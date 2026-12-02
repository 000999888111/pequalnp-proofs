import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128514__k13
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
theorem hh17 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh2 u bank a) : hh2 u bank (inv a):=by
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
theorem hhf {R u} {bank v} (w : Wire R) (h : hh2 u bank v) : hh2 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh74 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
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
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhf _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh52 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh2 u bank x ∧ hh2 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh17 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh17 hu ha,hb,cost_inv a,rfl⟩
theorem hh6d {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (comb d a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh52 hd ha hb
  rw [e,← cx,← cy]
  exact hh74 roots op hp hx hy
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
theorem hh1d {u} {bank : List (Wire Row)} {a} (h : hh2 u bank a) :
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
    (h : Reach u (roots.map observe) p bank) (hit : hh2 u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (observe T) → L ≤ p
def hh5 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh48 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh37 {u roots T L} (hp : proper T) (nT : hhc T = true) (nR : roots.all hhc = true)
    (essential : ∀ a ∈ roots,hh48 T roots a)
    (noRun : hh5 u T L roots.toFinset) : Lower u roots T (L + 1):=by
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
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : hh5 u (W T) K (rootsW R).toFinset) :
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
      hh5 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh5 u T cap ws.toFinset:=by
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
  ∀ s ∈ Ws,hh5 u (W T) k (s.map W).toFinset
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
theorem hh6 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh3 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh59 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh3 rows) = kept k (hh3 rows a) (ws.map (hh3 rows)):=by cases k <;> rfl
theorem hh30 {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh3 rows (comb d a b) = comb d (hh3 rows a) (hh3 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh60 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh3 rows goal) s (ws.map (hh3 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh59,hh30] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh40 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh3 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh3 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh2 u bs (hh3 rows goal) → L ≤ q) :
    L + mass (ws.map (hh3 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh41 nc (hh60 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh31 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh2 u (roots.map observe) (hh3 f (observe a))) ∧
    ¬Constant (hh3 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh3 f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f : Row → Row) (v : Nat) : Wire Row:=hh3 f (observe (W v))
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
    have e' := hh17 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh2 u bank (RF f a)) (hb : hh2 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh2 u next (RF f (nb o a b)) ∧ ∀ v,hh2 u bank v → hh2 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh30]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh52 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh2 u bank (RF f (P.getD i 0)):=by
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
      have out:=hh17 hn.1 got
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
  | cons v l ih=>rw [List.map_cons,hh2b]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh65 {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (hh3 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh3 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh3 f (observe (W T))) → c.2.1 ≤ p
theorem hh7e {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh5 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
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
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh3 f)):=by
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
    (h : hh5 u (W T) k ((s.map (permN l)).map W).toFinset) : hh5 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l,i < 5) (T : Nat) (s : List Nat)
      (h : hh5 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh5 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : hh5 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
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
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : hh5 false (W T) k (l.map W).toFinset:=by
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
    hh5 uB (W T) k (l.map W).toFinset:=by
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
    (hn : ∀ s ∈ next,hh5 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh5 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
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
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh5 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    hh5 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh5 u (W T0) k (sx.map W).toFinset)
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
    hh5 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (ht : TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a,ua,va,kaM)) (hb : WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    hh5 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (hn : ∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh5 u (W T) (k + 1) (s.map W).toFinset:=by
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
        hh5 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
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
    (hn : ∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset) :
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
theorem hh4 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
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
  have hs : ∀ a ∈ rootsW R,hh2 true ((rootsW R').map observe) (hh3 f (observe a)):=by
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
      have e : hh3 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e : hh3 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
def Wd : Index Nat:=(IB 228 (IB 114 (IB 57 (IB 28 (IB 14 (IB 7 (IL [0x30303030,0xcccccccc,0xf000f000,0xf000f444,0xf0c0f080,0xf0f0f0f0,0xfcccf888]) (IL [0xfcccfccc,0xfcfcfcfc,0xfff0fff0,0x44400000444,0x44400004444,0x444cccccccc,0x55500000444])) (IB 7 (IL [0xccc00000ccc,0xccc0000cccc,0xfff00000ccc,0x144400001444,0x3ccc00003ccc,0x444400004444,0x4444f000f444]) (IL [0x544400004444,0x544400005444,0x555500004444,0xaaaa0000aaaa,0xcccc0000cccc,0xccccf000fccc,0xfccc0000cccc]))) (IB 14 (IB 7 (IL [0xfccc0000fccc,0xffff0000cccc,0xc000cfcccfccc,0xe000e000e000e,0xaa00aa00aa00aa,0xcc008800cc0088,0xcc0088fcccf888]) (IL [0xcc00cc00cc00cc,0xcc00cc0ccc0ccc,0xcc00cccccccccc,0xcc00ccfcccfccc,0xcc44cc00cc44cc,0xee00ee00ee00ee,0xf000f000f000f0])) (IB 7 (IL [0xf000f030f030f0,0xf000f0c0f0c0f0,0xf000f0ccfcccfc,0xf000f0f0f0f0f0,0xf050f000f050f0,0xfa00fa00fa00fa,0xfc00f800fc00f8]) (IL [0xfc00fc00fc00fc,0xff00aa00ff00aa,0xff00aa33ff22aa,0xff00ff00000000,0xff00ff00c000c0,0xff00ff00cc00cc,0xff00ff00f000f0,0xff00ffcccccccc])))) (IB 28 (IB 14 (IB 7 (IL [0xff00ffff00ff00,0x202020202020202,0x222022202220222,0x333077700000000,0x333077700000444,0x3330fff00000ccc,0x808080808080808]) (IL [0x888088808880888,0xa0a0a0a0a0a0a0a,0xaaa0aaa08880888,0xaaa0aaa0aaa0aaa,0xc0c0c0c0c0c0c0c,0xccc08880ccc0888,0xccc08880fff0aaa])) (IB 7 (IL [0xccc0888cccc8888,0xccc0888cccccccc,0xccc0888fcccf888,0xccc0ccc0ccc0ccc,0xccc0ccccccccccc,0xccc0cccfcccfccc,0xccc4ccc0ccc4ccc]) (IL [0xcff08aa0cff08aa,0xe0e0e0e0e0e0e0e,0xeee0eee0eee0eee,0xf000f000f000f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0e0f0e0f0e0f0e]))) (IB 14 (IB 7 (IL [0xf0f0a0a0f0f0a0a,0xf0f0f0f00000000,0xf0f0f0f0c0c0c0c,0xfff0aaa0ccc0888,0xfff0aaa0fff0aaa,0xfff0aaaffffaaaa,0xfff0aaafffffaaa]) (IL [0xfff0bbb00000000,0xfff0fff00000000,0xfff0fff00c000c0,0xfff0fff0ccc0ccc,0xfff0ffff000f000,0x1010101010101010,0x1030103010301030])) (IB 7 (IL [0x10f010f010f010f0,0x2020202020202020,0x2030203020302030,0x20a020a020a020a0,0x20aa20aa20aa20aa,0x20f020f020f020f0,0x2222222222222222]) (IL [0x22aa22aa22aa22aa,0x2a2a2a2a2a2a2a2a,0x2aaa2aaa2aaa2aaa,0x3000300030003000,0x3000344430003444,0x30003ccc30003ccc,0x3000700030007000,0x3000705030007050]))))) (IB 57 (IB 28 (IB 14 (IB 7 (IL [0x3000744430007444,0x3030303030303030,0x30303030f0f0f0f0,0x3030707000004040,0x3030707030307070,0x3030747430307474,0x30cc308830cc3088]) (IL [0x30f030b030f030b0,0x30f030f030303030,0x30f030f030f030f0,0x30f070f030f070f0,0x30fc30fc30fc30fc,0x30ff30ba30ff30ba,0x30ff30ff30303030])) (IB 7 (IL [0x3222322232223222,0x3232323232323232,0x3300330033003300,0x3300770033007700,0x3322332233223322,0x3330333033303330,0x3333222233332222]) (IL [0x3333333300000000,0x3333333330003000,0x3333333330303030,0x3333777700000000,0x3333777700004444,0x33337777cccccccc,0x333f333f00000000]))) (IB 14 (IB 7 (IL [0x333f333f30003000,0x33cc33cc33cc33cc,0x33ff22aa33ff22aa,0x33ff33ff00000000,0x33ff33ff30003000,0x33ff33ff30f030f0,0x33ff77ff00000000]) (IL [0x33ff77ff00004444,0x3c3c3c3c3c3c3c3c,0x3ccc28883ccc2888,0x3ccc38883ccc3888,0x3ccc3ccc3ccc3ccc,0x3f003f003f003f00,0x3f3f3f3f00000000])) (IB 7 (IL [0x3ff03bb03ff03bb0,0x3ff03ff03ff03ff0,0x3fff2aaa3fff2aaa,0x3fff3aaa3fff3aaa,0x3fff3bbb00000000,0x3fff3fff00000000,0x3fff3fff30003000]) (IL [0x4444444444444444,0x5050505050505050,0x50f050f050f050f0,0x5444544454445444,0x5500550055005500,0x7000700070007000,0x7070707070707070,0x70f070f070f070f0])))) (IB 28 (IB 14 (IB 7 (IL [0x7350735073507350,0x7500750075007500,0x7530753075307530,0x7700770077007700,0x8080808080808080,0x80aa80aa80aa80aa,0x80f080f080f080f0]) (IL [0x8888888888888888,0x88aa88aa88aa88aa,0x8a008a008a008a00,0x8a8a8a8a8a8a8a8a,0xa000a000a000a000,0xa0a0a0a0a0a0a0a0,0xa0f0a0f0a0f0a0f0])) (IB 7 (IL [0xa222a222a222a222,0xa888a888a888a888,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaaaaaaaa88888888,0xaaaaaaaaaaaaaaaa,0xaeaeaeaeaeaeaeae]) (IL [0xaeeeaeeeaeeeaeee,0xaf00af00af00af00,0xafffaaaaaeeeaaaa,0xafffaaaaafffaaaa,0xb0b0b0b0b0b0b0b0,0xb300b300b300b300,0xb3a0b3a0b3a0b3a0]))) (IB 14 (IB 7 (IL [0xba00ba00ba00ba00,0xba30ba30ba30ba30,0xbabababababababa,0xbafabafabafabafa,0xbb00bb00bb00bb00,0xbbaabbaabbaabbaa,0xbcbcbcbcbcbcbcbc]) (IL [0xc0008000f000f000,0xc000c000c000c000,0xc000c000cccccccc,0xc000c000f000f000,0xc000c000f0f0f0f0,0xc000c444c000c444,0xc000c444f000f444])) (IB 7 (IL [0xc0c08080c0c08080,0xc0c08080f0c0f080,0xc0c08080f0f0b0b0,0xc0c08080f0f0f0f0,0xc0c0c0c000000000,0xc0c0c0c0c000c000,0xc0c0c0c0c0c0c0c0]) (IL [0xc0c0c0c0c0f0c0f0,0xc0c0c0c0cccccccc,0xc0c0c0c0f0c0f0c0,0xc0c0c0c0f0f0f0f0,0xc0c0c0c0ffc0ffc0,0xc0c0c4c4c0c0c4c4,0xc0c0c4c4f0c0f5c4,0xc0c0d0d0c0c0d0d0])))))) (IB 114 (IB 57 (IB 28 (IB 14 (IB 7 (IL [0xc0ccc0ccc0ccc0cc,0xc0f0c0f0c0c0c0c0,0xc0f0c0f0c0f0c0f0,0xc0ffc0ffc0c0c0c0,0xcc00cc00cc00cc00,0xcc00cc00cccccccc,0xcc00cc00ff00ff00]) (IL [0xcc00cc44cc00cc44,0xcc0ccc0ccc0ccc0c,0xccc0ccc0ccc0ccc0,0xcccc8888cccc8888,0xcccc8888fcccf888,0xcccc8888fcfcf8f8,0xccccc000ccccc000])) (IB 7 (IL [0xccccc888ccccc888,0xccccc888fffffaaa,0xcccccccc00000000,0xcccccccc00cc00cc,0xcccccccc0ccc0ccc,0xccccccccc000c000,0xccccccccc000c444]) (IL [0xccccccccc0c0c0c0,0xcccccccccccccccc,0xccccccccfcccfccc,0xccccccccfcfcfcfc,0xccccccccffccffcc,0xccfcc8f8ccfcc8f8,0xccfcccfcccfcccfc]))) (IB 14 (IB 7 (IL [0xccff88aaccff88aa,0xccffcceeccffccee,0xccffccff00000000,0xccffccffcccccccc,0xcf00cf00cf00cf00,0xcfc0cfc0cfc0cfc0,0xcfcf8a8acfcf8a8a]) (IL [0xcff0cff0cff0cff0,0xcfff8aaacfff8aaa,0xcfffceeecfffceee,0xcfffcfffcccccccc,0xd000d000d000d000,0xd0d0d0d0d0d0d0d0,0xd888d888d888d888])) (IB 7 (IL [0xddccddccddccddcc,0xdfccdfccdfccdfcc,0xe000e000e000e000,0xe0e0e0e0e0e0e0e0,0xe222e222e222e222,0xeac0eac0eac0eac0,0xeaeaeaeaeaeaeaea]) (IL [0xeafaeafaeafaeafa,0xec00ec00ec00ec00,0xeca0eca0eca0eca0,0xeccceccceccceccc,0xecececececececec,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeee0eee0eee0eee0])))) (IB 28 (IB 14 (IB 7 (IL [0xeeeeaaaaeeeeaaaa,0xeeeeeeeeeeeeeeee,0xefaaefaaefaaefaa,0xf000a000f000a000,0xf000f00000000000,0xf000f00030003000,0xf000f000c000c000]) (IL [0xf000f000cccccccc,0xf000f000f000f000,0xf000f000f030f030,0xf000f000f0f0f0f0,0xf000f000f300f300,0xf000f000fcccfccc,0xf000f050f000f050])) (IB 7 (IL [0xf000f44400000000,0xf000f44400004444,0xf000f44430007444,0xf000f444f000f444,0xf000f555c000c444,0xf000f555f000f444,0xf000fccc0000cccc]) (IL [0xf000fcccf000fccc,0xf030b030f030b030,0xf030f03030303030,0xf030f030f030f030,0xf030f474f030f474,0xf080f080f080f080,0xf0c0b080f0c0b080]))) (IB 14 (IB 7 (IL [0xf0c0f080f0c0f080,0xf0c0f0c0c0c0c0c0,0xf0c0f0c0f0c0f0c0,0xf0c0f0c0fcccfccc,0xf0ccf0ccf0ccf0cc,0xf0f0a0a0f0f0a0a0,0xf0f0f0f000000000]) (IL [0xf0f0f0f000f000f0,0xf0f0f0f030003000,0xf0f0f0f030303030,0xf0f0f0f0c000c000,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0c0f0c0f0,0xf0f0f0f0cccccccc])) (IB 7 (IL [0xf0f0f0f0f000f000,0xf0f0f0f0f0f0f0f0,0xf0f0f5f5c0c0c4c4,0xf0ffa0aaf0ffa0aa,0xf0fff0ff00000000,0xf0fff0ffc000c000,0xf0fff0ffc0ccc0cc]) (IL [0xf0fff0fff000f000,0xf222f222f222f222,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300,0xf333f222f333f222,0xf333f333c000c000,0xf333f333f000f000,0xf333f777c000c444]))))) (IB 57 (IB 28 (IB 14 (IB 7 (IL [0xf333f777f000f000,0xf333f777f000f444,0xf3c0f3c0f3c0f3c0,0xf3f0f3f033003300,0xf3f3a2a2f3f3a2a2,0xf3f3f3f300000000,0xf3f3f3f3c0c0c0c0]) (IL [0xf3f3f3f3f300f300,0xf888f888f888f888,0xf8f8f8f8f8f8f8f8,0xfaa0faa0faa0faa0,0xfaaafaaafaaafaaa,0xfafafafafafafafa,0xfc00f800fc00f800])) (IB 7 (IL [0xfc00fc00fc00fc00,0xfc54fc54fc54fc54,0xfcc0f880fcc0f880,0xfcc0fcc0fcc0fcc0,0xfccca888cccc8888,0xfccca888fccca888,0xfcccb888fcccb888]) (IL [0xfcccecccfccceccc,0xfcccf88800000000,0xfcccf888cccc8888,0xfcccf888ccccc888,0xfcccf888fcccf888,0xfcccf888fcfcf8b8,0xfcccfccccccccccc]))) (IB 14 (IB 7 (IL [0xfcccfcccf000f000,0xfcccfcccfcccfccc,0xfcf0fcf0cc00cc00,0xfcf0fcf0fcf0fcf0,0xfcfca8a8fcfca8a8,0xfcfcb8b8fcfcb8b8,0xfcfcececfcfcecec]) (IL [0xfcfcf8b8fcfcf8b8,0xfcfcf8f8ccccc8c8,0xfcfcf8f8ccfc88f8,0xfcfcf8f8fcfcf8f8,0xfcfcfcfc00000000,0xfcfcfcfccccccccc,0xfcfcfcfcfcfcfcfc])) (IB 7 (IL [0xfeeefeeefeeefeee,0xfef0fef0fef0fef0,0xfefefefefefefefe,0xff00aa00ff00aa00,0xff00ff0000000000,0xff00ff0033003300,0xff00ff00c000c000]) (IL [0xff00ff00cc00cc00,0xff00ff00f000f000,0xff00ff00ff00ff00,0xff00ff00ffccffcc,0xff00ff44ff00ff44,0xff00ff55cc00cc44,0xff30ba30ff30ba30,0xff30ff30ff30ff30])))) (IB 29 (IB 14 (IB 7 (IL [0xff33ff33cc00cc00,0xffaaffaaffaaffaa,0xffc0ff80ffc0ff80,0xffc0ffc0c0c0c0c0,0xffc0ffc0ffc0ffc0,0xffccbb88ffccbb88,0xffccff88ffccff88]) (IL [0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff0aaa0fff0aaa0,0xfff0fff000000000,0xfff0fff003300770,0xfff0fff00ff00ff0,0xfff0fff030003000])) (IB 7 (IL [0xfff0fff033303330,0xfff0fff0c000c000,0xfff0fff0ccc0ccc0,0xfff0fff0f000f000,0xfff0fff0fff0fff0,0xfffafffafffafffa,0xfffcfffcfffcfffc]) (IL [0xffff0000ffff0000,0xffff3030ffff3030,0xffff3300ffff3300,0xffffaaaacccc8888,0xffffaaaaeeeeaaaa,0xffffaaaaffffaaaa,0xffffbabaffffbaba,0xffffbbaaffffbbaa]))) (IB 14 (IB 7 (IL [0xfffff000fffff000,0xfffff030fffff030,0xfffff333fffff000,0xfffffaaaccccc888,0xfffffaaafffffaaa,0xfffffabafffffaba,0xfffffbbbfffffaaa]) (IL [0xffffffff00000000,0xffffffff00cc00cc,0xffffffff00f000f0,0xffffffff0ccc0ccc,0xffffffff0fff0aaa,0xffffffff30003000,0xffffffff30303030])) (IB 7 (IL [0xffffffffc000c000,0xffffffffc000c444,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc8888,0xffffffffcccccccc,0xfffffffff000f000]) (IL [0xfffffffff000f444,0xfffffffff030f030,0xfffffffff0c0f080,0xfffffffff0f0f0f0,0xfffffffff300f300,0xfffffffffcccf888,0xfffffffffcccfccc,0xffffffffff00ff00])))))))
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
theorem n0cfg : Cf n0R n0T n0E n0t 0 3 5 n0X:=hh4 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=(J (J (V 190) (J (J (V 286) (V 458)) (V 457))) (J (V 328) (J (J (V 473) (J (V 115) (V 163))) (J (J (V 196) (V 219)) (J (V 250) (V 276))))))
def n0d1:=F Wd 457 ((U 512 56 [0x1488a72588be]).take 5)
def n0x1:=(B n0d1)
def n0d2:=F Wd 457 (Y n0w 473 512 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 457 ((U 512 56 [0x521f4be]).take 3)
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
  exact hh6 n0B q3 (by decide +kernel)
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
theorem n1cfg : Cf n1R n1T n1E n1t 0 4 4 n1X:=hh4 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=(J (J (V 286) (J (V 190) (V 250))) (J (J (V 457) (J (V 105) (V 473))) (V 328)))
def n1d1:=F Wd 457 ((U 512 56 [0x2911e]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 457 (Y n1w 473 512 [0x70e23e5])
def n1x2:=(B n1d2)
def n1d3:=F Wd 457 ((U 512 56 [0x521f4be]).take 3)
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
  exact hh6 n1B q3 (by decide +kernel)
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
theorem n2cfg : Cf n2R n2T n2E n2t 0 2 6 n2X:=hh4 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2d1:=F Wd 457 ((U 512 56 [0x17fb17248841]).take 5)
def n2x1:=(B n2d1)
def n2d2:=F Wd 457 ((U 512 56 [0x5fe90bee4d21f441]).take 7)
def n2x2:=(B n2d2)
def n2d3:=F Wd 457 ((U 512 56 [0x521f4be]).take 3)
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
  exact hh6 n2B q3 (by decide +kernel)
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
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 4 n3X:=hh4 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3d2:=F Wd 457 ((U 512 56 [0x521f4be]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh6 n3B q2 (by decide +kernel)
def n4T:=0x1616161616161616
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
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 3 5 n4X:=hh4 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (J (J (J (V 351) (J (V 63) (V 150))) (J (J (V 187) (V 281)) (J (V 460) (J (V 58) (V 79))))) (J (J (J (J (V 105) (V 164)) (J (V 175) (V 181))) (J (J (V 183) (V 191)) (J (V 205) (V 268)))) (V 459))) (J (V 190) (V 457))) (J (J (J (J (V 354) (J (J (V 386) (V 473)) (V 65))) (V 458)) (V 250)) (J (J (J (J (V 107) (V 178)) (V 383)) (J (J (V 219) (V 276)) (V 286))) (V 328))))
def n4d1:=F Wd 457 ((U 512 56 [0xbfc5392cd5f7252c6b]).take 8)
def n4x1:=(B n4d1)
def n4d2:=F Wd 457 (Y n4w 473 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n4x2:=(B n4d2)
def n4d3:=F Wd 457 (Y n4w 473 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n4x3:=(B n4d3)
def n4d4:=F Wd 457 (Y n4w 473 512 [0x7eeadea8f7ab1])
def n4x4:=(B n4d4)
def n4d5:=F Wd 457 ((U 512 56 [0x521f4be]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 6:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1 : L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2 : L n4T 2 n4d2:=(f2 n4d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n4d3.length:=by decide +kernel
  have f4:=S n4cfg (nx:=n4x3) q3 e3 rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n4d4.length:=by decide +kernel
  have f5:=S n4cfg (nx:=n4x4) q4 e4 rfl
  have q5 : L n4T 5 n4d5:=(f5 n4d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh6 n4B q5 (by decide +kernel)
def n5T:=0x35a035a035a035a
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x9999,6,[0,2,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zNil))))))
def n5C:=(BC (C 65536 7 4194304 23 [0x210047840114800008401040000040000180000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 7 6 10 n5X:=hh4 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5d5:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 6:=by
  have f5:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 4) rfl rfl
  have q5 : L n5T 5 n5d5:=(f5 n5d5 (U 8 170 [0x30a092611092124d2090249]) (by decide +kernel))
  exact hh6 n5B q5 (by decide +kernel)
def n6T:=0x2ee02ee02ee02ee
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 7 9 n6X:=hh4 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6d3:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n6B q3 (by decide +kernel)
def n7T:=0x8e8e8e8e8e8e8e8e
def n7R : List Nat:=[0,1,2]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 4 4 n7X:=hh4 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7d3:=F Wd 457 ((U 512 56 [0x521f4be]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n7B q3 (by decide +kernel)
def n8T:=0x8ee08ee08ee08ee
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6042) n7B n7L (by decide +kernel)) (zNil))
def n8C:=(BC (C 65536 1 2 512 [0x0]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 1 7 9 n8X:=hh4 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d4:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n8B q4 (by decide +kernel)
def n9T:=0x256025602560256
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil))
def n9C:=(BC (C 65536 3 131072 30 [0x200470021]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 3 5 11 n9X:=hh4 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d4:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh6 n9B q4 (by decide +kernel)
def n10T:=0x356035603560356
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n10C:=(BC (C 65536 4 131072 30 [0x8011c008a00420000]))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 4 6 10 n10X:=hh4 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d4:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 4 256 [0xe5400]) (by decide +kernel))
  exact hh6 n10B q4 (by decide +kernel)
def n11T:=0x18e018e018e018e
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xa5a5,4,[1,0,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x4620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x642) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n0B n0L (by decide +kernel)) (zNil))))))
def n11C:=(BC (C 65536 11 4194304 23 [0x900450401149004180000010042040105000004400848000060000000000]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[],[0]],[1,2,3,7,8],[0,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 11 5 11 n11X:=hh4 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (V 393) (J (J (J (J (V 132) (V 133)) (J (V 386) (V 400))) (J (J (V 407) (V 418)) (V 460))) (V 190))) (J (J (V 250) (V 328)) (J (J (V 457) (J (J (V 473) (V 286)) (J (V 354) (V 383)))) (J (J (J (V 406) (V 417)) (J (V 458) (V 459))) (J (J (V 461) (J (V 40) (V 47))) (J (J (V 79) (V 82)) (J (V 84) (V 129))))))))
def n11d3:=F Wd 457 ((U 512 56 [0xc4be97c54]).take 4)
def n11x3:=(B n11d3)
def n11d4:=F Wd 457 (Y n11w 473 512 [0x239dd5c72d6bce68edbdea3ca34254e329d1194e08ca77f329d7cca71f329dbcca72f])
def n11x4:=(B n11d4)
def n11d5:=F Wd 457 ((U 512 56 [0x343cdc86279989b15239789a4479f4be]).take 14)
def n11x5:=(B n11d5)
def n11d6:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 7:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0x11101905b75a8602]) (by decide +kernel))
  have e4 : 14 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5 : L n11T 5 n11d5:=(f5 n11d5 (U 64 85 [0x110a208a04491f01400904458004e1d411009308104100104098094131404458000f0920845409870070000080012d30473521025c3080000943002002000000,0x101041044041]) (by decide +kernel))
  have e5 : 4 = n11d5.length:=by decide +kernel
  have f6:=S n11cfg (nx:=n11x5) q5 e5 rfl
  have q6 : L n11T 6 n11d6:=(f6 n11d6 (U 32 102 [0x91c108a2120a02081a12018010160]) (by decide +kernel))
  exact hh6 n11B q6 (by decide +kernel)
def n12T:=0x3dc03dc03dc03dc
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n0B n0L (by decide +kernel)) (zNil)))))
def n12C:=(BC (C 65536 7 2097152 24 [0x24011f00000a6144480220000020000080000]))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 7 7 9 n12X:=hh4 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=(J (J (V 328) (V 393)) (J (J (V 250) (J (J (V 41) (V 81)) (J (V 293) (V 371)))) (J (V 190) (J (J (V 417) (V 459)) (J (V 473) (V 457))))))
def n12d3:=F Wd 457 ((U 512 56 [0xc4dce90be]).take 4)
def n12x3:=(B n12d3)
def n12d4:=F Wd 457 (Y n12w 473 512 [0x278bc34bfc175fc165])
def n12x4:=(B n12d4)
def n12d5:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 6:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (U 16 128 [0x87a91111111111020000000020010000]) (by decide +kernel))
  exact hh6 n12B q5 (by decide +kernel)
def n13T:=0x24e024e024e024e
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x624) n3B n3L (by decide +kernel)) (zNil)))
def n13C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 2 5 11 n13X:=hh4 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d3:=F Wd 457 ((U 512 56 [0xa43e97c23]).take 4)
def n13x3:=(B n13d3)
def n13d4:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh6 n13B q4 (by decide +kernel)
def n14T:=0x1818181818181818
def n14R : List Nat:=[0,1,2]
def n14E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 0 2 6 n14X:=hh4 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=(J (J (V 328) (J (J (J (V 354) (V 459)) (J (V 473) (V 65))) (J (J (V 178) (V 286)) (J (V 458) (J (V 105) (V 107)))))) (J (J (J (J (J (V 115) (V 129)) (J (V 164) (V 183))) (J (J (V 187) (V 196)) (J (V 281) (V 336)))) (V 190)) (J (V 457) (V 250))))
def n14d2:=F Wd 457 (Y n14w 473 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n14x2:=(B n14d2)
def n14d3:=F Wd 457 (Y n14w 473 512 [0x11122deb3dc59e999e82cf5e67ba])
def n14x3:=(B n14d3)
def n14d4:=F Wd 457 ((U 512 56 [0x521f4be]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f2:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 1) rfl rfl
  have q2 : L n14T 2 n14d2:=(f2 n14d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n14d2.length:=by decide +kernel
  have f3:=S n14cfg (nx:=n14x2) q2 e2 rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh6 n14B q4 (by decide +kernel)
def n15T:=0x22e022e022e022e
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x4271) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n2B n2L (by decide +kernel)) (zNil)))))
def n15C:=(BC (C 65536 4 2097152 24 [0xc00004000010000000000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 4 5 11 n15X:=hh4 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=(J (J (J (V 105) (V 190)) (J (V 457) (J (V 49) (V 383)))) (J (J (V 250) (J (J (V 417) (V 460)) (J (V 473) (V 35)))) (J (V 393) (V 328))))
def n15d2:=F Wd 457 ((U 512 56 [0x520d231]).take 3)
def n15x2:=(B n15d2)
def n15d3:=F Wd 457 (Y n15w 473 512 [0x5f70b98c9f1d])
def n15x3:=(B n15d3)
def n15d4:=F Wd 457 (Y n15w 473 512 [0x12babee627c84f99d])
def n15x4:=(B n15d4)
def n15d5:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f2:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 1) rfl rfl
  have q2 : L n15T 2 n15d2:=(f2 n15d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n15d2.length:=by decide +kernel
  have f3:=S n15cfg (nx:=n15x2) q2 e2 rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact hh6 n15B q5 (by decide +kernel)
def n16T:=0x2ce02ce02ce02ce
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil))
def n16C:=(BC (C 65536 1 2 512 [0x0]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 1 6 10 n16X:=hh4 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d3:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 4:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n16B q3 (by decide +kernel)
def n17T:=0x3ee03ee03ee03ee
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zNil)))
def n17C:=(BC (C 65536 4 1048576 25 [0x10047100440000080000]))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 4 8 8 n17X:=hh4 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d4:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 5:=by
  have f4:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 3) rfl rfl
  have q4 : L n17T 4 n17d4:=(f4 n17d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh6 n17B q4 (by decide +kernel)
def n18T:=0xafcfe000afcfe
def n18R : List Nat:=[0,1,2,3,4]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xaaaaaaaa,4,[3,2,1,4],true)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x92461) n6B n6L (by decide +kernel)) (zNil))
def n18C:=(BC (C 65536 1 2 512 [0x0]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,4,5,6,7,10,11,12,13,14,15,17,19],[0,8,9,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 1 15 17 n18X:=hh4 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18d4:=F Wd 457 ((U 512 56 [0x1a4c4d21f4be]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n18B q4 (by decide +kernel)
def n19T:=0x1aa01aa01aa01aa
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n19C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 5 5 11 n19X:=hh4 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d4:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh6 n19B q4 (by decide +kernel)
def n20T:=0x13c013c013c013c
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x5555,6,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f,4,[1,0,3],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6204) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zNil)))))
def n20C:=(BC (C 65536 9 2097152 24 [0x100470802284010c2008210021000006000020000080000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 9 5 11 n20X:=hh4 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20d6:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 7:=by
  have f6:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 5) rfl rfl
  have q6 : L n20T 6 n20d6:=(f6 n20d6 (U 16 128 [0x827261512141303033033302033301]) (by decide +kernel))
  exact hh6 n20B q6 (by decide +kernel)
def n21T:=0x246024602460246
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zNil))
def n21C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 5 4 12 n21X:=hh4 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d4:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 5:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh6 n21B q4 (by decide +kernel)
def n22T:=0x3de03de03de03de
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[0,2,1],true)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n2B n2L (by decide +kernel)) (zNil))))))
def n22C:=(BC (C 65536 5 4194304 23 [0x1800004000000000080000080000]))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 5 8 8 n22X:=hh4 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22d5:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 6:=by
  have f5:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 4) rfl rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 8 170 [0x92492648e40490441024c2]) (by decide +kernel))
  exact hh6 n22B q5 (by decide +kernel)
def n23T:=0x166e166e166e166e
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x5555,4,[2,3,1],true),(0xaaaa,4,[2,3,1],true),(0x3333,4,[2,3,0],true),(0xcccc,4,[2,3,0],true),(0xf0f,4,[0,3,1],true),(0xf0f0,6,[0,1,3],false),(0xff,4,[0,2,1],true),(0xff00,6,[0,1,2],false)]
def n23z1 : List SliceD:=[(0x9999,5,[2,3,0],false),(0xa5a5,4,[1,3,0],false),(0xaa55,4,[1,2,0],false),(0xc3c3,4,[0,3,1],false),(0xf00f,4,[0,1,2],false)]
def n23Z : List SliceD:=(n23z0 ++ n23z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (zAppend (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x5360) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x5306) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x5063) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n4B n4L (by decide +kernel)) (zNil))))))))) (show hh0 n23R n23T n23z1 from zCons (mkMap (m:=0x4266) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n1B n1L (by decide +kernel)) (zNil)))))))
def n23C:=(IC 48 (IC 16 (BC (C 65536 16 4194304 23 [0xa9a483a2022a8808810020a4008a90021a40082a2120e0000280000400003000000000020000060000080000])) (IC 16 (BC (C 65536 16 8388608 22 [0xc20043040101d1010c10020720042a9990e080213a212080000004008d51010ba6a20020045200001c80102a6a20])) (BC (C 65536 16 8388608 22 [0x54d042a9ac85c802031002054c288a40111d10912a212254d641400000880103a692072008f60000148021a90023])))) (IC 32 (IC 16 (BC (C 65536 16 4194304 23 [0xa9ac8b10044e4011390043a99903a6a23a9851ea6a22e4008aa6922e4008fa6a22a9a486a2142a91487a6821])) (BC (C 65536 16 4194304 23 [0xc4011e10020a995029004684008aa6542a98d17a4447a9990aa6244e99903a6144840113a6540a8890aa4122]))) (IC 16 (BC (C 65536 16 4194304 23 [0xa98116a6923a9150790041a9050a90041a99106a6247e9891fa6147e9050290042a4010210047c4008a90047])) (BC (C 65536 4 4194304 23 [0xe4010aa6246a9851aa6741])))))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[2],[0],[0,2]],[1,2,3,5,6,9,10,12],[0,4,7,8,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 100 8 8 n23X:=hh4 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=(J (J (J (J (J (V 350) (J (J (V 188) (J (J (V 311) (V 352)) (V 64))) (J (V 115) (V 219)))) (J (J (J (V 232) (J (V 67) (V 106))) (J (J (V 167) (V 168)) (J (V 183) (V 186)))) (J (J (J (V 196) (V 275)) (J (V 282) (V 283))) (V 353)))) (J (V 286) (J (J (V 417) (J (J (V 461) (J (V 385) (V 41))) (V 105))) (V 460)))) (J (V 250) (J (V 458) (J (J (J (V 273) (V 371)) (J (J (V 123) (V 174)) (J (V 179) (V 184)))) (J (J (J (V 201) (V 203)) (J (V 335) (J (V 74) (V 80)))) (J (J (J (V 99) (V 103)) (J (V 176) (V 177))) (J (J (V 185) (V 192)) (J (V 198) (V 268))))))))) (J (J (J (J (V 459) (J (J (J (J (V 270) (V 272)) (J (V 276) (J (V 31) (V 40)))) (J (J (J (V 166) (V 202)) (J (V 269) (V 284))) (V 169))) (V 178))) (V 190)) (J (J (V 473) (V 293)) (V 457))) (J (V 328) (V 393))))
def n23h : Code:=(J (J (V 2) (J (J (J (J (J (V 11) (V 67)) (J (J (V 15) (V 32)) (J (J (J (V 26) (V 34)) (J (V 36) (V 40))) (J (J (V 53) (V 69)) (J (V 76) (V 77)))))) (V 12)) (J (J (J (V 8) (J (V 33) (V 37))) (J (V 9) (J (J (J (V 80) (V 86)) (J (V 99) (V 16))) (V 17)))) (V 6))) (V 100))) (J (J (J (J (V 5) (J (V 7) (J (J (V 44) (J (V 18) (V 46))) (J (J (V 70) (V 83)) (J (V 84) (V 90)))))) (V 4)) (V 1)) (J (V 0) (J (J (J (J (J (J (J (V 20) (V 38)) (J (V 48) (V 62))) (J (J (V 66) (J (V 31) (V 47))) (J (J (V 52) (V 56)) (J (V 57) (V 58))))) (J (J (J (J (V 61) (V 71)) (J (V 72) (V 73))) (J (J (V 75) (V 85)) (J (V 87) (V 88)))) (J (J (J (J (V 14) (V 22)) (J (V 25) (V 29))) (J (J (V 30) (V 39)) (J (V 41) (V 49)))) (J (J (J (V 50) (V 51)) (J (V 60) (V 63))) (J (J (V 64) (V 65)) (J (V 74) (V 79))))))) (J (J (V 27) (J (J (J (J (V 81) (V 82)) (J (V 89) (V 91))) (J (J (V 93) (V 94)) (J (V 95) (V 96)))) (V 54))) (V 10))) (J (J (J (V 55) (V 45)) (J (J (J (V 19) (V 21)) (J (V 43) (V 59))) (V 42))) (J (J (J (J (V 68) (V 92)) (V 24)) (V 35)) (J (J (V 78) (J (J (J (V 97) (V 98)) (V 13)) (V 28))) (V 23))))) (V 3)))))
def n23j : Code:=(J (J (J (J (V 3) (J (J (J (V 44) (J (V 18) (V 46))) (J (J (V 70) (V 83)) (J (V 84) (V 90)))) (J (J (J (J (V 20) (V 38)) (J (V 48) (V 62))) (J (J (V 66) (J (V 31) (V 47))) (J (J (V 52) (V 56)) (J (V 57) (V 58))))) (J (J (J (J (V 61) (V 71)) (J (V 72) (V 73))) (J (J (V 75) (V 85)) (J (V 87) (V 88)))) (J (J (J (J (V 14) (V 22)) (J (V 25) (V 29))) (J (J (V 30) (V 39)) (J (V 41) (V 49)))) (J (J (J (V 50) (V 51)) (J (V 60) (V 63))) (J (J (V 64) (V 65)) (J (V 74) (V 79))))))))) (J (J (V 468) (J (J (V 27) (J (J (J (J (V 81) (V 82)) (J (V 89) (V 91))) (J (J (V 93) (V 94)) (J (V 95) (V 96)))) (V 54))) (V 10))) (V 465))) (J (J (V 2) (V 464)) (J (J (V 5) (J (V 473) (J (V 55) (V 45)))) (J (J (V 470) (J (J (J (V 19) (V 21)) (J (V 43) (V 59))) (V 42))) (J (J (J (J (V 68) (V 92)) (V 24)) (V 35)) (V 12)))))) (J (J (J (V 463) (J (J (J (J (V 78) (J (J (J (V 97) (V 98)) (V 13)) (V 28))) (V 23)) (J (V 11) (V 67))) (V 0))) (J (J (J (J (V 472) (V 474)) (J (V 475) (J (V 15) (V 32)))) (J (J (J (J (J (V 26) (V 34)) (J (V 36) (V 40))) (J (J (V 53) (V 69)) (J (V 76) (V 77)))) (V 8)) (J (V 476) (V 478)))) (J (J (J (J (V 33) (V 37)) (V 9)) (J (V 469) (J (J (J (V 80) (V 86)) (J (V 99) (V 16))) (V 17)))) (V 6)))) (J (V 100) (J (J (V 4) (J (V 7) (J (V 479) (J (V 471) (V 477))))) (J (V 1) (J (V 466) (V 467)))))))
def n23g : Index (Nat × Nat):=(IB 8 (IL [(2,2),(0,0),(1,1),(3,3),(4,4),(3,0),(0,2),(2,4)]) (IB 4 (IL [(0,3),(1,2),(2,0),(0,1)]) (IL [(2,1),(1,0),(1,5),(12,12),(5,1)])))
def n23d2:=F Wd 457 ((U 512 56 [0x5cec1cad0f2f035e8f726e761e557a3d1ce4d7a3c1f]).take 19)
def n23x2:=(B n23d2)
def n23d3:=F Wd 457 (Y n23w 473 512 [0x993b86300c67381b701418c055378107698049d32a8c670ba34c0263a625768e9898d469805b34caa686f026b340d391])
def n23x3:=(B n23d3)
def n23d4:=F Wd 457 (Y n23w 473 512 [0xf698efb7b48a5f6f41d8b7695da3bda6351be614b0ded4a2dda1ec8de061ed515b37b43d3eded311f6f698f7b7ce68ddabf3768516ed1bc91bdd53437a63a3ac,0x1f3b80f036e0754de0e75e68dda448ad5980d560726aa9e189deea8df86ba37f0d1fb7b8a95376f0346f541cdda4471d])
def n23x4:=(B n23d4)
def n23d5_0:=F Wd 457 (Y n23w 473 512 [0x716ed4976cded4ec34177b52c27dbda112662ef6a4a0ca5ded148fb7b5240c45def9dd79da29ef6f7ceea89bce2cfc352ddd56c6ed4b79237baa9d0deeaa4765,0x5bb52b42b76a6b9bb52ad2b76a558566a48143752414a561bda36175d79dec296ed497376a58646fe187f0ea9bbaa07af3e7affb9dc2ca83eab84b76a7b9bbaa,0xa96ed4f763bda9c77dbdae12beded4aacbbd4aa8bbda296ed316ed4d768ef6a71a8deeaa5005ded39dec292edee3e5e77b083da9e0f699050f698e596eb8490,0x1ed700f6998596edec3dd51bb41cddd503c0f9d8e])
def n23d5_1:=F Wd 457 (Y n23w 473 512 [0xa4453769fcdda9e186eeaafd3bdd54f46f75527edec22a7bb7f09bd539dac73b8b979dc58bcee1e5e761141aa101ed4f07b4fe0f698a50f4c12cb46f69cc596e,0x1f39d51bb8c15bcee39c1cebcc3f0052ce02cebcea1ee603ea9ced60707b])
def n23d5:=(n23d5_0 ++ n23d5_1)
def n23x5:=(I 64 (B n23d5_0) (B n23d5_1))
def n23d6:=F Wd 457 (Y n23w 473 512 [0x141ed080f5c03da1e96ed4906ed4ad4adda9c5bb5250c37b526d2ef683da11391bda07be775e77fe41ed7096ed62dda9521766f6a4c85ded4984bbdf3baa948,0x1aa07b4887be76839376879bb4313bda9eedf5e769cee32541ed08968ded4ad8bbda96eded1bb40f7ceebced14e3bda957977b52dda9c7477b41ed0892edee085,0x1fc30fe1d43df3b])
def n23x6:=(B n23d6)
def n23d7:=F Wd 457 (Y n23w 473 512 [0x3dd43da29ded4b46f6a71ded4b0ded4ec])
def n23x7:=(B n23d7)
def n23d8:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 9:=by
  have f2:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 1) rfl rfl
  have q2 : L n23T 2 n23d2:=(f2 n23d2 (U 16 128 [0xcccc]) (by decide +kernel))
  have e2 : 6 = n23d2.length:=by decide +kernel
  have f3:=S n23cfg (nx:=n23x2) q2 e2 rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 128 73 [0xeba74660408f8c187c664ca3340c183368c1833402183099619a066819a3464]) (by decide +kernel))
  have e3 : 17 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 256 64 [0x10c0c03034e4e4e4e4f3e4e4e4b4e00000a0100050000206c03716b0402020c6a0c0c0c0c0c0018006e03170300691568716771001703040202030366711303,0x717402020c8176657383720c70647f1717756e6f7603656d0c0c]) (by decide +kernel))
  have e4 : 35 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(A (f5 n23d5_0 (G 463 n23g (Y n23j 100 512 [0x1582a55ab64641fab4d4c9b93f17d8ec0cfbe3e0e133334bc9959c719d81a5d5479182de7ca8471596bf070ac666068665736b9015e0cafe3fc4cbbe0fa85dd4,0xe4dac68fc01c38a83541329702c826d9e0c466c675df51ed9f980e3420d0a1afa240dcea8ee0bb92db096d8781b19a2c62387e95702bac11adeb195b5c7a3ad,0x2774f369dfae4a716b775c7ed3bc158a76e1a82b9d38e23ffe23ffe22fbe2e3c6c6fdd4a3efe37af5efdfc6fc7fdff940b80e0cb7652371180decc48e22d51bf,0x104cb9e9e3937e4d490976da736534fda74d2db4e4fe3fc4cbd515ade7d42e85d47ee236ecadb895dbb2b261e7a49532d53af3d29396b256e9c953bf5c97bae,0x4f2fa9755a33738ab6849124960d2480d23b3171db682416da45c01d58f4d1630fe08f470a95ac58ad7fffffdf7c44444669049cacd4c8ead53a339b07ea8278,0x123efbeeeef567aad5ab56ad59e9e4dbaa7879353c9ddf5ea72606560856846796189c4d53c3cd5a4739e9e3bbcd553a39764bc49092157af5cbbbe83789f997e,0x5e124baf2490b956ad5ab9aaa])) (by decide +kernel)) (f5 n23d5_1 (G 463 n23g (Y n23j 100 512 [0x25a56eceaed2472c1cae2e9670f4ad96fe9670f4ad86fd3a74e98a8234e9f8469d31ba74e951b11a42a69107254e760929e954aec155508ac07a6436e5206d2,0x56a410fccb94e4a9dca422720fd5b90b1a1e5aa01f19f5fc7f888ca32240f6cfa85d6ba821a41af4ad56faaa115c5702334b0ad5a23d847d9f8a679441ca1cae,0xfc765f89941154233ea6a175f9809403cc04e45afef38be5795e55f0ab76d30f0783d98c11307f74533d8a7867f65a1ca1da1647bbb9dd88114ad2a713e716c,0xfe2399fe62b295413bd84c8f93e324333c63e0fd959515656565f9208091528d8d8b163637ab56bd568cdcd0ad92d06cf874a9565ba909d7128279079f1d2c8,0x7bc18e294facd2d0cc473333f])) (by decide +kernel)))
  have e5 : 95 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6 : L n23T 6 n23d6:=(f6 n23d6 (Y n23h 100 512 [0x1256a5aa478bc499ff990ff0fff35eff99ff7f321fefc03f7efff800f192405aa5e2066c69c4ca66490001a30067c6ad2f1994ccc9a2400c346b86326b9632e0,0x3ffff7edb6db6a875b75f6bff6db6fdad98bbf6175b74bdeb8fe2c7436fd53f00b6db6dffff00b6d9b6a36d2db6fda016db6dadb6db6db72db45b6375b6dc8f1,0x1a5ce7cca8ed811eb34f0b8b9e75b6bb6ffbf7f7edb9ea61edb415b740adbf411e350dad4c1170db43436bf7f66d423d2eadb9c3436bb863d773b6b6db6dffff,0x17efdfd6dbb66da8db4b6eadadbfb410b820408102042e2ed7c08f1a868652949f99f79fb1f73fddf773e63b6996ce451445e40f5b5ad0200f3a99355f65de3de,0xf87efbfff9991799990cca0349c643332713884333281d333333787b5f5ce583685ca074cec4d8fb11f336db6db6db6db6edb6db74eb50e7582040815b6db6bf,0x28a3295a2c9495edfb78ed4e3abdf69321f37402db6db6db6666402db66d2db6fd75db645c5ce282d3211793fe09c4333ff33ffe71ff0fffffccffbfb27ffebc,0x1466b34b685a86d6f6e89c016db6c0f568f4b6db603adae03a86da1b6d4460db8498b450dbb8d7aa86dbedda20d4a4a4ad16b7b7b742eb8a171ad01b43f1b79,0x6db4b6e3b5bdba2f005b685b6f3b59aa96df80eb01cddb69dcef71b8dc51590badededd290b8109b5ad5c40da178dbca28cdc515ae371f6fe6513a9bf58ae836,0x6db71d8e791f913adb6f6db1e2bc56f6d81ebced6142a1b436db498b4508684ff91d8336d46da1b6bc41b02d78fadb68052e8b24748e8ad6da0163d6db6dba2d,0x3200486de40804dbdbc81ae013ae48e0c81a28004a503c6302614cc2999084333333ae1219a16d7940648699d798536c2990da1d4ebbe34b77231cb05a01696d,0x1fff7b6900451000021e002a073e080e10201a5de03f9e001f4b6f9011000094a33c632803aa087fffd2b83e94de03ffffaa0f0fffbe7757524f7f86d7eddd7aa,0x6b993da514648ccc8d6a5a09024f79977aff2f327707d14d3023b67d4df79aa69cd43434342ebf7efdfb6dbb5bd7793fa5b7e7ff77edbaa8000842100ffff00f,0xb6dfb6fdb7edbf6dbfffffffff77edd6a952a5543434342fdfbf7eddaa1d5b9fff47e7cfffd79edbb6aaea54a952a54abab2b2b2b2a868652949fbf9a63b6506,0x210a307500f09eae8f37aacde8f547a67fe67ffffedb7e67fdfcc9fffaf3dfdb6ffdb454dc528339bb7f6629a7f3d37e63fa577caffefefee2a6e293d9b6db,0x210e0073d8cf6b403c3184a9c6309d3a5e5e5c6a74e35a1e297a46d7d7d77efe514675e9183686671f8396233b9595b8935f5c02666402666403fffe400a0e,0x988018ca52f231602c30c26da4afd200451018088067f001a0ceafce5dabb3d31fbf7edb6dbff7aede4fedd13f0dbeff38ced2f2eaccc021c870003dfbfffd6e,0x5b6db1badb6dba2001d983e1c20402404406d84a501f87707cd8d8fdd85bf1b0900265e5e401cbcbb82696c6c677cd37a40d00db094a078db61a03197979754e,0x16ea0f797ad2d2d0968341dc37363637e360eb4e6ceb9cd076b8cdbcedb67e27275be6f4f3daedb6b6db6db69fd5d114459aaf1f5a2a368b6e5b7edb1b75b7edb,0xd94e9460d616a13e6044f0ed9d5f99af1ab7bc067f3ad453ac7cca0d5cc9ed9cce368b6e5b7edb1bb70437081ce56db616c376db6db1b6db6c2f3801202203,0x1018cd1803eec06cf9f3e76d16dcb6f4db1db6db6badb6db6db6db6a1d5bce4f9f3e7cf9f393ca2893a33318c6b59f40b9cc66ec6dc6ccd7b982df13f3367b6e,0x752dc9f11fb6db458e6378de6b6db0b3e3f11b6dc3f4b6db6db6b0c36cfd9b6e5e331bcccc87c64d7c40024f346023794969165eeb8ef8849f303131bccc81f1,0x5bf6db]) (by decide +kernel))
  have e6 : 48 = n23d6.length:=by decide +kernel
  have f7:=S n23cfg (nx:=n23x6) q6 e6 rfl
  have q7 : L n23T 7 n23d7:=(f7 n23d7 (U 512 56 [0x3a198028c3b19c020b1b82cd8011b805340105804d498018dc06680182c06170b85cdc013480e369b038040e374b805d66b030040c0b33805226e00a04d203,0x3e9f00c0303024fc0366b240a6d3480c0c02030080223009e00c06030180277011c846233a8080c0601320020139c68f2070081c467100818ee020301802b4,0x38080e2d428080cd701401fe67013bd0e7e010180c030484412805181422053981412058180c22036980c120364814d20341b89047f56ab00e03038455c03,0x5005d06e36804001b002e0000a002219ccd00338006e00a0dc4823f8180c020322404a5168b50c02030180508018b406d70101806060301994034400e170a,0x131588f37939404040381c0eb9020080c060322404d101194c8934921404cc36241000a0d82920960001c3607002f97a66000181406002391a010d8063001,0x180807010180c06030180c040301c04040381c0f19020080c06033a40471]) (by decide +kernel))
  have e7 : 6 = n23d7.length:=by decide +kernel
  have f8:=S n23cfg (nx:=n23x7) q7 e7 rfl
  have q8 : L n23T 8 n23d8:=(f8 n23d8 (U 128 73 [0xc1c369d61c3f9ca18373ee1c3ede218367e193466]) (by decide +kernel))
  exact hh6 n23B q8 (by decide +kernel)
def n24T:=0x11b5aaa011b5aaa
def n24R : List Nat:=[0,1,2,3,4]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,0,16)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x33333333,9,[0,4,2,3],false),(0xcccccccc,7,[2,3,4,0],false),(0x30303030,6,[0,3,4],false),(0x33003300,6,[0,2,4],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x48602) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x65319) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n4B n4L (by decide +kernel)) (zNil)))))
def n24C:=(IC 16 (BC (C 65536 16 2097152 24 [0x803204011c200881006808011040084200c610060080218401000000010023080106000020000080000])) (BC (C 65536 1 131072 30 [0x10067])))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,3,5,7,9,11,12,14,16,17,19,20,24],[0,2,4,6,8,10,13,15,18,21,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 17 13 19 n24X:=hh4 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d9:=F Wd 457 ((U 512 56 [0x1a4c4d21f4be]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 10:=by
  have f9:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 8) rfl rfl
  have q9 : L n24T 9 n24d9:=(f9 n24d9 (U 32 102 [0x1404f0b82d0882c2802028401004010048b50d22120e1098a101401]) (by decide +kernel))
  exact hh6 n24B q9 (by decide +kernel)
def n25T:=0x2ccce0002ccce
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xaaaaaaaa,4,[2,1,3,4],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x86341) n16B n16L (by decide +kernel)) (zNil))
def n25C:=(BC (C 65536 2 131072 30 [0x200820000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,2,3,6,7,10,11,14,15,17],[0,4,5,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 2 10 22 n25X:=hh4 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d4:=F Wd 457 ((U 512 56 [0x1a4c4d21f4be]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 2 512 [0x4]) (by decide +kernel))
  exact hh6 n25B q4 (by decide +kernel)
def n26T:=0x3d403d403d403d4
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,4,[1,2,0],false),(0x9999,4,[2,0,3],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x426) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6244) n0B n0L (by decide +kernel)) (zNil)))))))
def n26C:=(BC (C 65536 13 4194304 23 [0x90021a000011004444011c1002149a88d9002344008c000002000018000040000200000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[],[1]],[2,4,6,7,8,9],[0,1,3,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 13 6 10 n26X:=hh4 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (J (V 190) (V 457)) (V 393)) (J (J (J (V 383) (J (V 32) (J (V 49) (V 83)))) (J (J (J (V 187) (V 357)) (J (V 406) (V 417))) (J (J (V 419) (V 459)) (J (V 460) (V 473))))) (J (V 250) (V 328))))
def n26d3:=F Wd 457 ((U 512 56 [0xc4d9690fa]).take 4)
def n26x3:=(B n26d3)
def n26d4:=F Wd 457 (Y n26w 473 512 [0x1d61b4dbb121ec5976399761990f69])
def n26x4:=(B n26d4)
def n26d5:=F Wd 457 ((U 512 56 [0x196c4f33137fa43e97dc9c4d21f420]).take 13)
def n26x5:=(B n26d5)
def n26d6:=F Wd 457 ((U 512 56 [0xc4d21f4be]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 7:=by
  have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
  have q3 : L n26T 3 n26d3:=(f3 n26d3 (U 8 170 [0x7]) (by decide +kernel))
  have e3 : 1 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 16 128 [0x13ba9345d4]) (by decide +kernel))
  have e4 : 6 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5:=(f5 n26d5 (U 32 102 [0x2078a2200001000381ac640000e8805208438104410842d60d8358c90220480800000000018ad280803108629085]) (by decide +kernel))
  have e5 : 3 = n26d5.length:=by decide +kernel
  have f6:=S n26cfg (nx:=n26x5) q5 e5 rfl
  have q6 : L n26T 6 n26d6:=(f6 n26d6 (U 32 102 [0x290001780417040d20c601106209061]) (by decide +kernel))
  exact hh6 n26B q6 (by decide +kernel)
def n27T:=0xff110000ff110
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0x22222222,5,[2,3,4],false),(0x44444444,5,[2,3,4],false),(0xf0f0f0f,5,[4,0,1,3],false),(0xff00ff,5,[4,0,1,2],false),(0x11111111,4,[2,3,4],false),(0x5050505,4,[4,1,3],false),(0x550055,4,[4,1,2],false)]
def n27z1 : List SliceD:=[(0x5555,4,[2,3,1],false),(0x3030303,4,[4,0,3],false),(0x330033,4,[4,0,2],false),(0x3333,4,[2,3,0],false)]
def n27Z : List SliceD:=(n27z0 ++ n27z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (zAppend (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x86420) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x28064) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x20864) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20640) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n27R n27T n27z1 from zCons (mkMap (m:=0x4260) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x26004) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n7B n7L (by decide +kernel)) (zNil))))))
def n27C:=(BC (C 65536 15 8388608 22 [0x401a408032810045a000012000008000038000060000000000140000200000300000200002c0000400000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[4,8,12,13,14,15,16,17,18,19],[0,1,2,3,5,6,7,9,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 15 10 22 n27X:=hh4 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d7:=F Wd 457 ((U 512 56 [0x1a4c4d21f4be]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 8:=by
  have f7:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 6) rfl rfl
  have q7 : L n27T 7 n27d7:=(f7 n27d7 (U 16 128 [0x4e403d343c302191041b431a309020040843073212062250]) (by decide +kernel))
  exact hh6 n27B q7 (by decide +kernel)
def n28T:=0xff1f0000ff1f0
def n28R : List Nat:=[0,1,2,3,4]
def n28E : List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0x22222222,4,[2,3,4],false),(0x44444444,4,[2,3,4],false),(0xf0f0f0f,5,[4,0,1,3],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x86420) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x28064) n19B n19L (by decide +kernel)) (zNil)))))
def n28C:=(BC (C 65536 8 2097152 24 [0x80358401a8200d210068800000000010000180000]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[4,5,6,7,8,12,13,14,15,16,17,18,19],[0,1,2,3,9,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 8 13 19 n28X:=hh4 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28d6:=F Wd 457 ((U 512 56 [0x1a4c4d21f4be]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 7:=by
  have f6:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 5) rfl rfl
  have q6 : L n28T 6 n28d6:=(f6 n28d6 (U 8 170 [0x1f58000000012592c924800005924924b20000124a249]) (by decide +kernel))
  exact hh6 n28B q6 (by decide +kernel)
def n29T:=0x33f077f30003444
def n29R : List Nat:=[0,1,2,3,4,5]
def n29E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,8,12),(3,4,12),(4,2,18),(5,0,32)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xaaaa0000aaaa,7,[2,3,1,5],false),(0x111100001111,4,[2,3,5],true),(0xf0f0f0f0f0f0f0f,5,[0,3,1,4,5],false),(0xff00ff00ff00ff,5,[0,2,1,4,5],false),(0x5555000055550000,7,[2,3,1,5],false),(0x222200002222,4,[2,3,5],true),(0x4444444444444444,5,[2,3,5,4],false),(0x505050505050505,4,[4,1,3,5],true)]
def n29z1 : List SliceD:=[(0x5050505050505050,6,[5,4,3,1],false),(0xa0a00000a0a0,4,[3,5,1],false),(0x55005500550055,4,[4,1,2,5],true),(0x5500550055005500,6,[5,4,2,1],false),(0xaa000000aa00,4,[2,5,1],false),(0x555500005555,5,[1,2,3,5],true),(0xaaaa0000aaaa0000,7,[2,3,1,5],false),(0xaaaaaaaa55555555,10,[0,4,2,3,1],false)]
def n29z2 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaa00000000,4,[2,3,1],true),(0xc3c3c3c3c3c3c3c3,5,[0,1,3,4,5],false),(0xcc33cc33cc33cc33,5,[0,1,2,4,5],false),(0xcccc0000cccc,5,[2,3,5,0],false),(0x1111000011110000,4,[2,3,5],true),(0xcccccccc33333333,8,[0,4,2,3,1],false),(0xf00ff00ff00ff00f,7,[0,4,5,1,2],false)]
def n29z3 : List SliceD:=[(0xf000f000f000f0,4,[0,1,4,5],false),(0xf000f000f000f00,4,[0,1,4,5],false),(0xf0f00000f0f,4,[0,1,3,5],true),(0xf0f00000f0f0,6,[5,0,3,1],false),(0x5050000050500000,4,[3,5,1],false),(0xf0f0f0f0,5,[3,0,4,1],false),(0xff000000ff,4,[0,1,2,5],true),(0xff000000ff00,6,[5,0,2,1],false)]
def n29z4 : List SliceD:=[(0x5500000055000000,4,[2,5,1],false),(0xff00ff00,5,[2,0,4,1],false),(0xffff00000000ffff,10,[4,0,2,3,1],false),(0xffff,5,[1,2,3,0],false),(0x5555000000000000,4,[2,3,1],true),(0x2222000022220000,4,[2,3,5],true),(0x4444444400000000,4,[3,4,2],true),(0x50005000500050,3,[5,1,4],false)]
def n29z5 : List SliceD:=[(0x500050005000500,3,[5,1,4],false),(0x505000005050,4,[1,5,3],false),(0xa0a00000a0a00000,4,[3,5,1],false),(0x50505050,4,[3,4,1],false),(0x550000005500,4,[1,5,2],false),(0xaa000000aa000000,4,[2,5,1],false),(0x55005500,4,[2,4,1],false),(0x5555,4,[2,3,1],true)]
def n29z6 : List SliceD:=[(0xaaaa000000000000,4,[2,3,1],true),(0xcccc00000000,4,[2,3,0],true),(0xf0000000f0,3,[5,1,0],false),(0xf0000000f00,3,[5,1,0],false),(0xf0f0,4,[3,0,1],false),(0xff00,4,[2,0,1],false),(0x999900009999,7,[2,3,0,5],false),(0xa500a500a500a500,6,[5,4,0,1],false)]
def n29z7 : List SliceD:=[(0xa5a5a5a5,5,[0,1,3,4],false),(0xa5a5a5a500000000,5,[1,3,4,0],true),(0xaa550000aa55,6,[2,1,5,0],true),(0xaa55aa55,5,[0,1,2,4],false),(0xaa55aa5500000000,5,[1,2,4,0],true),(0x8888888844444444,6,[4,0,2,3],false),(0xa0a0a0a05050505,5,[4,1,3,0],true),(0xa0a0a0a050505050,7,[4,0,3,1],false)]
def n29z8 : List SliceD:=[(0xaa00aa00550055,5,[4,1,2,0],true),(0xaa00aa0055005500,7,[4,0,2,1],false),(0xaaaa00005555,9,[0,1,2,3],false),(0xc300c300c300c3,4,[0,1,4,5],false),(0x4411441144114411,4,[2,1,4,5],false),(0xc030c030c030c03,4,[0,1,4,5],false),(0xcc330000cc33,4,[0,1,2,5],false),(0x4444444411111111,7,[4,2,3,1],false)]
def n29z9 : List SliceD:=[(0xc0c0c0c030303030,5,[3,0,4,1],false),(0xcc00cc0033003300,5,[2,0,4,1],false),(0xcccc00003333,7,[0,2,3,1],false),(0x5005500550055005,6,[4,5,1,2],false),(0xf00ff00f,5,[2,0,4,1],false),(0xa0a00a0aa0a00a0a,7,[2,3,1,5],false),(0xf0f00f0f,5,[1,2,0,3],false),(0xf0f00f0f00000000,5,[1,3,0,2],true)]
def n29z10 : List SliceD:=[(0x5050505005050505,5,[1,2,4,3],false),(0xf000f0000f000f,4,[0,1,4,2],false),(0xff0000ff,5,[1,3,0,2],false),(0xff0000ff00000000,5,[1,2,0,3],true),(0x5500550000550055,5,[1,3,4,2],false),(0xf000f00000f000f,4,[0,1,4,3],false),(0x5555000000005555,9,[1,4,2,3],false),(0xf0f000000000f0f,5,[0,1,3,4],true)]
def n29z11 : List SliceD:=[(0xf0f000000000f0f0,7,[0,3,4,1],false),(0xff0000000000ff,5,[0,1,2,4],true),(0xff0000000000ff00,7,[0,2,4,1],false)]
def n29Z : List SliceD:=(((n29z0 ++ (n29z1 ++ n29z2)) ++ (n29z3 ++ (n29z4 ++ n29z5))) ++ ((n29z6 ++ (n29z7 ++ n29z8)) ++ (n29z9 ++ (n29z10 ++ n29z11))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (zAppend (zAppend (zAppend (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x905361) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x605300) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0xb85073) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0xb80573) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x915360) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x605301) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x785310) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x827050) n6B n6L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n29R n29T n29z1 from zCons (mkMap (m:=0x246180) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x402161) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x820750) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x241680) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x401261) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x807520) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x915361) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2486a2) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n29R n29T n29z2 from zCons (mkMap (m:=0x87530) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x104271) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0xb86553) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0xb85653) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x705318) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x615300) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0xb497b2) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x64aa82) n28B n28L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n29R n29T n29z3 from zCons (mkMap (m:=0x960153) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x961053) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x807052) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x206184) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x412160) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62184) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x800752) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x201684) n5B n5L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n29R n29T n29z4 from zCons (mkMap (m:=0x411260) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x61284) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x2286a4) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x7538) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x114270) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x615301) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x142710) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x260140) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n29R n29T n29z5 from zCons (mkMap (m:=0x261040) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x406120) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x412161) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x42160) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x401620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x411261) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x41260) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x5360) n1B n1L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n29R n29T n29z6 from zCons (mkMap (m:=0x114271) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x104217) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x200146) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x201046) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2164) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x905366) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x241686) n5B n5L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n29R n29T n29z7 from zCons (mkMap (m:=0x87242) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x174929) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x609349) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x82742) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x179429) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x438614) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x827058) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x426184) n20B n20L (by decide +kernel)) (zNil))))))))) (show hh0 n29R n29T n29z8 from zCons (mkMap (m:=0x820758) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x421684) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x208642) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x960553) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x965350) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x965053) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x905653) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x927590) n26B n26L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n29R n29T n29z9 from zCons (mkMap (m:=0x862184) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x861284) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x907592) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x428860) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x62284) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x935361) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x49426) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x194927) n8B n8L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n29R n29T n29z10 from zCons (mkMap (m:=0x468420) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x960953) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x44926) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x199427) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x464820) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x969053) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x448620) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x887052) n17B n17L (by decide +kernel)) (zNil))))))))) (show hh0 n29R n29T n29z11 from zCons (mkMap (m:=0x664182) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x880752) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x661482) n20B n20L (by decide +kernel)) (zNil))))))))
def n29C:=(IC 288 (IC 144 (IC 64 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x8400002200001d000007900833c8040320000180000079002134000014000003000001000006800000c00000700000110061])) (BC (C 65536 16 33554432 20 [0x3c80301e4010cf200847900413c80201e40208f201031800009000001e401a0f2010ea000003c80421e40230f20110800000]))) (IC 16 (BC (C 65536 16 67108864 19 [0x1eac8847ab0210000002b00000080000079006b1e401a87900691e4023c79008d1e4022879008b1e402247800001e40188790061])) (BC (C 65536 16 67108864 19 [0x3aa3114090020184011831004792a391481006012401143100412040188ea8e4518401090a8e4518000013000000200000480000])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x5c985115a61441ea8612122021569a88d60000000a0919e90021004010849004152000003100450240089ca80691a40184824462])) (BC (C 65536 16 67108864 19 [0x1a4018a5a8d4300a308049004200a2c82122068004008002826b90a391401006b1ea9e0d6100211840115fa85605e000010a8c45]))) (IC 16 (BC (C 65536 16 67108864 19 [0x401820a836700980800220605e400808262442098111fa83671a40110028e202eab8865a6843849a08e628e456ea2590028920])) (IC 16 (BC (C 65536 16 33554432 20 [0x508020da40109d200d7010042848035c000000f5170f800000a800006200000f50910e00000380000444020c0200c8028264])) (BC (C 65536 16 67108864 19 [0x6600000d9006b1ea321c7a848f1e9a21e6800005a000002900203c000015900476400001690046404011a49006b284011ce10045])))))) (IC 64 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x3e401861221681ea021e11002140401147a6a871e9a61ce900684640112b800001ea0e1d1000001ea221cd800005440104e10041])) (BC (C 65536 16 67108864 19 [0x5440108d900691ca2c8212856898401ac72892008a24811283681c98080bab1673840108228b200a000007100201ea11a0210020]))) (IC 16 (BC (C 65536 16 67108864 19 [0x44a0da47a84691c881802220600898081710047b0401ac728e2008a3882c28b652e4019cba8c6708a3080728c201e9ae1d126883])) (BC (C 65536 16 67108864 19 [0x3a401147a8b2110000021000001e9821d1283621e9021c7a42871ca09902282641c40180210060449aa0d12836a1ea11a9126983])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x20401108100461600001c900694240114b1002184a391019006184a29907a8a217c40184c100411ea20844900460c4010cc90041])) (BC (C 65536 16 67108864 19 [0x209118219004192401147a218caa4010549002184a2086890041104018601006178401a5d9006184a091241004584a391dc10061]))) (IC 16 (BC (C 65536 16 67108864 19 [0x849a112128a6742a24845900691e88620690046024008c61004118915066100452e400862900412640184828e4442a0d14828d44])) (IC 16 (BC (C 65536 16 67108864 19 [0xa0000000286421ea24847a218f16401acea892184991a24a8c451ea3484ea83451ea3085b000001e9a08441006910401ae126864])) (BC (C 65536 16 67108864 19 [0x1a98512628c4590a31161100202cac086110068584008949002284884807a82211ea00847ab32124401847a218a84911a0024642]))))))) (IC 144 (IC 64 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x1e886007a83211eac484baac21849a0825a8d408e98111c281640ca1d05726a231a911863a446012915043100681a911886a6146])) (BC (C 65536 16 67108864 19 [0x848858aa0000078401a9c9006a7e9948612216a849a08612216916401845a616b10985ac42616998a15047a21682c885a2110022]))) (IC 16 (BC (C 65536 16 67108864 19 [0x1e9a884ba218e98a0d14ba218d7098502128668584008e128264524008e1268221e88608b268211ea0486128a231e88606128c21])) (BC (C 65536 16 67108864 19 [0x1eaac847aaa211e885a87a69211e885a40289607400000ba8c212eacc865a8a627ea0514baa18584a05a25a886184a09a07a6b21])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x1e885887a61211e904847aa92184401087a21401e90c847aaf211a4018c7a60211e988847aac211eab4847aa8211e908847a4021])) (BC (C 65536 16 67108864 19 [0x1e9aa307a6b884e00001c8000044ac1a0b000001eaba207aaa8c1eac9a1f000001eac1a14000002a00002110044ac40102110060]))) (IC 16 (BC (C 65536 16 67108864 19 [0x1eaa206880000a400001d80000b2000029800008000001e000009e000007aa2881eac90112aa8c9000002b28a601eaba287ab26a])) (IC 16 (BC (C 65536 16 67108864 19 [0x2a400821800005600002b286601eac9887aa18c44a8a324800001ea8a31a800005c0000111008caa000007aa1889400002380000])) (BC (C 65536 16 67108864 19 [0xac9a1007aa88d44a02207a808844a0e211100881ea0e207a888c9800000b800008c0000228000088000009800004640119a00000])))))) (IC 64 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x444023c7a838f44aaa3c7aaa8f1ea2e3e7000007000001128c6a1ea31a8f800001e9a2307aaa8e449a2207a8b681e9a221090041])) (BC (C 65536 16 67108864 19 [0x8401902100421ea21a112a18a1ea86287aaa83844011eb28a63aca390eb100431ea9a2912688f1e9a23ce900411ea31a112838f]))) (IC 16 (BC (C 65536 16 67108864 19 [0x1ea05a2b268213891506610041ac885a07aa7811ea9206b10021449a2011100681ea0da07a68804440209110080ac40080900000])) (BC (C 65536 16 33554432 20 [0x8941a01e90a04f5068111006a8940b51ea0da8f502d47a6881888034c4a05a4f506d27a81698940b4449a5a0f4d2d0b10068])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x8e40112d1006b824019d12aa83444020512af811eabe047aac811e98a06b2882144aa2051281621ea0588a100431ea0d88a28741])) (BC (C 65536 16 67108864 19 [0x2e4021559002144a85a07aa6684a000010100411ea95a2b1006808401ad1280681ea01a07a6a831e9a60df900671e9a20e510044]))) (IC 16 (BC (C 65536 16 67108864 19 [0xaca15a112a2681ea89a07aae8b2e4023912b268aca09a07aac891ea3da0b9008d44ac5a07ab168aca05a27100647040102c10045])) (IC 16 (BC (C 65536 16 67108864 19 [0x44a82247aa0898440102b100441eabd0512b26b1eac9ac7aaf8944ac1a47ab06908a25807aac411eaa185f900452e402307aa168])) (BC (C 65536 13 67108864 19 [0x1110060444018912a28e1ea8a3a110043ac4011d12a3891ea8e25110043444010511004244401007aae83]))))))))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[],[2],[3,2,1,0,1,2,3],[3,2,1,0,1,3,2,3]],[2,6,10,12,13,28,29,32,33,34,35,36,37,38,40,41,42,48,49,50,51,52,53,56,57],[0,1,3,4,5,7,8,9,11,14,15,16,17,18,19,20,21,22,23,24,25,26,27,30,31,39,43,44,45,46,47,54,55,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 573 25 39 n29X:=hh4 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=(J (J (J (J (V 425) (J (V 447) (J (J (V 463) (J (V 445) (J (V 211) (V 109)))) (V 371)))) (V 328)) (J (J (V 458) (J (V 460) (J (J (J (V 232) (V 324)) (J (V 302) (J (V 372) (V 391)))) (V 417)))) (V 393))) (J (J (J (J (J (V 461) (J (J (J (V 93) (V 237)) (J (V 442) (V 52))) (V 448))) (J (J (J (J (V 135) (V 369)) (V 319)) (J (V 428) (V 444))) (J (J (J (V 145) (V 415)) (V 432)) (V 367)))) (V 250)) (J (J (V 457) (V 420)) (J (J (J (J (J (V 41) (J (V 19) (V 25))) (J (V 74) (V 464))) (J (J (J (V 230) (V 315)) (V 115)) (J (J (V 452) (V 89)) (V 409)))) (J (V 462) (J (J (J (V 95) (V 153)) (J (V 244) (V 289))) (V 219)))) (V 293)))) (J (V 435) (J (V 473) (J (V 459) (J (V 190) (J (V 238) (J (J (V 388) (J (V 207) (V 242))) (J (J (V 297) (V 306)) (J (V 313) (V 413)))))))))))
def n29h : Code:=(J (J (J (V 2) (J (V 0) (J (J (J (V 60) (J (J (J (V 160) (V 224)) (J (V 415) (J (V 57) (V 403)))) (J (J (V 151) (V 262)) (J (J (V 267) (V 420)) (J (J (V 238) (V 282)) (J (V 284) (V 291))))))) (J (V 220) (J (J (J (J (J (V 337) (J (V 18) (V 21))) (J (J (V 104) (V 174)) (J (V 215) (V 227)))) (J (J (J (V 230) (V 242)) (J (V 255) (V 259))) (J (J (V 261) (V 278)) (J (V 397) (V 432))))) (J (J (J (J (V 466) (V 512)) (J (V 525) (V 538))) (J (J (J (V 29) (V 39)) (J (V 101) (V 113))) (J (J (V 124) (V 126)) (J (V 132) (V 159))))) (J (J (J (J (V 167) (V 181)) (J (V 182) (V 191))) (J (J (V 194) (V 275)) (J (V 299) (V 301)))) (J (J (J (V 345) (V 350)) (J (V 352) (V 353))) (J (J (V 376) (V 385)) (J (V 431) (V 434))))))) (J (J (J (J (J (J (V 436) (V 444)) (J (V 447) (V 454))) (J (J (V 458) (V 467)) (J (V 483) (V 484)))) (J (J (J (V 486) (V 487)) (J (V 489) (V 491))) (J (J (V 492) (V 494)) (J (V 499) (V 507))))) (V 218)) (J (V 209) (V 371)))))) (V 13)))) (J (V 573) (J (J (J (V 3) (J (J (J (J (V 387) (J (V 61) (V 244))) (J (J (V 245) (V 250)) (J (V 422) (J (J (J (V 514) (V 520)) (J (V 541) (V 542))) (V 102))))) (V 234)) (J (J (V 66) (J (V 226) (V 96))) (J (J (J (V 148) (V 229)) (J (V 264) (J (V 109) (V 139)))) (J (J (J (V 283) (V 292)) (V 34)) (J (V 71) (V 243))))))) (V 208)) (J (J (J (V 116) (J (V 372) (V 103))) (J (V 125) (V 74))) (V 50))))) (J (J (J (J (J (V 69) (J (J (J (V 6) (J (V 119) (J (V 406) (V 280)))) (V 122)) (J (J (J (V 95) (V 391)) (J (J (J (V 146) (V 211)) (J (V 287) (V 305))) (J (J (V 392) (V 450)) (J (J (V 97) (V 145)) (J (V 156) (V 170)))))) (J (J (J (J (J (V 183) (V 196)) (J (V 253) (V 279))) (J (J (V 324) (V 426)) (J (V 544) (J (V 543) (V 30))))) (V 118)) (J (V 213) (J (V 144) (V 239))))))) (V 207)) (J (J (V 15) (V 9)) (J (V 1) (J (J (J (J (J (V 260) (V 232)) (J (V 246) (V 285))) (V 84)) (J (J (J (V 408) (V 423)) (J (J (V 91) (V 93)) (V 127))) (V 133))) (J (V 58) (J (J (J (V 311) (V 374)) (J (J (V 394) (V 22)) (V 150))) (J (J (J (V 204) (V 400)) (J (J (V 11) (V 12)) (J (V 72) (V 155)))) (J (J (J (V 241) (V 251)) (J (V 254) (V 309))) (J (J (V 401) (V 414)) (J (V 441) (J (V 40) (V 76)))))))))))) (J (J (J (J (V 55) (J (J (J (J (J (J (J (V 77) (V 88)) (J (V 90) (V 110))) (J (J (V 112) (V 115)) (J (V 153) (V 178)))) (J (J (J (V 184) (V 185)) (J (V 187) (V 217))) (J (J (V 225) (V 271)) (J (V 277) (V 307))))) (J (J (J (J (V 308) (V 310)) (J (V 341) (V 346))) (J (J (V 370) (V 377)) (J (V 389) (V 393)))) (J (J (J (V 395) (V 402)) (J (V 407) (V 430))) (J (J (V 476) (V 481)) (J (V 482) (V 528)))))) (J (J (J (J (J (V 531) (V 532)) (J (V 537) (V 547))) (J (J (V 557) (V 568)) (J (J (V 27) (V 31)) (J (V 36) (V 37))))) (J (J (J (J (V 42) (V 44)) (J (V 59) (V 82))) (J (J (V 85) (V 87)) (J (V 94) (V 98)))) (J (J (J (V 99) (V 105)) (J (V 108) (V 121))) (J (J (V 130) (V 171)) (J (V 173) (V 175)))))) (J (J (J (J (J (V 176) (V 177)) (J (V 192) (V 195))) (J (J (V 200) (V 202)) (J (V 206) (V 214)))) (J (J (J (V 272) (V 276)) (J (V 288) (V 293))) (J (J (V 294) (V 297)) (J (V 302) (V 304))))) (J (J (J (J (V 313) (V 318)) (J (V 323) (V 325))) (J (J (V 332) (V 334)) (J (V 335) (V 336)))) (J (J (J (V 340) (V 354)) (J (V 357) (V 358))) (J (J (V 361) (V 362)) (J (V 364) (V 367)))))))) (J (J (J (J (J (J (J (V 369) (V 382)) (J (V 386) (V 409))) (J (J (V 410) (V 412)) (J (V 417) (V 433)))) (J (J (J (V 456) (V 459)) (J (V 460) (V 464))) (J (J (V 472) (V 475)) (J (V 477) (V 485))))) (J (J (J (J (V 490) (V 493)) (J (V 495) (V 502))) (J (J (V 509) (V 510)) (J (V 513) (V 524)))) (J (J (J (V 527) (V 529)) (J (V 530) (V 534))) (J (J (V 535) (V 536)) (J (V 539) (V 546)))))) (J (J (J (J (J (V 548) (V 550)) (J (V 551) (V 556))) (J (J (V 563) (V 564)) (J (V 567) (J (V 19) (V 32))))) (J (J (J (J (V 33) (V 35)) (J (V 38) (V 100))) (J (J (V 117) (V 138)) (J (V 140) (V 141)))) (J (J (J (V 147) (V 149)) (J (V 152) (V 157))) (J (J (V 161) (V 166)) (J (V 180) (V 188)))))) (J (J (J (J (J (V 189) (V 190)) (J (V 193) (V 197))) (J (J (V 198) (V 199)) (J (V 201) (V 203)))) (J (J (J (V 236) (V 256)) (J (V 263) (V 265))) (J (J (V 268) (V 269)) (J (V 270) (V 273))))) (J (J (J (J (V 290) (V 296)) (J (V 298) (V 300))) (J (J (V 303) (V 312)) (J (V 314) (V 315)))) (J (J (J (V 316) (V 317)) (J (V 319) (V 320))) (J (J (V 321) (V 322)) (J (V 326) (V 327)))))))) (V 89)))) (V 62)) (J (J (V 80) (V 223)) (J (V 54) (J (J (J (J (J (J (J (J (J (V 329) (V 333)) (J (V 338) (V 342))) (J (J (V 343) (V 344)) (J (V 347) (V 348)))) (J (J (J (V 349) (V 351)) (J (V 355) (V 356))) (J (J (V 359) (V 360)) (J (V 363) (V 365))))) (J (J (J (J (V 366) (V 368)) (J (V 379) (V 383))) (J (J (V 384) (V 388)) (J (V 404) (V 411)))) (J (J (J (V 424) (V 425)) (J (V 427) (V 428))) (J (J (V 429) (V 435)) (J (V 437) (V 439)))))) (J (J (J (J (J (V 440) (V 443)) (J (V 445) (V 446))) (J (J (V 448) (V 449)) (J (V 451) (V 452)))) (J (J (J (V 453) (V 455)) (J (V 461) (V 463))) (J (J (V 465) (V 468)) (J (V 471) (V 473))))) (J (J (J (J (V 474) (V 478)) (J (V 488) (V 497))) (J (J (V 498) (V 500)) (J (V 501) (V 503)))) (J (J (J (V 504) (V 505)) (J (V 506) (V 508))) (J (J (V 515) (V 516)) (J (V 517) (V 518))))))) (V 257)) (V 78)) (J (J (J (V 418) (J (J (J (J (J (V 519) (V 521)) (J (V 523) (V 533))) (J (J (V 540) (V 545)) (J (V 549) (V 552)))) (J (J (J (V 553) (V 554)) (J (V 555) (V 558))) (J (J (V 559) (V 560)) (J (V 561) (V 562))))) (V 8))) (J (V 398) (J (V 47) (V 137)))) (V 381)))))) (J (J (V 48) (J (J (V 81) (J (V 413) (J (J (V 237) (V 248)) (V 231)))) (V 5))) (V 49)))) (J (J (J (J (J (J (V 123) (J (J (J (J (V 480) (V 46)) (V 68)) (V 79)) (J (J (J (V 169) (V 266)) (J (V 421) (V 496))) (J (J (J (V 73) (V 92)) (J (V 134) (V 162))) (J (J (V 233) (V 281)) (J (V 330) (V 469))))))) (V 23)) (V 219)) (J (V 212) (J (J (V 221) (V 52)) (J (J (J (V 67) (J (V 64) (J (V 17) (V 128)))) (J (J (J (V 235) (J (J (J (J (V 565) (V 566)) (J (V 569) (V 570))) (V 25)) (V 53))) (V 378)) (V 107))) (J (V 45) (J (J (V 129) (V 222)) (J (V 258) (J (V 228) (V 240))))))))) (J (V 4) (J (J (J (V 380) (J (J (J (J (V 252) (V 375)) (J (J (V 83) (V 86)) (J (V 114) (V 158)))) (J (J (J (V 210) (V 306)) (J (V 339) (V 373))) (J (J (V 511) (J (V 26) (V 41))) (J (J (V 106) (V 142)) (J (V 154) (V 164)))))) (J (J (J (J (J (V 165) (V 179)) (J (V 186) (V 247))) (J (J (V 249) (V 274)) (J (V 289) (V 328)))) (J (J (J (V 331) (V 390)) (J (V 396) (V 399))) (J (J (V 457) (V 462)) (J (V 479) (V 522))))) (V 416)))) (J (V 24) (J (V 56) (V 65)))) (V 10)))) (J (J (V 16) (J (J (V 63) (J (J (V 163) (J (V 295) (J (J (V 75) (V 442)) (V 120)))) (V 205))) (V 7))) (J (J (J (V 51) (J (J (J (V 43) (V 70)) (J (V 136) (V 135))) (J (V 143) (J (J (J (J (J (V 526) (J (J (V 571) (V 572)) (V 28))) (V 131)) (V 111)) (V 405)) (J (J (V 419) (V 438)) (J (J (V 168) (V 172)) (J (V 286) (V 470)))))))) (J (V 20) (V 216))) (V 14))))))
def n29j : Code:=(J (J (J (J (J (J (J (V 81) (J (J (V 2706) (V 2659)) (J (V 2687) (J (J (V 47) (V 137)) (V 237))))) (V 208)) (J (J (J (V 413) (V 2638)) (V 80)) (V 62))) (J (J (J (J (J (V 2684) (V 2709)) (J (V 2711) (J (V 248) (J (V 480) (V 46))))) (V 123)) (J (V 116) (V 220))) (J (J (J (J (V 231) (V 79)) (J (V 2671) (V 2677))) (V 221)) (J (J (J (V 2680) (J (V 68) (J (V 169) (V 266)))) (V 2648)) (V 20))))) (J (J (J (J (J (J (J (J (V 421) (V 496)) (J (J (V 73) (V 92)) (J (V 134) (V 162)))) (V 67)) (J (V 2663) (V 2675))) (J (J (V 2689) (V 2658)) (V 2634))) (V 3)) (J (J (J (J (V 2665) (V 2669)) (J (J (J (J (V 233) (V 281)) (J (V 330) (V 469))) (V 64)) (V 2664))) (V 52)) (V 1))) (J (J (J (J (J (V 2676) (V 2688)) (J (J (V 2702) (J (V 17) (V 128))) (J (J (V 235) (J (J (J (J (V 565) (V 566)) (J (V 569) (V 570))) (V 25)) (V 53))) (V 378)))) (V 23)) (V 15)) (J (V 69) (J (V 2625) (V 54)))))) (J (J (J (J (J (V 2624) (V 2623)) (V 207)) (J (J (J (J (V 107) (V 2681)) (V 45)) (J (J (J (V 129) (V 222)) (J (V 258) (J (V 228) (V 240)))) (J (J (J (V 252) (V 375)) (J (J (V 83) (V 86)) (J (V 114) (V 158)))) (J (J (J (V 210) (V 306)) (J (V 339) (V 373))) (J (J (V 511) (J (V 26) (V 41))) (J (J (V 106) (V 142)) (J (V 154) (V 164)))))))) (V 2618))) (J (J (V 13) (J (J (J (J (J (J (J (V 165) (V 179)) (J (V 186) (V 247))) (J (J (V 249) (V 274)) (J (V 289) (V 328)))) (J (J (J (V 331) (V 390)) (J (V 396) (V 399))) (J (J (V 457) (V 462)) (J (V 479) (V 522))))) (V 2662)) (J (V 2683) (V 416))) (J (V 56) (V 65)))) (V 2))) (J (J (J (J (J (V 163) (V 2631)) (J (J (V 2643) (V 295)) (J (V 2682) (V 2685)))) (J (V 5) (V 205))) (J (J (J (V 2633) (J (J (J (V 75) (V 442)) (V 120)) (V 43))) (J (J (V 70) (V 136)) (J (V 2710) (V 135)))) (J (J (J (J (J (J (J (V 526) (J (J (V 571) (V 572)) (V 28))) (V 131)) (V 111)) (V 405)) (J (V 2691) (V 2694))) (J (J (V 2696) (J (V 419) (V 438))) (V 2668))) (J (V 2639) (J (J (J (J (V 168) (V 172)) (J (V 286) (V 470))) (V 160)) (V 2670)))))) (J (J (V 50) (J (J (V 2635) (V 24)) (J (J (V 2698) (J (V 224) (V 415))) (J (V 2678) (J (V 2674) (J (V 57) (V 403))))))) (J (V 48) (V 7)))))) (J (J (V 573) (J (J (J (J (V 2622) (J (V 2632) (J (V 2636) (V 2686)))) (J (V 63) (J (J (J (V 151) (V 262)) (V 2673)) (J (J (V 2693) (J (V 267) (V 420))) (J (J (J (V 238) (V 282)) (J (V 284) (V 291))) (J (J (V 337) (J (V 18) (V 21))) (J (J (V 104) (V 174)) (J (V 215) (V 227))))))))) (J (J (J (J (J (J (J (J (V 230) (V 242)) (J (V 255) (V 259))) (J (J (V 261) (V 278)) (J (V 397) (V 432)))) (J (J (J (V 466) (V 512)) (J (V 525) (V 538))) (J (J (J (V 29) (V 39)) (J (V 101) (V 113))) (J (J (V 124) (V 126)) (J (V 132) (V 159)))))) (J (J (J (J (J (V 167) (V 181)) (J (V 182) (V 191))) (J (J (V 194) (V 275)) (J (V 299) (V 301)))) (J (J (J (V 345) (V 350)) (J (V 352) (V 353))) (J (J (V 376) (V 385)) (J (V 431) (V 434))))) (J (J (J (J (V 436) (V 444)) (J (V 447) (V 454))) (J (J (V 458) (V 467)) (J (V 483) (V 484)))) (J (J (J (V 486) (V 487)) (J (V 489) (V 491))) (J (J (V 492) (V 494)) (J (V 499) (V 507))))))) (J (V 2661) (J (V 218) (V 2679)))) (V 10)) (J (J (J (V 2660) (J (V 209) (V 371))) (J (J (V 387) (J (V 61) (V 244))) (J (J (V 245) (V 250)) (J (V 422) (J (J (J (V 514) (V 520)) (J (V 541) (V 542))) (V 102)))))) (J (V 234) (J (V 2641) (V 2644)))))) (J (V 2617) (J (J (J (J (J (V 226) (V 2700)) (V 66)) (J (V 2656) (J (V 96) (J (V 148) (V 229))))) (J (V 2629) (J (J (J (V 264) (J (V 109) (V 139))) (V 2690)) (V 2640)))) (V 16))))) (J (J (J (J (J (J (V 60) (J (V 2667) (J (J (J (V 283) (V 292)) (V 34)) (J (V 71) (V 243))))) (V 9)) (J (J (V 372) (V 103)) (J (J (V 6) (V 2647)) (J (V 143) (J (V 119) (J (V 406) (V 280))))))) (J (J (V 74) (V 219)) (J (J (V 122) (J (V 2637) (J (V 95) (V 391)))) (J (J (J (V 2705) (J (J (V 146) (V 211)) (J (V 287) (V 305)))) (J (J (J (V 392) (V 450)) (J (J (V 97) (V 145)) (J (V 156) (V 170)))) (J (J (J (V 183) (V 196)) (J (V 253) (V 279))) (J (J (V 324) (V 426)) (J (V 544) (J (V 543) (V 30))))))) (V 223))))) (J (J (J (V 51) (J (J (V 2654) (J (V 118) (V 213))) (J (V 2657) (J (V 2707) (J (V 144) (V 239)))))) (J (V 4) (J (V 380) (J (V 2666) (V 2649))))) (J (J (V 212) (J (V 2630) (J (J (J (V 260) (V 232)) (V 2701)) (V 84)))) (J (V 2621) (J (J (J (V 2703) (J (V 246) (V 285))) (J (J (V 408) (V 423)) (V 2697))) (V 2628)))))) (J (J (J (V 49) (J (J (J (J (V 2712) (J (J (V 91) (V 93)) (V 127))) (V 2655)) (V 58)) (J (V 125) (J (J (V 2704) (J (V 311) (V 374))) (V 133))))) (J (J (J (V 2626) (J (V 2650) (V 2651))) (V 55)) (J (V 2619) (V 2620)))) (J (J (J (J (J (J (J (J (V 394) (V 22)) (V 150)) (V 2708)) (V 2645)) (V 216)) (J (J (J (J (V 2692) (J (V 204) (V 400))) (J (J (J (V 11) (V 12)) (J (V 72) (V 155))) (J (J (V 241) (V 251)) (J (V 254) (V 309))))) (J (J (J (J (V 401) (V 414)) (J (V 441) (J (V 40) (V 76)))) (J (J (J (V 77) (V 88)) (J (V 90) (V 110))) (J (J (V 112) (V 115)) (J (V 153) (V 178))))) (J (J (J (J (V 184) (V 185)) (J (V 187) (V 217))) (J (J (V 225) (V 271)) (J (V 277) (V 307)))) (J (J (J (V 308) (V 310)) (J (V 341) (V 346))) (J (J (V 370) (V 377)) (J (V 389) (V 393))))))) (J (J (J (J (J (J (V 395) (V 402)) (J (V 407) (V 430))) (J (J (V 476) (V 481)) (J (V 482) (V 528)))) (J (J (J (V 531) (V 532)) (J (V 537) (V 547))) (J (J (V 557) (V 568)) (J (J (V 27) (V 31)) (J (V 36) (V 37)))))) (J (J (J (J (J (V 42) (V 44)) (J (V 59) (V 82))) (J (J (V 85) (V 87)) (J (V 94) (V 98)))) (J (J (J (V 99) (V 105)) (J (V 108) (V 121))) (J (J (V 130) (V 171)) (J (V 173) (V 175))))) (J (J (J (J (V 176) (V 177)) (J (V 192) (V 195))) (J (J (V 200) (V 202)) (J (V 206) (V 214)))) (J (J (J (V 272) (V 276)) (J (V 288) (V 293))) (J (J (V 294) (V 297)) (J (V 302) (V 304))))))) (J (J (J (J (J (J (V 313) (V 318)) (J (V 323) (V 325))) (J (J (V 332) (V 334)) (J (V 335) (V 336)))) (J (J (J (V 340) (V 354)) (J (V 357) (V 358))) (J (J (V 361) (V 362)) (J (V 364) (V 367))))) (J (J (J (J (V 369) (V 382)) (J (V 386) (V 409))) (J (J (V 410) (V 412)) (J (V 417) (V 433)))) (J (J (J (V 456) (V 459)) (J (V 460) (V 464))) (J (J (V 472) (V 475)) (J (V 477) (V 485)))))) (J (J (J (J (J (V 490) (V 493)) (J (V 495) (V 502))) (J (J (V 509) (V 510)) (J (V 513) (V 524)))) (J (J (J (V 527) (V 529)) (J (V 530) (V 534))) (J (J (V 535) (V 536)) (J (V 539) (V 546))))) (J (J (J (J (V 548) (V 550)) (J (V 551) (V 556))) (J (J (V 563) (V 564)) (J (V 567) (J (V 19) (V 32))))) (J (J (J (J (V 33) (V 35)) (J (V 38) (V 100))) (J (J (V 117) (V 138)) (J (V 140) (V 141)))) (J (J (J (V 147) (V 149)) (J (V 152) (V 157))) (J (J (V 161) (V 166)) (J (V 180) (V 188))))))))))) (J (J (J (V 89) (V 2642)) (J (J (J (J (J (J (J (J (V 189) (V 190)) (J (V 193) (V 197))) (J (J (V 198) (V 199)) (J (V 201) (V 203)))) (J (J (J (V 236) (V 256)) (J (V 263) (V 265))) (J (J (V 268) (V 269)) (J (V 270) (V 273))))) (J (J (J (J (V 290) (V 296)) (J (V 298) (V 300))) (J (J (V 303) (V 312)) (J (V 314) (V 315)))) (J (J (J (V 316) (V 317)) (J (V 319) (V 320))) (J (J (V 321) (V 322)) (J (V 326) (V 327)))))) (J (J (J (J (J (V 329) (V 333)) (J (V 338) (V 342))) (J (J (V 343) (V 344)) (J (V 347) (V 348)))) (J (J (J (V 349) (V 351)) (J (V 355) (V 356))) (J (J (V 359) (V 360)) (J (V 363) (V 365))))) (J (J (J (J (V 366) (V 368)) (J (V 379) (V 383))) (J (J (V 384) (V 388)) (J (V 404) (V 411)))) (J (J (J (V 424) (V 425)) (J (V 427) (V 428))) (J (J (V 429) (V 435)) (J (V 437) (V 439))))))) (J (J (J (J (J (J (V 440) (V 443)) (J (V 445) (V 446))) (J (J (V 448) (V 449)) (J (V 451) (V 452)))) (J (J (J (V 453) (V 455)) (J (V 461) (V 463))) (J (J (V 465) (V 468)) (J (V 471) (V 473))))) (J (J (J (J (V 474) (V 478)) (J (V 488) (V 497))) (J (J (V 498) (V 500)) (J (V 501) (V 503)))) (J (J (J (V 504) (V 505)) (J (V 506) (V 508))) (J (J (V 515) (V 516)) (J (V 517) (V 518)))))) (V 418))) (V 2652))) (J (V 2627) (J (J (V 257) (V 2672)) (V 78))))) (J (J (J (J (J (V 2695) (V 2653)) (V 381)) (J (V 2646) (J (J (J (J (J (J (J (V 519) (V 521)) (J (V 523) (V 533))) (J (J (V 540) (V 545)) (J (V 549) (V 552)))) (J (J (J (V 553) (V 554)) (J (V 555) (V 558))) (J (J (V 559) (V 560)) (J (V 561) (V 562))))) (V 8)) (V 398)) (V 2699)))) (V 0)) (V 14)))))))
def n29g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(2,2),(16,16),(0,0),(14,14),(4,4),(49,49)]) (IL [(0xcf,0xcf),(7,7),(50,50),(0xd0,0xd0),(13,13),(0,0xd4)])) (IB 6 (IL [(10,10),(62,62),(20,20),(0xdb,0xdb),(4,9),(0xdf,0xdf)]) (IL [(15,15),(0xd4,0),(2,49),(0,0xd0),(48,48),(4,1)]))) (IB 12 (IB 6 (IL [(0xcf,0),(49,2),(1,4),(4,3),(0xd4,0xd4),(69,69)]) (IL [(0,2),(63,63),(4,10),(2,50),(0,0xd8),(0xd8,0xd0)])) (IB 6 (IL [(9,4),(0,0xcf),(9,9),(4,2),(51,51),(0xd0,0)]) (IL [(50,2),(2,14),(2,4),(2,0),(13,4),(14,2)])))) (IB 24 (IB 12 (IB 6 (IL [(16,2),(80,80),(54,54),(4,5),(2,16),(1,1)]) (IL [(23,14),(0xd4,0xd8),(0xd0,0xcf),(10,4),(50,14),(2,20)])) (IB 6 (IL [(0xcf,16),(0x7d,0x7d),(0xcf,0xd0),(14,50),(60,60),(4,13)]) (IL [(49,0),(14,23),(5,10),(50,49),(16,13),(10,3)]))) (IB 12 (IB 6 (IL [(24,24),(16,0xcf),(14,0),(3,4),(13,16),(0xd0,0xd8)]) (IL [(0xd0,0xdb),(0,14),(0xdb,0xcf),(0xdc,14),(0xdb,0xd4),(13,10)])) (IB 6 (IL [(0xcf,0xdb),(0xdb,0xd0),(0,16),(23,23),(0xd8,0xd8),(0x74,0x74)]) (IL [(9,5),(10,0x8f),(16,49),(0x17c,14),(10,13),(0,0xdb)])))))
def n29d3:=F Wd 457 ((U 512 56 [0xd9dbe0efae4ecf43297972777257d27393bbc4d2131c9dfea64a8ee4efedf44e56fededb1a72767257685393b392a3827c9dfe86de06e4eff43cbd9e76de01,0xd9ebf43cad9ec33b73e4f037fa1e56ff679fb7f278189aaf2b7f6fa752393bfc4dbe8dc9d9e26af44e4eeb43cbd9e7f97b3cef2f679be5ecf35cbd9dd2dfca]).take 112)
def n29x3:=(B n29d3)
def n29d4_0:=F Wd 457 (Y n29w 473 512 [0x3018e57a2309e936829cac3b2103b951b8c27d71903395f5c649f64286809caec7ae09f5c49e29d48077ce0bdc613dc684e4f717fc9f5c7a4fae324faeefe017,0x12b98f642ee57a4da1672bebb25a488428e550f4a731561e6a9b6baf7d83bc93ebaf772c2fb2127d753f693eca75c9e93693eba8872d24c0e8695e936845caf71,0x95163c3d1c61238ce9238c927c47a2777f244d75f93e32f475ff6e84af71916b95e88b715395a9ee309f19d12b950f8c11b95f1922272b0ec879cafafa39f0d,0x5f5d6c13d130e4f4373a34af4924b95e8b44872e14684f49b48ae543d09e923d72a1f18367])
def n29d4_1:=F Wd 457 (Y n29w 473 512 [0x12e92fcc0e57a6fe4c3b211b4a8dc616bdf492469bf9692ef7109776fb884e62a7ffa9b6bb36695ee309e8b44b72b098bd87fef60dae93eb8bdf4b524faeefe8d,0x5e8d844395e5aed2c3a3602257b8c93d116e7b72be324f0e57a69ef35dd16e7672b8b4354d2bcffbdf5d939395e88b738395ee21b9caec79af7d71927d4effd8,0x18fe6d2bdc427a493d1b09872bd26d4bb94247b29272e078c7e8b4fe3141437545aec8c4ac3b248af5f47395e9ae93d246e4f77b49e9a6bb92344aba2dcaf45a2,0x1dc63f45a950b9745a92dc47f5d96c281cafb2fd3ae57d96c271caf5a5e130ea49e])
def n29d4_2:=F Wd 457 (Y n29w 473 512 [0x4af7127b8f5bae543dc499ff8cf695ee32d872bd25a8e5ddb82f70f7ae4ef7aa8f09ee24d27d71d27a3edcb76fd765b057b8c68395f5c5efa5a95fcad47ffe1f,0x70a3a7a1cc5e8a73c7a3519fa4fb4ffbd43d29cc54fff536d75efb07797e5c28571dd83dad749875f6f212a347ee772bdc5ef2d493b1bcbf134af717bcb52df7,0x65eef7cd5aec95e8b4f872bd169eee546e316d2bd1184f71224f712693d0ff243e9efae3a4f485393eb87beb8bdf37b3bf95e7fdefaecbbdcbc37467a1f69ff2,0xb0ce3bd420ee1c39af762ac20ac0369ef8d99defa])
def n29d4_3:=F Wd 457 (Y n29w 473 512 [0x17b8d09cb0ee3224f8c9eb93e36377fc9e9a983961d25ee5a20eedc150e8f7a69689e92d72c3a4b1c9d8f47f93d7bf4f762ac20a7a7798bd420b0cf3bdd8fffd9,0x197b95e88c5a2b098bd87fef60dae090fae24f555e74af7190a72bb1e6f05c670708287d3df5c7127c6cce5a20a87717bd6e77e1d6d77bd5777be34e784f719a2,0x50ec7ae0a87d712bd7bee090f5c1cb0a14879ef5f9def4478921e7bd11b7392371b63921eabbc2a1ee334543dc5ff2bdc4])
def n29d4:=((n29d4_0 ++ n29d4_1) ++ (n29d4_2 ++ n29d4_3))
def n29x4:=(I 128 (I 64 (B n29d4_0) (B n29d4_1)) (I 64 (B n29d4_2) (B n29d4_3)))
def n29d5_0:=F Wd 457 (Y n29w 473 512 [0x17b8a9eb4bce93dc63de8b4f763d7649e9ddfc9ee31ef29e8ffbdf5d7bebb2fc9a8f5c3e5a75fa29c9e8fce0e4f711efaecd9a4c3aea349e9d22b938fc60e017,0x2579ff97e0472bd16a406e57b8c7bd16a49f5d97e4c3b32127a4b60b497e2127a4915c9f642fe1a4faecbf4910a1a0272bcabebe3bdd8ee1ec161b8c261d70f,0x4af4463e4f47e6d07395e9236835caf4e92dc16e57d765ef4ec23414e561d7649d7b217c83491093d26cd03b95ee3240ce57b8c7bd16a49e7fe5f93d25b0057,0x2f4ec234913b2f7d9edd093dd916b93d2456e4f49153968e05f6a29c823cbdc94d3be48c5ee0d5341a8695e8fcda127])
def n29d5_1:=F Wd 457 (Y n29w 473 512 [0x17bd1d4fda4f4968b93dc47bebb2bf969d950b965b3b23127a7510e4f77b4224f765ef4089edc9ce8d3f418d349f5d9ec13d246d246922127a7496e4faeca350d,0x56a1f4a7cd53eb8568ad50e05d39e29e9a53d427561d22a727afd7bd246ef7a489df874db649e9d7bb93ec849e92e7727bb22693dd96fb93dc75ef49dd4cffd9,0x7491b491a4884913b3a127a48a9c9f6a48342ee57d71d927b8ef693dc45fc2ce57a233a1572bd3b21472bd119d2731ca79b4a7aa8ea7a9aea46a5bc7bd0ff7e1,0x3a4be607c34ae6394f535d48d4b78f43e94f4d75ef491bc93])
def n29d5_2:=F Wd 457 (Y n29w 473 512 [0x10eb95e8fcda1c72bd11b0bc0db97497c421a72bd11b0bc250f40b9883879a0b6d754fb07797bebaf777e17d90bdf5d4fdaf93ecbe9d727a3f3693ebafa21f0d,0x417da05e15e29c823cbf2438fc689c97e9a7292fc620d2b09d9133958713a4c17a75f938fc1a2572be31ee2d3df18a716bb24873afc46e575ecbe1e72b98f65f,0x9214788f92347e928b7244ecd9a4809d46e84a871e8725f8c1caf765f8b5caf497e2c72bd25f8adcaf4efa4921e8f7a4bf15395e9dfb4ad10c33c9243ed47e8e,0x51620ed9c01469dc17c6290134a716bb24e7677f246934f44ebd13b2fc901d97a3453ecbfed273b2d8])
def n29d5_3:=F Wd 457 (Y n29w 473 512 [0x17aa8f248ce543d3a585e53dc47bd16a49e93d827d765ef4ec2348ae57a4be3e72bdc648f1ca88fc6ee561250f24873afc98764aee3672a0389d2763c29f193a1,0xa98737b24f4eefe4faecbf2607fef693d3ad827598a9d7ff53ab6baf7d5ff2f930d26d261a221c9e8f9bdc98752f7a3fec120341093ebb366a34af4e92dc8ee5,0x12bd246d2c3978aef492739586924c72b0dc427a75f93d2ff7c96e5c280772eb770ec33d86bf3bd8688c2430eba4c34853930eb87bdc63f086917bd169eec7a,0x287d29f5c2b76fa75ef47dbc933ff67b49ee23609e929f729d91893d2510e587490893d246d27a496decd])
def n29d5_4:=F Wd 457 (Y n29w 473 512 [0x9234ebf1095e8b525c72bd24b6e57b8925a72a1ee213dc484b961403876ee0f1dd6e15bb975bb87794f70a7ae4ea7aa8f1f85ea3bbdee24d7bd0ff7e17d766cd,0x257620b005ea1c17a77d1ec3aebde91d79243d1ef497e4f4961b93d2584e4ebd90be3697443492f39501b8848b10542b76ce194f718f7a2d3c347dbc93d277f,0x179ff97f4d2bd3b27272bd0079134e2e57b8c9243d1f9c1caf711f37b95d8f4f7b8c7bd169ec39bd927a4efe4f3fea7d765f93d25b04d479b2ff60b8568692607,0x2f4945b9d9ca87a3de92fc90f47bd25ef47e8b73ab95ee31ef45a92])
def n29d5_5:=F Wd 457 (Y n29w 473 512 [0x5875d944395ee31ef45a927a75b0112ac06a1bc921e8f7bb2fc9ad0ecbc34b49c627b72bdd96c1e5caf28fa4921e9a7bd34a7a80f2fc9e97e269216bd116e767,0x10560010e2764b2d9d97e55a1b832ffecbe312baf65f473943b28d72e8fd18e57a4d121e9d27a7649e934f7a75f93d3b490f47bd25ef47ed7745b95ee32514e5,0x93eaff95fdf2b0d2544e50dc492d3b2fcb4bfe5f50b974ecb6140e5c2f29ee24a79cac3b29d72b0cf61b884c349275ea5f9b4ac2764ab23d97d24e50d286efb1,0x2d441c2b562ada53e6dffd927d70a7cdecbc5cb0a01e3bbaa9dffd7baf5f6f21])
def n29d5_6:=F Wd 457 (Y n29w 473 512 [0x62d3d8737b24f711efaecbf5fcaf497ece72a1a8f5c13acc54ebffa9d5b5c749a8f3787b51e8ff7b51070d662a50ad75cf3a9a8ffea75ce3a942b770f5e6f65f,0x17a4bf6b39582c37109ee274b0bca7b88f7a2d3df4a78b70776eb5e8a7a47b24f4eadad82ac0692d272bd25fb45cac37109e9d7ed072bdc5a5e130eb87bdc63de,0x7a4f717bdc63de53d169ec324ea61da568ad6186753b1070add103fa9ee2a796bb248794f71d7bd277533ff65f930ecba9fb4af765fb61ca87a3de92fdaee5,0xbdd7edd72b03ff0f7b8b4bbd871647])
def n29d5_7:=F Wd 457 (Y n29w 473 512 [0x17bd244efc3a6daf7a3f9e491a756d7e54307b0e3a5858766425406924f497ee772bd7c753dd97e26958692e272b0dc749868fd770b95eecbf6fb9586e3add7,0x54f3694f559d4f551d4f535e3debe3cd3debe3d01dfc375a8794f70ffbde93877bd0ff7e15a87d29f5c2b456a8702e9cf14f4d29ea13ab0e915393d7ebde9237,0x2f43dc5e87a9af091a519c90f5f1e6890f3d0f47fc90f49ab921e9267243e9f8500a1e53d7e753d118f43d35d243d246e4f4ec29c9cc417ffe53d7b753d7a7,0xbd23d7bd36d9dfcaf2afa4bc1caf4ecbbdca8731cf43d7a7])
def n29d5_8:=F Wd 457 (Y n29w 473 512 [0x1924727a77d246e4f718f7a2d6da4ec74853930ec1dc9875d7dbc95875d97bb95875d97b395ee31ef45a95b4af4ecbcdcaf71090f29ee2749ee14f718f7d7677f,0x5b4a7b8a9eb6ba9eb53a9014e78f406a33bde9df29876a69eb01a86efc2188753dc645ec3b53e77b0d3c77bdc5ff7bd25eef7d29e915a7bd258ef61d1ffd2406,0xad50addc3addb3b0521e9dfa7e161a077a16b098bd87fef762ac21cd7ac02b0c2eaef60da7bb1e94c39bc3df5c5efae2d2ef61c59ddec31eea618c753d7be530,0x17a2d4adc9d8e87f921d8ab0a015083c77])
def n29d5_9:=F Wd 457 (Y n29w 473 512 [0x612c2d61aeaf4372763b87bdc5ef719224ec64f5c9d8ee24d27b8bdee31ff27af2f1ef49b3cd5c90f49839216bd25ee5c175b856a1e53dc47bd245689e92c79,0x17b8bd0f5a5def446d0f3a5763d704fae24f4ef31cf580cda7bb1d7277bb1d117f19d6e15a85bbe75af29ee38bdee36c77bd9382ec7551def4efa9aef580d4c7,0x287957d7c7243b1dc13b153b10d1124352186e24861aa6f0a861d7048])
def n29d5:=(((n29d5_0 ++ n29d5_1) ++ (n29d5_2 ++ (n29d5_3 ++ n29d5_4))) ++ ((n29d5_5 ++ n29d5_6) ++ (n29d5_7 ++ (n29d5_8 ++ n29d5_9))))
def n29x5:=(I 320 (I 128 (I 64 (B n29d5_0) (B n29d5_1)) (I 64 (B n29d5_2) (I 64 (B n29d5_3) (B n29d5_4)))) (I 128 (I 64 (B n29d5_5) (B n29d5_6)) (I 64 (B n29d5_7) (I 64 (B n29d5_8) (B n29d5_9)))))
def n29d6_0:=F Wd 457 (Y n29w 473 512 [0x10e94ec74ec93eb29ebe3c7b5ac34ebdf5a29e9d97e4d47711eebd71d7b51ebb2f968fd14e4c34ea19c9e8fcece4f4ecd9a4c34ebdd7aebe8d27a29e92fc1a017,0x24f497ef6124681a4c34913b93d3b2f7a48350d02b95875d927a765f93af6642f906922126b5869366930d251a4faecbefd25f10e1a4f4eca1a0272b0dc4e93,0x5ef47fb08d07395e9d946829cac34ec93af5d97caba4be2103b95e55f453d3b2fc98692ec7261a4badc984ec8d106923431261a4bde92fd06e4f49b34986928d,0x17a4f6bf4908e849c918b93d245ae4878167f92f72469ef49ed7bd269a0d278ff244ae4e76446e8695e92f8da1072bd3af92dc1ee57d765f])
def n29d6_1:=F Wd 457 (Y n29w 473 512 [0x314f49153c0bd3b3da4f4ecafe4d6e923127a225c9e9d97bd3b4224f442b93d24f6e4f4ecbde8354d27a767b04f453d3b22127a7651a4e48ddc91a29cece850d,0x54f52de3de53d28eef7a4d3de94077bca7a49af7a4d5def493bbdf4ac2610f02f7114f02f491ebde8a7a776d927a3e5c9e9d95b49e92127a489a4f496fb93c7f,0x1153968e5afb5017208f2fbdc97d34ef92f8c5ee0d3f4d06e1a575d246d0c3950fad1ef49a7a1e9d924693a1243d241a1772bdc4ec859cba20a1f40be6e53d5b7,0x17d9ed7f424f765f16b93d25f15b93d25f])
def n29d6_2:=F Wd 457 (Y n29w 473 512 [0x12c62765f1893d3afa21c9eef6be1127bb2fbde8f844f6e4e7469f7e8f8c69a4faecbfd827a4be36923497c424f4ebe4b727d765f7bd1fec234913b2fe870d,0xe9105c9ebf54f491ba9e9227561d36d97bd3af777bec85ef4973bbdeec89af7bb2df77bdc754f49dc167feca9e8ea7ed7bd25a2ef7b88a7d7657f7cb4ecbea17,0x1ed7bdc45fdf0e395e88cebe1b72bd3b2f869caf44675ee638179b40bd54705ea6b828d4b78a7a1feac2610fa05f3417d700e89850e5ae9cf017a6817a84e0e1,0xbd4d7051a96f1487d02f4d754f491bcbe4f497c6d24692f884913b2fe849e92f8a9c9f6a4be0d0eb95f5c765ef71d])
def n29d6_3:=F Wd 457 (Y n29w 473 512 [0x93d1f93af13af930d104e4c248344ae5600b0d887922472b0c43a98591e3dd88384c21802c389d9243d1ee765f93092269397ff65f273b36688dcae63a4be1d7,0x287a3d0f02cff25f92c2d418586125ee4bf1a27a4bfed2d1ae19e4be4c24a69c824bc248d0c49e92fdec248d5341a5613b24f47e2772bacecbe2672b005869d9,0x12b92fc62e5725f8c1ca861a4930d34d1739586ec93d25f8b5cac3491639586922b72a0c30d2454e5d15ba26372ec32906187694c30aea430c1bc7b0904792,0x5cecd9a4c2765e8acebe8dd09586ed4919b97098430058713af61a3f1e49f64aae327])
def n29d6_4:=F Wd 457 (Y n29w 473 512 [0x95dc6ce5d10d246ae5d10d1e80d269eec414002c389d92468f468a73b2fc901a298765ef497fda48af13af6a3c4521456ed9eb0145668172ffecbd15ecf6bfa1,0x4424f4ecd9a8d2bd1ef4ec93d3b28d22b95d7491b486e575d246d213958491cb9586923872a0249392fc8248446ee54309d9243d1f93ac943cbe4c3497baf65f,0x153aebf3a9d74463d0ebd75eeba429deebd70ac35d22a7a5fea6a3d02ebcdecbdd4ffded7c9d747e6d275d1f443930d29a4c347b0d25eebd4bfd8261a4bd15d1f,0x161b88f61a48bd874a763a298691ebd869b6c93d3b2fc986ef696142ddcb98dc3bae])
def n29d6_5:=F Wd 457 (Y n29w 473 512 [0x195b49eecf693d3b2d827a764224f49a6935ac349ec59a5794f545e4939cac34ec935caeba4be4c72b0d09869d261a7649d7711f25b950c342430d3a58586928d,0x2c3767b498692bf922bb88f428ad5098db3d7453d2ff55747dbcbde92f177c98693d810970ad43070b0ca6b586e23df4ac2610f02f7114f48f5ef4ec25e49e9d,0xf4a75e6f65fec17098ae92f981ca830c347b0d3b24d456b05aeba29d7aecbe4eba4af5c9d7495938da5d1ae92f979caec41406530dc47bb15a80d3b24f4ecbf2,0x2f453d3b2fce0e5763a3d875d927a765f9351])
def n29d6_6:=F Wd 457 (Y n29w 473 512 [0x2487a3d0f497e7672b0c6be924f2afa29e9d97e4c34763930d1d6e4c3474b9309d91a20d2536e41a48c498692f7a4bf41bd34ac3453d200f282738b958692707,0x9f5cac3493d2fcf8e5585a830b0c347b0dd927a4bf261d91a258aea1bcbe4cc0692f662bd95574b49df18930d24227b72b0d24f4e561a49e5caf493bb950c349,0x64957b2fa35ca87a13d2490b5e8f7a4bf45b95e9d97e8a72b0d3b24ebd765f44395d8adc21a7649e9d97e4c3767b4225430d3a8672b0d24fee561a49f9cac349,0x200869d92d25f933013b23441a48d349caba50dd4a2b562ab6bc4ecbe312b0928f7286])
def n29d6_7:=F Wd 457 (Y n29w 473 512 [0x2a75e6f657f7caeba4bea272868f0d3b255dc497d42e57a3de9d94f395d7b2fa75caeb94ebb88f75d25f9b4ba4bf4a39586929372bacecbe9272a16ac069231,0x1ecc84915d25cee4ebb8eb75c9d4ffc29d78b23f5eeb92705d7b40e89875c3382d456e131a353f82f5ffd97baf65d4fda4b15d25a4e4ebb88d07275eb853d2ff,0x1d3c753e817a46ff53d262ea75e8ffebd15d248ef7a5ffb6bda8e90a77baf60eef75ebafb79275ebb2f77275ebb2f6727b88f7b88a7d765e2e487553af1d7e175,0x1585ab0eb75753ab694d47a05d79bc29d78b3ba9d71ee0bab6814569cf148aea33a9d7b534a58aea1bab0d710f22a75])
def n29d6_8:=F Wd 457 (Y n29w 473 512 [0x6ba98f1eb061d75d5e86ef6a3b8917b5193d77b51dc49af6a3a1fef4351070a16a856f1dcc284c6e1cc6d9dd7a56175d03a9061d662a75ffd4d441c35e6f65f,0x1d25a2e561a765a0e561b8858586530dc47b0ebb24f4ecbf5fca86a3b87b51d117a1d754de121d7ae3a4d47ae1eb15cda5351d7275351d1153d73ad6a3aa8ea58,0x16194c01618fea61b8ebd8682bbd86823c921e8f78ff14f49153c0bd3b2fc98692ea7261a4b81fb4ac351de5b4e57a4bf6c395e8f6b5869d96c15869234d272b0,0x161a8eef61a4d7b0d2777b0c9ba9d883a2b7098418d1])
def n29d6_9:=F Wd 457 (Y n29w 473 512 [0x9586ec93d25fb7dcac3496f39586ec93d1fb75cac3496e39586bf3bd86e2130dc749869037261a3fdc982986b23bd8649f2986ed2b44c30d867568863fc9ed,0xbc0bdc02f718a7817a48f5ef4eedb24f49783bf2a18684c3b3212b0d25cee57ab7d1ec375ed6b0d200f24d6b0d25f89a561a4b95cac3765c6e561bb24f47ee17,0x19344860a1869d27a40dc9e45d5a20a1f59487af8ea7aeeea7b8c7bca7a51dded6b0d269ef4a13bdad61a501def29e926bde53d1ff7bd26aef7a49ddefa561308,0x50f5f1e121e])
def n29d6_10:=F Wd 457 (Y n29w 473 512 [0xb0ca61b89207261a7614e4c34ec25c9e9d84393d3b007261b06f1f8e4c34ebede4ac34ecbddcac34ecbd9caec56a034ecada57a7677f299a8521f59ef5f9e3f,0x18fc2c351dde830c34d3d86a13bdd8838432986e245f84c2186530dc4f9dec24f5dec37126bde8b4f61a1ffd241861a48dc986922727620e10ca61b89b6961,0xbd875c3d0ec41c285ba2b542b78ee6344c284c6e5cc6e1cc6d9d86530d7e753b1dc2986b93a98688a9ad61b8a986b5ba9e05ee2d2ea61aa8ea61aa4ea614e7,0x5d8ab0ad430e9ec39af61987])
def n29d6_11:=F Wd 457 (Y n29w 473 512 [0x2c34a1b930d282e4c310efc2b5616e8addcb869224c37694c37127ce4c349d393d8b83c2730861a4d5c9869347261a4cdc9e8b44861a4a9c98687f9218692679,0x1585ab0c35d5dec3369eec770f60b0dc5ec3575dec3571dec3565dec3561dec3551de830c3535de80d4b77b0d4978485ac34a33930d28ae5a2194c376a4d12c2d,0x2861b87b0d119d2a0c3098a987ff9ef2afaf8ef7aeeef])
def n29d6:=(((n29d6_0 ++ (n29d6_1 ++ n29d6_2)) ++ (n29d6_3 ++ (n29d6_4 ++ n29d6_5))) ++ ((n29d6_6 ++ (n29d6_7 ++ n29d6_8)) ++ (n29d6_9 ++ (n29d6_10 ++ n29d6_11))))
def n29x6:=(I 384 (I 192 (I 64 (B n29d6_0) (I 64 (B n29d6_1) (B n29d6_2))) (I 64 (B n29d6_3) (I 64 (B n29d6_4) (B n29d6_5)))) (I 192 (I 64 (B n29d6_6) (I 64 (B n29d6_7) (B n29d6_8))) (I 64 (B n29d6_9) (I 64 (B n29d6_10) (B n29d6_11)))))
def n29d7_0:=F Wd 457 (Y n29w 473 512 [0x12ae92f8849d7497d1a4f4ecbf86809cac3ad1ec34917b0d3b24c161a3de92fc9d7713af75e816a3a765f261a219c9d74ebe8d261a4e84986920d00b958692007,0x24eba4bb1deeb3b234f957491a7c624c34959c9d7497d1a4c349193930d25eeb2469f06930d2446e4f4ecbef7a4be0dc349e9286815cac347b0d3b24ebd765f,0x648449e934d27a4e849e920d27a488dd0d2bd3b2fa341ce561a4825cac34904395d74ecbe0772b0d8378f61a45ec349f3bd869d926b58692fc98692344c349ed,0xb3fc9539234a7a4f6bef7a4bf4d0693c7f92f895c9cecbe237c34a87a485dca66ad4305f594f5fde3de922f7a7649e92b693d27b49e])
def n29d7_1:=F Wd 457 (Y n29w 473 512 [0x24f47d0ae4f497cf6e4f4eca9e834fd349e9d97fb04f405e9d97c424f4ecbe8d2725f1bb923405ceca9e93dafbf497c23a12725f18b93d25f16b921e92f8370d,0x5ee202f2d7a48f54f405e9ddb65ef47cbbde9d95b5ef490bde9226bde92df77bc7f80bd2441796bd3b3daf7a7657f7c998d25f1893d1f44b93d3b2a7a76be11,0xa90f4ecbe48d25fd0921e92f8343ae57b89d97c38e5d15a87d2d7cdc0bd5b705ea5bc53c0bd28eea7a4d29e940753c0bd24d53d26aea7a49dd4fa070e350f2d,0x28755aebc4ecbdd6489af93092827261a4d3446e57a4bf10b950fad14f49a])
def n29d7_2:=F Wd 457 (Y n29w 473 512 [0xe922772b0ca618ff249d56bae9d97c9d747d04e4eb25f06895caeab5d7621e4be247299a610c32986bfbc7b09d927a4bf275c4382eb6478a6a2b70bacecbe237,0x3837924f497e4c248d130d27b4b44c68e3772eeb814635d7b40bae15e29d6411e5eb06118d58759234f93ac97d34e5592aac91a7c624c3497bac91a7e9a0d2b0,0x6b3b2fa37425430d1ec27649e92fc986934d27a4955c64e5612462e561a48b9cac349275dd97c5ae575d25f16395d7497c56e54635d7497c54e5430ca607f530,0x2f497e4c349ed2d1ae8a45749a53515a8aad75e2765e8ae80baf67b5f20d24224c349a693])
def n29d7_3:=F Wd 457 (Y n29w 473 512 [0x1275d14eba4bfd8275d25f10a34aeb25f1cb95d7497c70e5612491592f9564be111bb950c349243acecbe4eba4be5771b39746ba4be3572a16a1868f613b3a1,0x4ac161a3dad61a766cd2bae8f75d3af75d3b2f92dcac347b0d3b24875d1e875d3afc2eb8175dc453ae922a75e816a3a02eba47aa75d36d97baeef6be4eba3f4d,0x255d25f18d34ac347b0d3b24d47453af5d97fb054635d7453ae9d97c6d2b0d1ec34ec93515a8ae05d77114d44c22ba765eebbb3daf75d257f7c9d7497fb021,0x161a419dec34823c935ac3497e4c3491a26194c349ed275d1d8ef75d1d2ef759d91a7caba4be9b7])
def n29d7_4:=F Wd 457 (Y n29w 473 512 [0x6bbb2f75ec8d3e4f1b5d25f1893ae92f844f6e575d25f3d39586924f497e7672b0d24e8e57aa7058639f29863fa986c1bc7b0d245ec349f3bd869d7bd20cf34d,0x510e5334347b0d3b24f497e4c349ed26a2630d74ecbdd7767b5f08950c34261a7650ce561a4a15caeba4be7f72bae92f9f5cac349261a48d12c18463561d7453,0x542e575d25f49b95ad0d249980d2468906162ba2aab6ba765ef1b59d91a7d7491a693be312b0d2520e57592fa3dcb5d25f46b95e92fd14e561a4a25caeba765f,0x5d749753bdd749703f693aea3bcb69c9d7491a69393ae92d17275d3b2d07275dc47e175c0baee229d7aecafef96ba2aba765f])
def n29d7_5:=F Wd 457 (Y n29w 473 512 [0x20baeb23a9d724f8175dda07471aebb0ce0e8d71fe29d751dd4eba4d53ae93ba9d726e0b515ba2630e3518dd175c0baad75c7f05d771d53ae82ba9d7411e7b5f,0xcecbc5c90eba3dd7b321275d25cee4f4cfa29d77644d275d25cae4ebbb2df7275d25bce4ebbb2dd7275d25b8e4ebafcea75dc47baee3af75d206ef75d1feef75,0x789153ac9eba9d77126a9e97fa9d743ffaf4635d7491bbdd74913bda8adc35c0baee26daf75d3b0a77bae9d7dbc93ae9d97bb93ae9d97b39351308ae9d95b49e,0x175d72705d7444175d54705d69cf1585d751dd48c6bae9a53aea13a9a8adc35c0bae])
def n29d7_6:=F Wd 457 (Y n29w 473 512 [0x2f75d268ef7a5fef75d0ff7a1d74933bda88384c21d7a53af354ebd70a43515b8506344c284c71df1ba38d50e3772f8ddc3e376ceeb8175d7e705a8ee2765f,0xa918d75d4d7522ba96f1e830eba519deeba515dfa35c0baeed49a7ac1875d286ef75d282ef75c43ab0985831a26372f5d245eeba4e9def5aeb784f8d43ae9357,0x43496cb9586924f497ed572b0d1ec34ecafe543aee14eba233a48c6bacc4175fff2960c2c3aebaba9d73694d4770a75d5d753aeae3a9d7565d4ebab0ea75d547,0xb0d245ec329869d927a4bfed2b])
def n29d7_7:=F Wd 457 (Y n29w 473 512 [0x1d245ef49f3bdad61a765f958693212b0d244d2b0d25c8e561a4b8dcac34970b958692df72b0d25bae561afeefd15bc8730831a2c016196705864df29863fc9ed,0x49869037261a409c9869017260b0d200e4c347fb930d1f8f2561a4be5cac3497ab950c3424068f61a7656d2a1a90c3423356a1828600beb29ebfba9ebe3c7b,0x1430ca61afcf24490c349f3930cf61a49a4c349ab930d254e4c3493b930e9eec41c2610c32986e23d86530d245ec3298693e7e930d1ec34eeda4c347b0d3b207,0x5869344c34a13930d280e466b0cf])
def n29d7_8:=F Wd 457 (Y n29w 473 512 [0xe883856e8addcbaddabadda3b0521874a61cd530cc3e7b0d7e77b0d7d77b0d7877b0586bb3bd86e1ec356ddec3569dec352ddec3529e130cf61a51dc90c349a9,0x266a01])
def n29d7:=(((n29d7_0 ++ n29d7_1) ++ (n29d7_2 ++ n29d7_3)) ++ ((n29d7_4 ++ n29d7_5) ++ (n29d7_6 ++ (n29d7_7 ++ n29d7_8))))
def n29x7:=(I 256 (I 128 (I 64 (B n29d7_0) (B n29d7_1)) (I 64 (B n29d7_2) (B n29d7_3))) (I 128 (I 64 (B n29d7_4) (B n29d7_5)) (I 64 (B n29d7_6) (I 64 (B n29d7_7) (B n29d7_8)))))
def n29d8_0:=F Wd 457 (Y n29w 473 512 [0x234f75d27b5f275d2f959c9d7497c1a4eba4be23727a4bf86815caeba29d74ecbe0272b0d249d7ad14eba48a9d74ecbe4eba4bfa1275d25f06805caeba4be007,0x2f5fde29e922a7a765ef495b5ef49ed7c9e92f8449e92fd349e92fe849e92f8349e92f88df0d2bd250d2bae92f825caeba4be0872b0d249d748a9d74ecbdd749,0x6a7f92f759234f75d27b5f275d25fa6834aeb8175c7f92f895cac34923371a875c0baebfbc53acecbe4eb25f41393ae92fd3446e543d25f0eb94cd3086b5f581,0x2eba29d74ecbe8d2bac97c6ee543ae92f8d9cac349241843ae8a759d97bae93daf957497c224eba4bf4dd09586923272bac97c62e575d25f16b9586924875c0b])
def n29d8_1:=F Wd 457 (Y n29w 473 512 [0x3a4bdd7491a7cf6e575d25f3a39586924f4aeb5d71cf8175c7f8a75d2454eba754eba411e5eeba48d3dd702eba4f6bf4d2bae8a75d3b2ff60aeba29d74ecbe21,0x5d749153ae05d74ecf693ae92d97275d14eba7657f7cacc57497bc6d7491a7c62575d25f44b958692466d7453ae9d97bae93daf844ac34943395d7497d0ae575,0x2eba4be5c9d7497ab921d747a2ba29d74ecada4eba4c849d7491349d74972393ae92df7275d25bae4ebafeead131c87c6a31ba2eab5d72ceb5d726f8175c7f8a,0x5a8adc38d43ae05d77114eb8175d247af75d14eba776d7bae90377bae90277bae8ff77bae8fc792])
def n29d8_2:=F Wd 457 (Y n29w 473 512 [0x1d7e753aebeba9d770a75d5b753aea5bc7bae53ae94777a31aeba4d3dd74a13bdd74a03bccd75ca43ae05d75f9e48bdd729d74935eeba4d5deeba49ddeebd765f,0x4cd5a860a61d67b0d7f784c3491261a4f9c9869d92b0d256d2b058692fcac349ed299a85ba2b7098d131b9731b5731b4775050ebd02ebcdca75])
def n29d8:=(n29d8_0 ++ (n29d8_1 ++ n29d8_2))
def n29x8:=(I 64 (B n29d8_0) (I 64 (B n29d8_1) (B n29d8_2)))
def n29d9:=F Wd 457 (Y n29w 473 512 [0x4c21d4175eb29d75fde3dd74917bae9d9275d256d275d27b5f2bae92f844aeba4bf4d2bae92fe84aeba4be0d2bae92f88dcaf497f0d2bae92f815caeba4be017,0x161a494cd])
def n29x9:=(B n29d9)
def n29d10:=F Wd 457 ((U 512 56 [0x367a4c4d21f4be]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 11:=by
  have f3:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 2) rfl rfl
  have q3 : L n29T 3 n29d3:=(f3 n29d3 (U 512 56 [0x91c8e46f72747e3f237b9ae4723]) (by decide +kernel))
  have e3 : 26 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4 : L n29T 4 n29d4:=(A (A (f4 n29d4_0 (U 1024 51 [0x4e19e400da410f8360d0360fa400f8361904e8fcea3a86b8fe4a11a4b0c241139339544e139210f84e8fa3d1384e1523e150ea4604e13c4f8f84e9304613a47,0x25213c4e1384e48c4e90c4e1526a138ea494ea48cf748cf73dcea9444e908ea0f84e0f84e0e43690cef9084e3e036908ef1184e1384e0f84e0f84f1384f13c4e,0x3e]) (by decide +kernel)) (f4 n29d4_1 (U 1024 51 [0x4e0fa4619e4513c4e1383e1383e1384e1384e0f84f0fa44900df19cd49103693c42104361065211867348410f83e150ea3aa48118301384e13c411383e1183e]) (by decide +kernel))) (A (f4 n29d4_2 (U 1024 51 [0xef0da533be511425093a4d3be4c92648910300c0300f83e0c0361184f3e04e1384f0f84f0f83e13e4213c4f0f84e98c673e2450f83e0fa463a84e13a4e17255,0x19c3e1384e13e470e44e0f85c0f8670f83e13846140503be54]) (by decide +kernel)) (f4 n29d4_3 (U 1024 51 [0xea13a5412d2612c4b9484e1383e1186b1ac461ae5411a4d3aa3e1384e1183e1ac6b1384e19c670f86b1183e1183e3a83e93846944f83e04f118671064795a55,0x25648c4e4ce3e1384e94cea1392348c4e8fc4e4946b959281384f9504e13c4e13c4e1391f1391f9a44193e4313c4f1504f13e55]) (by decide +kernel))))
  have e4 : 247 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5:=(A (A (A (f5 n29d5_0 (U 2048 46 [0x1f91d2424848c11848c8fc8c03f23a4741f91d07e4741f83e47cb6c1f9dc48eaf41f8ea2309082f83e230a186a1181eca04000002309081f91d07e4748e83f,0x11e83e48ebf46a0006088f42fa42084bb41f9180a090c1f03e07c0f8300500a0478280502104849083e480140841080a04202811e0a017c1f2421de3bc1f91e,0x1f33709e13c2704f48c13c2703e480cb92233848a9059e03e07c0081f03e2304607b2476448fc2705f09e4602fa4247c9101f03e0840f81f407094c402285f,0x338675cc9242705109e1752491e08ab95240df07c0c01f2d51ec3d818ac2062b2544a8f4f29203a0300e82d92406206097928a5d484139212471b00002704e,0x1b0360680fc1e83607a0d92824e49aa3803836062a0c1f03007c1193f27d08a9353d24c1ec3512624a4961382284f08a1382704e09e4782803a0ce12c2591e,0x94c1c83f07e0d82003e0800d801036]) (by decide +kernel)) (f5 n29d5_1 (G 2617 n29g (Y n29j 573 4096 [0x4aacfca883c3e614a52987cc0aa0a5c3e604a47f2a03f095494f12a33f35b18536507ac0a5cfc4181fc1c0c7c0960d0214a901fd3d3fc1ca0ce1f396793f171e,0x705bf8b6b6f7c79dbe3cec5ac5da8def8f3b7c6af9a2d235cd30d4f9a2cf2f57d7ca50d4092a9f95ff2c92712992c7387c25c24a84af8bce7c1caecd4f982b5,0x1a51615c2943e93c7d2762f432b3def8b65732b3ee1dabf30a24b8471c1841a52a0d4c1cd4a83f7f856ff2802bd730624a24e30524ae7f2f23f092092b1f987c,0xd3bee4af55aace159e3897cfcae7127132424bc4974f77be57389389921fc96cfc4e0964d4ca1899a7a7a5161525a24a4495c92b1f84b65f761714a5294a12d1,0x4944e82603f29fe13017dd56b8a9a34618746b40ff68])) (by decide +kernel))) (A (f5 n29d5_2 (U 1024 51 [0x3e0f84e1384519c3e118f8118f80f83e0f83e0f8333e03ec3830142640fc3f9887d9825f93a4e0fa5c1f65b9687b9647d9603e95e610fa561f655952532d252,0x3f0d0420c4380fc340fc430fc360f43f0fc3f1405010cd40f8d4220ef3bc3f1403f0f83e0fa679943e0fd081403f0c66610c3f0fc501404313c4f0f83e0fa64,0x37110370dc36106a10d8360f0340f0360f43c110370dc360f0370f03c10431150ea151354743f0fc3f0d8ea481201403f4743f0da690fc02420500ea680e842,0x54150549c670153d60fcea0fcef0fcefb803f47d1f0fe6a0da6f3a83e0fe6a33c3e37e6a0d8ea0ead49aa6b3bc3e3bc4b116727743c0d03c0d8360d83c0f43c,0x9b6720e4e23703f3a8f89c045c4bc49b0df0c26d9b84e0c03e9b0363a83a3a83f9b03f140361503f]) (by decide +kernel)) (A (f5 n29d5_3 (G 2617 n29g (Y n29j 573 4096 [0x175fdd6e1d7fa351a83adc5075a0eaeb8e9399b837db27223a7fbe027224dc6ac56ab7bfdfef27eff79389f79379f79359f7fbdca370acc4159883c5387bfdfef,0xff850215a12b3203027c26e12bde7128e50856e2c53db7575004ee4c7c997170993b95b78b1cfc562705b27f24f85e27624f67ff7b84c9b8ce98f14b46a377,0x7c9eea9ec02d95af93f9c075b2b7ff60c47e4fc56c716f7df93e9c1e70df69e56c1e701df327d2cee04fe52a7b3ce1bb927c258e4a0894092803815893493b1,0x2562c32ea39441d0ea5927e2c2301537c25107e3777e06e02a6cc9f1f82d94f9fb4b29d3a5e8fb44793ffebe0c3e5d28e50841afe5c9dce5c736eea49c401411,0x13650e5d702f52e3a9b5b79c])) (by decide +kernel)) (f5 n29d5_4 (G 2617 n29g (Y n29j 573 4096 [0x1f795a30c4160131e39728a2397514a00a30a5a11d0b97a27fa3db9929eabe58e6fe5cc2c93b9bf977becbe5def8b1ce5cb18fcb7162980250602f02c426c2412,0x2ceb87904ae65224b6495ccb1cbc52472e4a24a3cebfeca38e8fb47da3ed1f146979c369efffa3b4e4ea7ab44e87ed1f68f8a34a87af8028b25147df18f79461,0x13c922f0f859e417595cca54fef47a7f44fb6eaea52869e3a65c4d9491374094085204de14097fecad7ca449e51fcb4c9e492d23f1491f32fa2e08abccbf09481,0x1751c2d7a59ffb69e3a3575af1daff8d5d5d7ff8e1e5127fbd814b9])) (by decide +kernel))))) (A (A (f5 n29d5_5 (G 2617 n29g (Y n29j 573 4096 [0x129b34f1d29c29746fccd8e6b71f77e039f3e6fce3c7d8c26b37529931d6fda752992eaebaaf1dd76fb6eaea3a43a403b6ebd4ea5305d5d63b1d75752943d5d4d,0x7a86bd4ebef8c7bcf0493fcb28b8ce99712522e697495e6fdf18f79e3927dcb40b865c4e5494f112c78c45967978b24989912c7b3c4b09629d2258b1498f98f,0x4ca0fca9f2bfe7344a8ccbc9d09899fc74bff85327e757fd5db757501fbaf6ca50f53df0ef8832a33f23bfc74e39223b7e1dd5f0a88ebaabc76bd2cfd7514c1,0x713131313112d04aebd5d5d5d5d5d5d5d5db75f6dd6e1d7aba822bfabe7ff23b1d419529f91dfe3bf9af92a42df9f9511f9d5f0e70fc2a5353e68a90d78e93a9,0x18fab1bea46caa49bab61cfd5b0a09472ad296825c12e0b65584aa8e1f30f97f2ee0aa4e156ab1531261254e513cf9c35b11555874b05b1d21d25b5b5bc4c4c4,0x1cba51caf08315c11cae48e57472f9706f8b1cb7254256e6fb17ccdd1df62a7b250255e497c95a9cb95a125325667ff8ad09571bbcab89549bbead85df1eb66f0,0x4be497c12f72f3c7800a8ac32bc54c4b60a878b5c9016de78dd880f1a82d52f00a8ad7c187])) (by decide +kernel)) (f5 n29d5_6 (G 2617 n29g (Y n29j 573 4096 [0x1308244fe65f65c1157997f138accb3a57e5296e92b72e3c0bf7b9e4679999323257a4c88a559321232e063a4c10981130125fe4bf895e92fd25f84bec97d1,0x49f096192b825824ad8b8ece27c77bf2c1239641fcc24bab839639fde264c4b0962c631f4ff7e3a51cb009c56a702b15a12bf25784c589c992b125384af895d9,0x92a98bcf54cb28d1a5a7eaea8ee816817e2584b60776702c425724b2095912b03f1c5864770994f91ca74adad9589f8b1c95d13092e049cc4af12c259c5b730,0x12653c7038e382dadbb60f1d1130a311f71b6f47404fb89c740623ba91f815b99d293ef3e67dc5cc0e84936209ad9cf96593512a325985d7aa7d605967e59e89,0x3f2fe5dc50c2860b659c4b34e1416e820c17b026b2596705b2cc2b6746630b718c18826c460722705b4fe07484c5c9c99])) (by decide +kernel))) (A (f5 n29d5_7 (G 2617 n29g (Y n29j 573 4096 [0x188b60e1568589161e6ce6ce69ed3d92612d72ed56796eacb6b70f074b5c96c1256254e70f32d425a85ab45a24b4ca5d1a57eb0a337f68a72d03412eb03756,0x252a4c64bae03b50e62e4b74f1473163f2cb809891a1fb4c44d0758e6204c3ca530e235f8c54d3fca4f28f2718a1b6b71429ce1cbc483b13d56765b88a3496b9,0x1ea32b294018f1fcb70e8b6cd3db5d2705b474086a7aa53da838122e4340b78f6c6ebaf0a9416ca5882d4c1add3fcb09048b8898d94a5b85d73ddc61f0c68a55b,0x3f2ee3e5a52e22953dbe3ae7b4ace6ce6eaea6644c80baa5a05c469c9dc99794b412d3c77a8cb8d04b4e73a99694b4e70032c24d85d7a8ee8a949939a78e9521,0x175b526a9abababaf575474f68a51baeb2e33dba0eb7597214f6a153b6ce6ce6ce6ce7db3263dba0ea9ed429e3bd5db32e3429e3bd5429e3bd466073ddc170975,0x8bef817798c0e5e0473153f97292893ffce53c74b84fc8ed3fcedc769d2babad075757575edf6e3b4ff12a6aea5be535a7])) (by decide +kernel)) (A (f5 n29d5_8 (G 2617 n29g (Y n29j 573 4096 [0x25dc4a4c913936936425d84a38c74a28c77a8cb897591de2e922d6c89de2e822ff6768f0a3c1e2e72f225791e92ec2f6052049f497592e92f605205c4f974176,0xfe5064c90e81cba8df62f99ba36e4b04b64df62c4f386d3d96a92572c55b79c369efde5e27dfef8c460908ad896e70b77ff2dc4dc4f98c763b81f2936525de70,0x588266b85e82ac6c9b947465ea401859d0f0e64a5e2f42cb3dd9967bb3b16b17b04f93f12be2cbf95cc14fef27b366087001a3ed1af79b0127924d24a109961,0x93f9319257e56de3193855b037565ba66f036ea6064a2ce8fb4031989371ee15be6212d398a1f9c2b9fce799701a65be6868d0d8b4369e8d0779e8271830f3ef,0x4de039f3e6e1e5ee7ce8e8e997c128525f26112c92da24614013212f386eac5d66ad7de70988f998e9c1c095197b1f7924931b3ef7122bd3e47e4c80adbb1489,0x96e1371141132326fce8e8ca1897e94f60e9f94b6ce2140932230f7ba97525d3de80af52139ef1739c3a9149131d30fc4092e9e4b44246cbdc9bc23eef8f5b,0xb7fb25c25ba4de0dde70da7b2d726cbf89b2fb26cbf097d179c369ec1dc3e253002ea97037884c04c009bf32e1311b9b618f3a3a388c04943930229ed3d92d9,0x127826484c10c06cbb4bc6064d98117dc5d86ac6666ff99809be5c44b609b2ff26f0])) (by decide +kernel)) (f5 n29d5_9 (G 2617 n29g (Y n29j 573 4096 [0x1240264c56d96b69fa32b39f311f8b4032f1861f87eaf84b75750e2584b757c03e16ec2ca80979978595012f222cff8bc60e4000ea16ec2fe2c735e89c07d5fe,0xc6231186209b111835a3188c462307844d78c6308c46231eff79b01266ba4cb4adce02b414700b95b02b402c9c156620bb893095198698c461ca326c413a3a3,0x24c244e9dc0927ccb89219f7fbe8dc8c460acc438c415a8c9921132e2b7df05b73f31938136768fdfefa38c194924f2658412dcf231ce1882ef356f7fbe3012,0x94892b18c92e83a0c0097b98fe709b18a924e25e049a7c998e1f7b880c6304cc3c98d932f24d0209379274262a5c31126cc4c6892212f124c84f0cc74d6c9661,0x12b158ac5670ac6327b4f2b558ad5624726664ac562b17492b158ad83770adef2b04bdfef24a26387dee51958ac6305cf7923123e26644c68fbdcc0ac56c1c,0x18c3abac63df18332318f7f6cc98babaf6dd5d74ebdbedba837519191d3efbaa7b33324e04d9c990128c265e7dfd518edbaba803ba8cb8a5a738019612b18e9,0x3ef32e318f7998927237ccb89b493333af24e26547ef3662922124224e650789389f7f6fb7ef2752656492c99497541d26d44c9c9b41])) (by decide +kernel))))))
  have e5 : 624 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6 : L n29T 6 n29d6:=(A (A (A (f6 n29d6_0 (G 2617 n29g (Y n29j 573 4096 [0x4cf8df23f238311f1d47b76e47e6bd98c1777142e1d637684122522529e3b1da7b8983a0d9d08946ce80dd1bb406ebae3a3763a376841076d02dc2ebfcb98d0,0x2969ffee3baff1ee3f6cff1db33992002fe36cffbd9fa06fc602253f1854ad9a56ce9e3b1da7fc6eb2422d9b6770ea385782c752c749008e4827411f1cd98aaa,0x371f92299835b5bd2cc2926968024d040b88187f4183f92212533b6af64884940b9213c838122124b2780458f14a5a09490c8ed9d06cc76cd2b67429e853a5a7,0x3412d3c763b4f70eb24337b3d6d6c9088e47c5b3252249e4924b66858660e60e60e60e60e60e3b3071d785eb6b7f8db38efed9b664a25ed2c914e7bd2597a129,0x5b34ad9fe3a1f8ee33de7b8ea58ee7b4b4f1d8ed3a523d342e12e0a5b94b7112895b36cd2e7b1c950a51d2b6695b34b9ef3dc752c773da5cf696e1d69681231,0xc5f8cfca48c7f1922985845811f92503103ae03af03a8de62074dc46e22583a89e6fc224b2392510625331f21f7a11ecdfa78ec769d2d0b8b8246342e33dfe3,0x26626ffd7debf44ff92c11c19b997125724ac6d67a8794222a4aa4af0964925624aa7b92e9f952bbc5584938928124124a647cbb7c48b02402496624f7081d,0x1be8906f92e12593f92c125e296853b8872495cf992d97372f28c0eccd7baf6a1e25524b275ff6de3dbb735126c8497affb25a24b04d18df8f6eaabe6726f9a69,0x37e65bff5f9953671b92c9697fb8a7fd2d088dc4e7c2592d07dc98ca0ea57a9f3ff9fa0ebfff2a1bf3361225b76ff64ac49709b25b24b4fb7766e9efedba231,0x5293114b412fed1a687c8746e3f70990dc50a7a097ffb25b9ee8f9f0b1d9bc92c970b7b8f8b4479d1479d1e2f2e4b5f024d2fe97f9b77db930973ef2f20de65,0x661369919eb830e65649b0e0a30796f1a8316321359909b8935131324d656c9a88e2dd85b3a6404c74b84d2499ce82663a23e43ef41dcef934126935ee19339,0x1a953017aa9aa90416cb820b65b2e09509d89399a980f2f6d427124e86a0eda8b372bd7d53d4a952a2db506f7ca9f2a14d11780b65b2d965a24b3c8bc05b2e96,0xbdaa8ed52bd7f84f26ba0ebfca9f3faf5fe6a5ff0d4f4a00d4f41ff509d496928b96d45163fbad06838220d0753e54f82fe0b4a2ea542713042723f20904f883,0x24f47e57fca40bc3cbeb94a1ae8303a807f2a01c4a249c57aff00ebc4a24381d70356a5d840d5ad756a8341b5ad6fca953e3c83a8d6bdf0e79f1e41bda])) (by decide +kernel)) (A (f6 n29d6_1 (G 2617 n29g (Y n29j 573 4096 [0x9d53ff9ff7f9fa0f09dea77a8065a45a44f640e245a49c7efb9f7448001ffdb03ffbd294a7c41d4f84f67e13d141bdf294f94a14f1f9820d97f0597b94a2fe0b,0x49fcd7af52bd4aff2bfcae3b6bd7fb5a7015fffb5aff2a7c25535d0752a7ff6a6a449f4ad93e11c5fc7aa4bcc80b8f20d0677cffbfc390677ca953e3c83a8754,0x8516da8142ec66c60e17f1ea3c506566a0645e0b317a78dd4b84e24a0c9411f9c5f8d41d4d36a6966b3e2850b2f28124f874a064a4c8e44e6d84dccd4aff2bd7,0x7e1df10650c507ffc393d08edf9a28e2df8b3f870ff07f872665ff2a5441a0d0753e3cd6b5ad6bdf0e79f1ea951d906f69ed27192852508470b5fbd7d54f9a,0xfcae3c4abab5a9515a8e8356a142d756a16bfcee8341a0def8f69ad6b5b94f9ff7f9ff7ee831a8d7e54f95ff4f6250c65ea0445949178a34e8aa0e50e309cb1,0x250a65e79e5e3d935ea54af5d075d06068b3c0eba0ebd7d57a9af95fe5739b5eba2cf3abd38f5ff1ebfc272353e1441289207500c7282207f00c2d4af500fe57,0x49e89479762863827995b5bd60522749f06a2dd4c2a0ba986aa685e9d96d6d6cfd89f61c16d6ddb07659a7c92a029ea45eaa4bde3f525164728c25144a7ca7a9,0x16d7ef5c7a9f076b5aa4f3881081344084fe1027f5d075fe1491d27f1d4beba0d075fe54f851a5ad6fc3a54ff9a012a7a0ff28f3af95ffae3a8c9aeb3ae351ad7,0x3f3fefdd07ffdffcffbfc5b97a0ea543ab9d5ff4443f2a54f88341bdf1ea9f0a548b761fe0e17e0ba9505bc8376f8f3b7c7aa547641bdf3df1e764e42526680d,0x35ff47e35ebd4aff2bcbebacebeabd7a27affd7fd1f4d7a27af4e03e5729729d249e4fe4fc4aacd13a25979140fcee8341a0def8f1df3feff0e78f10638f9ff7,0xa16116f15097858ea024a44e8a30a2f16751fcd294a54a952a0ba952a54a853650752a7f505d44ff3854a89ba9bb52a26eaacf4513402551069d245d7febf7,0x127d25424a2cbdf1e76f8edf1ef8ecec8a45d9c76f8f2859a82ca6c9521aff94b9287252c7f48122d43493d978a74a7592a325005a53249fcfeb3c59ffa401,0x2cb65b2ff17fb890c45fe38baf5ea7cae83aff2a7c7abd7f852075f25ff197f05a0ff4a2def8832a228325625487e3cb0abdf0fca5467e3cec832952f60f1409,0x1a82ea5417a6b5ad16d6b45d439e541752a0b65b2f42f551e541752a0bafdebfca951e6b45e9ad6b459c2d96cbf82c6a2ea54a952bf7aff1af54a8cb0b2f978b,0xbc7940a077efdfbf71c3eeffba72929d35df777ef5d39cd4a853274df9a6b729dfbfcef9441d4a952a57a952bd4a9f2bff53497a953fa9dea50fea54a952a3c,0x6a57aff1075d075eb9531d2cebd77abfef57a77bfa952a7f52a77a82ea541753bd43aa5478f07153fef53fa953bf7c27741d4ef505d4a82ebf7aff2bd47aa54,0x4aa8beefca8ccbee2bd7af52bd4a95ebfcae83ae832a2353e69675ebbd5ff7abd3bd5ea57af52bd4af5d07535f355ceafa4bd741d73abfef57a77aa57af5ea57,0x1ed81ff12ef50ac496929516d45293a1d62de2b02f0b0651f255e7455c5c6751fcffdfbb5777dc4ec5f71501fdabf6aeed47351cd47350e3bf7efdfbf7c277f8d,0x17dda0ddfd7522352a15b1d37e69adca77eff0dd9468b52725665e2b72a464ae095a9695b12b43a01b4e68485285840cb48b48acc81c48b4938d0fb9f701c4bf,0x167a530a509e8b3e89e493c127724ec49d493a12732ee78560d99e479fce4e455ac1b2b58366727133243623fe9f1a5765f7682b83a06b87dda347ea424adcd7])) (by decide +kernel)) (f6 n29d6_2 (G 2617 n29g (Y n29j 573 4096 [0x12842eed61e0a0cb3bb80e2450440c528979fcf87acf2c32a1e0151409bf28d4a00f8994e4fe59eb830e65649f8e0cf6b3de5062c49f4c8a0af893e1d183293d9,0xa878a2cb3d7061ceb8945190cf801bc2b06c2914496790eec19f0604ab60c094a52981ce1eb758a20b0260c08c0857a7498f050e59cb009431b8559f470a9429,0x1799d4100a54bca1e762033b514a167d7829335d4c0c867d782922a0a44d7d148167a514d094792c02ce51c6be931e0a349c57c7c1461c19cb1c95f950f1d91,0x94d967ab9bcb29a3fb531e0a64d7ca57f05304af09ca594b92c233130a594b167257258259f067c16d9d6d6d9d43ccef101e37943ca1e50ce406750403b4240,0xd2908ae14a528f1bc74a283b932b3c652a227d2507d23e933adbca2ae723cb2a13a3076a6a4c6272a0258e78b3130a594f9a50a78c81af829d32240e9829c298,0x53098f0f33d74b964126f3e0aacfe58c59caa8a705886415496a63c15412a734e54c4a94d2908a96292bd25844b049521672c63a33079440f2a334a5294a1629,0x76e78d4485706435ebc15b96b6b5f67e0ad8b5e8ad4c9d995a1d185664ac8958951b76dcf1a8ab9c8f2cac0a82af2716592ae2cf5d2e59449bcf82ad288a9649,0x12ba257259cb30e8c])) (by decide +kernel)))) (A (f6 n29d6_3 (G 2617 n29g (Y n29j 573 4096 [0x2eb75e059c56dab6b65a44b40e0cbb8c12d04b41038e0b74746d835e0fc1c1a17878b8b33b80a0c9f00be02eb62e2d6e658303701b805c73a381acb30b395d9,0x11703c6e03702459171cc1f17b2c21781de461671c348c8610b5b830ab41e0f5f847ea869d6eb3a81671978dda03d0d50a7fe3b423a3d3d06a181b8a1d543fea,0x1786d4df3f1e398e639a2c7e9145de783d79e8d1e6e53fe99d4cda9be7c73174bb63fc1eb36d41a881d3a2c1db069b587a7b1cd6e700b805c02e2d6c5eadce20,0x1a71baeb1ba3dc0dda7fc6ef881c6ec3db8b58d5bd8f0b1e398e777c78e74e5294a09042d33048243f7b87ca505b5b6b0f87c3de78183c8f791fe7a3479b9ddc,0xad96a95b88dc46d6cb58f9c1474711b88df8182a439db638316a1bbf8b9b1b6fe02a57e9dd74f4f714e94b4cd04a5aa4b50d38dd3a9c2d01e805b81e9ff1bb40,0x22d3d9b8fd3812a3a3c05b2e8c5b94782de2518b805c46c59b65aa439b2d969f4fb2d96e0b0408102040810bfc5fecb65b2d96cbf8168116b9878912dd5b7bc4,0x58b11b8a084e455aab52d83048a1f0a528a528a1f294529452973fcfef66f9fe7cdc46e5282412086d5ac3e1fcf9be7c7303370f2db341e1db41664e24dc504,0x6090fe7cd8e69c1b878b8216d1b6e52a7042da3048232cb60a5824112dc3aedadb5c09b609048213a05bc4b64d0c0797b68170127325b2603707dd13efed8ac5,0x2eb75edf6da94b6800a7a11dfe3b429ee10b0d0eaa1dbeaa05ba7b6375d65b46a34796d001f8eda17171705a652c12e2dadb52697e0b4b71412bac9c1209bd9b,0x18793a92dd301bd06e1e39e8dc06eda9b87ea9e5b86237a0de8370f1cf9f7ada8b3713ac06e036dc9d096d980db7fb628dd7596f9eda575a5a0eb42e2854ed8dd,0xe8cb93b92e23f7f7f7f71ec56ec562d10b80c104906e4ec4b78c10470137f42a936a237555f6aa21be57efec97a2886fefecac49709e54b7ce8de880dc3eda9b,0x52fc014f714e96825fe9e9d2ea5ff004bf1be7fc0d53cb98d387e8db1741bfa3e1f9787b158bee5c9e0972980dfdfdfdfde5fedbfdfd95912e43f65c67efefd,0x1b6af3b2575a572daa5a104a04e85b5a0e5b57be75fbfbf746c60ff5f6f97fb1e5beddbfcdf5faf1edbb7cb93c92e7305dec56ef58f6f2a6ff74f4e94b9cdc00,0x68cdd1d19ba3828e07a8e0c28e0a3a380dc1466ee2e280d6b5a95e2572e209a7b495d695cb8a0d6c12839412dc5c11e98217492e8295cb88225b6ae5b572daa5,0x83b01751f27fe39ff4c5c25f8056000ac4f51bc4661fbaa3198213d4783d033b03d060566703ffcce260d40cde75329b091b9956e6536b66e8cdd19b17466f0,0x180a8bcca2f32975999609945c597792639b86e03700be1051c05d445fccbec8b27653bf0])) (by decide +kernel)) (A (f6 n29d6_4 (G 2617 n29g (Y n29j 573 4096 [0x300b93805ecb65c20175b805fcc5c5cbc09789a738fa4b83cbe9d010d397712ff2f9c474f83cbb897f1db9e5edc5dc4bf0e8c2fb25a97c1f3177014145e470f3,0x11c0e9fababe5fcb4b7142e0bd0a52f3294bc0a52694993265fa4be493f82ee1c4bf2d2fcb4122959b0e096e28e8cbc897898831084053072a5e449e8978117c4,0x7b7dbedf6e876e876fb771db6a43dbedf7a095d69dd52d3f576e9fb7d54e07dbed979903895003ed81a5032f125d840fb7dbed81fe07db4e3f75751c0fb712,0x62ed97592fc3bde276c9ec97a1ed979988bc897512ff2d9862c220c45e7179a2e98b088593b297f12ff303629815266d34225db4b122f5297b741297a1ed9769,0x1a2481d03540398bc4bf1c41fc1e76017a2481d03540065f04bd4863d0c752839c0be81700bf382fc22cbd8f38172fe2398b81e3701b805ead015992fa3117c1,0x1a1a6bae3bfc75d7fd03013aed8dda1dba1aa14ffc768477b74f41a85e6e287550edf5181130026046057226f2e6c44d9801866320171745fde41fc1fc1e76017,0x7f1c2572e1cffba575a572e281d40ea0e507284285461c519e51a2a3450a8d0a8d151a2a37f151a9a2db72945bdd1a8d4e8d0a8c2c99801801fd683013a8f85a,0x307de079dfb36d7b17ef360a77a351bbc546a37f1688bf8546fe8dde8c6067f1c51a2a30e28d46a7fd3f3b4c3116f6751a8d4ee2e0e4bdcc0cfe384a75c1ce25,0x11d6d6cc28991131a2f4c920ecb5e933e83a2d7ee5918cf4c6446322319965dfb8e0c642319e98cf4c653319e74c618c318630c6533194cc6650b2ee03091ed,0x93264d3e9f4fa7c70a002850a1428204081020438226127024e13713e00960985900e27c991f130c2b6b66104730a23d1d1d1d1a4b94602e1ec970c1cad9831,0x72edc9a898313a937cc54989127c262263d540c44e6107c1d22a74e70312202aa043a62620473243e9aa1fb501ad06c47d310261e72edc18c68ebfecd0cbce13,0xab2b19090418b15b1c1a1a498f1a893031f2a2486467bcb7b4c0c78a8194b5f37bcd61c98d931524dc6474e3a18a1041dedcca4b7cbb70add8b05dedcca0b7,0xd138038c70ad98890a644704b850d3ce4063660c1bc8376edd6e0c2fe0dd5ed8ca8ed8ca4a64cecca0993932624de6474f3a18c9f279929af664856cc8cbcb,0x4ef5b3bf0be6244c8cbd41d4743138ec4d65e4f983936b11bc0da7b4f782a46465b98f91cc74e5dbbce6bfed9d5ca642572ac59c2fa6e84b95c1540c39931,0x4187c0c8caddfc19d30a363b1aa8c9cfee37074ebe7798f15b30f263e68e7d1cf23f264a49f498e1])) (by decide +kernel)) (f6 n29d6_5 (Y n29h 573 4096 [0x14fb06dab32d45767bd2bf7bddfbe2458915137f3bf94a65d3f4fdedf4b7b7dde5d491569192a443104654ba5730c42755914730c8518a2e99528ac078acf985a,0x29a269bd13439ce7ef7bdef77dadbd134d2dbedbd344d1123bd0e914ef510ae5744de8884d88c395b7a689d32d491e95c9f91962b6f4d13a65a90d06dbd344e8,0x77dfbefbf74d3dfbbefbefbd99beccde65eb7efdfbd3de9a7bf136fdfdeefeeffef37bd0772b83bd110d06dbd344e8432e50c65fd939ce7b6fb6fb6fb6f4d134,0x50f3112cc434549bd2c8889a77a9ba6e574ea5b7a696621a224de88868690d9d18422ba19b2dd0d42bd99bf76f4ecc4eccde9a7beccef6ccdfdeefea69f77df7,0x13d756338564b4a8892ad2a1fca22226eb2226e444d2d2a4b2cb9c80f4cdd3c2674b7d9134378a92cb2ca5706cc1fcd9966199adf644d2cc34149261c5a05e1,0x82b0c315b799da4d3bbd1138a0ecc7c0ad26c4d1137591107f296444dc8965a852a5accce44dccf616e60db7a689d353a6948ae4f655996de9a2598684924c,0x29d984808cf15980ca9a7282861e8ced23c208366039c9a79c09a69a7b881041041b6fde9a219eab311165b7975a4d156d19e23324868e90b4d2574d2d229a,0x77da5b03bd6bd4a9a27b8cfd2120a34b5be5df2a224a92f151fd717737730a5b9f123de466e8d291852dcd3773479a06e7c28029d989ee766598867a9012075,0x7a6668d253c3b9bbbc26908f7d185aef6dbedbe73394d134a6a6b32ccb33b667520d2422eefddfbbf6fb7ded96f7b6f0ee6ee68f787759bbc2b2cc266468eacc,0xfcf4d213a8a558e3b46aa1cd5516c99e59aba18d591aaa3545e4db566a2bc9910b64c3b1489665b7d815b05beccdf666f1fca689ee340483f941fca19a2e9a3a,0x25a5a89c8fdbed8c906f636fa739c99d1fc98b6319aba2708073d4437a4c1a25996de9a2cde91442d356469e8c411aba8c6b0b952e4b29e4d3d169a9a2e5ca95,0x11a99726b3082a61dc6d983e50f77e54c9ac2f269337ef470bf9a24c1c99261ab2f26350489e4d262c9337dadbd134d0af262252930ad116efde88739693fa2d,0xb256a8d811aea458759d1d28046b89162c3efff936a59bee660b7dadbd134d100e9afa33246c68d06dbd3406c6a611babb3fdd9fac64d894c230db26b28d7d0e,0x4184236d4ce4900975179526cc819b1a995964db90ccfd456465d2b7c2b5acd991b5a846554ef5198b316a9dfaab33176acd9515e21bbdb4ad964d910ccbce2,0x1b6fb6f4d1344436e5bd0ae4da95b7a692622c4e95ca6f444d991336b49ca886dca70689a140a36849ca8624912288ea9010510d351112526888fcd0da1188a,0x3bb730773077020824848dc14b2cb2e767676715c82f3ffbc82083bba07d25d026e281077026e281ddba302]) (by decide +kernel))))) (A (A (f6 n29d6_6 (G 2617 n29g (Y n29j 573 4096 [0xd38f880e1fe81c4063b3f5f0b8f17977af8ecf5ef24d7ccbda27af889efb91f97177cdc8b844f1e2dc8fd7ebfefedbb997227735ff63de8bed6fddbe5db96d63,0x8e2fca81d22a6fd802c02e2e2f652833a85ac2ad86a3cdabd641354d6fa6addea15b830e93790906e9adf1ec9708a088e0712363ca6c0e2030b120656b128f03,0x26e07abaae1c3812ea1429be171a6f45d7bb63b7dea38b8f70dd0b3d1d50d3399a0573707979bb167224f059acde6edd8adfec5c5c5c285a454d83e0a0171717,0x1712b8d6b5ad6b52bc4a9f4f8f70e35ad7be7afbababd7fefdd1ad017b7db753822eaeaeaea03b6ea6fa4df8baf57525ea4bd4ead37b2eb4eeb1dfe3aeb4eeaeb,0x4c6633863d631a64d818d3397643f3385298a108fa5b17d077efedeb201497f763faf96d97906e3dfdb7d8ca22a82df1ef4315bb5be5e41bfd7fed2bcb8b8b8,0x38478e7afe7cde11f77db7779c514c70e6fc3ce37eca46d8aaa37779c31bbc29b1cd8e70a61eb71b1e3e2370fbbe3eef03e7cd9c6fd38730fce1a64d8759326,0xfdfdfba0db158ac5d1cfebf5edc1b632fe5ca149c41d7aaafb158addeb1ede54dfed5249c411ce24850a169fbd3ea82597856d0f877be1cd6c73386270e63c73,0x10a17e1c102cdb5ff7f7f7f797fbfbfb264c9931c2800a14282040810e093e9f4fa7c2850408d9c511cd8e614d8e6f473e6f41b1e3e1e39dde9c73e0c3fd9c49,0x45e24f22d7caa0fa0f3b066d20c5fbf603700b8b8b8e160f60d1af9068be6d20c5fbfa037043da6e03701b80dc06e037afd1b87b158bf71ec580102d7ebf5faf,0x1fe654433a5c7c87dadc9266fe25ba6667fcbb74b412d39c39c6966e24cff8b87aa74840748587167c450c7ce9eb0d2cf9cc0da87b6eaea03feaff4b42c3a06,0x26f474d6fd946a5a0969ce2433f1c7965624cf98b879669d084d38bd0b09c713343f94393143a734bcd98b2a2595e938e2f3a6481f433f0f4dcfce16e7ce16e,0x80eaeaeaef25fd697e01800f6fb6bce4e40baba9bb9d37b673a9d2f1acbd2f2f97cbe5f5c71d5f8f5fa97b0d4a839be1418f94fbab0984f9950bad7a89f21b8,0x549f5fa97b8d4a800df8a0c0757575477f8eff4ecaa5d6bd64f94dc1bd9edf6ffedfe01d5d7f75fc03af6dd4e5080ffababbf5752f69edf576c0751be975ea75,0x12ec35ea1d52baae1aff0ef95fe54f872c728d6b5ad6033a6b4e4ccbebfe38aec026a545e827225066f074034d6cbf29db6b029edfeead3952ebfd7fe3bd51d,0x712ad89879e2626262626262626262626262686ad6b041d1769af1dfe3b5dad3983a55d35e3bfc76bfca9f0e5ce806949f5e3bfc76bb011a9517a49c91419bc9,0x117e0f5af83d6be0f5e0f5e0e9b52a76dadd1428508e68d384147487482a2a2c285965965965965964328ca32edc328ca32e0328ca328cab6b78988734465c4c4,0xa6eb3969b0eb43c136dc63319d11eb18d326db8c70fa94339d274261eddd68766dd81d01ab18ead4de22eb53b5a8fad45eb56b5ad6eb56eb5a7e0cef063f83,0xa5a70a06000e9c7a71e9f9f8f3a131e70e6173e6f08fbbe3d6cde11e3981e11f8479c313639c46e3c731ce28f1ce9c7f3f1e7424e14c51e7451e7ac4e749d19,0x1a777e11f4eef8aef0a39832b58f1ceef8f289273e63d16efc23c7031cfce2bbfce3f311e94b60d04a73c4e7c81d0031c0d2818e1680f402dc050b429e801a5a7,0xc46e23784466a708f3a23568fdecde051056ce78e10a1f8451f81d018f8bce2f38bce1f891fe7147c5e7179d38f])) (by decide +kernel)) (A (f6 n29d6_7 (G 2617 n29g (Y n29j 573 4096 [0x23d38f03bbc0cdc50a251200381d3894407ef57501a719803897ad49e4223fdbbce36746699d0903a6074ce794d14731c02be769c7d3d11e7ac4df3e72709c53,0x3a25728254f8eeb0b7038204081021c150a7a14e969d2d385a7003d382050f87bc786cecbc3f287adc6fe8f88dc3e3fee1ec5d1b80e909d2972c180d5ac48703,0x3affb551d59a25dedfebff16c0d7cf64b8ecafcc8efec75464d1dbcf9d21f9ab87ebdfd8ea4c9a138191d40e859664db1d417ab3a1d312be321d3979e3a4c93f,0x5eb970adc1819be5db94513af3affb551d81a25dedfd25e6b26d8ec08369afd7fdfde5fec285cdb5ec5fb040a3c5f2f0f557c0816bfedbb997017ceb0dfcbb7,0x17a0298f589ea1c1e59d313d12563b2275c54bfe9032878fccef88caaf3fccf049e71f3979e76255ebf5ff7f797fb0a142e6daf62fde5966daf62fde594177b7,0x9fe9ab31b93fb2a303f92f14c544fd0d8568fccb06962a271f9160d251c7e27a93161e0a9f816142c564fbcf9b1513ee2b6c184cfc55b0ab16012bcf561f39,0x4a3b63aadb9bf10ac3cebdd7b7aacec202020810754202156268276a481b7285bdb96d6e4eb680e56deab3b2dd58b53b5276c4b049cd9c3cd018bd0940530f6e,0x6bda2317b471f5bcf21b7993ae6ce2493ac7706471f9ffa54b4ceb9b38677ce76e7cf279f092490ee0c923d248a2492478d44923d23c5a94a36e206a8d649da9,0x17abfa9f5ee19e29c113cc52944e330cacf8a2750f1f6722251a5bbb0ff9bb2c33f587cafb224993476f467451243af67665120bda161187f04472f447051243,0xa2e9b117094d6d45a3635b59c8b27cfb34582d7576e868aa6aca0ee4a8bfcf20100ed0a8c2478c589d9179e376505650f1bc65678d419a969ba08ab3d752e678,0xd5b0c5c9e398da3646a2f8e368da270bd218d94490f6e936e568d25ed1e5d5cd40ca59a7ccf18e08d05ef38a63b7610f6e5b465356c2ad64346430d32309f3,0x186774533969b0eb43c13263198d1b0f58c699360638764346b3273ba3e761dd97c67785bcb10be3])) (by decide +kernel)) (f6 n29d6_8 (Y n29h 573 4096 [0x51bd736ad56c5021c995b4d3fe7f2299926cff3198a38edd4bfe66cc8f197f9ff9a3721dfe7fe690a43fe74d356a999f22962a332ad546d46655abf315e9555,0x28e48b317374d5e3d6256a38aa57af5b578786b9b3c452e65c9632e6e9e18ca3c94ad56a382e6d5aad8a44f4c95b4d5e6cf014b909a445e6ead5318479095aad,0xb28f49754f0d2ced923caa4f092d74acb1d0d4cab5b2ca3c21995ade9d32386a65c9daa359477549e0aa4ef923b2a4efd1dea4754386a65c84d29aca3a2a6ad5,0xf571ad5d24d333e5245792417923d0d6c3ecda9891cbcd9df7dbe167be1ed393922d33d3aec29d42376a67b36324521ec9e2aee947b4386a4f11739a987948d,0x119f09a351b0e457c2a63e15309111e5219f08c7709f0be17c32ad727be14a14f864fbb0be1bb0be13ba493cb6db0ad27543189bd0c938babb2f50991925143,0x510d3510ea9268893aa1e62e9e6ae9e823af482697e11c4200f1462ee4b55e479492ad137a199652a90ccbd5267ec2ba5323c94122ae5c9e524a551549f09e32,0x36de9a227bc889bd0ea51d42444dfbd10ec54561d625857eef3d1485188f355933b05e3ab5b31d3a4cf39272a22685168f31272a221e8a8c5111e123b244041,0xcb2cb283b95cafb83d3e14f0eb0a1bbec89a7cd439eb248efde914b6f4d0a351eaa39d116226fba27fe89bd113a8123d2b9e9ae9ea24df644d1613850ab91e92,0xf77df72ef4c90957d1ec20771ee2dc09692d23df45a083bb71c5a3d752cb2ca6ceba634ba7c48f811ef2e9d6a3da4be88f6d1c2264b46cebe6f78bc53dd5d041,0xd92c889e4792e5de4b9f322e5c12ed41df72e5cb97dcb952e7969e5e4b81ddfe5f7dc9a2b716824c2812d077027b28b7bdef7bdef7bdef7bdef7bdef7bdef7bd,0x329fc23ed52cb2b0722b2ca5652bb8aca0a8dc25973b381065e8e9fba60f482897e16e05474f9d147289cd6ef8f7a46891fb7dbd64f79113d1d544fac44dc9f4,0x298f178af1714de54a47d68e4d0efbbde82e5af3d337ccde795f9454af40ed99bfdb3e85d0f3e79eb49279e879f0f8792f047d0899b0653eb52ca253ea425965,0x65898da3fb556ac4fb955ddba316da513f451c69a76ab1c68da2a353e5b4b2a9e5228fa95a549584104da612c4cd93362d6b58db5ad68d91001616b5ad6b593,0x14b24b2da54446dc6c229254446dc56444f224a96d73ef48c2a9238e353e5b1f9a2f247d6a58c718b1f8ab1f72aac229b6d7ad696313ef46708fc1475ca3d1f42,0x2880e7444dc8964408914b46d2a2592596d2a2471a236e26db4892a0f4b222224a963f05653e54b24b2da544453d84923851114f4441f64441e889a58fc95a54,0xda364f791104755116226e4fa592c88881112296402c1110471a27bc892a0f4b2591102590a411f4a4]) (by decide +kernel)))) (A (f6 n29d6_9 (G 2617 n29g (Y n29j 573 4096 [0x62c1db05b5bd45a89e4583b60d6b5b2ac0e5b5b5b37f67e86270e3779c7e669ff1f4f2e4b3f22c2657e8b80125b8716e7e2584cff1edfe72e4b3ee3e92dc38df,0x3636ed83521636edde5f8f62b7a21fd98302af27f4603f92de430beddbfdb7176c10fd6500b93805c5f501b87fdb76ff6c57abc84f22c1db06b5ad6b5b84473c,0xc3e9dd74f4f714ee25a094ff0b83d39dc5a71dd63854a3a50b4ffa5f8b4e3baf8b703d3fef7880b04aac6141ed8adfebe5b65e41bfdd8dade41bfa3db775bf44,0x4025d001e9ee2e29d2d04a7aa5ad6fdfa5f827906cab26fa1bfd7cb6cbc837fbb1e2535bab42f3a7879ad9fe15be7f036b67fa69f9d3c2fd1d1e046119e022a9,0x14b7170e2571293701020408102043a5fc7183fc2a51c285b81fe05a05079c012f47b6ede40a489ff18195ccaa9f9df6f477dbd95bca9bfdd3dc53a53fe2974d,0x6f96d1f446ec59551025051fd7dbc855aad0612af3bf477db83ede54dfee16147855a8f0ab428547813a3c0dad9b5b40034fcd6fce8f0beb7003f832e1e94993,0x9bd6a6f46da6ce37423e1e39dde2cdfc6f46ec70f166fefbfb54b280452ed69bf94033a204a7ef4e3d04a3b5adf85a051f88118bf77fbefee41b2a36dcdcdfe,0x25285010c7c81b85fe83ceebc5dbc3d8b06a03640839b75a9bd43fce9b6a46ff363c7c3c73bbf46f5afd7b7cb94994023af6f2a36c56ef58f6f2a6ff6399b91,0xc3e14240834e15bb988475754583d0896ca031896deab3d844b6810708b02952f60f3b60b6b680e56ce68f9e1160b7e7151e0ed46b69ef036ab70aca2fcaa029,0x1b855724e9cea7c253aa2142b2e24614b4e816555c9739fccb0a151008985c45f3717171f5c7c9682565334e0ae3540b8710e8dc7cfd2fe0ec4f033b05885f7b,0x931d9689f51d1e6937326145258d1a7e8c9b9f134f93266e253ff2fe5badd64e83add681e6e1d67502741d6cb05514d0c283adca3a309049234a2b909540950,0x14672e27de764ae33f9a04d03ca0b9a7fd02ca16930b293449b4092f32e2089563282c4d70b503480fe60d024967165b2a7c4faccbe5e72c47499383882a70,0x296825729e9d2dc1f49d2597a5264fe4bf7c16e25b8095c12e1417295cc8af7129231245285c5058a5730b8c1c368263850549e614a9f4ae51dc51b89f4fa501,0x69d2b9f024fbac91ca1895b3743839869e97d1d1b84dca34fd1a7fe49729105cf996eb75d3f7a74ad71d63a1811d66b30a17e1fe7921cbdf32e9e9e825a7b8a7,0x93a0eb093ac980a0e1a09fa327409d024838219141b3409e0eb5b3693820d1c285193a3274747428e8c993a348924e8c5b2c984a81311728389fa0e50709d3f7,0xa0e9a1f2121faa7ff50ffefd8ac5fba0eb75bca04dd64e80d6b5ad6b683ca04dd7813c09e1a17aa0f28137593a7ef4e95d6e352ed6b5ad27813c09fc4fed0b,0x169c0941e26f47e4233f6bbfddfe1abd58a4beea985040d3b69d554bad030f7cf7fa53929d2fcf6725d538e17e7beef70eb75d3bae9dd6969ffa0ebd25e81c01,0x139e3ca1de8137593264c993ffbdc50ef409bac9d3f7a74b4f41c75f778f28140264c99327f13fbbbaff8454d282269dd70984a75522eb40d3aca352e9a974d,0xd3f7a74bf51fc9f4f849c26e27e8fea1f1326e12494362b79497ad9c7971260b84d3f464d3f466e253e4dca3709b946ceb8750759cebef409bac9d0efde81ceb,0x1ee95a84c5d7f41639ed2e92cbfe256a119fc0174168b295078bae7b4ba4b944a3fca7ef4ef3ada24fdffcf1cdf9ed35ed37e3cf8be6472b98ed7906f69e2612,0x93759327704f42f541d6eb4fd04fbac9b9402801e80eeb1c28504081020409cf810b0477778d584752de2ea8285abfeed47351cd47350ef1a8e1c6102850a17f,0x285a69ee1d672e4e50babababaf6fb66e0401861ea4a8294850d8f53ceaebdb757575edf6dd407fd51dffaba929cd3bae9e9ee29d2d04a4f28d6b5ad6d3bca7,0x7f8eff4eaa65d68505a7307472a7f7538228664decf521b9ea9839833012d324bd0a5edf6d2ab894292ac8683abad04b410b8d04a6ba5a85040539a798eff1d,0x1b8eda56a1b9a7fe3a963a029ee0ba4d0b86a22d426e10ccbadc5c76d2f5757c75eaea754ac295d52f525eaca17a9fd2e9aeb1dfe3bfaa794293a4aeb4eeb1d,0xe7b])) (by decide +kernel)) (A (f6 n29d6_10 (G 2617 n29g (Y n29j 573 4096 [0x1cf770d4382eb4e963bfc752d3a5a09685c5c5c2171a097e3ae7b4aebd497a9d683aa5a775d3e51ad6b5d69d29c969d2d04a8565ada7794e01d6eba01a75b875,0x23a211440287e475b5b36a3f383a4b9460287c47766afe3ad5fc74c0cffdbfe3bfc77feed4d5ddd52fe95a9abba5754aebff54763bd5ddd7f7575757575b875,0x377b7f49688c47ff2edde735ff6aab1f389960bbdbadc93a5ea3fe8125660eef7e9c5ec5ab0ab3143c2f0b43d22de3503dd0ecbb32c928a2095b5b36a2398e9,0x1d7fdaaac6f384eefa039b977d08f3873bbe3e8eefa38ffa3fe7a3dc8fd6b77e11eb38f79cffe8f17a8f44826a27f3393fbce6bfed5563cbb744723fe52c78b44,0x9a61527997132d3acbadc68c5efb2e6864ac0cc44401128bce4177b7362363427264874e7c44ef512ef6ef58d67affb6ee65c05f3afc7b7a25dedfebff16ce5f,0x11eec609bf76f976e5305030c177b71ec7bb1ebfed6ebe69a689efe5dbd13a1d9be0d7c192a8df49c37f5ff66c84d94df6f976e52e502cebfedb9d7cea270197,0x2902512cbb32ff762cf2cb854fc9f6170f649b6132028fe4f3ca279cd98a67c51ece82b6289a4d88fba07d0850470a37373704dfbb7cbb7299281a6faaac763,0x2f5f6759dc01fc20f3828f953701b805d22c95a0171729a281c708336c20164e036a348d99f948a383349bedcbdcb60956728a25e168a445bb0bc58bcd4892e9,0xc0cc06acdd238c08b060097db7f36e9b16d20dca6ca0798197c9909be9ba12e54692a39be91c4e66b2a8c607824f5fa7a1ea381158f6debe8ba3b6f51c0f0d2,0x9b9bd11bca9b94e9411303319fb6f2a82cb87dd1df6e0fb7d17d362da41bd36e5385040c1853552aafd13a9409bbf69bb7db8b906e6ebe12a2374d9ba6ea1e1,0x162b80dacda8e0f382cbe7043e0f3171717e5517494f141220ef2a2e6d5b20fdd3f36e6807415b945b3022d12f826d1655a34852750595b18fdb7a3bede9c837,0x930951d1b812709b89fa3a300f0027c127d25cb88c07e70992714a32b6f38b72f97e0e3c8cc7026398514962cd44fe8e8f48b9a5c7f2ac5341292674e5fcd9c,0x2e1345426a64978a4d144c2e27fe4f93264c93ca5212d02cba5e17aa013ed26da4c88a4b13d029fbee6bc99373edc6759d70adf310f39af73efe6747bf63cbb7,0x142b32064e74f2301d7a349fb34325606621100e5dbebe2fb342293a7d79cd7c5f7e9c012708f7ec655650a8c177b73263632f92d8e5c6c42ad2515cb84d19c93,0x1d17cd54dfd0aad1c582ef7a84fa2f9a29d065275afbbdba3a91ef45f6e688741941d3ce6bcbecfdab5947426c46fd8cd50e81f43ce6bedbfbf4e01ba7ae5bf63,0x1bed57f5faffbfb6e8f072e6aa6fe8be15bf76f976e53e504cebfed557f8b7cebef39affb47726c44d1ce8d7f2bf736e209f45f25e85568e2ebf5ff7f68ec47b,0x97e1fb56c28f44d8cdfd17cd58e81d1048325597ac784e8f27d6e69274216932a2740d9260c26ddfc2fb70c481ac1bfa2f856fddbc8372a02828605bbeaabfc5,0x14682b7113494773138ec5605e4fa3314f711bc0d9b536a8ca4cec9592849591a491cf239e6464ef250294a4a84a0a954b04072a9617db9919be7a25e4623af,0x170a88bb049cf3c31310dac98f1468279c68e8e8dea3a3f3a3a3a3a3a3a3a3a38824128a8e8e8dea3a3a3a3a37a8e8e25b8a8dea3a3a3a3a37a8e8e8e8d6d6d52,0xf9c2f38b035f37d1dcbd51e499e147a3127b8a103b09d4a8ca17175416309020c5819294a53e789898947e7894789888da71024e08a91b8bce79e21b5c4c4c4,0xe96e3ce621b88d9b54723179c48da7ce104a112c9667a574f893d9c710751dca239891e49521417312031076278ae0bce3ce239971d62846e2368e051c4c418,0xe96edce1e37ce0da371e70f1b78dbb738beba7df79c76139e6f9c125947a3ce1d9d90f4bced0fab3c6dc6f98f94a128d26fb7])) (by decide +kernel)) (f6 n29d6_11 (Y n29h 573 2048 [0xb7555051a6bf64fd536c5bb0951fd75eea377352305021d6769ba0e026eb3fbefb5b7a269a2cdac2a9541852cb2ca87071fbab9248db1244d0eb3ab217ae8,0x50e8744d0e8b137dd10044de964441fd3cc44dd341f34d0fddc8d4c68d8fc8d1e6f15a724bea4128f88d347f1479a6f15c62498a402888af2a5a2878fcccb32a,0x36444011102226102587a38507a25a4c4589b8f4b2591107f4f3113a6a58934688744b3e960fecea91cea89a1d67564305d3a04df744ffd137a59113bd43cc44,0x1f4513c9a71c69a7f59f8f7c71ef58b3fe906b34838d11664fa7d2c96444ff91666da22588ab32227fc83f1596f4353fbc524f93cd40891b21d13eb11374fa6f4,0x1f279166088b13f644d026e9f4de96444ffbc8870956ad5ab56ad5abf166fffab56ad5ab56ad5ab56ad5ab56affffffbfef7bd56ad5ab68d544448d9134de889f,0xa269a222c4b2453e9f4b259113fe46da45b69f8b4923fdf1ef48a26b162754145949a7f59ffef8e3deb167fdef48359a41f91162591344fac44dd3e9bd2c889f,0x18bd9d6c5c4f61fb7db8e36dbd8f63d8f63d90d17dec7b1ec39cf18c699c07b13759fdf7dadbd134d0ef63d87ffcb7fe44c1d13de89a2689a269bd134440113,0x183eadbc595ca2ddfbd663f6fb63241a69c62789cf4ca9916d316acc7edf6fbf4fb6b3eb3fbee07c2777dadbe311ec58c769a4d1348c7b7f2dedf426377b1ec,0xa3924c37a260278018986f4ec8055aa74587df761aa4cffe4a2df7dadbead54d1348c554284087422ba52496f58786ab7d965b7b4e6b6fb592d6b59344d153a,0x36df139914d138fc9ef059ac9e8fa31f2714facf1f7933fbefb5b7c631da89344d0000261004f783eefe7fdf7a5b7c71ef44d3deb581ec8758b0fbfffbef4b6f,0x107381ddb81ce04eb161c029b37ffb3000efb675a3bc10773dd9c0820eece064fb5a0dad93f39344e3dc89454a740ecdb3032ca9f1f9658c53deb0fbbf9ff7df6,0x14c88191aa462041ddba502dc0831816e077032254884e3525249354a8526544557992d25bb7668599d36d5fd9a4b2ec3e4dd95424082fe13f75b303b303bb73,0x6b7291cb66d9a4fb5b2855ad93d4f4d131f229225352ad6cdb34425b343f5bd4fdea7a2229e8a7afd5ba6a2ddbf56fc4c11265526d49540820eedf2b7c2ada81,0x18d3589c7e4e47a8d6934f7fd649e47ddfcffbef4b6f4d38e38d4a38c2b7a268aa542256b25846bf96fe5b36cd262c592603ffecdf92eb6692cb7d94fb1bbf7d2,0x137bd1e3fbd6bef356bef3534d34d6ad5ab56a6b535a9ad4d0000000000000004d62727927f4fbbd34d3f6f4d3920ba9ef4e362de9efdfdea69c834d3ea7d4d13,0x18ef44d2318e0a38aaa509904c45300fbfd66dd37db7ef44d2318dea3891b212a074cf75baefb820c975b81041dc0d0741820ee064fb5a0dad93f7dd2a29588d,0x511abaf34b52ad76dbedbd56a944adbd344d1123bd13439d13d1442d2d44954a54a44de8c9920444576a4fa4ceb238a87084538acfaceb4fbfffbc634df6df1,0xef5fe9251a4adea52a]) (by decide +kernel))))))
  have e6 : 751 = n29d6.length:=by decide +kernel
  have f7:=S n29cfg (nx:=n29x6) q6 e6 rfl
  have q7 : L n29T 7 n29d7:=(A (A (A (f7 n29d7_0 (G 2617 n29g (Y n29j 573 4096 [0x4df80461186d8bf70827a7f9bd065a4df8013e8d2f468b2e882cbe760feb4f259b9eaf5a251254d6b5ad17b1b53668dbf9b6392fdb638023058c1fb184a6a54d,0x7dd1edbb6ea5c28b9fdf03ff03ff001f23395b2e46b07df022dee096def7bdf81144a6a9e47c62508f4d3827ba347a3e8fe9c23b9d31da8be039e03de01921,0x16cfbf76cfbb67dfbb67ddb3fc7129f8c90cfbfe5228307846ccea050280d6b67dfbb67ff7efdf09dc8fc8f9a92011c1b499dbbf69e50b2f03dee030997fef9d,0x18d3f54df815811f92462202049e754202104647b51028b590b551221f928b586543298c5aa15956dfa16af6848a7c66a48e4938cca5937ac5bb344a2aff6cff,0xb460ff6bc4bf152fc54bf152fc5e2e1308142850bdc6ad79c270e099c384ad270e1c798479f1c38f1077df9231f048e472503a8253b67789aa2452557b6f2d4a,0x3dfb8ed9f7ee3b67f8e253f19251f47fdb3efeb67846cc76cc76cc76cc76cfbf76ce4bfefdfbb67dfbf7efeb67de67fc4776cc71841c6114b091e924924904e,0x25b688403b8001dc0296923e249a492c922101f8c1fe3a9891d4ec8e4844724c23edcc60ff183fc60ff183fc60ff1e4bff103f7eed9ffddb3efdc76cfbf71db3,0x11e2deedb0779ce224322b3c92c92512482b6b72f2403c525032fed2e7371d9c7cc31fce7058839ce3d374dfe733798df39df4d037cee7f9dcf427f14d32773,0x311bd111b8bf8b41b1737043e08596637bcbff7ff69fb4fdd1ee5ffbdc07e97077597fdfb83e463d496a287dff284b68ab7bd9279a76ee8d1e852413a3b9271,0x742b9abb9a40c708494c92914c2614b2512cf22be6ebc6a0bb8fba34663f887dee14224f36dc20762fc67e524d3f8c9249d16a297c43c40eb80ebc0ea939881d,0x5dbb1625332432583f625a3268ee0c4e8c6633e476a24775ec59da1215684c55d19fa3b7b4764a464e30b7d895cc9a4181d1da676ece70bb3b42c62543324ff4,0x1bf0a3e984e38b1e50b6d7ebfefedb92d1cb92b9259b9b92b12552dfbb7cbb725124b260bbdb92a13afae95f9e571b8bdebef5cbd36feb74c337d314df87e6c6,0x7ba0f09dfbfc5923f3b8bf9de1b7ff0ef9a1afcffbfcffbfcefa5e8d10b5fcac7ebf5f4cdb1427fbfb8f62bd74688bbf71c478be5e1e9b1b913feee5b497fdfe,0xc00f8f00b805c5c5ce835ca8bff216523241dc984c2964b85dd22bc867fd9ff25b2eeaffb3c8f9dfe7ef7cffe7e8325b3f0970fceff0e78f10638f9ff7f9ff7,0x1b2b84b6f20dc96c92f980978dbadcdcddcbe5b483726737ce62bd5eaf536decaddb92c97eb72d9eade9b728978c3281f17177906b517f60d103907f00bd1240e,0x66dcdba736e29b714db6483989b64c06649fe8ed8cc6fe01707c5c5c5ff73d83441fc02f4490266301d003e085c5fe2e2e2e2e3c066a60f85ff81ea2ff4144,0x8f72a6e4b4d9b9339868442379329b13144c85ad31c526f72ca6dfb36e9cdba736f2cbbf71c4db459b796536fd9b736e6dcdb9b7ecdbf66de633136e29b714db,0x1782e75ba4c8741b8ef5cf3bfb8f1ea4b1787f1459d1e8b1e8a97a0451f1611eaeae62ff2e4b6f20f1bbd6dd6e6e6ee26d44a2377abd5eaf5a2511bbd496f5d37,0xfc947093852fdfa5ee95ceee7ef774bfa573b8e3bf7f7468f7084c645dc7a92fbf70494eee0dfa505fbcd1fc5fee7e97ca028bbbd5c8815f9b66f9f25e24ca4e,0x63dbd95bd36feb7a6dc969b372592d2f74a73894e4a75c12f94a4d052f7ee94e78f2e0e4bdd29311709a4a7ee1cffbbc4af36528e09a51c003929c974354a38,0x1375f7ad1288dd3672fbc75f25826f09bc84837f9b96cf56ff5f7abd68965726db77ab77ac85badcdcdc984b8dfbb7906e4b849a0c04ca626e4c04e62bd5eaf5,0x187fddfe8f458ffa3e2eef51717d97451ff4c63fe5941ec1ec0d488cf721ec7b9090cb2efdc714c5c27f47bf6dd2592ecb4409e67fd2592c964b6edc97216eb7,0x14ba5e2d45a6fd11ba17da22def442377b0b4450b4661ad37135926a2d7e3b326c3a6b4deb166b710ae0f3bfc1ee8d1e8bf9df3b36cdf3e9f89ea9b38712e939c,0xc2d116885a22850a168d1177ee384545850a168fa23742fb47bbde88b7bd1ec2d1142d10b5a3511ba2d1a2168d117fe77bc2d116885a214284dd0d8b5de8035,0x1fea7f505d4d34a808b7aa3ccba838b65d43859d5197505d416cb658e2d9753f16cbfea13795b26e21418cc8066ce1e3506d66426d3245a34450b453d1bdf9d45,0x12742ec4ea5658d4fea7f505d476a82f658e2f5534cba82ea3ccba8cba82ea3cecec4c5b2ea7ef32ffa952a54a951e5465d4a84e445e92f505b5acb97cbd65cd4,0x7615175fbd429f3f1eaef7c175c717aaf40175c5d7fc5ff5c5d4a9f8b41fe4c5b2ebf765ff5c5d4a9509dcd4a84b65ea82de76a8cba9aa793c1a8cba9509d88b,0xb5a50874f35ad4bb46ad5823a68bd3566d6a93ce78f1c1bce0de7676d383d1e71d383ca0ba9fd4175eba0ebfc1753e13e9164f66bfe4fc7fae754a82ce4193e1,0x1aead46bfc3be57f953e1449fdad6b5aaee74d69441a035604e9a2f4d2923a6bcd6b549f5ff1c57ad2a953fad2418d4068fb8eab4b4f1e3c78f13a178a14b5a97,0x15652f13a978a3c94712883a4bf155cce96615af3b355e8abd90b842ab3ff142aba91c58e2c2acdaf3b0fc5e2bc3bc3bc3bb0eec3850bfbc17f789ecd7a8754,0x8bebd4a95eba0ebfca9f0a54eb29dda97a9ae2a5fe6b8ada054175cea83d73be3d5cef83d7ffb8f5ff1c571ea54fc741e138a3d7ff0838ae4f85e148979e1481,0x25384a54aba12722cb57e2afa4a14ab097628f251c74506472803a29b239469178bde178bde178b785e2de17bb0bdd85e2f9217fef28014d422f17fef2a9e2f,0x186dfd786d52a7ef20ff86d5fbc3686dfd70000013e916a9645ac495882ad85e25c2f14d12992eccb29e22dd8a089409fc944fe53a4a6094b979d85b2ca248acf,0x273cf8ececa4a74f69e41bda7b55ea54aef57ffe7ef7c5663f2a7c29a25325dabab41a82eb8ba85306bf7f95fbd73aa545802720ca40eab8eac46803d786d5ff,0xfc2872f69dbe6be14a1787785d4a82de41bb7c79dbe3b7ff1ef9fbb54a8ec8379c76f8f3e346ad4bb49e88b6b5644ac816fc41a0def8f69e6b5ad6b5ad79af7c,0x1d35a54874ada7fefdd59c93c12aa25385ad6e51ad6b5a2a7e86bdfbf7efdfbf7e53f4357be7ff3ff855250752a7c785d441a0ddbe3df1ea853c45bb7c3f29551,0x15953faca1ffe77f9fbdf3ff9ffcfde41bdf1e28a235eff35f0a58e1309f3feff0e78f10638eff3ff9ff7f9ff7f9ff7ee83fc70351a8bd35ab26744fc7fefdde,0x116662ccf43517a6b567ce8ab89b8ddfbda6b4ac0e96749b8ddface12ad25624abcb5adca35ad6b454fca650dc6eefdfcef737729f946b5bdfe13f9fc5f7f9ffc,0x998b338682482b8256a64603cbdb209d495992b632140b1db21664e87cf5ebe89ccc8912242db4cee05c03377286790cf20b7099e067e0cfc17f9f0e3719391,0x1773ba08cf700cd9ddd219e479fce4ee45998b339120accc10ad0b3c1208ceee9122e019e067a91a910433f3f9c9d88b])) (by decide +kernel)) (f7 n29d7_1 (G 2617 n29g (Y n29j 573 4096 [0x18686860678693d1d031ad8686af5d9caecd057b025777576790cffd7aecfa97e519f52484f2581082bd811813c33f89920adce93c5bf49760b642eb9fe0793c1,0x661691503cbeb96b1ae4f85dc07200d9e25200e2512892715ebb381d789448703ae062913d90314a25f0a818a4ee7735ad6b5ad6b5ad6791219d43ba435ad6f8,0x62512d27a71fe8cd1912ae031480c5227e2062944a94a519ddd219caf4b395e133b81700cddca19e9467a50b80b3e0ee333333e2e37193e916662cccaf0b3d7,0x136b25006450ee771ccff8219ce771ccfdd9ff774c1c020e76791219d43ba41d20e913247f22633fe086798ee99dd304fe7f047739e41cf200f49fa4f2bd20712,0x12c121a7d7af5e457915d9ebb3d71db5f55ebeab8dce9eb8a08d71b9d7af5e678aecf219c948d7ae1a7bba448fc6e673a4a0495f95b2be21418cd9d448d3c6a07,0x2f1ae2133c16667a50f1a8f050a7ce5664b14962167e2b3b5dd234d91a59acdb0d2782843af0df3f9cb0c95f16bacf5c425aa4750f1ff4bc14198f6915d9ebd7,0xb3a86b5ad6b5ad6b5ad6b5be21a1a1a1a181850e75e1ad683169096392c62385b856e150b5fbd7d4867d05336c8ca0d4e153856490a18850be267890a0b148ed,0x59e433d798b6e4b20e9674b2e19332d42a0b3ce8ba8e9466eccf05127b499ce67771641774c67396d48ed67d16816b3acdb0d0c510740c6f8679121dcee7748,0xd71e255c0ebd70314a40a506c29338a506c441480ca2c858361c521c0ebc1b0a55d9fbbb9dcee50cea1ad6b5ad6b5ad6b5ad6f88686868686061451d786b5a0c,0xe99ebb3d739b5f55ebeab9acf14abd3d71461aea5d7af5e678aece568643396512cb207200c72c4206ce06160d80e401bc2a06ce06381c48703915e401b3d767,0xe04059add12e22b6c4cf5234b378d47828e259a472ce25984b84adb12c732f0650f18e81a540bca34d79122bd7775777019acf03aeeeae075c0ceaf5ebeabc8,0x1f0d2d13a67af32b8ebb46b948959d799a1ad729025784b44900b20e0b6856d6f581699d2dc990b72309067230d48d19e88185596fc61e1048f892428f2b6b640,0x3e14100a50bca1e76202d292d53406b6bf7ae3c8671dad6b5ad8692486862933af0daeeeaece5a874b7e752faeee77576790ce59e5ad6b5ad8692486862923a,0x2b72f7748907573abea9699e0a54b3c890ceee77286751219cb5c999007671c2b399c89066a1dca19d43ccef48902de773b28794339019d44890407728f9e67,0xd7f53d466ec0a90a487b21612972cfdddcee77286750733fe086739e3c771ccfdd9ff04021dc08041cecff8219e61ce73bba67dfb3f8987394b1fc11dce767,0x141548772d5133af32ba62bd7a5a62965326bd7915d9ebcbebacebeabd7d57d52d5ebebd4faf5e65799e2bf8af2485306bc0aabd767ae5b256a895d9fcb009769,0xa82e32a0cc75c225a67459c5e351aeb9c8ce3c14d9a52949122448339122448905ba5dd2244c906721700e121054015e08aa0abff3d0b4c9214d1415269e82a,0x142e24079d9414f17943cec406750b98641996e92e635ff2d925924b60cc4c29653a4cd73895e9505be56b097292c22d2db25827f59bc79bb9481f33c14e133,0xc853e45998b3350ceee2e42ee25325cc59d4422aa19e34f2e52cea080ee2d72a30505864afc97192cd2cea1e6779dcec4078de50f1bca1e20339019d43b88040,0xf7aecedcdd9120cccc2cbe5e3533d52d7006b700cfc4c3399e2fa5e26492150116662ccebd790cf5ddd5d9e433e6ed7aece5a474cf2f1ab3eae019f867f1324,0xc89067a6b5ad336b5ad6b5ad6b5adf10d0d0d0d0c0cf0d2a23a0635b21e48339120cebf7aecf22466eb5a67a6b5ad6b5ad6c34343434921509d786c89122457,0x12df35f46261315d6a0c8905b674d676b5ad6b61a1a1a490a90ebc35dd22448915e448af22433d7fe4692f2246528133c4cf122490a8ca6131224489121e4833,0x4700839e477913244898739cfdd3054c7f047739ddd23bc8339120cebf7aecf5e466ec89073c4ba5c7008046528130e739fc4cf132490a94a6131a33f4c2d31,0x6457af5e457915ebb3bbabbbabd72e83a59d7afaafa78ebd7515e678aee3719539aea2bd799224489922477906722419c8ef20e9120e78f247791fc891313098,0x1915ebb3d7775777172190cfa59d7afaafa78ebd799e2bd3d71549aea2bd7af22bd7915e457aeee91a67d573abe92f5ddd5f55e815ebccf15e9eb8aa0d752ebd7,0x139a8e6a1c357ed5fb57ed5fb57ed473535354c6ac4ffe279989e66279989e662799df13b515594c77c4f31a99da5d87467e5ca65ef3a9ebf9e5546bd7af22bc8,0xc48ab8818a512905e6749ef1a85eb2d90bd45ae42ad266a0bc8a833cd57809789d178178d46bae72338f0558667739da931a30ae0e8c2e2331abf6a39da8e6a,0x74d676b5ad6b61a1a1a4d1581d78699af412f52a0be4af212fa25ee5a5f04bd8b5e6ba78d469ae4ecfc157903d27e93cbd481c4a2512d27a70d7a334601c4852,0x8e14282044fe04081027010b0403e0477c0898273e04e7c09df88ff0204ced2fd3a31acbe8eb3578d479cac4e8c6b6bfd78897c9afa31adadfd75e3322417c1,0x1f062fc1eb5f07ad7c1e9667e465fe0c5db06b5805f42e0f9d0051765c02fa805f42e2fa82ca7403c0f0bc80bcaa03e022f41d6eb4fd04fbad3f402801e80eeb,0x8b23d5593609b507eb57eafaba23233002e323d11aec9d769bc45d6a76b51f5a8bd6ad6b5add6add6baf07af06df06df0660075af83d6baf07a6d3f074fc18b,0x99b8cefab661a164660850d8b799b8f0abe36eababea9819])) (by decide +kernel))) (A (f7 n29d7_2 (G 2617 n29g (Y n29j 573 4096 [0xeafd26abaaba698390634a2d4e2bad0dd66bb593d7b4c98c6d31f056ac1eba66e3c1776e23233062e3235db80472e755443ab0eaa261abc64d6555d3052886f,0xd079402d01e80e1428b6580a07503a80f434d4a62168381680e17e0b402fd40b975e6afd3c3082a59cf3cdadafcfad64ceb1d63b593d899318ecfcc6ba976a6,0xa291981821a781391659809c205b3bf0835061a303306f646595c1700b705f3440fd941f4d63620d0afb185075bade50264dd660249eb8a60475409b5a165f2f,0xef7aa7a4bd3d32da15a0fea0307234b4779df2f4bb4db4dc02fa835103a7443bb0ed80a32f3be1e39be7f0168a0f9de0fadc02f0801f3053017f1c2030622e0,0x1b6cdf2a6d141fb769e83753f5ca7fd3453bcdf3f0fd5317a16d59f141fd1188a77c1a230ea66085ada7a698111dada6b380c3aa7e9ba9e884531e9ff4daa0662,0x4bde0f133c4cf0c28a9673cf36b6bf3eb1cfd678ed64f6264c63ee634c99326309298b93685c5bc1e983e0f98413915148c230efd78140a673c367533701a4e,0x30cbde0a9264d6155d9ab97c530f3e8326ab0dd97b549598cc66187ac63f53264c993396993264c9ac94a52826aa4e20206167542104102ac93ca5564f2793bc,0x7284037b4fd8598b772004e640000039fb1fe9dec7fb0fcb227dc9c7a2c7850e8a1f10e789aadb8ab3130d5150ca86b661a44040c40ea84042ad80879c3b0ca,0xa2fb4c7a70885981e21e230b36d988130f39780765c51f8a61c470a6184e451f8b0a10f97fe05032f87ffc0fc7fbc0657c045d53ffc050223c2843f81965953,0xb2d97f0b65fce12e97007ccbf996cb31322c285042d966247e1fe65b2d96385840bfc5fe2fd1608e07ecbd0bf85fccba62f42ff16a0245c42e216cbf817af32,0xc06286fe66e4b32737c9b8dc5bcdcc889b6e0fb76ff64b39557debf20dcf1c8f7e55639537a6ddfcb7e54dcaccc328c50c489f399d7b8f8b869b42fe17f0b,0xca454a51f94a528fc3f3c3f395649ec876438fc38fc32a1ca504f3f9e1f9e1c9e4f6438fc7cc58f9e3f048fc38fc7e4f6264c070e4f0595cbfb1920dc9d098a9,0x193ec63064d224ce95459ee870fbb16234387fcf0fcfe72b4306d06daaf395272843ce211f3173aa1056b1f8fc9e3f12455ac7d5a8847fcf2935cff39527948a,0x93cf8fb5c3f3c393a672ec8fc3ab0dd95b18643fb19119348943a3b1687e09e72ac8727b21c7e3e63c7cf1f8247d3264e21c9ccfcf6142e3e63a652b0c7095a9,0x1870e994116166335bdd0cc9c8b0b1799f3c3b1a263e64c750daeac393c9cadcf9eac38fc7cc94f9e3f12a63ed70e4e9936a1d58727a79fe72a1c7e3e6487cf1f,0xb97debe6304db707dbb7fb259caabef5f9040ab70add210d8d557e54ddc9ede9b7aa6327d6ecae0c3209f6329326912c7473f2adad5fd7ebeb763ab6a23119ee,0x60862861f043173118b1a66cc7898e188db904362dc87c46e237cfa2f3fcff3fcfc857d887ea9eb9f75f360dc165824837275263460825f6f9adb6e6524ca0b7,0x29f31a341c27409b8eb4f934f934f8b6580a07503a813a09fa0c8a9326393d50d131e87ce13a04c9fd429c105d3364bc79f362cdc129c10c74d38213b16598d9,0x30432334eda8b7672da9b16cb70db90f8273fcf9bfe9fe6edabb1b7059be7f9f2741d663e5d64be5ca04dc4fd0264e811f123d26424c80d0264dd66364998a9,0x311b948dc46e143e287ca50a52264ee59663e499b30b314237143e237142372973fcfef66f7b37cf9b45b6af5b5decd8b88da2db536e73e6de376d6287c46f9f,0x4dae789177b3233f7f74c314e15b70bc0defb64f04c84f6cc80d331d300e60209bd58dbcf84f00c7da7a0dd4fd1f47f4e101cfa63b69ca50a5285293911b850f,0x458585b6c2cec585bbbdd2f4320b4691d0cac8b0b7ad7b62b9327d8ca8c9a44b9d05858585b6c2cec585bbbddf0298b2ad2f38f1368af73b68a0f9b80c949931,0xfd8cbcc9a3b8993a4376844ced2aec5a4f617ba79fe7b21c7e3e65a7cf1f279f1f87a870ff9e1c89a4fb693c3f0ffba47e1e9b62ba30c87f632c32691307416,0xc06e037e9b62fac562bd4db14cbcdfcc5ba009e49a9e6a79971006c5cdb17efd3713d4d8f7f1bfdea6fe7af3ef5365b64f537a951b1eff1bd56edded8aecc9c6,0xc06e03701b80dfdfdfc6d8bf5f166d8a2ef801ccc48ff0b7673e362e6ccc0b15cfbf4dfe9b1b1efe37fbd4dfd7c5f3ef5365b02551bd4a8d8bbf98b7603701b,0x7e362fe363fc6c11bfa0fa07be81cfa037f1bfa01fe80141f1bfa03e5f811b89e428509e89ed25e2d13d17b46665cd45acdbddb62e9bd4f345bdd86d3d2fe7be,0x8e2e0fff0021717f8b8b8b8bbd0594e807805e892078c471768bea89f0b9f0917b18b9b821f01b81c36e43ccd09370dcca1665362e6e087c1f1bf8d93fa1ff1b,0x1c20c1c8283add69fa09f75a7e805003d01dd63850a08113040810204e02160807c08ef81030273e04e7c09df88e0b5f6be040816be1b7f0204f402e2e2e160,0x16a2d1bd474c1f781f334346e51c0e3d47003e67060728ff80515fc5ef408a466066e69d18bdd9ca383076c05f0336306f6465953f470668a8e0b2d1c0ed03bf9,0x2e3440b233bf02d6af814c5f7fbffbffbaba88c23117f98af457a0fc8cfc7fe999b9a68be022f57e03a878053fd36c0da7f03fe9bbab4423abfa68a9fe62dec7,0x1c87c80fd03f7203cb855ee40663201717893ce545fd82ca4c98b8bfc5c5c5c5ecb651e0a15402f44903c5270bb45f544f45cf888bea88674574cecf99a0133,0x48c8cd14b8c8d7626891a21756eaaef9aeaed36a54edb5ba14285080c9ecab50300095e074c0e981c40716407901d3c80fdc80fd03f40d73fa0708cb2a796598,0x220696754202123e626c883911283057995e68684ac0a3371a20d089a19aa6944591c90171e3555270b267a4a3462188420e9ab0e99e92bc2e35dc4aababa88,0x269a431e863a92ef6707aecb99a093371cb9ae9a11232334c2e3235db80469932887561d55ddbaa97a9d51467e7546824ab310af4ea8a33d26744d0cc6991010,0x60fe0171717b2d94782c9f00ba3d1be2f9a0900a2e90a742e3d13d1749922fed113265d894c7191919a717191fe47fd58641ebaf77aceaad5574aa47a0199f9,0x1264e813a04c9dc1316cb004e9de504a5295ca771293a7779239327aa74b83a2670f4ff13274e4c9fd4e632017173453072a68c49f09a2117e5721734e310b93,0x4e2740ea04e9e9ee29d293a094d1c93014e00e349200d209d4e73ac99d7068849d39c4cea7])) (by decide +kernel)) (f7 n29d7_3 (G 2617 n29g (Y n29j 573 4096 [0x7cf1395f382172a4e0f38b95b299e12701a611706f7caf9c469662f3264fa59668e49f2b08d148b99d934a3042f372cb085f345e70597ce04e136577a3172b65,0x573ae71cb4bdfe11dedb0c7a18b7475cf1284781e8befdc9f7f7bfa46119ed3ffda7ed96cb98b76165901f8197701848033ffb97fef9df747b6edba970a79c2,0x3eb3aab555d2a91e855c7f892c57ff4e0e7c4973ae7a7fd32d28a2469a62fe2edc4b9edb34b2b9f203ed8193f1fc0cd24f6cd20f6c0e981ae703880cd18c021,0xe85cfed3fe9f9da6d4fd316f6d699b8cd40d5b2ae9af42c8cd50a66f35026a24d48d564130f6c75c61feeaababa5d31c6755232334f2e323fc8ffab0c83d75ee,0x68c551bf2a8c551a8c551a8d010ba02152937d946a359462ea3519be8daa62f28d27aef4f4d6c08ba0dd4cd44c1a233fa66a85ada7a69a991ab762bf54fd3753,0xd1a651bfa351ac8096007c040c37d8751a8d651ac173a34046f809463a02518e809462a8c51d010ea31aa952c71462a8c5518ea351a8c7518a809462a02518a,0x9d0b36f76d8ba7fd3cd16f76299d4ff80946a37f010aa351bf809d995011be8d46990128dfc04a315461c51a8d46fe8dfc04fe8c6ae7fef466ba31546fe8d46,0x35dfbabbf77eefddfbbf759fbacfddefeef7f764df94caec8d60d77bffa99b56422489aaf1a1f164d5429a65a45de14285fc4f1aa98bf3573fc4713f9ee6ac5c,0x19357edcf227d10089b01361239b71f4e788dcebbed628d675c72cb2fddefeeaefdd5dfbb2caba611089fb9bff76596591ac9aef72fdd97eeff2cb2fddefee,0x1d1de10cc15e0ef0d0ef57f636532774dccbbdb3b763c8ec7d21fe30b7d8d90c9dd3722ef6cedd937192130e8808559b39362257c64db1b1989c3a0f9a8e0dfd2,0x2a343bcda88f26d9d9bc9cd5067d449c616670f1e8b94db0ae5657382b37829a7c90ee0ad37741f42a39b8137723cd2815487513e954da0bbf5bb76efec6ea64,0x1779eef3c8fc9b792bf37d23bd6cefc159b1136d2acef3bcde8df48ef3be520c4e93bca2d510c9521009bca87a4be93b52a1e10ebdd7bc15236d2ac8ced09a5e,0x137423e6a6fc4706d1decb65729b61366239ba137d2535e8e56b04263351f036d2b6af037c20c3b38f09d4eb3a9d1cdc49bd99923b2d4e57fe8779b49be91b51,0xc4e0bde26d2f1ae970d70c7d8830e563f0bf98de06c27c351ec6f85b85cd474c9a74f9d3ddf93fc9e0c38537f215160c22103850a98ce8ab62926de5d9b01,0x162a26f056cef5ca6f45729de6c249509be9377214d7c8303031bc91cef3bd72ae524026fc4a009bb18fc1990c7e17f037537f036437cd8c9be11d551739a769,0x42853bc9809de6f642853bd729de92838537f2142850aca8470a14d94850b081ff1ff840ff0f25f85fc735e3f05cc3d31e5f10f60788797d30a14cecb3395b,0x323bcd6477b677f638232777d23032bee938186396ec73802ae138e855766a580618e5bb1ce00ab3813e8344f1d03da18e5bb9a49dc94d02855caa9e572b351,0x68cd84f47fbb231971324b9ec9ec9c6e371b8c2c2c2c2db616f74f74f64f7438335d9689b431a6237772ca41eb8892265ddb49c8d08cb4aae5bb426dbd56c6ae,0x117b84c24e51c19b39471ee0489d19b6293a3bef0b705bc009549cb9002f7af8bde1782beeccb705e2f716d6ce208e72a47d2dc9e589bc7b9051f2b1f477c99b,0x1be9f8f264ef9c5924127244e38c797f11767c3975ed30f38d37ce24aa8d7c9cb139123dfd2dc3e5723dc17732e4e1e4efc90bc5e2f46427185c38f26ba5cd2dc,0x5e70285043fc3fc087658576847c0bf0408113f8153f8139f028be043fdafb5f0233c3066ccfe63d8ac9b629c81bee4793be72849b86c01f292b1be7324e4c80,0x155024c0384c25c00e1370f9400e7304767923931ce288ee0e03e01f13f89fce7ce7c8ca47f8735e3f00f8100f810b262c98227f13f813ce3ce0273e73e04f0b,0x2e2341440f3adb4b9bbae3a620360d3f8c2dd9a6423bae3a026c04e849d29f65f895635b1bccb8e8cc3be6afd39f35d258e88fa94f38e68bbae92dea53d02c93,0x80d9584f92dd9c89aaf1a1f16cd64b214192da6e7a5b42f635c9933bc8b04d746a1f723a835dec4f9f50a8fa069c26ad508c89a8fa373ae2ac3a1274e7ed7d,0x4e90d3692311d1939a26c24e9c9d116ee6973a5147d97cf958ff3bf4cdf99b09fcff5d289180c4994629244c99dc963a0237339b203601b1d491b980d834f,0x80a68b6dc2b772fbdcbff7ef69fb953f72b772b7728405029979c7c5e71f4c25e77e9f9bd42515b70895c92edd1ec0003e55b8ea4fda9d3101142b6ce949409,0x9389ecfe924e0a65ddb49ddb66969de13cb5eb435a275a64e49d813b126b66638a886396957b4f72ca9e59536a48bedbb96616e8a142b7723a83900282200000,0x2468a13a319110ab7a476a247684e459daa4ad468eded1d97b998a31aa4eb09d9956d7ef67e25ed7a2c23312624095913b2331a4ebcc5013ab2adadafd90e7,0x525cdf55378f6bfc6167676e76dfd2938c2df63ba3268eb3f492cafb3563fd76ced9c2b99a3ba5bbb0f9db17676e7ea2c586648782b3622efec77264d1dcca9,0x11b7f36c725fb6c65a7ea3dc9fa95375faffbfb6e77272e7346f9d7ce249c416e774489dbe5db94193b83affb36437cd8cd8ec64b4ee37d320b8dc5ef37786397,0xc48f088a40714462512280ebbad12cd45203eb2603b13140727f4c712068918fd03280f4b39e6bf5fafd7fdfdfdfde5fedad6b5b1fa17d47caa1f638a58c6b63,0x2885d2c53a6fd1e218a33d6dbb0d2676a63ab04ff5a6bf54d5dfd8f0cc9a11935d1095d23bcd6477ebf5bb4d55fba3b06d1dfaad8cde5884520389438a7c303,0x3633af9caa55512892a97df6ca8f0cc4dde5f555f7a89447ad8c9675f0adc19ebf44a23d6c6efec78e64eebb1687ddbdd0e81edcf86464678a5c647ed55d5d5d,0x178f221dd9676385442334970ad0616d8fd369ea3f4b387c05159e9673c80e80e8078166d6b5ad17d716fbc552aa8944952cec7636caac68de60a26a54d99fa73,0xacdad52529665af1e0e0c0c14181b8ad706f69af69b13c89a78245c7bf0a54f25c6a09ad06fdad7823a17a59b5db46284f10a5ca108ed68be8d8f29bd1e11887,0x26e0d0bd0203a07852f0845de1cb8578bea0a26b2e8de602305e1ef1e3c78e18a970f20d01ad6b5c6b5af1e1e011cf248ee0ee2cdc1e92ed4bb5e0ce9a4f4d,0x74b39e40e0e00b7dcbfa5bc89bb571171dea4b6b5e6b5b40a036c6e0de6d8de10e89cbf28f36c7443a0b2bd00f7db8bca9b01b1e5])) (by decide +kernel)))) (A (A (f7 n29d7_4 (G 2617 n29g (Y n29j 573 4096 [0xb8dc5ef3778631edec40dfc2befaaafca9bd86f6362d10e81e5f3afc84869673c6ad22e3aa9c9535a2fa71adb1b5ad4bd8d2f637853058c9c1a5558e49c1e9ad,0xbd7deb1d8c965b026ef7ede4241bfd7e54dde6f637ad12cae66bf9afb7cd204b3af9c511dbb8379bc8372852790603c437c796fb73652aab1d8c969de6fbdb1,0x75970a6fedeadecaf5555fa155f90906ef2f92dbafd9be758ec7937509313700e3786dfb790906e3dca9bb2b7e54dc96ddebf204b3af92e4241bbc3df7afb7,0x12672ddb0afef23d163fd8f8b44b80b3125e3dea743e076e55e442eec9f88cc0ec65fcdb184b0b2f979b1e5363d3ef4c10ff8bfdc1fd1e8b1ff47acc5df659e51,0x117058c1b52a6c0741657a01efd1288de54d1768b8f28b83e7404c98bb2c5cb4f805f504aa405f5072b65171f4ba154474508964b392e9788d8f29b3b316e80,0x4e7ac23afe44b8563fa22da17d7eca13d94ebfe8f70b52a88b6d2ce7901d01d03d03833af9d7debef512892a6b5ad68be9e6b6c697b18d6c636dc1b5e1cc163,0x476af23931dc0ae0573e73e73e73e70127c13837074f9ce1ce00713e4dc4f9de173e043acdcd3815c4fe62dd82cbec00d00f93d47b2592e4243316e9cf1e3c17,0x5c900039e691fe706ece7cd6045c7553b0f7fd73f4d9c1ec6dfce7dfbd5c7ac6e401383e77a6f82552ce54f16c4d54493009f4f804f934fa7c012111cf309e59,0x258c4f44c5219207c3fa6e7f4b5161609feb1e4637d8f40c9a1187d0593bf5faedbd6efd562dddeee97f3df40aa4600103d07ce3d7de017fe73ebee3df5109df,0x131c3b13397614e59ea13d62ae4e743f6521616f3c372cf4cb963f9e18f0c78fc7cf54f9e3f1f863c7cf48c9fcf0fac98a872772d3396070ec31c7e198e19d0fd,0x3eb58b1ed9870fc3ed70ece33bcd7ebb62c730cdb0eefec7b464d1d8311a294e90dda1133b4abb164c9b0eb264c7a64f50a64c99326e318cc67b07ac634c9b0,0x4d8b363c7d8370fd5df1f77e8ddb70f867ae7cf0d3261fcf0c78fc7cf74f9e3f1f863c7e1b5c3b21f9e1f59349d32672d3887618e3f0cc79ac82c0da1ee11616,0x4daaa1e3dff4dfe9b1b1efe37fa6c6febe5a7f3ef537630aaa37a9573eaa37779ec1bbc29b878e6c73d527ac61e7ba4f6cc3c73639b878e6eef1efe6d0f3b9f,0x31f8f9f01f3c7f51f87561d587561f1b50e4f0fc3e2c9a1faba5587a6963830f01b80dc06e087b158a0d7c1bed81c9b629ed1be7a2473dc214a18853d9239b17,0x1d35ada7a6b626b628d1ab46dfcd6c97ed690574da7a6d39e9b135ad5d891ce34411919f1171919c46992b5618e3e355f5c3e2ded587574aa47a49f5e787561d5,0x5e17bce2dadcbe5f1393cb12a9e9f78031f5682c41568f49137eac6f31bab5f06be0da7340c9c441b52a7689e4245dedea62e28509e89e8adbcda4bb5a50e5e,0x3d5ff57535bdbffbf7eaefd4d6baffdfbf577ea75edba9f1999f6b5ad8a35ade53ff6b5ad6930951d1b812a3a3785b82de01dc00273f06fc5ff3b32c90c9f19,0x8bea544b6a8e959cb9f0565ce4b4cf07ce6652d240f4deb1692c8a248db9f1180983e62084ced085907cecd1f218a63240f411355c94e9b9f28d1ab5b94ea,0x4e783d380758e02e1660280d77c3a693d35234e9ae69bb73d3454f01aa0423a2847c862d34a208ed6c4dca11d11de8eb77e3b6014559b61682b6c9f64f6a349,0xc47c865f2f84aa7b916973a53a509df4c7d96c72b1e91c5ea6f31b25a3097aea2d28d14e3316a55da5100a7a0750a7014e94e4b4e968253e52735ad6b5ada7,0x5a8e6a89aa14284d509aa26a89aa135426afe26a78af85e7bdf9d30953f385e7104a2b6e16508e88f98fa00738b2b75697e7ce478a15b60ec228927ca69b699,0x1fdad7783a6d3d369cf4d89ad69f41f130b249b31d1f49ca45399207a6ab0fa54a236e78508788d54c56dc285bdff4fe2bfdca1428509aa1351d1350e1a9e3553,0xbaa9a04e9c9d0014e8cc52b94ee25014fe23c40059d3edcf400ef114e73c8bbc2ef139ddc8a142fe27a2cd166d0d5ad28a2356b5ad6c4d6c51a3568dbf9ad92,0x72c8fc4d77b96596594232cb2cb2cb2cb2cb2cb2cb2274f409d0a7729d2b8969d2d04a7d469c91080e280387a739d7c5b8e28278089fd43e73e4bf293c00ff02,0x3a56da009a56c7e47c355b6e556da56cd56cd56d66af3b57804d5e01357ee5d5fb9757eb57eb57ab6d5eadb5791088442214dede7e06c6fae1c88442e2e6f6f,0x14fa7fe040c093ecb4f850bf0e0810ecb0a1611f02fc102040df02a7f6be06f8145f021fed7daf8178009e00259b94edca01372f8dcad68046b4026e56ee5d2b6,0x5361d6878264c980fac9bac98f4cc34c98a86993264c98a4c9935898c6633f83d631a64d818d318cc6e5d898fd09e912931c5263f728204102164c593f818102,0xd7759326cd7ac9932672d31659eb262e72f04c381a63198cfecf58c698c6634c9bd4c63064c634d1524c69bcca72fcd31cae5d898fd0a63d42de7f261d899cb,0x327c0a4d81f994c21d610319fe1d5080818e3e6386634c20639d32634d150440c6202063eb798cbd62bce4f889bcca4c57995e663c431f593759326b1cb29cb,0x103b00ec39e585ca2a319c63787fa54b39e264dd6033c03fac9ac6b4c82064f61c9c271618ff4f17331c3f3c3eb6abac98fd4f59315643eb1651d56ab55d66f,0xd31e9b2a39fe91f350314bac075c07d6b1301b96070ca6f8944ac89140d123181fa0663891ff114a2512f40d383940e25eb057ac775bd4deb967433f6361fa1,0x18f458f46226f9f1db4f088b1f4eef1cd8f1e62c61e7f063c70a142c7d3451e98f0f0a163c70b1ed64478f3d526e28f88d8f1f4d14700a8f4e3d163cfdc9be7c7,0x11dac8a28e784610f0806f69fb4fdb76dd841ff1f402a15163e9dde4c84da29fc9a7e00f4c7e2d345f029c79fe9a63e51e3b520b4ce3d63087451cc700a8857d3,0x1cc65985ba142850b2f03d3fe3ee471461e2801e9a2db70addcbef72ffdfbda7ee54fd0a5bb95bb94202814ca983531e20688788c5cdb67f84fec8e516429fd1,0x193bbe918195f762a8e955cb77eb1a4f2739e79e19d1f8fa001f3c7ce8feda4f949fcf0e44c54393a61693c3fa875748fc3d3284037b9654fda7ee54da922fb98,0x45859343e13c7ae22489aaf1a1f16f64f7440a35d9689b431a62377611a65a499489aaf1a1f16cb2d32eea136d5d23bcd6477b676598618e5bb1d020abfb2049,0x9671864340827786708045174836915874d33b0d030bb162cd3243c15bb40e2deed11ca22976f48ed448ed0148b3b3bd5fd9170c9a3b8ab3dd5046795f778dc6,0x18ad3a2548df919095d9a8e81e55a6f58b35b88568c07d062f03271859dbc56ef6c808500cab77f645f326919c74769933b40b2535ffd9a2f198d79ac899038ab,0x15761c991a0d53bd677d5d9d679bb6b3bfafd7d7eb7672bfb23399343b423777d4102844db6632311e30b167993276d6efe91dcc91ded9dcd2569dfb2309934,0xa0892d02c02f69acdb58ad1a4c571])) (by decide +kernel)) (f7 n29d7_5 (G 2617 n29g (Y n29j 573 4096 [0x76e8661e36e2d330cc15e0dc446943d2389ab69aab4589d1ee21538f4babae35d5d441191a381719190a88ea91ab4ab8f5575557575764e46468de5c647a23,0xa3a9aa82c6aa099f36e32e544e4743561d4143aa41525662d13aac0a3682836710a4133e6dee524a41925d2710104733aa10109f3315e442af9972b724362391,0x4cfd6eccdd8b7d91e0c9a3bdbb4aa82e5dfaf08660addb558dc655bb72b3eb7673bc15fd91dcc9a3bc34ab99050ab6ee2aec2e4763b743106099e9c0a2ed55b4,0x12d2323b4ae4eddfad2aed8df647a326916074875dfaf08660ecb9db95972a2efebf5f5bb7782bfb23c9934778777ecf720a9fafaf08660addedcdc8782aaddbb,0x51f8a099f58ce8855a3e9877d6748ed2b679bb6b5613c27bdcf73b769d76c6fb23e19343bbbf67b92b0cd3b4a973b78efebf5f5fadda77ec8f664d35a11bbbeb,0x2d6b5a53c2a1a19ad6b52b81cb6b6b7276a411f0d6b53a8324a7442e5a40939060d9fa6b36cc6480282e5b94b63173e2c67442ad1fcab4162dca7f4ce7a76cc6,0x633ce8ed77507c9f59555d5d5dd5523234852e323d11c9e4eeddc3eec5bec90864d21e90d0c53c2a1a19ad6b5ad6e051cf0a86865b5bd15a6b5ad48320c6b5ad,0x2ec593bf64893269aeefd92b23bf5bbc95bb7b93aefec91064d35a6a19af5a75dbb78af6c2cefec90e64d35a5541b25e26188345dfaf056edd8b3bfb2431934,0x1762c9dfb2461934d6846eee23e3db9bfcecc3cf07c70ecc21ada0e1b3cecc15e156cab617b42f3278da3648b2f8e368daad846d552b22572570fbbfafd76deb,0x322561bb6b3bfafd76deb762c9dfb2491934d777ecf779e4addbbf596a18638014ad9e6addbb443b4abb16fb24719347716474b1ee4ac895c9db5bbfafd76deb,0xe90fac9936a4dcb0f52700f86c1587e787d64d274c99cbd43d47e3e9307cf1fd47e3e638663e33bdb16a9938ced2b0dda1133b4abb16fb24b99347716674aa95,0x1c1daadb7b7a878ac1ec1e49a2b6f3b60a2acf288b5383b2876c143ca1e5155761d41d25ac5c69bd6d65d8638f8cbaee4f0fd5d5523234992e3238b424757423,0x1b24edede8406c6f601cb087819d840404126cea840a7943792c141e2560f28db943c52da101c0a78b5ca8c1410307b05b41f2b67e07cf02b05bf329e203d857b,0x9c982728e3eb79e49244213d690e6cc9324eb49248e3eb79e4907907423322111924fa4905f2492289241e4980d252d27025ed2482f91e2d4a519a90355561d,0x172ddcd24eed9da629ca3da21294c16c1e2bdce5bbf58c98841116c5090a636ced4431cb773493a986410f692e7e2ab96ee4b22a1569846652c57898b32d4ab3d,0xed9d96c9938c2cece5677d9338c9a3b8b73a40aa4db78c19f38427007499a689f4d499e57842821ed0c72dd9d714e9b71d2651d5031c94d10989ce1ffc4c510c,0x6477b6765b4618e5bbf55faad3bf64d0326895237eafbb1707492cafffaed9dc0abeb9aabcd5164ab4532afec99e64eecc2352cafbbea7e9c6163b4276a55bb,0x6ac3f21544a2d69a64f4a8a097c190eb8fad7e3b359c6b1d1348e9afd76d677f48ee648ef6cecb6cc8ee692753bf64d1326895237eafbb17274f55a77e91dcc,0x22f4d514933e2e3858b4a169506685c4cd41ce952d4b429240333398402ff2e0257b8a091905fe0dacf840d22fe0476bd9e3bdaf651c09c08f1a8e04bd90aca6,0x15689a4e70a2bf85368a6ee94566cabe70ec3ab0eaaea26183d7574b70b8f0e355c2a9191a6b17191aed151aa4717448cce18ed46943f0896707092adda6a9,0x99faddccecd5fd7d6ee63b4d3e18e0876e7689a7ec9b864d1d822ba5543022cefcd5bb99f5f5bb2dd30c70326d855fd936cc9a3bfc8d176744d3e4874693001,0x459dbbb3d6edacedee7695765be618e0e459da57ec9bc64d1dc5e9d21d167765576d6ee67d7d6eec765bc619858ac7563bbfb26e993477f91a2f0e957a90b3b,0x68bca6abe757ceac9eaf9aeaeaec3a8684b80b8cb5aa8823234e12e3235d8be24755dab8f916b3cddffd9a70198d65f26188644cfcc32e4ab5b635ce89be61d,0x1e3142ca5a2a1f53a89d46443da4e3142de9de114ccd2569d2ed30c72dd9b814ea749c94d35462632ce9240f4d0ec3faa4513a4e33a6e710])) (by decide +kernel))) (A (f7 n29d7_6 (G 2617 n29g (Y n29j 573 4096 [0x8b3179443275c55a74e78b5ffd9bda276998d61ed271ac285bd3bc30cfae5569df59b89d2761c94d35ba7a8938c87245bc3cbcd7c5526d9da75978f4671d73,0x3c54f1331af8dc616164453eab6b5673e55b5abffb3e2a78198d755cb4258adad5f8eccdcce93bce9af8ce5bb4443eab6b56efc7666e4749dc74d6a24e31a01,0xed8e7cab6b57fc8ee648ef6cecb84c31cb763abe2ab395fd93ccc9dd9846fd5f762fce8a24e30b22313ae3e3b37b44f23a6be343a2d67cab15b5ab6335abffb3,0xd2c844d62b4483ebbffb33742727a998d755c80d9f56ec31eb3aa2adad5ff23b9923bf5bb2e230c5b763abe2ab6a57f64f432776611bf57dd8c03a71859da239,0x552c107caa582b766da55a071549524f737e5549e8d02f68f2854b42b2a5468685c95a304aa4a24e31a091663028924ec0abecd59d01ecfc66a8b45e3d13d8cc,0x14f9232e26262626250e1c48c23e78988a921c1289aca2312a420179150f497e5af6543c21bb576a86e6fcaf2d158bcb4393af3f5e79b693bc918a2b92e337e5,0x5ea33c43410104fa3aa1010a273186443131313131313110f4e20ca328ca87c465197cf11dae262620ca5c846519465197cf0c4c43b626d250e0a061c4c4c4c4,0xea84043de7c621102d4a505f45448a18cfd548df0ca8688051049418f36ff33ad2ad118a11120ea9124955eca6f2d5bcb94ea9bd0809581b794572f46c17b4,0x150eda47f487dd51a3c7dd78ded1e51a3b81f22893121950ddaa2112bcca43d3e6537b198daae33caaf67d04b5446284a4a44825cc754520f1dcfa3da080827d9,0xe89fa74d703e451228872e70d0f8cb9c3f3c3925cd5f19eadda4502f3e1cb9922944932e7228202109908127db941db9566d45158a1c957b9f47b47a451a27e1,0x99a8201024bc7f0d0d0d0d0d0deb427f673244d578d0f8b16ae20b9cc8556d6d5fa143d23d24fe32153d26bd3fd23149e919c8c8255d875c558b7ad7e3b3598b,0x6477b6f5bb1feb14f56efd57eab16fb28119344a91bf57dd1f452d4b52d4b52d4b52d4b5066a2f6f10d0d0d0d0d0d0d0d0d0d0d0d0d0df4343296a5a96a599a8,0x32595f66afefafafd6ecce48a7bb1d42bfb282993bb308d4b2beedc0d2abb5b1dfaeffecd410cc6b3390ef5761deac5bd6bf1d98e2f45033a6bf55a77e91dcc,0x3f5fafafd6ee67d4b56a57f650a326846eeffa3bad3cb556ee64895fb2849934ff4427afd76d677f5faa67b9da57eaed3b0fa753bf650632777ec95d382aadee,0x2a1a465f3c4c4c4c4c4ffcf13121df356ec27fac5b6cee64853b3beca1864d08dfe9272e93f5bb3ffac98b9335b5821382d538b3ba859fdac63fcc698765aab,0x193423777feeb584ff58b277ebf5db7addcc90e77ea77eca1c64d08c46eeffa626262620ca328ca32f9e26262626262620cb306519465195e3cc4c4c4c4c4c4,0x1432284fd359b663288986d6d70d820a18993f5bb3ffac98b9335b5821e2705aa707775103fb58c7f98d30edadee87ddb59dfd7ebb6f5bb99f539596a9dfb2879,0x29aa6beccae87c29928a1aecb4f74ffd87f6c2c2c2c2c9a1f7695921f87c5beca2664eefd92ba3b6b57eb637d7ebebf5bb99f56a42352bfb289193423777fd3f,0x1c8ba0d716bec6c9f7251735dec631f5354d4a4d430866535f4b9a9354d5354d5354d5354d5354d5355152555e9aa6a9afb937d90fd6a6a13c89226abc687c5bd,0xe8434fe8c0ffa4641102fc2e34cd7ec6d12351929aab5d58638f8d57d6baba2c2c5d25c7c6d5523235182e323aba11e918e48cbecd7264c5afa069c49dbce5,0x1d1e7ad6d7ec90d26db8d5eddae9343fa4ea5dbb974e5fadad51b3e1ba6b46e27aadafdfa4d549639d148c89aaf1b105859bcba8eab53493a2020a347542094f,0x129e28f152ce51569fe8f0a3a1b19ac77b243489aaf18a6f72530e1f4ab5b0d3ad6a8e9f0dd35a361a60a48c159926db8c5db61678ba14f5bc51c2a59ca2ad3f,0x2ac91ca2d1919c211991088a6db936dcaddedcaf6e6759c2909670ced2dd73a5b4a5a6338d3ae6ce1be1a66bf6460acc91355e314b94a870fd872b392e5aface,0x8b17597c6baf76ac8da365222f8e3651569fe91926363422e7864b767d9c9690e7671305f247b26abb7555099ce8b18944d2f2fc548ac7c54f2f6e870f99a259,0x7cf0dcb43c2e5a64c3f9e4e9c49c7863c7e3ea487cf1f8f98e198e3f0c78fc387ec86d70ec3a1a27143b2a4664e99ac8aa7d9182b324db71a4e5c8746c4353b6,0xea1e8a10105283aa10ff4ff48ca2210f41492616bf54dc6db0b37a1f9b0a8d3f541487e88082939d5087fa16ba0f6a210dae1a2a987e787d672e4e72693a279,0x253bf123b459323bdb1b81569d77f652a326919a744a91a8dcabee97e9d543f5ad104e8a8db220a526194d6d60c7b21cf21562b4dc66fdb0b37a201b0a2ec3aa,0x1fb552a917cdf45d2812626e9e653c0b74062e3717bcddb24e5cf68df9537494be98d0cbb63228ae5d9d093bc22d11d4acea8e0f18bbcc31cb7684db0b64ece,0xfdfde5fec2850a142e6daf62fda051f4296ccafe147b4073f052da4bf0bf5fcd3c78f7f28eaa0bafd7fdfdb745c3973a237d178df0adc1819be5db946945b3af,0x1bee7d7de044c993269f4fa7d3e4dc1c2800a142850a08102040813808704de0400204bca70204d9a49820496e498204e0260123fc081696385d7ebf5faffbfb,0x3926defd7c1f1ec1f1eedd5564081404e02707d07cf5f7af82be0df5f720a213be142fc3820438b8f7ddafff97df815f657ff815ff81367127f41f5fb14fe83e,0x5a15cd4bde050a142850a15ba4800af12d89dc50ad90470a4c70ad9785f870a17e1f2ca0f60f606a4460f63d92c9765a204f96470fc50a0f918f525ff97dcbe,0x60c2fe6bf85fccaa552439bf636ea31374f429e25bb97debed9263dbd8906f2a6f4dbd8beaa6ff66885e236971e236160a2e18d1711aca351d7151b8d025f2f,0x1bedd669b7396e837d1dca3a109c9e17f0277db1cc013d8a68f2642c613d8b08f65be6cd84165c335fcd7f0bf56bf9a06f9a409675f0adc19e6f20dca38a351,0x29b370946feb725e97855b0345302aa1811cca391c20ab40b67466fa3b1be71a70be8f06ad7f36680f90e08ea56ca3cada359c1acce02eb763375382431d2389,0x1bef5a23d5557ec9f7e4241b948146c2ddeaaa552441bf63c9ba85189bb97cb690906f63])) (by decide +kernel)) (A (f7 n29d7_7 (G 2617 n29g (Y n29j 573 4096 [0x1170669f00b83eaa90171e0e56ca2e3e9764f88e8a123994723112c9652251b4e96711d0f8b284ff46247d3e935bbf271e8b1fec7c4392e044c49027d8f7a9d0f,0x216017cc2f4447b3202ed83500bea017d228bbc171e0170367917171717d0b9d0595e802c0df30bd111ecc84823c98154b3171e01e0171d145e04cc091171e0,0xfe3b6594559b626fa5bc1f4b783c07408fc603a047d24b25862f9d7d82ca3a1d45a78f1e3c8477b09bb0c439b95512ab47e3b6511e0488ef22b29d059419e17,0x11739bbcc0464853171e429fa2e6e172707f00b8b8bd96800da79ab3e28f06a0480268c4e25d8c30730614752d6c5a6a3711dab389b16a26ed3e8fa0dc77a3e8,0x4317ce552aafb06982888ee6f9cf1e0fc51f8a2fc5be1430f3fcadd84285fd360b7db30c03df813300f7de2a82c073c2e38b8bd9730bd111f0c80be85ce78f20,0xf172f87fdefdef876bf23a2a285a042854e63e5987909e443bb2cdad6b5ad6a4194822d6b5ad6b5ad97c473c887761c2856e132f6c5ad2de0f01d023f9807807,0x17ac21efe88b685f5fb284f6546132ab1c2b1b69ceffaf3245f69bd4e110b30f44f668adb48b39bd841dc5cb8a3bc724511c2b5a139147e2c2843ff97d847e97,0x208e07e3bda7be1fe6be23d31e98e165f0a15398ff02cc5bb0597d8254f8006607b843d92c9765a224719545a8a1491953f491a40685dd60e9ebab1ff973198,0xfd7dc802707c1afb5eaf58db4e6f5f9efa255524e21fe7819efa142f819e887fb3444e249039a105840877648f3f0ff35a90a142c2843ff97d1e2fc7657f0b98,0x7e1ff83f7be8334f801fd403c1a82cb65a73e561697f1df407400207a0f9ebe75f057defafb90511244ca92e97067b40df685c7b1bdab1fa0c5b6107b05fbd5e,0x1d7dfa6ff4d8d8f7f1bfd3637f5fcd3f9f7a9b1efb5ea6f52a374e6f51deb2aab182caf403c5caf2bca8b9b517cdca85882bb056b6238b85e56159731fc1fc220,0xc5f8ecafe1731f0ffbdfbdf0f2f454520a8f2f850a9cc78a1696f1c9f01b80dc06e037f7f7f7f6c224db1525cca92e972932409a49429264d98011775e26f4c5,0x1a3be4cdd19b277e8cef4df73e73e51f29ce5cfaffced10ef4245dedea62e28509e89ecd166b6d268d8cd9a20a936478872942f0ef3b0e1515142c28439f89f47,0x45e2f705ee13093946e1326e51a7c244e8dc4f93a371e16e0b780770009c06fc5e0df8bc138eccb24a29725c17bc2f785eb6b72f97c4e4f2c49f8f720a381c8f,0x2c8ab5b930124c9bad1759279057c0a7d1aca351d1dc11cdd8e92848e8b64fa8b8aa7b84d3e4dc4f934f9370ef09dd935e26ba7e71480a7414b229407e705e2f,0x820408145f02d020436fe0409e0468e49aab926f1c5e34b1b1709a0b893e5278a7c9934a424d3e00e909c4b24e4a3201274b89f264c99f2924b249052e8a511,0x80a00f4f4ef29c03adc00e250095c014ff380007d4f0d8000264c99379c793ef38f137007c08ef8113f8113f8103021c2801c2850aecb3f9804fc382d7c08102,0x5cf93ff293173e713e9f04e0279da9dd74ee539c94e712b0714b412a4f949e29fa761d3409d393a0029de25a7007003a9ce75bae13ae11b0ea9d7f4801c025e9,0x13ce3a734e5c2cded2555824d2b894e4a7250095c4a66449b89f4af2e5e58b89f4b7002e09a7d2b9f024a498474bc296852b5c11c9acdc1d2e9285707b80a97e,0x8e974947709bac9b970e254fa54ffc95c4bf389fa0e50713e95c4ae3cec95e256a5da976999926d6bcc97982d4b7170e25725ed4bb5ad6b5ad71a95e25707707,0x1eeb36f797fed6f76b65f2f97cbeb4b508377568847535af0a28e79a610f947129c94e4a02e1d695c2742e2e13e95c4ae504a424d3e9493492494be296a52e9c,0x1fdbb7339ad3023a6bae9d357c4e9a8dc747dc747d674f3bf15ae88ef46473cb23a5a1598d7280d946b5bf6befc71d5f8fff50b6bce9edfe3f71de6a57175fc7,0x7494e7897ba5f9fc7094e78f2e0e70ef929c97e39c4bf8e12b89f4fdc39dc6a9727a6b5e78e8d209d84c239a6b52bce98dc9d84c23079320296a5288e9ad183,0xe51d7fefdc07577ee03a9d7b6ea9727f01ffbff5757fef57569bdbeaedf53af53af53c4a6ac4e26f129c95e809cf3e4e4bdd29ce253929c94e72e1c4ae69e25,0x7f00c204c84a5f14ba27de4fb09f6900307df94f00d76403d59007984025e101ff792ffbb72994eaefb73ffababbedcffeaea1ae53b7ff7ee03abbf701d435,0x94a964569e11612f97c2734b9d28a3ecbe7cac7f9dfa66fccd84fe675fb76dd393a8c43dfbce710c18c1fe6a65af544d2480fdeb8fe01908b52ecb1c101fa5f9,0x726b5ad6d3fe98ed6c5fc43c56da6096b5addb98ed6b5ad65749779eff08a7083a9e6210745141ae253c3122c22b6e1662dd0a71c56e06fd3088f142b6e12609,0x14579dde22a2a29cf12f4d1517da7f5345fe9fd4d151754fda6753def7b45fd17fcbbb7bfbfe59536d3cb2a6d4a9db6db772cc2dd0a142657fc9b94f72cb2cb2,0xf71e2850bf89e8b34598e8bfee3888e296384ef8478f1e428475022eecafe38cc7c777eff1cf299d4cee2d03310a9cce8a122a2a2a2a2a2a2a28fdc745454545,0x4de8db93cdb5ad6b79fd35a6db0f4842d6c2850a119a9ee98c6142850a14284d8b4d8a364bf6b46dfcd6d3d35dece9b169b13626b5ad6b5ad6c4d6c5de177887,0xfc0a9fc09cf8145f02d25d2f2ff9a0b42f4b359acf29f34153788bcff3fcfc3cee7cd8b364e1f0fd1bfda6fd69b921ab4d8dbfb4d379a9e8de8d905746f46e2,0x16b65ed6937801c7801c26e263901f1df13f89fce7ce7da4ba5d66b359acce02cfc47c03e0477c085bc26089fc4fe04e3c70139f39f027196e7bf02ffe05a693,0x1cb31966328a051b1479404bd3d53d45a8b594f5b953f8ef91517e174fea6f29fccbf9c45b0d1ab628d381fb5a36fe6b69e9a415d362d3566d6d36b5bf69b4f4d,0x1889c56dd868d5b1469c0fdad1b7f35b4f4d20ae9b169a9245ad0a35ad4b824f4da6d6b5a90a74d0a65953cb2a6d4917dcb30b742850b4dfbdcbff7ef69fb953,0x63c5f2f0f952abed02bfafd7fdfdb7732e02fa661be09b8bdebf976e4b9e5be7cae5f7b2e2efa6cdc5ee6bfed549965b9c294e637fd79922fb4c5d317ec2cc0b,0x674a749bb0f1cb9979be9b37297293a60bbdb9bb94cd2dce08df3812a546fa749be0816bf5fafd7fdfdfdfde5fefd049b02be7cbf027be8f17f5f0a17e1c102,0x1fbcbfdfb91f2fd90f733ffe5f5fa7ec7c43de5900298200000019b6bd8bf7633833ec21958a6544cdaef62b77ae5f26e99c496000374cf344edf2edc967cae37,0x16f826b9a25968debef5f2746ddebef40dde9025bd7fede8f6ef40ddb92cb604ddefdbc837fafa6cdde6ff3779c830beecdddafaa941cdfcb2d7ebf5faffbfbfb,0xd1bd464e02700489d1c0f4147474debef04e4c9d1bd004f629bd2012be9b26f93a3fd3617bd7dda009cb692785edc25826c1c28c5eec4e8c9e02eb77d808bb13,0x689e70394fcefbd5eaf57ac83d643edcbf3a57d878c7b7b10376f93750c313700e3786dfb7906e3da6cdec37f5b94c949e303b09bf09baff14ec2dcdec9d7f4b,0x83e12a68be64c27a61383e13d84590a7e613d34db2139c81095f4dc2ab3deb6509c27b14ec37f345f30914d14dd4dd49f2124517762213aff9a68adcde0a6d1,0xa669396272a4e44b3aa4259d4eb2996552548737c292834869128152b25365284c7981977531eec06fb75f2290c6fa389d4a8df0a2f9be8ba7cd1712007f101f,0x4df8acd4accbcd28be493362f8c6226c29e462705ef156179394b89c863ec4060660cd1ef8858e4a6d162529ae5521a49ee4692a5997c89b62d84d537ce9cbc,0x53e8db67644ecc9d89d58da9e45344a691be7507d3a53a0dc9ea7d398239c91d1dd3d88f16f76dc2e73893049f1929c297452e4a5113042ec857cca3a9d1bf9,0x2be851d89c6fa4e45e3ce7ce62f2af2f38f4f2f6939da5da560d50c19b3e697ce31e696625ceb9e23372f8e73321936c54de29be6fb1d1a6180c5362629b077b,0x314799c17c828a6d8b61380df09d36c84ec4e5364ef69f66dbcc42375f4ce24b399272e4e4ce8eeba499861229f49e734f229884f98a7a929d29464c14bb29,0x37cf945e7ca2f768f65df3e7249c53d8a611178bdd93008be3cc188bbb39cbafa987a3c1be7746f831bc952129d641afb7d2dc79c8acb9b667cf31f147be51,0x94f1764a42e66cd09268e63b926f453dca2e1d2c5ef0bcd30c19b3e598f17c19b0be3d8ec9b62a6e1be2f36c517df7a3c5df4fc22de367524e98fe9b2e92679,0x84f65c0adff47bcc5ba4ca7cb2d29493b02f61eb091e8dfb1c2d443bd5c7a2cd1424f9316689e893e0bd112d14fb311ca171e4fc2f386d4da9b58893ca7d189c,0x1f9cfbf7ab8f7d7eca1383f815be0afd31d3fcd3f85eece7d605c7553b0f2a552cdc1efe62dd82cbec02e01793d47b84f5277c8c7ac8644b843dfd116d0bebf65,0x8bfafd96c60fe056fd309e98ea06698e54059694c47b02e3df0a778f2a552ccef1efe97f3df400f83ef41f5309de09fe73ebee3df51027a721ed3fd36707b3e5,0x1d150917a4a924f5605ddc4d8b1afb1549a8f6654f5549b4e77f4b1c583e0f83e2e0174c273bc270b7c58f4409e9c87b4ff4d94108f6cec7e6752396d25fa829,0x12a222f495449eac53d3b91b1a5f63a47b3a5bc07c1f07c5c02d14ebef027264c5df6593be6d6009c1fb17fda65b6107bf89fe9b0bfafd942707f02b7db2a4bd3,0x1edfe4b25beefe2d1fc4c245360bdfbcd95653e2dba2bfd7dda0ddffb09880a28fa34450bf887eafc0750f2f97d3788a8a8a2e98ba6f2993659336a8b63497a7a,0x7da7ed3f746597f9770184a00532c8e86df8e0038703e466598dec964b0c6403d01ed3f69fbc5f6ddc9e000070bb76f63a00f7ef77bbfdffdffdd5d507f02841,0x1e7deb92dda345bb9662168d0a1a62b6f2ca9b5245648316596596596634688b2cbbf71c22a2e597fec36efdc07fdfd2308cf6992c9796637b6473ffa18cbff7f,0x23ca9540eea21ef4ba76dd94df2a6e037043c27a7f7f7f74cdb1427f4d84f4cd8f7f73e9b1bfafd3e7dea6fd4d827deedb38a8cf74ac29564d8bfdc3e54aa37a,0xd8ec709b4e77f4bef65fe0b2ff00f17e9b44f5fd3625b09982889ba6fe6349b03a3dfc0efe9b03bf5f61b3004e0fa681bfddea0eff11d715fdd2b4f145c75542,0x7bd97f82cbfc0fee43117e9b060964b25b0a182889bc6ffa1888b6657f5123f8f7f31412dbbfd7d864c01383e9a26fb654358b454846a95e52b8e85ddbce9eba,0x74b])) (by decide +kernel)) (f7 n29d7_8 (G 2617 n29g (Y n29j 573 4096 [0x1bebee623a247c32a552fc1a00f7f28560728d094ca778350288934d3fc4d953431a0ddfb0a94df316a20c7a18d06effd377761a28a9a45ad6c5a6a5d91ab5ad,0x13916c1cbf24e4673a5f7844672b65fe0176dfe9b4413938bf4da2277cdac01383f62fe60b6ee3dfc4cb6eff5fb28f60fe056fa2bd7bc471529ee960499c2f60e,0x104f41f400ffd0596ca0b95f85de177a0fa0fe0b2fdca858be781021c5d6703df6810bc2233bd3b14d15ff0a2ff4c5d3ef4c9f7266d516c53ef4ce2a63dd2c493,0x3940d488cf72fb283ff7e801ff6007fd83282dd82cb65e545ecbec165b2fb07b928b9c9c2a72ec01c07c8cd403c5328395b2820501382caf7d002f4141f8283e,0x5e3800e8a8a1484053285081028899388102f7e05f820409ef8153f814285f028813d13d1137b5f7ff45f02882c5f3c0810e1567f3df6be04f427b2c88cf60,0x1548692a51eda8b4d6d8d586a5dad6b5ad6bbb16b5ad6a439d05211965953ca9b5245f72fbdcbff7ef69fb953cb2caddcc2dd0a142b6f598cc6590f96471541,0x1a7f02850813df45f0289e89e05ffd17c0b49789af7cd05a59acf29f3416a2d3cf1e3c783499d675fd8b46ad8a364bf6b46dfcd6d36b73666bc78a933acea839,0x5d9da2d35af35ad6b7ed35ad6b5af6a2790be3be7be7be8a14227166f9e8bed25e2d2cd66701ed788fb514be2f811df0289e4409ef9ef817bf02ffe05a6bdf02,0x1fbdcbff7ef69fb953cb2caddcc2dd142856ee6331945028d8a3ca025e9ea9eb29140a4522d4477c77cf1e7cedf346ad8a34e07ed68dbf9ada7a6acde3cf9dbe,0xbdebcc917da7ba7d300d1ab628d381fb5a36fe6b69e9afea7418cc1d166374f880456da7618b4d684a35a146b5a97a4069b4f4d6b5ad4883acb2cb2a6d49174d,0xbb007029080a648a8b0a17c09e05efc0bf040816f76dfc0a98205ffd4fe050a17c0a2040bffa2f813d13d6da7c116ed1058be78102d7cf7daf810b4516f42,0x13704285093e8d385081d84ea55452f8baa5a9d45a8b4936628465965f7b97fefd9654f2a6d49172a7ed3cb2caddcc2dd15bb98cc659885093e4d385964e1549,0x31684545d06ea66eee8a8baa66ed68a68a6ed08bdfb8e11515e3c076278ac4bce3ce5457b8eb14236d89a6d4a0a949883198d06e8b31fc43c06e037bdef66e0,0x7445cff3e6fd37f9b8b9f879b8ddb66f41bfe1f0fd53fcde8da2db7a0dd177ee38368a6ce879c8ba117ed06ef914dda29a2a2e8d68f69a2e8a7a117cea2ef66e,0xff168d117fe77be60dd1686541d88dda1424c2d117f11939893bcb4dcdcc374362d77a00d52e978a808ba117e37f9bfadbd1a22cc8bcf9b88ddba6e2b6f9f,0x188dc6e7fa317fe77be635a22d0129f8622371b9428c2d117f11941893c4ea168d683b0911b8dc745ff7c2611e3c84976f7fb41bbefe2d1a37bfcdd4f43fe9,0xbfd9defced3fe9fbbde88b458fec7f6d9bb45350c30b445fc56dae9650ddad076122d06e8bfef84c222bc84383777fb41bbeef11b8ddfef7f9ba9e87fe3f9a71,0x8e1a8e6a39aa26a3bbf734f3ddffc8fdc70c7751223f71c306524309e84eeef0aacf74b63c5e2f178a3fe6eeff68377dfc5a34456ec2d14f466ff37f08dda22,0x3fb51b9a995fcddf9bb477eed4d5dcd5cfeb9cdc6effbb53577f3bff70c45fc5fb5357e18fe2d117f106220c7ed46e6afc7109abf6aeed497e7f])) (by decide +kernel))))))
  have e7 : 535 = n29d7.length:=by decide +kernel
  have f8:=S n29cfg (nx:=n29x7) q7 e7 rfl
  have q8 : L n29T 8 n29d8:=(A (f8 n29d8_0 (G 2617 n29g (Y n29j 573 4096 [0x58cd657f5fafafd6d6c8d6c9a5d4eb52ba6b4d49ad08f4f86e847a55d08ddd6e8dd3f6b9dfb522756e783244eafb9aa9db2aa77455a4ab6c1b744ecdcf6e89d,0x31b7ad6d7ef8ece6786f679f60edb34d635b0bdc85ef71590b60c32f756cab64387c59bf42f6b8ae962bb3f86d65ce6197bb15b5f893c431aeaa220f92b4f,0x97bf66576447e6bbdffdcbc7b5deb5fac06025c28148a3e2be97b71911c762ed90ea23223c88cc1cfa5edbec6fb0ab0bd959b3df1d9048da3623e2f8e36baaf,0x4f49ae61e96519c08d59e79e938a9c4481ecd8ac8b9853388ab62ab884c76a55b88879a1b885675655b88fdc4359e793ae2e23f56d6dfa64a38ab4f6cc9bf2,0x1aec82994cbf9089258bb62118c7c27dff2d32d1bcb8ab090cd8c06b6bf7ff1215ecce72423e1bcb8a2d5c4141b3e42ab6b72f2403c524432f3d23d22483215,0x88081251d5080d4ad1d5788145af9cb51c57ce7de4a2d4a86d65432bf29ae1aec3ab27aadf1f2d7b158ffb937d9978f6bbdb3db3d6bf72ffd995da2d42991249,0x3c5e2f147439ecafe89ff9c0ff915fd95fd948b2b63fb0cab2bfa1d965737f9995657f6d3d953bd6b6bf7c4c2bc15637b79219b0a6f2d4a4d9faa38ad152f287,0x2ed42bf5426dac77ebb3a42ace98ab80fd1dbdcf477dfb91f9ee8c047ee3a2b1ee49247ee3a2a923e24944920b2aca9ccafeca9c4824e259fdc91c92312453c5,0x327cadbd3172b386a95eeaec1e534fd5bdcfbe89de30b3b24e3b624d2c66b3bfe47732477b676496618e5bb24c272bfb127993bb308dfabeeb3c9d1ee6af3da4,0x1670440f91ae42b8d0ea6e371ac870fd8ac5859343e846b6b2a4047791355e343e2db9f46bd3f93fd0940ffdf44da18d311bbbdf44c69fb59cefdfc9fab50af7,0x59fbb39cf1e3b8e67eecff82010ee9838041cecfdd9e61ce73bba6774c1289fc11dce739d9d2fcb3820cd9c10c15f319ce67d0d59e60d59e62619f49867f1ff8,0x2baba741fb95748c8c950b8c8ce23f6ab5d58641ebaf77aceaba5523d2cab07c1ebababa755d5523aa470eaeff5508bb67ad9fbb3cc50cf319e63b8948b39299,0x7db3fed9f51f272d9f8758cefd6ec948c30954fd8958c9a3401d180edacefebf5f5bb25c2ace2311a1f09e13d090dda21dbb6331bbbddf5dfead08eec77655,0xd9faeb3f9655d308844b3e5d67f2cb2c8964d77b959fcacfffee5965959ff6cfd9fb3f67ecffb67fdb3fed9ff6cffac0aeb3f5d67cab3f67ecfd967cab3e559f,0x298ac221164895fed8c6f0c6c677eb3a47684603b6b3bfafd7d7eb76c6fb12e99343bbbf64204f09ef73dced08c64269dfaed3a8477fbbeef77dcb2b3fed9fae,0x533b443bb1dfaeec568477fbb6331bbbddb3f27b095492d939e2e9cc025a2d6d63bd9003e648f108c65d784bc54b39e0b9e9fe927eb1ca5f59317262e4bd00a,0xfba65a7ac0fafd510f758aec1fac66331bbbdd876cfbb7684f5b01db59dff23b9923bf5bb25330c25b253b258272bfb130993bb308dfabeeb409d2184f09e84,0x62b1fd888940fea8a9319898c8c447a7f41d3132bffb27b0cf6afb560f93dcbebf5f5faf2ca4995c4492c5db15e4afdd3dd3d93dd098cd765a11e957423777f,0xb5acd6b37b62ef0bbc44ae7b932125939a2cd1131985fc44c4622563113098bbc471289ee4c0497c9c4a84e25e274225d3e95f9a244f8a515fdce7c489ffb289,0x257800fffc37b594d6578eccaf0deded6b695a99e3280c4ba5cad37e9af29e06a4cc7b8d45cf4356bd15a1ab6635bf786b37fde1bec6b6f6b7aded6537b59cad,0x16b6b2931dfb971714deded6d6577ee4ce7bf71731732e6b6b6fefdc10ded7f14d66ff9ace5b1adbec6bf5bdaca6f6b6fd35e8a6b68a6b37e9acaf0d7e0a6b6b,0x496793a126f290649a4a44948524d85200939126e2700e01c092923812525252525252525e224a48a6b6b29bdaec6b2803c03cb9bdaca6b2bb3ecca6f6f6f,0x4ce477e79999b696914b0b6f83bc4886910c67e0cfc19b7e78b0613491666cbf067a8698670d324135946829185220a41125124ea49c4a40926a24e649c09369,0x116662d9666a3c4898a3c19cc91224489121e48333391209dc99e92f20cdad333397cbe4692e2f52342f42f57034d33d2621913244c9067234d2a5266a242833,0x321fa4fd2902e44865a816a2e00b502ccd42619913244c906721d4f5123374cccc733d48d1999c8d0ba5a452c2f5224122a6720ce4485040202057b2d41351,0x1af30ce65752e44898a5bba657112b93591667305cc33afe2b9cfe14b995cce448904f864482522a2419a820483333919b3c9f4c8333391209ec9993c92013d1,0x4cca00d79850666573a4483339dc5026bd7af5e96af22bd2d5d9ebdc03ab9c675f82bcceb9cf20a90b3a8aea19cceb8e67aaf4033afaaf4b57a5abeabd6cf,0xa5dad2893a50d6b5ad6b5ad6b5a976ccd352bce9a67a68fe7e9adcb69ad92d35be21a1a1a1a1819e1a4d8740c6b49cf40c98672264833af5ddd5d9cce4339411,0xcc6b5ad6a521d35a51a5ad6b5ad6b5b406a571d34cf4d2973a6a86b5bbf9fa6b77cba6b6bc357f10d0d0c0cf0d26d3a0635ad73d031e3c78f1413c9505145ad,0x2404ba5de3d3c7a51a51a59b5674b3c6da59e36f83bc297e1478510ca219417e78fe21a6288698a344dc42a81fc2cca00d790748ae92e6bb39ccf5d9e4339471,0xd739e1a657d1379394b987784b94097852c543c29529245413d1505284a4c9469d25f8a94074b30ad50406a5394a821661c560667142a5111ccc7330ab36eacf,0x1aecf219ca68b661ced4bc8d7152ecfae2b68120ceb9d207ae733a8ae7338f5e61cf5f55f49791a4bb3d01b40a057d502bb7c57990d5fc48f133c33f8984486,0xe5af6d2892e04a59e3d28e0478d43c77b280f60f6bd83d8cd419a820103c5ed96bda6283d0275e7c5ed3141fe78bc5ea09c08bef6502f517b28af22457aeee,0x1985444a7494e18d9e407e9199994710d9e5424a68a5092772666695652a8945148e240294252674510472853a2a0239491cddcddcddcdd335066a08040a59e3,0x6bd739eba972244c52ddd33c5739fc29732bd7112b938986d373990da64dceb94113346a26696c52d4a4c9504a65414f929e24033332a326640287250c661259,0xc86729f253c4b67a8ae92a6419d7339053a6b9cecf5ce7ae7489095a4e7714a9d571d23cd007af5ebd7af4b57915e96aecf5e96afaaf4b57d57c0af3ab9d373,0x1336b52f8a5e96b3bb9dca19d46b567b5ad6b5ad6a86b5ad6c969ad6e5b4d6b5ad6c343434357e7e819e21819e1a4e4740c6b6bc8915d45798cf31433a49967,0x99a8772867753dd4f67a59ed33d2ccfa7691205bcee79e37943c4067c455433f851319fc33cc20489040772880af76504e65e50f3b1019de33b6669a97693f9,0x1d033c4343434343033c349d0e818d6a86798cf319cab8bba4486750fd290ee77288d9ecea19d4482a326640674d9e55e59ca30a8d1019f4ce532540ea0ce448,0x139ce7774cee982753f823b9cfa99a33d35a980745066626130a34d69549d24d198984c24a127d255e4a84e9ad6cc6b5ad6cfe7e9ad6ef974d6b5ad6b5ad6b9d,0x167985b3d9e633cc6798a1dca19d4147999a39d9f4ce536661d30e67fc10ce73c78ee3a60d59e633e519fbb3fe08043ba60e01073f839d9fc33cc39d9ff0433cc,0x2d6fd32495912b625685ad6e51ad6b5b6a7e9ad68557e9ad6b5ad6b5adf2afd033c4343434343031ad693b1d031ad39d9ca10cc3339d9e633a611989826633f7,0xb8c8f4476553aa8b71ae99c1ebbaaabba5d5dd5533235d1646ba883aac31c6bbeb5d4ad5d2a91e86a657743533d35a998745665acd6fd469ad2b53a4ca2d6,0x1d5fad5fa009abf40135795d1dcbabf72eb57b5aadb57e95b6afb357d9abc026af009abf72eafdcbabf4b356dabd5b6af36332fd5ebba83f72d55dd2e919195c1,0x2e35dcc55955116553b1362ad157d8c08ea91d5f0013c004b3729db94026e5f1b95ad008d6804dcaddcba56da56da009a56c5727c355b6e556da56cd56cd56da,0x30795f183cbaad9815e1b1c64ee4cccf5b41eb677e1575570d15d9ab611b15791d871d8232c23adac0b23aa4646bb608dbb091d56a522c8c5d8232acab62220f,0x1aa57e46968ef3bf5055e976c36c3aabbaaba69619060b691e8cf446d28b538af3c379dabfc65e77c9c793c7db1fb1c7c55ee32eaa77d9560f83ecaa57a6aeb6,0x1f0e3d262ba83f556c2e3beaeaad87585785adb1ad6d8b3c2af691ea615d11b4b10831ac007567ad6b1ae116434334f48b7d9ab34d6a5ec7199f868b71b6caba,0x5c65d56caa5804e2e2eab655b0efd17ba05873c867590ce23388de162952ce78c024eb0a870ec3b0baab02c6b6b59ef9ec99e72e3be4f649e3f67f1fd58455fa,0x1b08a5846c531cb10d31c9a4b2cb048f60ae4d8b14ec0e570472c323b2d1a7629a269a7629b2c917254e485d8a6a15f629a199b19a9e6b16299056c0ebaa5b8ce,0x1aef6bbdb3d6f39581913c1ae4c9bd4de9dea6f64f91661aef72c9a98fb965d622759317260a1c549ca4c98c7918e98e615e8a8a8a2e98ba64a84b14d31d963d8,0x1ae2c927170fc56f6f1f2c87ae8416690b088dbdb3d10f581c5f4e8465f97ba065f574c2f7307fabac67cbd976acfcbd9e891dbdbc72f7ee414fcbdfeb3cb2b32,0x1b2abb762c67a3b17a3b631cafebf5f5bb33523ab4aa748c464abbb1d9a2aad2aefd22645ded73e3b2b8e560576a8aae28b20d8516592ca3917b3b2ae1d4b387,0x1d1aa0e846eeb18e57f5fafafae7bb0aece48e9dee92b4abb0c55dd8efbbdd87427fadd93c98616795799dfd8b40c9a119a9ce8c62db2ac5c8ecce4765ae61bb,0x16a922e3e2ec47e1c7e3f27b21d90fcf0fcef95f624fab350ec5953624f1f871f877d6ec9e8c3208adde6b0a765ba4b70bbfafd4b4cc37765576ec5bec5bc64,0x1864aa61d90fcf0fcf6410b54d9e727b26667adbce59e64f042d2251689b2196b12d42543f3c3f3c9ca86549cb8ba3ff95f1fb1e7b11f2df3adac0b8fc7e4f1f,0x1f3c32c82537c32a4e54a51f94a3e21e7108f9711d5080b8fc38fc7e1c7e4f1f6aa22e3e2c423f0ca6f872943f3c3f3956432ac93d90ec871f871fb3ce055fe7,0x31b2fd95fc30f49d6c32e56bf47db1adad67be3b399e1bd2abec1db669ac6b2979dae7f9dbe52f3c3f3c9ca872943f3c3f395272a4f2937ca5e727c26667aa,0x1b09152b2248ac9b8a9e2bb8ac85d561d52d925b461ae728b8a1616b031637d853797b2ac27d2f8ec2d520f3db8083cfd1715de92e2ba46d1b17197c71b3559,0x4dae6a762c5323e25c6699326a2cb2e024ec58452df360b40e6cc5bc5960d3b14d138d3b14d95c8b92a7242ec53e4afcd4f02b62c3101b1629a0f1b162997b,0xf75ab088682021a7b0ca4243f55fd0e62121fc848762121feaf24243d25618e95d3f42689da64c52be9d8a68a5c469d8a62e99709174c958e6a64d964cda9b5,0xf8b05f8ccdf6586d9ab1e0a495d0c87561d587561fb0e1ff61f87d090e1f2e82ace560484fc755aad5490d761c3e2dee9ee821208685d27542021a43d2ae846,0xd8f952be4a9a1917337d99cb1f30f11c6dfc84247b1f15e0ef0dedfe1e2818972b44fe4184e60c2b598ad25f378cda2eb24e799ed3da2b4d5a74dcda28b8a,0xae9aa15dd3dd4feb4aff9151451514545c953b1f532572e532ec3f0b9217f396114bbcd8a639781a7f4932cbb8fd611472ed23b83e9cfa763e44fa6a73fed4af,0x207901fa079219fee407fbaaaeaec48e71c3aba46465e45c646711fb55115ce35d3371aeaeaeaea23d235d1646ba888641ebaf77accd09cbad5dd2a91e9a7bbd,0x8194011480eb85203b00ec03280d819019799aec80fd03f40fd03f40dab881c4bd03c80f203b3203f7203f40fd037c57d03f625ec4b2caccb239721f203f40f2,0xe4ba5f44a5d83e0f5d5d5d44119197d97191b57923aa464755110c83d74e20ab5dcd57d61574e4ce97477bbd5d39e2bbebdda5523d052220a429110526f6f6f,0x220465fa754202c8ea9191ae8811b93123aad6045918b10236ff383dc6bb98af3aa88f3aa772510b5e4a8751047548eafeeaababa5e86ac3a5ea4a04b8d761d,0xfb5deb5fac06025c28148a79b8c6571e243be7560f83fcca87511aa83cbe0b8e1db21df328bdc95e6e328226667aa71c3ade5e8574bc497b1abe647e64620e3,0xb0075cf128401e4065efdad9ffd738eb888e3f452aef6ad956cf6cffdb3d44220e56037e590197bca6576557ffe91fb911fa07e81e45fc6bbdffd5f83ffb978,0xe51228322901fc2a2901d806b9c0ca032f52dc240e24f8a81ae7149738197f9f85573fe07f81d807f819406d6240e24b9c0d7e4ae75ce297b5def7b0a0c7a18,0x18caf1733feccfa9cff39fe8657d8a686262cdee68ac7ac386c58f508cd8b1e959914a25555e2959073e24b9d738a532c148a8917c914a6142914b9ec28bdcae7,0x7db21a19a79c5becd35ad0a13f39fea381b14ec53b1ed3174c5fb0b302e227158b6cbf4d82f33e91f92ff25fc7d264d65965f849d845b05e46117d9d39f63d,0x330a2e2bfb265999becb161d64cb3fb35619ebc38f4b55fa71e9adaa5cd6d6b0c04d5d55b3fb0c08b5b669ad16d23d4d57e88da606418d1aafd59eb5ac6beaaf,0x5360afd1587843b15e1a933cc4cab230bde6962f5eda299e5776f6f6f9857e6084afcc14fe57e5084e7273c237e62bb959bfcdf9831273cdff76f98d647f0466,0x128529289b052429b057818695781859566144c4c8eac74944943172928a67830ea678e0ce7c41876b32a6794e20efc9525eca09a0a817c892898de7d5c21d,0x2433e3d83cbca1e3151ca1e5f60fba4165f25f85fc7cb68297895262a104c3c9deb94c44ae53bcc249261314261c42a4a66b9ae6a620473bcef5cab9490098a9,0x42853bc9609de62442853bd729df34870a62c42850a1548c8e14298611c2859a534a694d20a14c608e142850a142850b081ff1ff840ff0f96981660f25f05,0x1d0ae85742ba155ca8de572a949])) (by decide +kernel)) (A (f8 n29d8_1 (G 2617 n29g (Y n29j 573 4096 [0x6c53925191132026124c94990910103283aa104a7fabdafaeaa5d48887ad68441584f81f9ed2264479c3a9bcd5d90fce1d8afcff7b9946ee4a3a72569b9e03f4,0xe5935a9cb2cb2fbdcabbdfbdb3dcacf726064c0ca10140a6414cb20a79a62bcd379abb3cd09614de49a4a4264ac89bdac963273aa32435c537d8519192863aa,0x3a318f00ab17c8eef691dad99db1ce177ba4ee4cf577b68ec5fa3bf72caccb222110e5cb222110a6f606464c72ae28724422171737b7e596591949aef72cb2,0x3a913b9606489db457498315d255b966e89d926e89de30b3b32d3b63202ace57e247665c6477b67651064e30b18595661453a9dfb19799344a919d70abeeb5b1,0x191de6bf57b9ee422747d1d8368efc49e24e371b8dc616161616db0b35b235b226d2ee932564fa4ae9ad3526b43303e1ba26d0c6988ddd6e8dd2289d1aa764be,0x5ba37bbf64aa552b2257ea6fa6abdda4ab6c1a8cd25744af74e56704f09ef73dc9590756d4a999129dbc5613c27bdcf72113bf633632777ec95d08ddd631cac7,0x1d2ca04bfacdcd419d64da6d9a4da1cafd49d7f88f2f31b419a63f1278861d54eab07c8d6c8d6c9a5dd7155bc57f5fafafd72f6e9ad3526b43373e1ba11e9574,0x1aa5a7f59756d0b8d77555eed6d8df4aed8bb2792af31aecf1123aa632cf266652e5127c35abba8714f87a331250ef1e1524348d4231975a670418d6e74d6e9a,0x1562f91dded23b5b3299dd8aaed4abddee92b4abb8c555a55d8b5eda3b17f75dbdc7554441ff576ba9571eaac38a7c3aba5dd119199d9719191e9574d119d54e,0x7d6efd56957658aab4abb637ba3b86da3b87732b779bd6c6395f891dd8aa477eb7651461866655c53d5bb30c2ac74ea77ec67c64d12a46706afbad7074631e09,0x12e4dea62b4c65ff2525d3210e93fa633929fb0ae10c6ed8c13fd6c6fafd7d7eb7677d58ced380ab393a9dfb1a019342311bba76993b3d6253bae91dcdce477eb,0x116e35d3371aeda2b55775552beb5dd5533235d1646bb0ea2176481ea5c8714dec6631c974b950e29f0ce7868454b3b73e8768f0e56057758e92da55f30eeb26,0x48ddd6e8dd12e9d99a4e895783245b43553a67553b9ae92adcb3744eda9edd34f71d551107fd5ee7b9da55c7a5d6aec53d748c8cd0cb8c8c8f4aba688ecaa755,0x26885c18dbd310933b363560d0c9981d53999b93363615f9b5e24f10c3aa9d560f90e5672bfafd7d7eb6b646b64d2ee9469ad4ae9ad3526b43443e1ba11e9574,0x1706682733c340399c1b8333f398b40e633e3a4ba5c9b0b83d19d13393a2b83a338399340e6cda337266c58e49c47a7489e4e6574c6e58d899e933c325a9292,0x15d3908de72bf74f743a43b43452a5bcd08f4aba11bbaf3479a64c66f4efd24c4249f2b4458ad1072bc95b7e92a57e95d3f42689da153ca151791786844bb4b83,0x5355871f8f9a89f3c7e3f0c78fc3d23fa433a1d90fcf0fac9b32be1c9f4e5a672f50ec2a4e638fc331fb25743111ed583e4c95b015fd7ebebf59cac091e3c90e,0x3fc3f55fd0e62b990fe5768ac3b1090d3bba43ab2caf87a4ac3b12ba7eaffd13be786e59a6172c7f3c3938f0c734a269664e6a04d38c9e487e787271e1b963ab,0x30fe6aaf35164ea30e1f34d2acd248e69e4790a2c857f2c90d74587938eaf73e868ae8fe591fcba1a917f2a5cf1f487a55d0188c0ddd6b923e83a5cfd3d87fab,0x14bb5a518418d6b6cd35a535ad6b5a6aa418d6b5ad6ba2d6b5b1468d5b25f35b96f0d6af974db34d519a694d6b72da6b64b4d6c0f92b2be190eac3ab0eac9e1f,0x4e35734092921e4b436fe97cbe5f2f6d3ce1b7a44f3a82baf11e206dfcc3e4186deac030dbd2041061b7acc0c36f5c8ac96a1a18a2e2a1a19bdbe1a18ab0acda,0x277b0d0cac04b966d29a6b6418d765ad6b4ad1e57c8dbb9832437c2bba4ab19a7d2567b95fa35463749d9ff1df137803e0606f9c7803e0606f9c26e1ab1d1209,0x441bfeabe42a07e7b67b1522d894c88b10ea639a284879a1b18de0a134568f989dd12b49571514f55fa15b9e03e03cad0a38a6f3582569a51a7c35a53726f38a,0x129a9a8a6a6a2bccab3cecf36ff32ac29bf26f38a3593ec36aa4b00cfcc35a3e0a6fb0a2d5bca38eaac56f251ac197cbc4040d74ea84129fa10d5693c411ab5e1,0x713b7b7b537b51c5351d89da8ec4ed56351cd453537b514d4762739a8d78a96386afdaac6a29a8a6a39a9a9a8e6a6f6fc4ed456276a29a8a6a6f6a6f6afca6a,0x2ae475168d6cb69ecafabcabcaca8099fd4cfccfd05682b873f4c3a69d8d58a6cae9018c59b59a26574873d95d1589cac4e6084ab1bdbdbf13ccb313fb96276f,0xe9b669aa334d29ad6893f4d6cdcf6b429fb3de61cff4bccfb4d5d4d3f69d695300a147306bc62cc56944022b6cd74b2aca9ccae9958a1369ad2d1ae101aa7a,0x3615cf2b9e6d44731fe9e86798e1a18aee5434337b7c3431598acda1ab5a51e418d6b5ad29ad6b5ad36020c6b5ad6b5e96b5ad8a346ad10afcd6adcff0d6ad71,0x8f5dd61d30fd6ae4ca92474c694619498a863a6b0b87eb0e6336c238531a63198d347cc70cc614c614c63a6f4c6398fd4dd6033f2e7f5931726365327b07b07,0x4c71b46c6da5f1c6c3c6ca2af636f5326eb019ed95fd64c5c98de4c9ec1db6612c31fe9ebe531f593759cbf3c3eb262d132736629bac142f5874d6170f60f27,0x6ae7fb5ded77b67b67ac060420dacfb964067f5b2e7f5ac4d63964b461971b39b0bd8f60ef8ceb0b8bdd898da8d83e49ab982af8ebac38d2cb78e5dfa798d0cf,0xe4c0cbb2bfd0a05320a659052b9f1d844d5155c51691b0a36926d06b8a4085e15572a492e433ccc4b78fc2aaee157a6dc7855573e111b7b67a21eb01af8c207,0x35ded77b96567b67b911089930181911088dededf917bf4dacfb957148922110b8b9bdbf2cb2cb2c8dbcd77b965965935f9cb2cb2fbdcabbdfbdb3dcacf428c0,0x1563c8ef3591ded9d949186396ec75639bb1566e84dc494ecf149e11762f91dded23b5643b634d2ad2aee692bfb1fa193ba3918195f75b00f76f6230bd5f772,0x1fc7842b92f879262bcb4c1e4f95de9e3a634547573482ee7d374b41e41f43f52385d1368634c46ee85d02e9fabcb2cf4921ffd13bc616766e676c642559ba9,0x357d56c056fa7fb969ee9ec9ee87f06bb2d08f4aba11bbb08d32d3d4ae9ee89d81f22657c9c6e371b8c2c2c2c2db6160a1640a1644d578d0f8b1b91f42feaf8c,0x5dee93b16fb1fd193bbf6763918195f75b04e846eefb27b0cf6afb560f93d57eabfafd510f758af2ca41eb889258bb62118d22af72fa4f55d749f2bb2afaaec,0xe846eec3b995e657f5fae6aaef37ad8c72b1e4779ac8efd6eca4cc33057995e0af32b1d58e72a55a755fc94ecf189e1977f5faab214ceec7adda55dd8ef0cf,0x55f8ab38527046c57f5faab19ab62bb161c39f5a76c57867d83892efd15cd86e7d3ae7e88159102ba1fd940aba2b86847a55eeba2ba3da1eeb611c34c1d15,0x12377607c9795f217a1aa8e46a9c093803560f90c88ab3842ad02bf53863f58b9f9aa9ac1c0e0ce1214a15b40ac8a94705d5b4e9869c0e50e8dfcab580362be9,0x75421b9f4519a3621104a798ff31bb637ad8df5fafafd6eca54fd5db1875639cb1569dc9d9eb96304f09ef73dced2aeff77a2a77ebb637d8ff0c9a11bbad8674,0x354723aa4647561d442ec903eee721c5379c09380253198c52c755a5994749cac9bd7bc947167deb49699d64c5c9bd4c50ec6603251c79f53210e9388081fe9,0xd5d3447548c8d74eaa8883e483ddc5cf5d7b8e24fafd670e7d63b8f4ba3d51eaae8e5cbac0a5810aec1f07de9f5576cf58feb5d1ea91919ff1719191e957423,0x1d0ed373e8768f1000a9673c6b9898aa7554466ae35d1e18bb9975ee3893eb5dd41faaabbaaabba2e5d78bb07c1ead45757575775548c8cffcb8c8c1aa91e9547,0x1d34a335a35004831ad6bb81f21d240f90e861d54e30d53aa9c596331830ace569d64e08e8ad3c78f1e379deb7ac092876b2b1d8dff660856523b0211de37ee7,0x123d2ae846468045c646711d52323ab405cafd78935773d433554e3897a9398c9d0c1c9d84e0cb5a535ab329a568a5823e8ed6d63bd868656625cb3695395ed,0x47907d100c8e17423d2ae846eef174387d3f57334ff498f71ce35d917575119975ee38a3eb5dd2ebc7907ae9cb0e576cf5d8ba3faecf575acbb07c1ebababa88,0x321d0c3aa9c69ab07c8185672bfafd53b4d57b8e14ab78f241d4b38790e5de2ab0a187922a581322a1ff9262b9927ead59cd51d5b029aa3ab78ac70bb9f43b4,0x17bd7bdb3d7bd60717d3a11fbc14fde0a434314f0af10c0c6b5ad6b5a7224e40b5ad6b5ad6b65e51cf0a86860a155e8cbda569ad6b5010831ad6b5ad6b5ad6c0f,0x4e560573c557662ac28e60e6f61077172ae1d4b387ae54b27170fc56f6f1e455ec23f4bf172faba62898a3eae55f23971705a037b7a8c84659643d742101485,0x6455eb018cdec057f49310927cad1162b441bc14aa75bd3ad518afdd3dd042410d1018ea84043423d2ae846eeb629d69a10d3f4ae85689df4899177b5ca2cae,0x918ee31c8d02485788c8d748ea9191d51de2378723feae88ff23d55f64ae86223dab07c9eb0108c057f5faa21ee39a2952829214b9066aa4d2eac99d21349d,0x183d1ccd54441ee3442220f71aebb55dcd0e8529c63900771aa611d742c3ade88397fabfc22afce39956638feab7a7d5b2aeaaee955d554422146556f6f23119f,0xfeaff87eabfa1cc57321fcaef4f8762121ee92b6a121e92b0d462bdcfa1da393e4727e88145c9e373c813487a55d08ddd6c63ad34373f4fd2ba7fa6908e3919f,0x2f20590af3b170b79bde6c723bb28761d47ef6947ef69440f90e8643ab0eac3ab0c585858593b8c387ce70aba0502429820c727c90cae8aeaca187a87f42dec3,0xe62b35851cf9b19b31414e808e53c532540ea0803bc39717056f6f1cd88fa395f8fc67e14e5f9e98a2628f9e9797172f94797b7b7a8c1dbdbe3e7c7cf287787,0x1913223ce1d4de6aec87e70ec57e672b60300e3bc2c057ee4a1420208307542094ff44340cfa246ad906cabf73e901fa149f3d3e7b7971560bb1e29bdbde29e,0x3a4bf8f7c7b6420eb0e5841c54506ad6b5ad41920c6b5ad6b5ad6b71310ab0a6f395815de35525b35987467c14df614de7444a68b957d981584be5edf240fcf6,0xe5958db32cbc113c14d2b2cbc113c37b7f19ffb146e596596590d5b148a45328a20d1aef629148a45229148a35ad6b61a19ad86862ac28e88e9ad6b5ad6b78c,0x4b8b8b8bb08738e0b8b8b8e7897b0b8bbdb3eb0ba659f585c5dab3db0eb0ab0ab0bbf2e2e2e1c0e106ca967772e2e4c260e4c6126176acfecd59fe5ff86d778,0xb7b79d402bbc19ff8e0e5fbf39ce7fbf7961d61dc5a01cadea30e6f6fee50e07083854b1c7704021be636493bb82308081a8206b30b8b8b8b8b8b8b8b930082e,0x74d5b03a695a694d29ad6b5ad6b5a535ad6b5a83a418d6b5ad0b19a6b5a24fd35ad695ddbfb94980414dedf30afcacc56638affb8e0afca6ccc3a61ce7611e3c,0x5ad86d939c91d35b1fd47f5e7d47d078f86c7e1c7e3f0e3f278fc9363fa87a87966c7db1f6c7e1a19bdbe1a19bdbdbe1a19bdbda569b146c58cf0d68857e6b6c,0x16e4d4bb629e3cfe3cf643b21f9e1f9e4e743b21f9e1f9e4f27d43fdb0fd6c3cb033cfa8725f6bcfa87c33f66a1ea1af9750f50ca87a8618ac36b7ced6f9e1d9a,0x29631ad6b4299656659782278cb2f044f0dedfa6fdee55defded9ee567b930326064d8a052800cae0659ab34568ad653d6e5148a651442235dec5229148a4532,0x55f75b28e9ec3645dec3431cac086862ac2ac346ad8a35b4bc35b9633e6b6cd357cba695a69cd96b428d6b5b635ad69c996b5ad6b508c831ad6b5b24fd35ad,0x76d93b3a92c6ae91d9d5191ded9db1b7b591de7b48ed3fced8ba0bbfdd94e186396ecc389d41766345598c93f22aceecabfb213193bbe919f60919daf6a4680f,0x1aef64f95d9ea6602bcb290a74d711244d578d0f8b274c6cfb08e322992bf74f74f64f7442735d9689b431a623777d56bdac534b079689d6cb3ee996955cb7684,0x177ebbfdde99eefd7653c618b2e55b7bb4e1277c5d9891395fd90a8c9ddfb3bfb3bf48d0d95f75b30e9ec9ec9c6e371b8c2c2c2c2db616f72ded7ef64f55b9d,0x6369236d10acbe38da36d08f4abddfb3b8db47e23dd6cd31b691b46da55f3b3cd5a102784f427ad09eb16fafd53fca67762abb7793b3d9253bae91dcdce477eb,0x307c85de7f5fad956c5760bbd7679d8aec3b3362b7c7f53b4322111162bb15e99f65877e65de7214f97c6f8df1c85cbab306c569c46c2e7661e4ec8abf3d3cf4,0x298aecad594cb2c55bb4d22728559bf9d254c4c9bb1566e863da3d90b0c7b099e2f6df2f68f5ec267e8cee84cfd40c97eb2cee9b38899fe720cb279d5b2ae255,0x1923d931bcfaa5766ae64cb8e54349d91548691e491a4a97a2a9a461c3f60ec0ab3252f0ea0c347b3383eb2ce0ef4f8549529a46266690d21a44884fcc95018f6,0x25785668a6993833a316262a5667e665f928dc472534715407b8ab4ed2ed242d3da5773daf5155f947f62356cf3773cbd8ae49289949e212a4bd941589502f,0x4acca3261c3e76c4edcab50e360603161561e59b0a32b26584ca8e93ad3c427584eb4ab3263e99196b6b1e39f6180e7f66739e41f0de5c537b8828e889509ed2,0x2b3653509c2138c509c6ea773e8f73d17497490b8ae93ee6d731f73043dcd30da05f737119281ec56843da46c573d9b1592c1811e3555cd2b9c5317b92973ae7,0x32285646fe355ccb9e5314997289498ba1c3f60ee0abb159d99b10961e61b0a395bdacacea4b1bbae976673a857f6f2e35f2e20f109d29359278e4a88ae915e9,0x2b3a76c9aa64e70c559971579a98813eb277a73557b9f4819fd05f25eda2179bd85ea344da18d311bbb4b2bcb5ed334b53f81296d262be0478f478ef6d1dc0f,0x78d5572ca6e371943cc387ced0ab16165098cd59e6933510cc9c992198ae62854ea8abe79e2fe79f210131999ab35a24844f209d1992f6201d0991315f15d,0xc0f9142b217c1])) (by decide +kernel)) (f8 n29d8_2 (G 2617 n29g (Y n29j 573 4096 [0x4a2737941e6950f3b576aed4a24327964a78a8c9009cdecd99bce7ce632d26224f249b992a8cfa33caccf66790c0939e679d9bddb3287fb2f286d12f287b328,0x13333d5496176c211bce20ab4eb7e8a1d5fba7ba084821a2189d5080bd08f4aba11bbbfa5742b44eb69117a0b10d0a633d8cf2b314de7945bde29e289389e61,0x3a55d08dddfd5e5ac6b4928023fe89d6d322f417634f64ae86223dab07c992b6004f09ef75884f5fa72a1180afe9262124f95a22c568880f5792b3958121521,0x13d33eab92fb5b49315e5a61ea193e56884ed95603d5972bb073d2364854a4cccf5b49617475614ef1d5a76692ccefdd257b9f48c574b1258d10cceb6b02f423,0x508a935462bdcfa1da5892c6886875b5817a11e95741695d05e89dfd2ba7fa275b50eb4d58d207c8855f0cb2ad9560f90b959df604f09ef758aecf5fb67eaff,0x1ab07c85c72b7962bf1219ab3393c2b76b56c57655b0afdb3f5784f55fd24c57324f95a22c5765580f56d4aa5ec90a988335b49ab0bab4e6c275358aa4d389295,0x4ef05c5de05d9e2c796783333f0ed4bac692f668a9c8335b032c59a5a836349ac747126cd25ec78b1a4353adac0bd0bd59a17a17a6d53a6d8d40f90e865956c,0x1d3243835d905329ee59488f3eb8e22495d62ed9ee4df63198c18cbc7b5ded9ed9ebe9e77ac0c8eae5d76ed3b40f55fb921b9aef61e79dee9ee5a7a14a07b678,0x122171765965965965921c9aef72cb2cb2ffdcb2ffd479ffd7495c44865956cf6c6331bdc9bec51e3ffb78ae5e3daef6cf6cf5af2cbfca657500290f3fff74f72,0x1dcfa59a46d246da21d17c71b7fa43d2ae846eed895d3fd13adac7fd3f8db42b222113dc8e56f6b6b3da2558565911088a3e4acb2cb2cb2395adacacb2ae9844,0x1c4fd207c964888870ec3ab0eac9ec5760b0b0b590e1fb15fb0ec57643f55fd0ec57321fcaec8762121faaffb1085c5485504e77c72435d870f8b274787a8762b,0x1ab62bb2a9d5957dd085afe549b55e73853e439747563b78ead3afa796ba602bdcfa7fa627c989fa21d90a7e27ffa11e9574fc8dff77f4ae9fe89d2c57fd3f,0x7443c21298f3ffd08f4aba11bbbfa574ff44eb6b9d69ac79fa40f93f867f551107c857eaff2827cc5733ea9de6abdc76a559ca9dfcb5f55fd24c57324f95a7e9,0x3f54f0355ee3b62afd0c15fab833ff3df3ffaafe9262b9927cad3ecd5b15d954eb0ab6a546a54855241812926975694e909a4ea75bdaa315ee7d3fd02524094,0x7f29a956861adadfa7893b72568abc57d0c35b5bff61a193f0971d696b5a569ad6b5b8cb74d68ab5a350f4831ad6c0f93f867f551107c8182bf57f8618df5,0x4e569ae4a38a38a2ad3a3a6e9a00eaf73e9fe9624b1a21f1d6d63fd08f4aba7eae669fe9315fe95d3fd13adb07fd3fb1a650ad4ebc49a6aafd433554f7897c9,0x41162640f93f9111643a8883e4b0afd5fe558aff9262b9927eaddad5b15d956c2b397f57dfd57f49315cc93e5688f55d95603d597213b952155139f5b4872ed8,0x7d23d2e9191d56da3e91e447677b2c585cbe24ba659fd9dec4c021da9758b3bd9f955939f5b610bac1c9bc4e37a3677b2c7f63f43f3adac7fdcba626130db27f,0x1ae71fd56cabed5b2afb572aac0ab07c1f0eaea23daa88447b57dc8f8ce4e32ac35c4471d8bb66aa8f14caac3a88f48fd23f5c7e91a209aec88c8d748fdaba23,0x1cb2397222111bdbec2b4729cb9643e5957156922110b8b828fa7fa14c9bdbf2cb2c910cd77b96596414c829964db672cb271fb07d9ed5caac1ee3f72f9c7ed5,0x178f21a19521a4a9499fa2b4d6e19fac33da976b5ad6b5ab585ad6b5a72a5ad6b5a888418d6b64b4d6b72cd6b5ad68532cb2b3222113dcbef72aef7ef6cf72b3d,0xb7b7e4c06064d8a052800cae0659ab35948a05228568a8a45328a2241aef629148a64dc9b148a25db14868678f21a19a356c51b96f0d6c97cd6d8d6dbcfb79ed,0x2c086862ac28ef895a6b7454d6851ad6b6cd35ad6b4e58e9ad6b5124831ad6c93f4d6b7467f4d6b5ad6e596597822031bf7b9577bf7b67b959ee591cb9782278,0x16f6f3ca3637e595715712211029080a645c5cdedf9659648966bbdcb20a6414cb2cb26dc3965943645dec343346ad8a35b4bc35a633ff35b669abd87418394e,0x16f2af3aad15a2b47404a1fee7b721fb9f1fec5594fec563e202089875420352b4dba443dcb2cbef72aef7ecb2b32221132b3db3dcb2397222113d394e5c8e5,0x1efdc5cc5ccb9adafbf7ee082d4ac454ad8e22be71c567151c57cedf0da53619f813f125060e56b6b303c4c2bc558756195615643ab0eab7b7b79e59b1bdbcb5,0x7e6b6b7c5cd6d65c5cd7a6bf6c2e6bb1aec00f00f2e2ac6b14d65c5cd6d6b3b3ecfb97176ac6b69aec2e6b3597263bf72e2e78f0bb4d6d6d1735b5d9dfba269,0x16b43b0a87e787e793c9f567f0f50ec2e29adac579c11dfcf0cba19d273ac8fea1ff0f51f2a3ed71fffcffc7d138ffde3f0e3f1f871f93c7fbc7d311f2e6b2e,0x9540eed6b34ad35e53c0d513cf71a8b9e86ad7a2b4356ccd1735d9e7fa1ff0fef395e76bf3a8cf9743b21950d810cab0a87635950fcf0fcf0fd87fc32a1d927,0x4aefdd30356f7fbc35bef05786bf167ed6b1ad7c8fe535b595e003fff072b58a6b2c54b529acd67ac4af1d995e0a2db251e096b59a72b5ada56a678ca0312e97,0x7b9cba6b29af455f860a6b358f5c95d9f6657e516e128f0ce9bdaf4d67610a6b358e2bf0477c23c78de381ab5b5b5dca6b35bf2bbf74503dfb8b98b9fed66b,0x2535b58afc11df085cf1bc70356b6b650a6b6b2bbf74513dfb8b98b9d8d66b2bbf74c776b77f9adadf7729acd6fcab3f6b58d6be67f2fa25359acbde4a00f00f,0x410d6eff35b5befca6b6b2980ded763587cffc3e7feded66b297c09401e01f67f61cb63594d7a67ffa67ff614d66bb0f6495d9f6657e55853dcf28d6d359d84,0x4a6afda9a9aa63577ee6007bafa14c02031dcf7ca6010182dd2183c627771c158139c29f84e2f178b067f7ef89ffe27fe8a4429f89fdd30984c261b78fe08c4f,0x7fbc54afcafda9abf0c7f89fb32b1394182831fb5359abf1c37b5354cc4ed5fe276a39a8e6a29a870d4d6d5fb535357ed5fe27fda914cffdda85cdabf6a6b6a,0x4757b23c90f2439fb91d5a4ab41b03d83fe27ea47ed9e66e4cd8b6cfcc3fed4d66a833ff6b7f89daf13ff89da9abfc4e60a7f5ced66b7fdda9abfc4e01ffe27,0x830f98974e63fc2383030e9ec7316f1cc7f64fe89ad91d0048526e214fe48ea9e473ff2399b93363987cc808732c295862b065610b2a3a291450280650009fc1,0x19292921e4a48755023931cce48ee0f41500cafc89e01b4ffa7678dbf957893b1f5826c1c7e3472e66fb3387ee7e381243d93c7b27d93cbeca3a940227fa4706,0x9a314ce28204fd89c09292f11e21797ef11e23c47c4d1d893005dc7e920692066253f384be5c00a0a7e9206920640e3f384dc40c2009188e82c504c8e36fe,0x138bf0a3b962c2c4c544c9301415281e53dc9701412281a4d709239245282e5050af2aa892c12c50584099d14d828224fe49b095e55e55e555d256e589cb069,0x41a9c2216601a21e2b6d060b2beb2a720d14192f09bcf157978a8bc5843d05595f7f679d33feccf9c515feaae1a763db14d83cfa68a62cdee688fe0fafb3d95,0x1e39f9b331cfb160d74924142d28304d589381178bd034a06155525846c586122c224cf8a6c9cd98fec9fd1330265e4c6098b944428584fd49fa1f5e648bed3,0x2c8058fca8a1cc4c273215942a2a0c730bc5e85250a0e6cd62c2181b19b3194932824a0493ca28942e284e509898f931e263a4c70c90be4a490bc8bd094a121,0xca57e6f9404bd63eb0f2129fa515927800e86c47fa49d9038fcab04726399f9761c6dfc9ca5e4472f1fb9fa74a79674a748bf4d8478361908b2092ef3605e2f,0x100ab25158509a01847f8595f5390a719449286e4fe0fb273fe939ff1347b24c07cedf3c4c45e019be927a4a49e4f82f13790a4a141d455e44ff913de5457e,0x7da70da980cde9319890e4e6850da2009f262b6d0aca151d45737ae95e0267fd99f5456ce7faa0069d8f6c534273e99cf26336e92494383e8027130da1b2079,0x192ccf4969118a229ccf66d1759b19b366d326164b39b3450a13d13d1668b3666d9f1692f1689c8bda4112e68b0ce9858e6ed9facdacd16640439bd01673f245,0x45e6639f6dc284f44f66e39f1668b35343036336688928a26189c2732ec8245c35539b3459a240b39ac22d8cd0b344f213c89c7673368998c59b4890621b7a92,0x5130a16965682ba6574cafe83450649c6ae744e846a82e5058a0a14133a2c43a6183a4db3a4013138c95f1668899cc59a244b31668a49e9289128bd122ef6f53,0x3a153dae689fddae7dce2bffb06065150eac6994cb2a12ff25fc7f66a3fb2792f03dd934e651a247a759b487850f4a8b15153fa299fd0e0a839ee86c53e89719,0x1cd17789ceee66d4562cd166890e4e685fc4f459a2cc6c04ecd166890709c6bc62fd14cff11c4ea7ba0a970e2c52730c93a166655f67fe7009d89c0fc6deb915,0x7319cf8a515ff344e73e244ffe2ef11831cd633668b344cac7332a9])) (by decide +kernel))))
  have e8 : 167 = n29d8.length:=by decide +kernel
  have f9:=S n29cfg (nx:=n29x8) q8 e8 rfl
  have q9 : L n29T 9 n29d9:=(f9 n29d9 (G 2617 n29g (Y n29j 573 4096 [0x713ffc4ffc90c853f13fba6130984c493ff04627ccac6719fb9dfdb4bffc57f73bf9b69e32c7f638ce33f2c63c666ff3719c67e24fe30eb07fc93ffac67f60ff,0x4934946ac4a23d3f95892b8cfec195fb9ff81b1560ffefdc8fcf72e8298041731ee482530082e5247c49089201e338c3b8cff8c1c3691ce14fc27178bc51fbf7,0x12bf246273d99f8424727125939bc92895dcab33ffb33ff24e3667b7cfffb82010df30e50fe086f9f33036cc539d2abe7fe5f3ca73bf9b612ac7f60a2453f9ccf,0x39692cb5a9f259692cb659b49b4b2cda596cb65b2d96cb65b2cef9f25259625132596929292cb658aeedfdca4c020924e62b31449a5be615f944904a24c2577,0xe585c959242f2d612a12ed260a4c0497d924624bc496897d125324b8496492b16d225d24b04bf0929130225fc495497c925b24ae77cbbe5df2ef964b2d259692,0x36072602393191ec9856615b2c0bb02c998eb6b02d965ccb33166674045998bb0666e66cb161691b2c59242f2d66585c9589f9f62c2bf3633599ac58b17cb607,0x6c653f35901f62c1a81b162c2b2362c599617256490bcb17262a98a9717170bb05d848e4994d82ccccc5d8b05c4c46c5839321b0592913333d6c2ec1309b162c,0x247c49b4d82c94c9999eb61762c171359b04d2736626a366f4b7a5658176059371d6d605b2cb996662ccce848b331760ccdc8d962c2d33658b2485e5accb0b92,0x5ced71036f7df3ec5857c4acdee62ac7a69c6c58f4ad0d8b1edccff6c1fb60fd0fcff6c3c54f15b2c585c4d84b85d82ec24839ac1666662ddabb576b9acb162c,0x1332ab8ab16144ea6c1399f48fc93b92763ed712a13333d6d5d60bac13916f274396562bac7a4f075b5817e8bf6cf45fac03a222fd1763db99f63da06d5ce77d,0x4ee335252462af196d65b2c5127c4968d449421b1ab05104a00e946141128131f9f9b596cb662ba92d49491eb9d6582844f4bc0d8b2c5963dae176571cac0ae,0x1f1989a4e62853a4ba5c954830c540c2603a283398c20e6cda282250252e973157831568a2898ab315707a707a707a707a707a3a33a6e62ba35a2711e9d16a1,0x173ba73ae76b15f158ae8d3cd963562ce3345504acdacc5719aac6719a127893f8cd583d583b06bd2d2f4b4a5f83bc13917850e7c58aac55e333c2863e2c5562a,0x16078d515e0ab0a2913c67187719ae32284ac41814f0659a3373a2b452062914c4ff189fa293214fc4f01a8db5668434568e90e9b89fa127f19e885442bc678,0x25044a04bccfcc3a8c518a31461e9e39e9e396c93d3c2e785061c187061c1873a523850b9e3c90f961e487cb423c577a4e67db0ce4d9ef87c767831a2729491,0x11ca8c85257214f4f1cca88e542472822502730f98a98e633e267e4cf099e9e3072d725aa4a94951129b23c90f961f2c3c90e6684cccd81ec150129a23fccf,0x2655f088dbdb3d10f58074c4ef4e127fb60fd5e97b60fd127fb773bb9ddceee64e84bc8952129f23e6b9a8f98928e629e23e6b9a8e624731351cc53a4a709481,0xfbc61c55c4ab49d5c4b054b3842b5c717715bc75e9719ed62b5ce77d73b5c215f4cc8d963db161a11f4a2c959bdcc514d9f649fc61d964bcb5cbcbe96e15e5,0x8be7945e5ba67967b5178bc5f7b0bef617dec2fbda485f969ed72d7b4920519217e5af63a722fbd85f3dadede91322ef6b9f1d95c72b02bb545571561455878c,0x20b3f366de958b0522490095d12ac22f25937b5ed3ca2f32c24c46c5834426864a149849cd98a7494e128024fe49f093d92cd25724a6894c980f80f80f80f9e5,0x360bccd835f26bc45f7b5ec2f31c398930e62b8256e45f7b5ec2fcd9ac582bd36336627e24fa491492212d625764ad895a992929e517e5af6cb658af0ded242f,0x94316f29e3c67a61e4c3896792c225367dcb2333eb8ccff4b7c999f9f3c07b1b7b67a21eb02c1fa30afb60fd399fe9d4186dec36cf9fee7b67b67b67b13a9,0x3e926928b10e62abb5455718992ac28ae095b9185737be33f5ce77d73b5ce33fe98b1b2c7b62c2b63efee649a5804824b0cfb5c4b466e7373333eb8cb8971a31,0xa5cad12d90613983098ce8d20e6f99facdacc5662a6398ad25f378cda2e024e799ed3da7b5259a4b596d496b2d9b2da7b4568ea4e9b982844c8bbdae7c765766,0x970b79bde3aa2f287b3282bc1de0a785782078cda24f2566d16712a4b596cb66f196d494966f19b44e06c66cd9b46d04d9ce6ccdedfe1e2bc1598acd99e6795a,0x1b0a6f6f78a7b302cf2b3159ac2bd36336628908968929e25c24027378a38e6cc56628aace6b05d63337e62994f653caccf6678b84939e676927b2c549159676,0x1927eac1eab19ab0758cb07a1a8d5ae7e1ae7a2e22d733b9e351a8d46a353ab3a69dcfd1538ace2a566289409598a2d0254915967b2c5493c5171560bb1ecdbd2,0xf839fc66320247a759b458e4b2098f131d3f96c1fcb0cf839fc18a126d25a24ae8f18bd2d719ae33f2ae255a52e4ba418d73061321d1a51d1859d15199279d69,0x7f2bb959bfcdf9719273cdff704021be61d61fc119a671924ffdb4897cb697873bafc574e77f1573be3ff1ff8b04f24b90eac68db89b7927724ec7f37f3f9b51,0x1371398dc0e62bb949804661854acc56628b10e66f9857e5662b314a13b31598a2b02714912bf2d83f95f92f139c9cf084ca4e34b2737e6fdcffb065606c5583,0x131524dc4b8496e929324864b8896e128f24a264a48b6c96d133124cc4e1c9c0128a261a4b8096c9cdfb9955f3ff73a517cf29cefe577289e8e6b19b31598a,0x199f44f99f99f27825ea4e289c312713252470a4c7c92712e325be4c60c94916f1])) (by decide +kernel))
  have e9 : 17 = n29d9.length:=by decide +kernel
  have f10:=S n29cfg (nx:=n29x9) q9 e9 rfl
  have q10 : L n29T 10 n29d10:=(f10 n29d10 (U 1024 51 [0x2b0b6529064a91e448f64b9182d8fc2b0accc0b6549025a95a43946499142208822088cc0b4cc0b64d3302c0b42d0b42b0b42b0b42b0b42b9842d0ac2d0b02b,0x250942509490a4f976590b42b0ac2d94e3e932480b42b]) (by decide +kernel))
  exact hh6 n29B q10 (by decide +kernel)

def raw : Nat:=18212830125215435707
def wit : Circuit:=⟨[⟨.or,[3,2]⟩,⟨.and,[6,1]⟩,⟨.or,[4,0]⟩,⟨.and,[8,7]⟩,⟨.not,[8]⟩,⟨.and,[10,1]⟩,⟨.or,[11,5]⟩,⟨.and,[3,2]⟩,⟨.or,[13,12]⟩,⟨.and,[13,12]⟩,⟨.not,[14]⟩,⟨.or,[16,15]⟩,⟨.or,[17,9]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh72 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=n29T) (V:=13) (p0:=0) (p1:=2) (p2:=3) (p3:=35)
    (by decide +kernel) (by decide +kernel) n29B n29L h hlt
end PEqualNP.Outside.V_meta_128514__k13

theorem PEqualNP.Outside.V_meta_128514__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212830125215435707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212830125215435707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128514__k13.upper, PEqualNP.Outside.V_meta_128514__k13.lower⟩
