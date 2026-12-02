import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128491__k13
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
def Wd : Index Nat:=(IB 135 (IB 67 (IB 33 (IB 16 (IB 8 (IL [0x55445544,0xccc00000ccc,0x444400004444,0x4444cccccccc,0x550000005500,0x5500ff00ff00,0x555500000000,0xcc000000cc00]) (IL [0xcccc00000000,0xcccc0000cccc,0xf0000000f000,0xff0000000000,0xff000000ff00,0xffff00000000,0x44004444444444,0xaa00aa00aa00aa])) (IB 8 (IL [0xcc00cc00cc00cc,0xcc00cccccccccc,0xf000f000f000f0,0xfc00fc00fc00fc,0xff00aa00ff00aa,0xff00aaffffaaaa,0xff00ff00000000,0xffff0000ffff00]) (IB 4 (IL [0x300030003000300,0x444044404440444,0x500050005000500,0x544054405440544]) (IL [0xa000a000a000a00,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa,0xc0c0c0c0c0c0c0c,0xccc08880ccc0888])))) (IB 17 (IB 8 (IL [0xccc0ccc00000000,0xccc0ccc0ccc0ccc,0xccc0ccccccccccc,0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xfcc0fcc0fcc0fcc]) (IB 4 (IL [0xfff0aaa0fff0aaa,0xfff0fff00000000,0x1010101010101010,0x1100110011001100]) (IL [0x2222222222222222,0x2a2a2a2a2a2a2a2a,0x3030303030303030,0x3232323232323232,0x3300330033003300]))) (IB 8 (IL [0x33003300ff00ff00,0x3322332233223322,0x3330333033303330,0x3333222233332222,0x33332222ffffaaaa,0x3333333300000000,0x3333444433334444,0x3333666633336666]) (IB 4 (IL [0x3333777700000000,0x3fcc3fcc3fcc3fcc,0x4400440044004400,0x44004400ff00ff00]) (IL [0x4444444400000000,0x4444444444444444,0x44cc44cc00cc00cc,0x4c4c4c4c0c0c0c0c,0x5000500050005000]))))) (IB 34 (IB 17 (IB 8 (IL [0x5050505050505050,0x5454545454545454,0x5500550055005500,0x5511551100000000,0x5544554400000000,0x5544554455445544,0x5550555055505550,0x5555000055550000]) (IB 4 (IL [0x5555110055555500,0x5555444400000000,0x5555444455550000,0x5555444455554444]) (IL [0x5555550055555500,0x5555555500000000,0x5dcc5dcc5dcc5dcc,0x5f005f000f000f00,0x5f005f005f005f00]))) (IB 8 (IL [0x5f4c5f4c0f0c0f0c,0x5fff5faa5fff5faa,0x7030703070307030,0x7702770277027702,0x7733773300000000,0x77553300ff55ff00,0x8888888888888888,0x88888888cccccccc]) (IB 4 (IL [0x88aa88aa88aa88aa,0x88cc88cc00000000,0x88cc88cc88cc88cc,0x8a8a8a8a8a8a8a8a]) (IL [0x8ccc8ccc8ccc8ccc,0xa000a000f000f000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0f0f0f0f0,0xa0a0b0b0f0f0f0f0])))) (IB 17 (IB 8 (IL [0xa0aaa0aaa0aaa0aa,0xa0b0a0b0f0f0f0f0,0xa0eca0ecf0fcf0fc,0xa0f0a0f0a0f0a0f0,0xa2a2a2a2a2a2a2a2,0xa888a888a888a888,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00]) (IB 4 (IL [0xaa00aa00ff00ff00,0xaa00bb00ff00ff00,0xaaa0aaa0aaa0aaa0,0xaaaaaaaaaaaaaaaa]) (IL [0xaaeeaaeeaaeeaaee,0xaaeeaaeeeeeeeeee,0xaafaaafaaafaaafa,0xaafeaafeaafeaafe,0xaaffaaaaaaffaaaa]))) (IB 8 (IL [0xaaffaaff00000000,0xaaffaaffaaaaaaaa,0xabaaabaaabaaabaa,0xaeeeaeeeaeeeaeee,0xafaaafaaafaaafaa,0xafffaaaaafffaaaa,0xb0b0b0b0b0b0b0b0,0xb0b0b0b0f0f0f0f0]) (IB 4 (IL [0xbabababababababa,0xbb00bb00bb00bb00,0xbb00bb00ff00ff00,0xbb88bb88ffccffcc]) (IL [0xbbaabbaabbaabbaa,0xbbaabbaaffaaffaa,0xbbbabbbabbbabbba,0xbbbbbbbb00000000,0xbbbbbbbbaaaaaaaa])))))) (IB 67 (IB 33 (IB 16 (IB 8 (IL [0xc000c000c000c000,0xc000c444c000c444,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0f0f0f0f0,0xcc00cc0000000000,0xcc00cc00cc00cc00,0xcccc00cccccccccc,0xcccc0ccccccc0ccc]) (IL [0xcccc4444cccc0000,0xcccc888800000000,0xcccc8888cccc8888,0xcccc8888cccccccc,0xcccc8888ffffaaaa,0xcccc88cc00cc00cc,0xcccc88cccccc88cc,0xcccccccc00000000])) (IB 8 (IL [0xcccccccccccccccc,0xccccddcc00005500,0xccccddccccccddcc,0xccccddccffccffcc,0xccccdddd00000000,0xccccffccccccffcc,0xcceecceecceeccee,0xccfcccfcccfcccfc]) (IB 4 (IL [0xccff88aa00ff00aa,0xccff88aaccff88aa,0xccffccff00000000,0xccffffccccffffcc]) (IL [0xcfcccfcccfcccfcc,0xdcdcdcdcdcdcdcdc,0xddccddcc55005500,0xddccddccddccddcc,0xe0e0e0e0e0e0e0e0])))) (IB 17 (IB 8 (IL [0xe0f0e0f0e0f0e0f0,0xeaeaeaeaeaeaeaea,0xecececececececec,0xececececfcfcfcfc,0xee00ee00ee00ee00,0xeeeceeeceeeceeec,0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa]) (IB 4 (IL [0xeeeeeeeeeeeeeeee,0xf000f00000000000,0xf000f000f000f000,0xf000f000f0f0f0f0]) (IL [0xf000f050f000f050,0xf030f030f030f030,0xf050f050f050f050,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0]))) (IB 8 (IL [0xf0f0a0a0f0f0f0f0,0xf0f0f000f0f0f000,0xf0f0f0a0f0f0f0a0,0xf0f0f0f0f0f0f0f0,0xf0f0fff0f0f0fff0,0xf0fffff0f0fffff0,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300]) (IB 4 (IL [0xf333a222f333a222,0xf333f33300000000,0xf333f777f000f000,0xf3f0f3f0f3f0f3f0]) (IL [0xf444f444f000f000,0xf444f444f444f444,0xf500f500f500f500,0xf544f544f000f000,0xf555f555f000f000]))))) (IB 34 (IB 17 (IB 8 (IL [0xf5f0f5f0f5f0f5f0,0xfa00fa00fa00fa00,0xfaaafaaafaaafaaa,0xfaf0faf0faf0faf0,0xfafafafafafafafa,0xfc00fc00fc00fc00,0xfcccf88800000000,0xfcccf888fcccf888]) (IB 4 (IL [0xfcccfcccf000f000,0xfcccfcccfcccfccc,0xfcfcfcfcfcfcfcfc,0xfcfcfffcfcfcfffc]) (IL [0xfefefefefefefefe,0xff000000ff000000,0xff00aa00ff00aa00,0xff00ff0000000000,0xff00ff00ff00ff00]))) (IB 8 (IL [0xff00ff5500000000,0xff0aff0aff0aff0a,0xff33ff3300000000,0xff44ff4444444444,0xff4cff4cff0cff0c,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa]) (IB 4 (IL [0xffccffcc00000000,0xffccffccffccffcc,0xffeeffeeaaaaaaaa,0xfff0fff0fff0fff0]) (IL [0xfffcfffcfffcfffc,0xffff0000ffff0000,0xffff00ccffffcccc,0xffff0cccffff0ccc,0xffff3300ffff3300])))) (IB 17 (IB 8 (IL [0xffff3300ffffff00,0xffff4400ffff4400,0xffff444400000000,0xffff4444ffff0000,0xffff4444ffff4444,0xffff5500ffff5500,0xffff5555ffff0000,0xffff8888ffffcccc]) (IB 4 (IL [0xffff88ccffff88cc,0xffffaa00ffffff00,0xffffaaaa00000000,0xffffaaaaffffaaaa]) (IL [0xffffaaff00000000,0xffffbb00ffffbb00,0xffffbbaa33003300,0xffffbbaaffffbbaa,0xffffbbaaffffffaa]))) (IB 8 (IL [0xffffbbbb00000000,0xffffbbbbffff0000,0xffffcccc00000000,0xffffccccffff0000,0xffffccccffffcccc,0xffffeeee00000000,0xffffeeeecccccccc,0xffffeeeeffffaaaa]) (IB 4 (IL [0xffffeeeeffffeeee,0xfffff000fffff000,0xffffff0000000000,0xffffff00ffff0000]) (IL [0xffffff00ffffff00,0xffffffaa00000000,0xffffffaaffffffaa,0xffffffff00000000,0xffffffffaaeeaaee])))))))
def n0T:=0x6e6e6e6e6e6e6e6e
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 5 3 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=(J (J (J (V 270) (V 286)) (V 112)) (J (V 151) (J (J (V 29) (V 98)) (J (V 105) (V 188)))))
def n0d1:=F Wd 270 ((U 256 64 [0x9769]).take 2)
def n0x1:=(B n0d1)
def n0d2:=F Wd 270 (Y n0w 286 512 [0xb5863])
def n0x2:=(B n0d2)
def n0d3:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh4 n0B q3 (by decide +kernel)
def n1T:=0xacacacacacacacac
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 4 4 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1d2:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 3:=by
  have f2:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 1) rfl rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n1B q2 (by decide +kernel)
def n2T:=0x88f088f088f088f0
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zNil))
def n2C:=(BC (C 65536 1 2 512 [0x0]))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 1 6 10 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=(J (J (V 188) (V 218)) (J (V 286) (J (V 112) (V 151))))
def n2d3:=F Wd 270 (Y n2w 286 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n2B q3 (by decide +kernel)
def n3T:=0x3e3e3e3e3e3e3e3e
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
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 5 3 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=(J (J (J (V 270) (V 286)) (V 188)) (J (V 151) (J (J (V 29) (V 112)) (J (V 176) (V 191)))))
def n3d1:=F Wd 270 ((U 256 64 [0xbf97]).take 2)
def n3x1:=(B n3d1)
def n3d2:=F Wd 270 (Y n3w 286 512 [0xce893])
def n3x2:=(B n3d2)
def n3d3:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh4 n3B q3 (by decide +kernel)
def n4T:=0x3efe3efe3efe3efe
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n4C:=(BC (C 65536 5 131072 30 [0x1004680224010a00800000]))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 5 12 4 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (V 188) (V 218)) (J (V 286) (J (V 112) (V 151))))
def n4d4:=F Wd 270 (Y n4w 286 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh4 n4B q4 (by decide +kernel)
def n5T:=0x1bb81bb81bb81bb8
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xf0f,3,[0,3,1],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,3,[2,1,0],true)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x462) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n1B n1L (by decide +kernel)) (zNil)))))))
def n5C:=(BC (C 65536 8 4194304 23 [0x4008490040000002800008000018000040000080000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[2]],[3,4,5,7,8,9,11,12],[0,1,2,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 8 8 8 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=(J (J (J (J (J (V 273) (J (V 286) (V 15))) (J (V 230) (J (V 18) (V 30)))) (J (J (J (V 49) (V 52)) (J (V 98) (V 107))) (J (J (V 212) (J (V 37) (V 45))) (J (J (V 47) (V 92)) (J (V 101) (V 106)))))) (J (V 270) (J (J (J (J (V 111) (V 157)) (J (V 158) (V 173))) (V 272)) (J (J (J (V 211) (V 228)) (V 170)) (J (V 178) (V 271)))))) (J (J (V 112) (V 151)) (J (V 218) (V 188))))
def n5h : Code:=(J (J (J (J (J (V 7) (V 6)) (V 3)) (V 0)) (V 8)) (J (J (V 2) (J (V 4) (V 5))) (V 1)))
def n5d3:=F Wd 270 (Y n5w 286 512 [0x2fe629fbb44fdf89ea6448a78])
def n5x3:=(B n5d3)
def n5d4:=F Wd 270 (Y n5w 286 512 [0x17eef98ef6402777acfdd67d359f8d4a7e90c9fbf3f4e89fa5e24303329513f4dc4fd3227e9e17a44617a44fbd2b30])
def n5x4:=(B n5d4)
def n5d5:=F Wd 270 (Y n5w 286 512 [0xa18199ecfbd4a7e9513f49c4fd3b13f4b09fa70])
def n5x5:=(B n5d5)
def n5d6:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 7:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3 : L n5T 3 n5d3:=(f3 n5d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n5d3.length:=by decide +kernel
  have f4:=S n5cfg (nx:=n5x3) q3 e3 rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 16 128 [0x6b5a2192812260c6b61156098]) (by decide +kernel))
  have e4 : 19 = n5d4.length:=by decide +kernel
  have f5:=S n5cfg (nx:=n5x4) q4 e4 rfl
  have q5 : L n5T 5 n5d5:=(f5 n5d5 (Y n5h 8 64 [0xe79a7494a28c4ea03d8a33fc2f755c66f2edf3ecebfd84235fe4f6a5af3bb7cf72e35fcf05ef26c8558c9e6c91f952b767f9ab71dee44a4cb1ab0ab93c552588,0x7c93b146644cd25396289f15306a89f]) (by decide +kernel))
  have e5 : 8 = n5d5.length:=by decide +kernel
  have f6:=S n5cfg (nx:=n5x5) q5 e5 rfl
  have q6 : L n5T 6 n5d6:=(f6 n5d6 (U 32 102 [0x8a5ed982c0581c02a0b42c0ac028a0]) (by decide +kernel))
  exact hh4 n5B q6 (by decide +kernel)
def n6T:=0x2e2e2e2e2e2e2e2e
def n6R : List Nat:=[0,1,2]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 4 4 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6d2:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 3:=by
  have f2:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 1) rfl rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n6B q2 (by decide +kernel)
def n7T:=0xefe0efe0efe0efe
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0x5555,3,[1,2,3],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zNil))
def n7C:=(BC (C 65536 1 2 512 [0x0]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 1 10 6 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (V 188) (V 218)) (J (V 286) (J (V 112) (V 151))))
def n7d3:=F Wd 270 (Y n7w 286 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n7B q3 (by decide +kernel)
def n8T:=0xacfcacfcacfcacfc
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0x5555,3,[1,2,3],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zNil))
def n8C:=(BC (C 65536 1 2 512 [0x0]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 1 10 6 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w : Code:=(J (J (V 188) (V 218)) (J (V 286) (J (V 112) (V 151))))
def n8d3:=F Wd 270 (Y n8w 286 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n8B q3 (by decide +kernel)
def n9T:=0xaac0aac0aac0aac0
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zNil))
def n9C:=(BC (C 65536 1 2 512 [0x0]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 1 6 10 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=(J (J (V 188) (V 218)) (J (V 286) (J (V 112) (V 151))))
def n9d3:=F Wd 270 (Y n9w 286 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n9B q3 (by decide +kernel)
def n10T:=0x7f7f7a207f7f7a2
def n10R : List Nat:=[0,1,2,3,4]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,0,16)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x11111111,4,[3,4,2],false),(0x33333333,5,[0,3,4,2],false),(0xcccccccc,7,[2,0,3,4],false),(0x30303030,4,[0,3,4],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x42600) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64802) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86214) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n3B n3L (by decide +kernel)) (zNil)))))
def n10C:=(IC 16 (BC (C 65536 16 2097152 24 [0x880354401a6200d1100628803044010a200811006788032c4011e2008b10022800006000000000080000])) (BC (C 65536 1 2097152 24 [0x11006b])))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,5,7,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,25,26],[0,2,3,4,6,11,19,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 17 20 12 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w : Code:=(J (J (V 232) (V 286)) (J (J (V 112) (V 151)) (J (V 188) (V 218))))
def n10h : Code:=(J (J (V 3) (J (J (J (V 8) (V 9)) (J (V 10) (V 11))) (J (J (V 12) (V 13)) (J (V 14) (V 15))))) (J (J (J (J (V 16) (V 17)) (J (J (V 4) (V 5)) (J (V 6) (V 7)))) (V 2)) (J (V 0) (V 1))))
def n10d7:=F Wd 270 (Y n10w 286 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 8:=by
  have f7:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 6) rfl rfl
  have q7 : L n10T 7 n10d7:=(f7 n10d7 (Y n10h 17 32 [0x43e75a9aeaaac86318e8cac5f9ecfa793ef67e3]) (by decide +kernel))
  exact hh4 n10B q7 (by decide +kernel)
def n11T:=0xaefeaefeaefeaefe
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 0 12 4 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11d3:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n11B q3 (by decide +kernel)
def n12T:=0xeefaeefaeefaeefa
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 12 4 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12d3:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n12B q3 (by decide +kernel)
def n13T:=0xeefafffaeefafffa
def n13R : List Nat:=[0,1,2,3,4]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,24,26),(2,0,4),(3,0,8),(4,8,24)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x86420) n8B n8L (by decide +kernel)) (zNil))
def n13C:=(BC (C 65536 1 131072 30 [0x10063]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,2,16,18,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 1 26 6 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=(J (J (V 232) (V 286)) (J (J (V 112) (V 151)) (J (V 188) (V 218))))
def n13d4:=F Wd 270 (Y n13w 286 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n13B q4 (by decide +kernel)
def n14T:=0x2eee2eee2eee2eee
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6142) n6B n6L (by decide +kernel)) (zNil))
def n14C:=(BC (C 65536 1 2 512 [0x0]))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 1 10 6 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d3:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n14B q3 (by decide +kernel)
def n15T:=0x1818181818181818
def n15R : List Nat:=[0,1,2]
def n15E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  zNil
def n15C:=(BC [])
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 0 2 6 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=(J (J (V 188) (J (J (J (V 206) (V 272)) (J (V 286) (V 29))) (J (J (V 90) (V 176)) (J (V 271) (J (V 45) (V 46)))))) (J (J (J (J (J (V 47) (V 48)) (J (V 67) (V 98))) (J (J (V 107) (V 124)) (J (V 170) (V 191)))) (V 112)) (J (V 270) (V 151))))
def n15d2:=F Wd 270 (Y n15w 286 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n15x2:=(B n15d2)
def n15d3:=F Wd 270 (Y n15w 286 512 [0x11122deb3dc59e999e82cf5e67ba])
def n15x3:=(B n15d3)
def n15d4:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 5:=by
  have f2:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 1) rfl rfl
  have q2 : L n15T 2 n15d2:=(f2 n15d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n15d2.length:=by decide +kernel
  have f3:=S n15cfg (nx:=n15x2) q2 e2 rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh4 n15B q4 (by decide +kernel)
def n16T:=0x1888188818881888
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xf0f0,5,[0,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6142) n15B n15L (by decide +kernel)) (zNil))
def n16C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[3,7,11,12],[0,1,2,4,5,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 13 4 12 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 16 128 [0xcba90000876500004321]) (by decide +kernel))
  exact hh4 n16B q5 (by decide +kernel)
def n17T:=0x2aea2aea2aea2aea
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6412) n6B n6L (by decide +kernel)) (zNil))
def n17C:=(BC (C 65536 1 2 512 [0x0]))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 1 8 8 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d3:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n17B q3 (by decide +kernel)
def n18T:=0xad80ad80ad80ad8
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xaaaa,3,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xff,3,[1,2,0],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x4621) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x426) n1B n1L (by decide +kernel)) (zNil)))))
def n18C:=(BC (C 65536 9 2097152 24 [0x9004748022a400892008490040400006000020000000000]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 9 6 10 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18h : Code:=(J (J (V 0) (J (J (V 8) (V 9)) (V 2))) (J (V 3) (J (J (J (V 4) (V 5)) (J (V 6) (V 7))) (V 1))))
def n18d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 6:=by
  have f5:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 4) rfl rfl
  have q5 : L n18T 5 n18d5:=(f5 n18d5 (Y n18h 9 16 [0xe2deeafdde8b313063c5]) (by decide +kernel))
  exact hh4 n18B q5 (by decide +kernel)
def n19T:=0xaaad8880aaad888
def n19R : List Nat:=[0,1,2,3,4]
def n19E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,1,17)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0xaaaaaaaa,4,[1,4,2,3],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xffff,4,[1,2,3,0],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x48621) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6428) n9B n9L (by decide +kernel)) (zNil)))))
def n19C:=(BC (C 65536 15 2097152 24 [0x4401aa200d31006688032c4011a2008910062880214401022004510020800006000010000000000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[3,7,11,12,14,15,17,19,21,23,25,27],[0,1,2,4,5,6,8,9,10,13,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 15 12 20 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=(J (J (V 232) (V 286)) (J (J (V 112) (V 151)) (J (V 188) (V 218))))
def n19d6:=F Wd 270 (Y n19w 286 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 7:=by
  have f6:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 5) rfl rfl
  have q6 : L n19T 6 n19d6:=(f6 n19d6 (U 16 128 [0x2ed223323333333331ccb121a191313080207060303051044]) (by decide +kernel))
  exact hh4 n19B q6 (by decide +kernel)
def n20T:=0x1e1e1e1e1e1e1e1e
def n20R : List Nat:=[0,1,2]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 0 4 4 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 176) (J (V 112) (V 151))) (J (J (V 270) (J (V 45) (V 286))) (V 188)))
def n20d1:=F Wd 270 ((U 256 64 [0xbcb0]).take 2)
def n20x1:=(B n20d1)
def n20d2:=F Wd 270 (Y n20w 286 512 [0x70e23e5])
def n20x2:=(B n20d2)
def n20d3:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 4:=by
  have f1:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 0) rfl rfl
  have q1 : L n20T 1 n20d1:=(f1 n20d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n20d1.length:=by decide +kernel
  have f2:=S n20cfg (nx:=n20x1) q1 e1 rfl
  have q2 : L n20T 2 n20d2:=(f2 n20d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n20d2.length:=by decide +kernel
  have f3:=S n20cfg (nx:=n20x2) q2 e2 rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh4 n20B q3 (by decide +kernel)
def n21T:=0x1efe1efe1efe1efe
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n21C:=(BC (C 65536 3 131072 30 [0x4011a00880000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 3 11 5 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d4:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 5:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 4 256 [0x2400]) (by decide +kernel))
  exact hh4 n21B q4 (by decide +kernel)
def n22T:=0x3fe03fe03fe03fe
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n22C:=(BC (C 65536 5 131072 30 [0x100428020c008a00420000]))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 5 9 7 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22d4:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 5:=by
  have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 8 170 [0x23440]) (by decide +kernel))
  exact hh4 n22B q4 (by decide +kernel)
def n23T:=0x3fefffe03fefffe
def n23R : List Nat:=[0,1,2,3,4]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,10,26)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x86420) n21B n21L (by decide +kernel)) (zNil))
def n23C:=(BC (C 65536 6 131072 30 [0x200d500688011c008800010021]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25],[0,16,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 6 24 8 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=(J (J (V 232) (V 286)) (J (J (V 112) (V 151)) (J (V 188) (V 218))))
def n23d5:=F Wd 270 (Y n23w 286 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6:=by
  have f5:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 4) rfl rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (U 8 170 [0x58d0009249]) (by decide +kernel))
  exact hh4 n23B q5 (by decide +kernel)
def n24T:=0xbebebebebebebebe
def n24R : List Nat:=[0,1,2]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  zNil
def n24C:=(BC [])
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 0 6 2 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=(J (J (J (V 270) (V 286)) (V 112)) (J (J (V 63) (V 151)) (J (V 188) (V 206))))
def n24d1:=F Wd 270 ((U 256 64 [0xce3f]).take 2)
def n24x1:=(B n24d1)
def n24d2:=F Wd 270 (Y n24w 286 512 [0xfb071])
def n24x2:=(B n24d2)
def n24d3:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 4:=by
  have f1:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 0) rfl rfl
  have q1 : L n24T 1 n24d1:=(f1 n24d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n24d1.length:=by decide +kernel
  have f2:=S n24cfg (nx:=n24x1) q1 e1 rfl
  have q2 : L n24T 2 n24d2:=(f2 n24d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 2 = n24d2.length:=by decide +kernel
  have f3:=S n24cfg (nx:=n24x2) q2 e2 rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh4 n24B q3 (by decide +kernel)
def n25T:=0x8bfe8bfe8bfe8bfe
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x6420) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n6B n6L (by decide +kernel)) (zNil)))))
def n25C:=(BC (C 65536 13 2097152 24 [0x9004288011c40104200431004348010a401042004710021800006000000000080000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,15],[0,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 13 11 5 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=(J (J (J (J (J (J (V 207) (V 274)) (J (J (V 37) (V 48)) (J (V 51) (V 52)))) (J (J (J (V 92) (V 116)) (J (V 163) (V 166))) (J (J (V 214) (V 228)) (J (V 231) (J (V 24) (V 26)))))) (V 112)) (J (V 151) (V 188))) (J (J (J (J (J (J (J (V 36) (V 38)) (J (V 39) (V 44))) (J (J (V 68) (V 72)) (J (V 73) (V 120)))) (J (J (J (V 122) (V 132)) (J (V 172) (V 196))) (V 49))) (J (J (V 226) (J (J (V 202) (V 203)) (V 47))) (V 271))) (J (J (V 273) (J (V 69) (V 176))) (V 212))) (J (J (J (J (J (V 230) (J (V 286) (V 19))) (J (V 130) (V 206))) (V 272)) (V 270)) (V 218))))
def n25h : Code:=(J (J (J (V 1) (V 3)) (V 0)) (J (J (J (J (V 6) (J (V 7) (J (V 12) (V 8)))) (J (J (V 5) (J (J (V 10) (V 11)) (V 4))) (V 9))) (V 2)) (V 13)))
def n25d2:=F Wd 270 ((U 256 64 [0xd47431]).take 3)
def n25x2:=(B n25d2)
def n25d3:=F Wd 270 (Y n25w 286 512 [0x7e5237f67f2e1bfaa45fdd19faa32e0a0c052fece17f630bfa8f24ecf4099fa233b59ec571bfb285fd55d37b31c3])
def n25x3:=(B n25d3)
def n25d4:=F Wd 270 (Y n25w 286 512 [0x1fa5f9421bf94e17f28c2fe48f3f67f74fed664e533f2119ca2b8dfca50bfacc9ea67a8ae9bf94c1bf9441bf9481bfa5f8d4217f28037f29f17f4bf28f17f54c3,0xfc91db8801c04f2f31b3fa04fee39f305e017d4979497e8e9fca33fb44fe50b3f2479f908cbf9461bf94a1bf8f4fed567e96c6515b])
def n25x4:=(B n25d4)
def n25d5:=F Wd 270 (Y n25w 286 512 [0xfd98382c404f2fd2fc7a7f6aa5fca2b7f298df534dfca10])
def n25x5:=(B n25d5)
def n25d6:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 7:=by
  have f2:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 1) rfl rfl
  have q2 : L n25T 2 n25d2:=(f2 n25d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n25d2.length:=by decide +kernel
  have f3:=S n25cfg (nx:=n25x2) q2 e2 rfl
  have q3 : L n25T 3 n25d3:=(f3 n25d3 (U 16 128 [0xd9c90d]) (by decide +kernel))
  have e3 : 19 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 32 102 [0x2c0a19e43e663001e0393000ec1a40a2e14120dad204ac09b803fb1aac6ce14000634a655488434c454306468440f01dc5000a4290ce3085a10749f07ad00d3c,0x31b37062e0]) (by decide +kernel))
  have e4 : 48 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (Y n25h 13 64 [0x667d350a8c542b8f16f9b5f9fa2814e28c08879725bbfadb5aa0dfe6f779eea1de3cb40735bf3b787154be4b193533d4925284c909b2c89f12e4b63bbb821d98,0x63eda75d7da2d57b65adb555da26edaa76ca53176cef58f9e8b68084eedd34f9d729fe949552635c4cede7321db9e97006bb5e9b74e208004515bb70e23ebc7b,0x13f37efdf83aaa54fe79f32f9e3cd9aab6cb6c]) (by decide +kernel))
  have e5 : 11 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6 : L n25T 6 n25d6:=(f6 n25d6 (U 32 102 [0x1a3b0de0a81c305e60806811864100620]) (by decide +kernel))
  exact hh4 n25B q6 (by decide +kernel)
def n26T:=0xbdecbdecbdecbdec
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[2,3,0],false),(0xf0f0,4,[0,1,3],false),(0xff00,5,[1,2,0],true)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x1426) n15B n15L (by decide +kernel)) (zNil)))))
def n26C:=(IC 16 (BC (C 65536 16 2097152 24 [0xc802344008f2008500000d32208401082008026246910a1e401062004380000c8011e400850000000000])) (BC (C 65536 5 2097152 24 [0x1a6923c80100401132008b10043])))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[2,3,5,6,7,8,10,11,12,13,15],[0,1,4,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 21 11 5 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (J (V 270) (J (V 176) (J (J (J (V 66) (V 86)) (J (V 124) (V 126))) (V 67)))) (J (V 112) (J (J (V 272) (J (J (V 168) (V 286)) (V 47))) (V 69)))) (J (J (J (V 271) (J (J (V 94) (V 166)) (J (V 167) (V 273)))) (V 151)) (J (V 188) (J (J (J (J (V 36) (V 43)) (J (V 60) (V 104))) (J (J (V 137) (V 164)) (J (V 169) (J (V 44) (V 63))))) (V 218)))))
def n26h : Code:=(J (J (V 0) (J (V 4) (J (V 12) (J (J (V 15) (V 6)) (V 16))))) (J (V 21) (J (V 1) (J (J (J (J (V 13) (V 19)) (J (J (V 2) (V 8)) (J (V 10) (V 11)))) (J (J (J (V 14) (V 17)) (J (V 18) (V 20))) (V 5))) (J (J (V 7) (V 3)) (V 9))))))
def n26d2:=F Wd 270 ((U 512 56 [0x14ea687a9cbc45]).take 6)
def n26x2:=(B n26d2)
def n26d3:=F Wd 270 (Y n26w 286 512 [0x16948b6e67ca72c99d7a25aa16848d53385cfdc0e949c5ee6c1de8e12f07])
def n26x3:=(B n26d3)
def n26d4:=F Wd 270 (Y n26w 286 512 [0x7db737f3ef9f464deebd1f7760fbab106945d34ce9742eace2ea2787b4a2ef703ab860757270eae1fab9b07573b8f75471e9507])
def n26x4:=(B n26d4)
def n26d5:=F Wd 270 (Y n26w 286 512 [0x3ed28fba5d07570f75707babdc7bab6])
def n26x5:=(B n26d5)
def n26d6:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 7:=by
  have f2:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 1) rfl rfl
  have q2 : L n26T 2 n26d2:=(f2 n26d2 (U 16 128 [0x8]) (by decide +kernel))
  have e2 : 2 = n26d2.length:=by decide +kernel
  have f3:=S n26cfg (nx:=n26x2) q2 e2 rfl
  have q3 : L n26T 3 n26d3:=(f3 n26d3 (U 32 102 [0xb24e03a6b6a9d29]) (by decide +kernel))
  have e3 : 14 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 64 85 [0x984525e2c924914080a7dd5015957a07c71c000411b88012260902164401b6900041415d065000059d1044916065d601705c40d589549]) (by decide +kernel))
  have e4 : 21 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5:=(f5 n26d5 (Y n26h 21 64 [0x8db18db38ed3bdb7031fff652b65f7a05c40002241f7de6d795d856910c2ce27000c0ea72470359956331706361da71ad9b63bef66cd96f616bd2bdb27616644,0x6e4ae5966556a19d99df7089b8075]) (by decide +kernel))
  have e5 : 6 = n26d5.length:=by decide +kernel
  have f6:=S n26cfg (nx:=n26x5) q5 e5 rfl
  have q6 : L n26T 6 n26d6:=(f6 n26d6 (U 32 102 [0x8421084212ac6670401080b8180b0340]) (by decide +kernel))
  exact hh4 n26B q6 (by decide +kernel)
def n27T:=0x8b808b808b808b8
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0xff,3,[0,2,1],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x6421) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x462) n1B n1L (by decide +kernel)) (zNil)))
def n27C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 2 5 11 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=(J (J (V 151) (V 188)) (J (J (V 112) (V 218)) (J (J (V 18) (V 90)) (J (V 270) (V 286)))))
def n27d3:=F Wd 270 (Y n27w 286 512 [0x6c5bc13])
def n27x3:=(B n27d3)
def n27d4:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3 : L n27T 3 n27d3:=(f3 n27d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 4 256 [0x93]) (by decide +kernel))
  exact hh4 n27B q4 (by decide +kernel)
def n28T:=0x8a808a808a808a8
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  zNil
def n28C:=(BC [])
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 0 4 12 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28d3:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 4:=by
  have f3:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 2) rfl rfl
  have q3 : L n28T 3 n28d3:=(f3 n28d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n28B q3 (by decide +kernel)
def n29T:=0x380038003800380
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xaaaa,5,[1,2,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x6421) n15B n15L (by decide +kernel)) (zNil))
def n29C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 13 3 13 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29h : Code:=(J (J (J (J (V 11) (V 12)) (J (V 13) (J (V 1) (V 2)))) (J (J (J (V 3) (V 4)) (J (V 5) (V 6))) (J (J (V 7) (V 8)) (J (V 9) (V 10))))) (V 0))
def n29d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 6:=by
  have f5:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 4) rfl rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (Y n29h 13 16 [0x180f3ac6d2a42e33ffff]) (by decide +kernel))
  exact hh4 n29B q5 (by decide +kernel)
def n30T:=0x8ffa8ffa8ffa8ffa
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n24B n24L (by decide +kernel)) (zNil)))
def n30C:=(BC (C 65536 7 1048576 25 [0x90023100422692290021100218000000000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 7 11 5 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (V 218) (J (J (V 272) (J (V 286) (V 178))) (V 112))) (J (J (J (J (V 230) (J (V 15) (V 18))) (J (J (V 67) (V 98)) (J (V 101) (V 115)))) (V 151)) (J (V 188) (J (J (J (V 182) (V 206)) (J (V 220) (V 273))) (V 270)))))
def n30h : Code:=(J (V 0) (J (J (J (J (V 4) (V 5)) (J (V 6) (J (V 2) (V 3)))) (V 1)) (V 7)))
def n30d3:=F Wd 270 (Y n30w 286 512 [0x23bcfaec81c83abbc759])
def n30x3:=(B n30d3)
def n30d4:=F Wd 270 (Y n30w 286 512 [0x109b93b21eaef1dd4f8ee27c7763e3b91])
def n30x4:=(B n30d4)
def n30d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6:=by
  have f3:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 2) rfl rfl
  have q3 : L n30T 3 n30d3:=(f3 n30d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 5 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 16 128 [0x81010328101060101cb59f01]) (by decide +kernel))
  have e4 : 7 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (Y n30h 7 32 [0x17e8dbafa0a0867e7c74eed9ab50]) (by decide +kernel))
  exact hh4 n30B q5 (by decide +kernel)
def n31T:=0xaafefffeaafefffe
def n31R : List Nat:=[0,1,2,3,4]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x86420) n7B n7L (by decide +kernel)) (zNil))
def n31C:=(BC (C 65536 1 131072 30 [0x10021]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,27,29,31],[0,16,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 1 26 6 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=(J (J (V 232) (V 286)) (J (J (V 112) (V 151)) (J (V 188) (V 218))))
def n31d4:=F Wd 270 (Y n31w 286 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n31B q4 (by decide +kernel)
def n32T:=0x808ffffa808ffffa
def n32R : List Nat:=[0,1,2,3,4]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,21,23),(2,0,4),(3,0,8),(4,0,16)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,7,[0,2,3,4],false),(0x3030303,4,[0,3,4],false),(0xff00ff,6,[0,1,2,4],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x64200) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n30B n30L (by decide +kernel)) (zNil))))))
def n32C:=(BC (C 65536 11 4194304 23 [0x1100674401951004544018d10061440085000008000018000000000080000]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,23,31],[0,2,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 11 20 12 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=(J (J (V 232) (V 286)) (J (J (V 112) (V 151)) (J (V 188) (V 218))))
def n32h : Code:=(J (J (V 4) (V 3)) (J (J (V 1) (J (J (V 11) (J (V 5) (V 6))) (J (J (V 7) (V 8)) (J (V 9) (V 10))))) (J (V 0) (V 2))))
def n32d7:=F Wd 270 (Y n32w 286 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 8:=by
  have f7:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 6) rfl rfl
  have q7 : L n32T 7 n32d7:=(f7 n32d7 (Y n32h 11 16 [0xd57bddf5edb8307399df19a75318f2af6123]) (by decide +kernel))
  exact hh4 n32B q7 (by decide +kernel)
def n33T:=0x2c2c2c2c2c2c2c2c
def n33R : List Nat:=[0,1,2]
def n33E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  zNil
def n33C:=(BC [])
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 0 3 5 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=(J (J (J (J (V 164) (V 167)) (J (V 176) (V 286))) (V 151)) (J (V 188) (J (V 270) (J (J (V 45) (V 67)) (J (V 98) (V 112))))))
def n33d1:=F Wd 270 (Y n33w 286 512 [0xa0e2])
def n33x1:=(B n33d1)
def n33d2:=F Wd 270 (Y n33w 286 512 [0x1526cf6d76c7])
def n33x2:=(B n33d2)
def n33d3:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 4:=by
  have f1:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 0) rfl rfl
  have q1 : L n33T 1 n33d1:=(f1 n33d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n33d1.length:=by decide +kernel
  have f2:=S n33cfg (nx:=n33x1) q1 e1 rfl
  have q2 : L n33T 2 n33d2:=(f2 n33d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 4 = n33d2.length:=by decide +kernel
  have f3:=S n33cfg (nx:=n33x2) q2 e2 rfl
  have q3 : L n33T 3 n33d3:=(f3 n33d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh4 n33B q3 (by decide +kernel)
def n34T:=0xffe0ffe0ffe0ffe
def n34R : List Nat:=[0,1,2,3]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n34C:=(BC (C 65536 5 131072 30 [0x100428020c008a00420000]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 5 11 5 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34d4:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 5:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4 : L n34T 4 n34d4:=(f4 n34d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh4 n34B q4 (by decide +kernel)
def n35T:=0x9a9a9a9a9a9a9a9a
def n35R : List Nat:=[0,1,2]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  zNil
def n35C:=(BC [])
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 0 4 4 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=(J (J (V 112) (J (V 272) (J (V 137) (V 212)))) (J (J (J (V 270) (V 271)) (V 151)) (J (V 188) (J (V 286) (V 47)))))
def n35d1:=F Wd 270 ((U 128 73 [0x382f]).take 2)
def n35x1:=(B n35d1)
def n35d2:=F Wd 270 (Y n35w 286 512 [0x7acb605aa8f])
def n35x2:=(B n35d2)
def n35d3:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 4:=by
  have f1:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 0) rfl rfl
  have q1 : L n35T 1 n35d1:=(f1 n35d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n35d1.length:=by decide +kernel
  have f2:=S n35cfg (nx:=n35x1) q1 e1 rfl
  have q2 : L n35T 2 n35d2:=(f2 n35d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 5 = n35d2.length:=by decide +kernel
  have f3:=S n35cfg (nx:=n35x2) q2 e2 rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 8 170 [0x463]) (by decide +kernel))
  exact hh4 n35B q3 (by decide +kernel)
def n36T:=0x99ba99ba99ba99ba
def n36R : List Nat:=[0,1,2,3]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x3333,4,[2,0,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[3,1,0],true)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x6204) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n33B n33L (by decide +kernel)) (zNil))))
def n36C:=(BC (C 65536 6 2097152 24 [0x22008726543880202000020000000000]))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[1,3,4,5,7,8,11,12,15],[0,2,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 6 9 7 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (V 188) (V 218)) (J (J (J (J (V 15) (V 69)) (J (V 108) (V 157))) (V 151)) (J (J (J (V 226) (V 286)) (V 270)) (V 112))))
def n36h : Code:=(J (V 0) (J (V 1) (J (V 2) (J (J (V 5) (J (V 3) (V 4))) (V 6)))))
def n36d3:=F Wd 270 ((U 256 64 [0xdabc9d70]).take 4)
def n36x3:=(B n36d3)
def n36d4:=F Wd 270 (Y n36w 286 512 [0x11c5f717a6e2f8dc5e1])
def n36x4:=(B n36d4)
def n36d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 6:=by
  have f3:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 2) rfl rfl
  have q3 : L n36T 3 n36d3:=(f3 n36d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n36d3.length:=by decide +kernel
  have f4:=S n36cfg (nx:=n36x3) q3 e3 rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 8 170 [0x45a28d446]) (by decide +kernel))
  have e4 : 4 = n36d4.length:=by decide +kernel
  have f5:=S n36cfg (nx:=n36x4) q4 e4 rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (Y n36h 6 16 [0x56aa000fedf3f1ed550]) (by decide +kernel))
  exact hh4 n36B q5 (by decide +kernel)
def n37T:=0x6a6a6a6a6a6a6a6a
def n37R : List Nat:=[0,1,2]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  zNil
def n37C:=(BC [])
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 0 4 4 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=(J (J (V 151) (J (V 286) (V 137))) (J (V 112) (J (J (V 31) (V 188)) (J (V 270) (V 272)))))
def n37d1:=F Wd 270 ((U 256 64 [0x8970]).take 2)
def n37x1:=(B n37d1)
def n37d2:=F Wd 270 (Y n37w 286 512 [0x9f9713])
def n37x2:=(B n37d2)
def n37d3:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 4:=by
  have f1:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 0) rfl rfl
  have q1 : L n37T 1 n37d1:=(f1 n37d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n37d1.length:=by decide +kernel
  have f2:=S n37cfg (nx:=n37x1) q1 e1 rfl
  have q2 : L n37T 2 n37d2:=(f2 n37d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n37d2.length:=by decide +kernel
  have f3:=S n37cfg (nx:=n37x2) q2 e2 rfl
  have q3 : L n37T 3 n37d3:=(f3 n37d3 (U 8 170 [0x306a]) (by decide +kernel))
  exact hh4 n37B q3 (by decide +kernel)
def n38T:=0x87f287f287f287f2
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0xaaaa,4,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xff00,4,[2,0,1],true)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x2641) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n37B n37L (by decide +kernel)) (zNil))))))
def n38C:=(BC (C 65536 13 4194304 23 [0x10043440112100464000001004029a48a10044240084900228000018000000000080000]))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[1,4,5,6,7,8,9,10,15],[0,2,3,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 13 9 7 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (J (V 151) (J (J (V 108) (V 178)) (V 90))) (J (J (J (V 199) (V 29)) (J (V 271) (J (V 30) (V 37)))) (V 270))) (J (J (J (J (J (V 101) (V 220)) (J (V 273) (V 274))) (J (J (J (V 28) (V 83)) (J (V 87) (V 98))) (J (J (V 205) (V 286)) (V 45)))) (V 112)) (J (V 218) (V 188))))
def n38h : Code:=(J (J (V 13) (V 1)) (J (J (J (J (V 6) (V 4)) (V 3)) (V 0)) (J (V 2) (J (V 9) (J (V 8) (J (V 10) (J (J (V 5) (V 7)) (J (V 12) (V 11)))))))))
def n38d2:=F Wd 270 ((U 256 64 [0xbc571d]).take 3)
def n38x2:=(B n38d2)
def n38d3:=F Wd 270 (Y n38w 286 512 [0xbe0e67f1ad0a22f92])
def n38x3:=(B n38d3)
def n38d4:=F Wd 270 (Y n38w 286 512 [0xb328bc45c5cf8a0e7e9733e2c9cfd2a9f2739fb8a7ef3d67c56b4388b8aa7c114fe4b3e289])
def n38x4:=(B n38d4)
def n38d5:=F Wd 270 (Y n38w 286 512 [0x5fa0b9f1499f174e7ee67ef39f17acf8b2])
def n38x5:=(B n38d5)
def n38d6:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 7:=by
  have f2:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 1) rfl rfl
  have q2 : L n38T 2 n38d2:=(f2 n38d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n38d2.length:=by decide +kernel
  have f3:=S n38cfg (nx:=n38x2) q2 e2 rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 16 128 [0xd7]) (by decide +kernel))
  have e3 : 4 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 32 102 [0x42208785010ad400402f4390d60884211a6319c509088]) (by decide +kernel))
  have e4 : 16 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (Y n38h 13 32 [0x34f2a9ff55369c1d77b4b6eab8e5b75bb9d0087041aa9c555b6db6db5b31f7ec5554aa9df7dddddedb2e5cca0dccd77b929a4f1d38ce2368d902666234aaef5b,0x16e5cb6dd76f7b913b1829]) (by decide +kernel))
  have e5 : 7 = n38d5.length:=by decide +kernel
  have f6:=S n38cfg (nx:=n38x5) q5 e5 rfl
  have q6 : L n38T 6 n38d6:=(f6 n38d6 (U 32 102 [0x1c31cd2018120480230c82d0c40f48600]) (by decide +kernel))
  exact hh4 n38B q6 (by decide +kernel)
def n39T:=0x2ac02ac02ac02ac0
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0xcccc,4,[0,2,3],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x6412) n33B n33L (by decide +kernel)) (zNil))
def n39C:=(BC (C 65536 3 131072 30 [0x4010e00800000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 3 5 11 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39d4:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 5:=by
  have f4:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 3) rfl rfl
  have q4 : L n39T 4 n39d4:=(f4 n39d4 (U 4 256 [0x9]) (by decide +kernel))
  exact hh4 n39B q4 (by decide +kernel)
def n40T:=0x8787f7f28787f7f2
def n40R : List Nat:=[0,1,2,3,4]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x11111111,4,[3,2,4],false),(0xaa00aa,4,[4,1,2],true),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,6,[2,0,3,4],false),(0xff00ff,7,[0,1,2,4],false),(0xff00ff00,5,[4,0,1,2],true),(0xff0000,4,[2,0,1],true)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x62400) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20641) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x86214) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x21864) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x10264) n37B n37L (by decide +kernel)) (zNil))))))))
def n40C:=(BC (C 65536 10 4194304 23 [0x8401af000008401a200000200001800008400800000040000280000]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,4,5,6,7,8,9,10,12,13,14,15,16,17,18,23,24,25,26,31],[0,2,3,11,19,20,21,22,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 10 20 12 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (V 232) (V 286)) (J (J (V 112) (V 151)) (J (V 188) (V 218))))
def n40h : Code:=(J (J (V 5) (J (V 4) (V 6))) (J (J (J (J (V 9) (V 10)) (J (V 8) (J (V 3) (V 7)))) (V 1)) (J (V 2) (V 0))))
def n40d7:=F Wd 270 (Y n40w 286 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 8:=by
  have f7:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 6) rfl rfl
  have q7 : L n40T 7 n40d7:=(f7 n40d7 (Y n40h 10 16 [0xfc6e0529e71f715557f555463c7dd8c7536cd]) (by decide +kernel))
  exact hh4 n40B q7 (by decide +kernel)
def n41T:=0x7e7e7e7e7e7e7e7e
def n41R : List Nat:=[0,1,2]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  zNil
def n41C:=(BC [])
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 0 6 2 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (V 151) (V 188)) (J (J (V 270) (J (V 90) (V 176))) (J (J (J (V 29) (V 95)) (J (V 191) (V 286))) (V 112))))
def n41d2:=F Wd 270 (Y n41w 286 512 [0xace6266d5])
def n41x2:=(B n41d2)
def n41d3:=F Wd 270 (Y n41w 286 512 [0x1b4e63a98e3])
def n41x3:=(B n41d3)
def n41d4:=F Wd 270 ((U 256 64 [0xbc9770]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 5:=by
  have f2:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 1) rfl rfl
  have q2 : L n41T 2 n41d2:=(f2 n41d2 (U 2 512 []) (by decide +kernel))
  have e2 : 3 = n41d2.length:=by decide +kernel
  have f3:=S n41cfg (nx:=n41x2) q2 e2 rfl
  have q3 : L n41T 3 n41d3:=(f3 n41d3 (U 16 128 [0xa5]) (by decide +kernel))
  have e3 : 3 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh4 n41B q4 (by decide +kernel)
def n42T:=0x1ffe1ffe1ffe1ffe
def n42R : List Nat:=[0,1,2,3]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x5555,5,[1,2,3],false)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x6420) n41B n41L (by decide +kernel)) (zNil))
def n42C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 13 12 4 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42h : Code:=(J (J (J (J (V 11) (V 12)) (J (V 13) (J (V 1) (V 2)))) (J (J (J (V 3) (V 4)) (J (V 5) (V 6))) (J (J (V 7) (V 8)) (J (V 9) (V 10))))) (V 0))
def n42d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 6:=by
  have f5:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 4) rfl rfl
  have q5 : L n42T 5 n42d5:=(f5 n42d5 (Y n42h 13 16 [0xc079d6369521719ffff]) (by decide +kernel))
  exact hh4 n42B q5 (by decide +kernel)
def n43T:=0xbffebffebffebffe
def n43R : List Nat:=[0,1,2,3]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0x5555,5,[1,2,3],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x6420) n41B n41L (by decide +kernel)) (zNil))
def n43C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12,13,15],[0,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 13 14 2 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43h : Code:=(J (J (J (J (V 11) (V 12)) (J (V 13) (J (V 1) (V 2)))) (J (J (J (V 3) (V 4)) (J (V 5) (V 6))) (J (J (V 7) (V 8)) (J (V 9) (V 10))))) (V 0))
def n43d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 6:=by
  have f5:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 4) rfl rfl
  have q5 : L n43T 5 n43d5:=(f5 n43d5 (Y n43h 13 16 [0x180f3ac6d2a42e33ffff]) (by decide +kernel))
  exact hh4 n43B q5 (by decide +kernel)
def n44T:=0xbffcbffcbffcbffc
def n44R : List Nat:=[0,1,2,3]
def n44E : List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,0,8)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0x5555,5,[1,2,3],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x6420) n41B n41L (by decide +kernel)) (zNil))
def n44C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[2,3,4,5,6,7,8,9,10,11,12,13,15],[0,1,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 13 13 3 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44h : Code:=(J (J (J (J (V 11) (V 12)) (J (V 13) (J (V 1) (V 2)))) (J (J (J (V 3) (V 4)) (J (V 5) (V 6))) (J (J (V 7) (V 8)) (J (V 9) (V 10))))) (V 0))
def n44d5:=F Wd 270 ((U 256 64 [0xdabc9770]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 6:=by
  have f5:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 4) rfl rfl
  have q5 : L n44T 5 n44d5:=(f5 n44d5 (Y n44h 13 16 [0x180f3ac6d2a42e33ffff]) (by decide +kernel))
  exact hh4 n44B q5 (by decide +kernel)
def n45T:=0x8bfffffc8bfffffc
def n45R : List Nat:=[0,1,2,3,4]
def n45E : List (Nat × Nat × Nat):=[(0,26,27),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x11111111,5,[2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff0000,4,[3,2,1,0],true)]
def n45Z : List SliceD:=n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x86420) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x21468) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x12468) n28B n28L (by decide +kernel)) (zNil)))))))
def n45C:=(IC 16 (BC (C 65536 16 4194304 23 [0x69a5a12454429a1a42686929a5a0269686401a1100440401a100000600000000002401a28000080000080000])) (BC (C 65536 14 2097152 24 [0x200d4a856a142b56401ab50ad526146540b50a05aa2008c9006ac8034c40115200d210069])))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[],[3]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,31],[0,1,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 30 26 6 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (J (J (J (V 272) (V 273)) (J (V 286) (V 156))) (V 151)) (J (V 112) (V 188))) (J (J (V 218) (V 232)) (J (J (J (V 265) (V 270)) (J (V 271) (J (V 12) (V 23)))) (J (J (J (V 162) (V 189)) (J (V 190) (V 213))) (V 215)))))
def n45h : Code:=(J (J (V 2) (J (J (J (J (J (V 16) (V 25)) (V 20)) (V 4)) (V 30)) (V 0))) (J (J (J (J (J (V 21) (V 24)) (V 3)) (V 6)) (V 1)) (J (J (J (V 8) (V 9)) (J (J (V 26) (V 7)) (J (J (V 14) (V 15)) (J (V 17) (V 18))))) (J (J (J (J (V 19) (V 22)) (J (V 23) (V 27))) (J (J (V 28) (V 29)) (J (J (V 10) (V 11)) (J (V 12) (V 13))))) (V 5)))))
def n45d3:=F Wd 270 (Y n45w 286 512 [0x7f0ebf5e2])
def n45x3:=(B n45d3)
def n45d4:=F Wd 270 (Y n45w 286 512 [0x1a77c29fe8bb])
def n45x4:=(B n45d4)
def n45d5:=F Wd 270 (Y n45w 286 512 [0x69d85d33807fa2])
def n45x5:=(B n45d5)
def n45d6:=F Wd 270 (Y n45w 286 512 [0x23a614fe8a74e89b])
def n45x6:=(B n45d6)
def n45d7:=F Wd 270 (Y n45w 286 256 [0xd3a2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 8:=by
  have f3:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 2) rfl rfl
  have q3 : L n45T 3 n45d3:=(f3 n45d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4 : L n45T 4 n45d4:=(f4 n45d4 (U 32 102 [0x63df]) (by decide +kernel))
  have e4 : 2 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5:=(f5 n45d5 (U 32 102 [0x42cfc42bdaf610b1810b9be6c3e785c17b8216b16a]) (by decide +kernel))
  have e5 : 3 = n45d5.length:=by decide +kernel
  have f6:=S n45cfg (nx:=n45x5) q5 e5 rfl
  have q6 : L n45T 6 n45d6:=(f6 n45d6 (Y n45h 30 64 [0x1a5b6bd450f6ffbb643fbd75b2aec2d760a8f516d09ce739fcfc6318c723998e35c6bd1d1d2ae31acb42c042c108abc55ed89fe0fd16132105021288360]) (by decide +kernel))
  have e6 : 3 = n45d6.length:=by decide +kernel
  have f7:=S n45cfg (nx:=n45x6) q6 e6 rfl
  have q7 : L n45T 7 n45d7:=(f7 n45d7 (Y n45h 30 64 [0x1869ea829faffffffff99999999fff9ffdb696db696db6db696]) (by decide +kernel))
  exact hh4 n45B q7 (by decide +kernel)
def n46T:=0xb333f766afffafee
def n46R : List Nat:=[0,1,2,3,4,5]
def n46E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,0,16),(5,3,35)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0x5555555555555555,8,[3,2,5,1,4],false),(0x3333333333333333,5,[0,5,4,3,2],false),(0xcccccccccccccccc,7,[5,4,2,3,0],true),(0xf0f0f0f0f0f0f0f,6,[3,0,4,1,5],false),(0xf000f000f000f,5,[0,4,1,5],false),(0xffffffff,5,[0,1,4,3,2],false),(0xffffffff00000000,8,[3,2,0,4,1],false),(0x1111111111111111,4,[5,4,3,2],false)]
def n46z1 : List SliceD:=[(0x4444444444444444,4,[4,2,3,5],true),(0x505050505050505,5,[3,1,4,5],false),(0x5050505050505050,7,[5,3,1,4],false),(0x5000500050005,4,[1,4,5],false),(0x5500550055005500,4,[1,4,2,5],true),(0x555500005555,4,[5,1,3,2],false),(0x5555000055550000,4,[1,2,3,5],true),(0xaaaaaaaa55555555,8,[3,2,0,4,1],false)]
def n46z2 : List SliceD:=[(0x55555555,4,[1,4,3,2],false),(0x505050500000000,4,[3,1,4],false),(0x3030303030303030,4,[0,5,4,3],false),(0xc0c0c0c0c0c0c0c0,6,[5,4,3,0],true),(0xcc00cc00cc00cc00,6,[5,4,2,0],true),(0xcccc0000cccc,6,[0,5,2,3],true),(0xcccc0000cccc0000,4,[5,2,3,0],true),(0x33333333,4,[0,4,3,2],false)]
def n46z3 : List SliceD:=[(0xcccccccc00000000,4,[4,0,2,3],true),(0xf000f000f000f0,5,[0,4,1,5],false),(0xf0f00000f0f,5,[3,0,1,5],false),(0xf0f00000f0f0,7,[3,0,5,1],false),(0xf0f00000f0f00000,5,[1,5,3,0],true),(0xf0f0f0f00000000,5,[3,0,4,1],false),(0xf0f0f0f000000000,7,[3,0,4,1],false),(0xf0000000f,4,[0,1,5],false)]
def n46z4 : List SliceD:=[(0xff000000ff00,6,[1,0,5,2],true),(0xff000000ff000000,5,[1,5,2,0],true),(0xff00ff0000ff00ff,8,[2,0,4,1,3],false),(0xf000f00000000,4,[0,4,1],false),(0xff00ff0000000000,4,[1,4,0,2],true),(0xffff,4,[0,1,3,2],false),(0xffff00000000,6,[3,2,0,1],false)]
def n46Z : List SliceD:=((n46z0 ++ n46z1) ++ (n46z2 ++ (n46z3 ++ n46z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (zAppend (zAppend (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x6a2480) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x468a02) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x24861a) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0xa62084) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x840062) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x68a42) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x1824a6) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x246800) n8B n8L (by decide +kernel)) (zNil))))))))) (show hh0 n46R n46T n46z1 from zCons (mkMap (m:=0x826410) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x862040) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x284160) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x640020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x841620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x206840) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x816420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6824a6) n40B n40L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n46R n46T n46z2 from zCons (mkMap (m:=0x46820) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x162040) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x468102) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x246118) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x241618) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x408612) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x216418) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x46802) n11B n11L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n46R n46T n46z3 from zCons (mkMap (m:=0x128614) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x840162) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x802064) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x602184) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x416128) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x162084) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x162184) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x600042) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n46R n46T n46z4 from zCons (mkMap (m:=0x601824) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x411628) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0xa6a284) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x140062) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x141826) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x6842) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x102486) n30B n30L (by decide +kernel)) (zNil)))))))))))
def n46C:=(IC 176 (IC 80 (IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0xe00000580000000000c00000700000200000400000800000280000480000680000180000900000080000600000380000])) (BC (C 65536 16 33554432 20 [0x9800000c000015000010000005000000400001300000f8000000801100400800200d40100688400003200001d00000d00000]))) (IC 16 (BC (C 65536 16 33554432 20 [0x448011164010114d2444100449000001c40112300001010022008031ae00002500001010040008035a2000002200d0500000])) (IC 16 (BC (C 65536 16 33554432 20 [0x3c00000040238051840a100660080462040086120040028d6870801000402366200d6a90021288034ac401114200cab00000])) (BC (C 65536 16 16777216 21 [0x2616802226a02682002206a210068a10060990060510042026a20790020a28962026b2031008ba10062a10061110085]))))) (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x9880103a40108f440c419004201409004ac5a14200d2a1006a508035c04010c0200d251004024803200881a18200d0890021])) (IC 16 (BC (C 65536 16 33554432 20 [0x7522912a9a18c348a446100208c8010aa4018dc200d42100210080308c40104a200c40100890080451e40188020102a10022])) (BC (C 65536 16 16777216 21 [0x2221681a2245d800009a656a12858ef90044c9002101004389004289004149004111008ee90022d10022190022026120])))) (IC 16 (BC (C 65536 16 33554432 20 [0x1353180ac9ac020082228f212d332128a01944518421aa2450c8022889a884b4c48ce9004551343294915a0a200d1090023])) (IC 16 (BC (C 65536 16 33554432 20 [0x146c400a223402011ee1002314802280a363262008532204201451004a39a04200d412688e3c804400aa184051c40a90068])) (BC (C 65536 16 33554432 20 [0x144101240109f200804a41684d4032944019c250ad10100624c803294a390144cad501002001104614a09a26200d002ae8b])))))) (IC 80 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x13430924008494c842510060008045aa40080220044010088188034844018025410a0281882c802212401a2020088aa2068])) (BC (C 65536 16 33554432 20 [0x8080228cac1a4a51880490022254491269a995d4c28a1a62450d22b0944011e1200d41a61450110309288591d48ac2126885]))) (IC 16 (BC (C 65536 16 33554432 20 [0x2542a13440084044102ea81450d50a2c2401a0055b1659004201113400a3e2805151e026a8e0147350cac9a46566d2a28f22])) (IC 16 (BC (C 65536 16 16777216 21 [0x11008202b16b128668126886190047e90047990066110086c90023210023528a6059004601008302a8810288818a6542])) (BC (C 65536 16 33554432 20 [0x688020b4905a1d200c41a618c0d4630ba401853514c41900621c8031c0a391c3200c202684609554140a091d520046510043]))))) (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x808023b2401a0255d053100444c80310c40110048d1c028e46688035149a500051a8c01004668803428a298832011c19008c])) (IC 16 (BC (C 65536 16 33554432 20 [0x3d441014401a8a480d479008d6880212a9a08c3552c41268828146a384a09a204808f0247403d40c40c40204f20103110084])) (BC (C 65536 16 33554432 20 [0x191040c09a101e200c612a068194090404019c6557033100601880423c00000a200cc79006128803286401053512c402a920])))) (IC 16 (BC (C 65536 16 33554432 20 [0x50802100882395200c8f1006b088010009a23405191a3100834c80200caa60d3200d501006a09513440401a02566d1010065])) (IC 16 (BC (C 65536 16 33554432 20 [0x508022cca388142008ca100686c8031c0401094200809900415080208cac880620040a10020788034a6401846201127a2088])) (BC (C 65536 6 16777216 21 [0x51002231002202208af10043126822e90041])))))))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,13,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31,33,34,37,38,40,41,42,44,45,46,47,48,49,52,53,56,57,60,61,63],[0,4,12,14,28,30,32,35,36,39,43,50,51,54,55,58,59,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 342 46 18 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46w : Code:=(J (J (J (V 218) (V 232)) (J (J (V 247) (J (V 150) (J (J (V 217) (J (V 72) (V 236))) (J (J (V 265) (V 257)) (V 228))))) (J (V 112) (J (V 272) (J (J (J (J (V 74) (V 121)) (V 145)) (J (J (V 78) (V 113)) (J (V 133) (V 140)))) (J (J (J (J (V 9) (V 12)) (J (V 13) (V 16))) (J (J (V 71) (V 144)) (J (V 194) (V 198)))) (V 69))))))) (J (J (J (V 286) (V 188)) (J (J (J (V 274) (J (J (V 80) (J (V 34) (V 50))) (J (J (V 99) (V 175)) (J (V 204) (V 240))))) (J (V 275) (J (J (J (V 66) (V 127)) (J (J (V 49) (V 79)) (J (V 177) (V 210)))) (J (V 63) (V 276))))) (J (V 271) (V 270)))) (J (V 268) (J (V 151) (J (V 178) (J (J (J (J (V 249) (J (V 267) (V 62))) (V 246)) (J (J (J (V 94) (V 197)) (J (V 201) (V 225))) (J (J (V 227) (V 235)) (J (V 256) (V 261))))) (V 273)))))))
def n46h : Code:=(J (J (J (J (J (J (J (J (V 132) (J (V 63) (V 167))) (J (V 46) (J (V 39) (V 118)))) (J (V 135) (J (J (J (V 83) (V 96)) (V 230)) (J (J (J (V 283) (V 288)) (V 169)) (J (V 184) (J (J (J (J (V 337) (V 338)) (V 87)) (V 76)) (V 116))))))) (J (V 27) (J (V 50) (J (V 22) (J (V 256) (J (V 58) (V 62))))))) (V 14)) (J (J (J (J (J (J (J (V 91) (V 198)) (J (J (V 165) (V 194)) (J (V 231) (V 308)))) (J (J (J (J (V 147) (V 156)) (J (V 171) (V 178))) (J (J (V 180) (V 189)) (J (V 191) (V 219)))) (J (J (J (V 220) (V 234)) (J (V 244) (V 260))) (J (J (V 276) (V 280)) (J (V 312) (J (V 88) (V 93))))))) (V 36)) (V 26)) (V 11)) (J (V 4) (J (J (V 81) (J (J (J (J (J (J (V 98) (V 102)) (J (V 142) (V 143))) (J (J (V 160) (V 161)) (J (V 162) (V 209)))) (J (J (J (V 210) (V 229)) (J (V 238) (V 249))) (J (J (V 261) (V 266)) (J (V 272) (V 278))))) (V 114)) (J (V 245) (J (V 155) (V 59))))) (V 3))))) (J (J (V 0) (J (V 24) (J (J (V 57) (J (V 64) (V 55))) (J (J (J (J (J (V 252) (J (J (V 303) (V 306)) (V 45))) (V 30)) (V 82)) (J (J (V 97) (V 277)) (J (J (V 67) (V 77)) (J (V 94) (V 146))))) (J (V 121) (J (J (J (J (V 74) (V 90)) (J (V 149) (V 221))) (J (J (V 235) (V 246)) (J (V 270) (V 319)))) (J (V 111) (V 138)))))))) (J (J (V 104) (J (V 12) (J (V 18) (J (J (J (V 279) (J (J (V 336) (J (J (V 341) (V 51)) (V 53))) (V 47))) (V 247)) (J (J (V 103) (J (V 92) (V 137))) (J (J (V 197) (V 95)) (V 239))))))) (J (V 8) (J (V 17) (J (J (J (V 105) (J (J (V 123) (V 157)) (J (V 243) (J (V 65) (V 182))))) (J (J (J (J (V 227) (V 326)) (J (J (V 60) (V 73)) (J (V 148) (V 172)))) (J (J (J (V 173) (V 181)) (J (V 186) (V 199))) (J (J (V 206) (V 215)) (J (V 226) (V 236))))) (J (J (J (J (V 254) (V 258)) (J (V 298) (V 307))) (J (J (V 309) (V 314)) (J (V 316) (V 322)))) (J (J (J (V 327) (V 339)) (J (J (V 52) (V 61)) (J (V 72) (V 85)))) (J (J (J (V 101) (V 106)) (J (V 110) (V 131))) (J (J (V 133) (V 136)) (J (V 139) (V 141)))))))) (V 25))))))) (J (J (J (J (V 9) (V 2)) (J (J (J (J (J (J (J (J (J (J (V 174) (V 176)) (J (V 177) (V 187))) (J (J (V 196) (V 202)) (J (V 205) (V 214)))) (J (J (J (V 216) (V 241)) (J (V 251) (V 257))) (J (J (V 262) (V 269)) (J (V 281) (V 285))))) (J (J (J (J (V 286) (V 292)) (J (V 297) (V 299))) (J (J (V 302) (V 311)) (J (V 317) (V 334)))) (J (J (J (V 335) (J (V 68) (V 78))) (J (J (V 130) (V 134)) (J (V 140) (V 145)))) (J (J (J (V 150) (V 151)) (J (V 152) (V 153))) (J (J (V 200) (V 201)) (J (V 203) (V 207))))))) (J (J (J (J (J (J (V 208) (V 211)) (J (V 212) (V 213))) (J (J (V 217) (V 218)) (J (V 222) (V 223)))) (J (J (J (V 224) (V 225)) (J (V 228) (V 237))) (J (J (V 240) (V 242)) (J (V 263) (V 264))))) (J (J (J (J (V 265) (V 268)) (J (V 273) (V 275))) (J (J (V 282) (V 284)) (J (V 287) (V 289)))) (J (J (J (V 291) (V 293)) (J (V 295) (V 296))) (J (J (V 310) (V 313)) (J (V 315) (V 320)))))) (V 66))) (V 20)) (V 13)) (J (J (V 75) (J (J (V 294) (V 54)) (V 190))) (J (V 31) (J (J (J (V 84) (J (J (J (J (V 321) (V 323)) (J (V 324) (V 328))) (J (J (V 330) (V 331)) (J (V 332) (V 333)))) (V 70))) (V 120)) (V 271))))) (V 6))) (J (V 10) (J (J (J (V 42) (J (V 32) (V 41))) (V 48)) (J (V 34) (J (J (J (V 21) (J (V 109) (V 125))) (J (J (J (V 56) (V 99)) (J (V 183) (V 267))) (J (J (J (V 71) (V 89)) (J (V 119) (V 163))) (J (J (V 175) (V 304)) (V 35))))) (J (V 49) (J (V 80) (J (V 113) (J (V 127) (V 248)))))))))) (J (J (J (J (V 5) (J (J (V 29) (J (J (V 122) (V 179)) (J (V 250) (J (J (V 305) (V 129)) (V 112))))) (J (J (J (V 117) (J (V 144) (V 168))) (J (J (V 259) (J (V 204) (V 232))) (J (J (V 253) (V 290)) (J (V 300) (V 301))))) (J (J (J (J (V 325) (J (V 69) (V 86))) (J (J (V 100) (V 108)) (J (V 126) (V 154)))) (J (J (J (V 158) (V 159)) (J (V 164) (V 166))) (J (J (V 170) (V 185)) (J (V 188) (V 192))))) (J (V 40) (J (J (J (V 193) (V 233)) (J (V 274) (V 318))) (V 23))))))) (V 1)) (J (V 15) (J (V 7) (V 28)))) (J (J (V 19) (J (J (V 43) (J (V 33) (J (J (V 107) (J (V 79) (V 115))) (J (J (V 124) (V 128)) (J (V 255) (J (J (V 329) (V 340)) (V 195))))))) (J (V 44) (V 37)))) (J (J (V 38) (V 16)) (V 342))))))
def n46j : Code:=(J (J (J (J (J (V 0) (J (J (V 49) (J (J (J (J (V 89) (V 119)) (J (V 163) (V 175))) (J (J (V 304) (V 305)) (V 35))) (V 670))) (V 11))) (J (J (J (J (V 676) (V 80)) (J (V 680) (J (V 113) (V 701)))) (J (V 29) (J (J (V 720) (J (V 127) (V 248))) (V 672)))) (J (V 4) (J (J (V 694) (V 679)) (J (J (V 122) (V 179)) (J (V 250) (V 732))))))) (J (J (J (J (J (V 673) (V 682)) (J (J (V 733) (V 117)) (J (V 721) (V 727)))) (V 17)) (J (J (J (J (J (V 112) (V 144)) (J (V 168) (V 259))) (J (J (J (V 129) (V 204)) (J (V 232) (V 253))) (J (J (V 290) (V 300)) (J (V 301) (V 325))))) (J (J (J (J (J (V 69) (V 86)) (J (V 100) (V 108))) (J (J (V 126) (V 154)) (J (V 158) (V 159)))) (J (J (J (V 164) (V 166)) (J (V 170) (V 185))) (J (J (V 188) (V 192)) (J (V 193) (V 233))))) (J (V 40) (J (J (J (V 274) (V 318)) (J (V 329) (V 340))) (V 23))))) (V 3))) (J (J (J (V 654) (V 33)) (J (J (J (V 107) (V 700)) (J (V 719) (J (V 79) (V 115)))) (J (J (J (V 124) (V 128)) (J (V 255) (V 736))) (V 81)))) (V 10)))) (J (J (J (J (J (J (V 667) (V 132)) (J (V 677) (J (V 63) (V 167)))) (V 34)) (J (V 37) (J (V 655) (J (J (V 703) (V 729)) (V 683))))) (J (J (J (J (J (J (V 738) (V 83)) (V 39)) (V 46)) (V 652)) (J (J (V 686) (J (V 118) (V 707))) (J (J (V 716) (V 730)) (J (V 742) (J (V 96) (J (V 195) (V 283))))))) (J (J (V 135) (J (V 668) (V 663))) (J (J (J (V 230) (V 698)) (J (V 710) (V 728))) (V 651))))) (J (V 342) (J (J (V 28) (J (V 653) (J (J (V 744) (J (J (V 288) (J (J (J (V 337) (V 338)) (V 87)) (V 76))) (V 169))) (J (V 688) (V 718))))) (J (J (V 50) (J (V 22) (J (V 256) (V 678)))) (J (V 25) (J (J (V 709) (V 717)) (J (V 725) (V 726))))))))) (J (J (J (J (J (J (V 44) (J (J (V 737) (V 740)) (J (J (V 184) (V 58)) (J (V 62) (V 91))))) (V 5)) (J (V 2) (J (J (J (J (V 198) (V 715)) (J (V 734) (J (V 116) (V 165)))) (J (J (J (V 194) (V 231)) (J (V 308) (J (V 147) (V 156)))) (J (J (J (V 171) (V 178)) (J (V 180) (V 189))) (J (J (V 191) (V 219)) (J (V 220) (V 234)))))) (V 36)))) (J (J (J (J (J (J (J (J (V 244) (V 260)) (J (V 276) (V 280))) (J (J (V 312) (V 689)) (J (J (V 88) (V 93)) (J (V 98) (V 102))))) (J (J (J (J (V 142) (V 143)) (J (V 160) (V 161))) (J (J (V 162) (V 209)) (J (V 210) (V 229)))) (J (J (J (V 238) (V 249)) (J (V 261) (V 266))) (J (J (V 272) (V 278)) (J (V 303) (V 306)))))) (J (V 114) (V 692))) (V 43)) (V 48)) (J (J (J (J (V 712) (V 245)) (J (J (V 155) (V 59)) (V 723))) (J (V 64) (V 664))) (V 1)))) (J (J (J (V 16) (J (J (V 665) (J (V 691) (J (V 724) (V 739)))) (J (V 55) (J (V 82) (J (J (V 252) (V 67)) (V 30)))))) (J (V 24) (J (J (J (V 685) (V 690)) (J (V 699) (V 704))) (J (J (V 705) (J (V 97) (V 277))) (J (J (J (V 77) (V 94)) (J (V 146) (J (V 45) (V 74)))) (J (J (J (V 90) (V 149)) (J (V 221) (V 235))) (J (J (V 246) (V 270)) (J (V 319) (V 336))))))))) (J (J (V 38) (V 649)) (J (V 19) (J (J (V 13) (V 57)) (J (V 669) (J (V 20) (J (V 111) (V 138))))))))) (J (J (J (J (V 14) (J (J (J (V 247) (V 695)) (J (V 697) (V 711))) (J (J (J (V 279) (V 103)) (J (V 696) (V 706))) (V 661)))) (J (V 15) (J (V 26) (J (V 662) (J (J (V 722) (J (V 47) (V 92))) (J (J (V 137) (V 197)) (V 714))))))) (J (J (J (V 104) (J (V 659) (J (V 675) (V 681)))) (V 7)) (J (J (V 650) (J (V 660) (J (J (J (J (J (J (V 341) (V 51)) (V 53)) (V 65)) (V 95)) (V 121)) (V 105)))) (V 6)))) (J (J (J (J (J (J (J (V 239) (J (V 123) (V 157))) (J (J (V 243) (J (V 182) (V 227))) (J (J (V 326) (J (V 60) (V 73))) (J (J (V 148) (V 172)) (J (V 173) (V 181)))))) (J (J (J (J (J (V 186) (V 199)) (J (V 206) (V 215))) (J (J (V 226) (V 236)) (J (V 254) (V 258)))) (J (J (J (V 298) (V 307)) (J (V 309) (V 314))) (J (J (V 316) (V 322)) (J (V 327) (V 339))))) (J (J (J (J (J (V 52) (V 61)) (J (V 72) (V 85))) (J (J (V 101) (V 106)) (J (V 110) (V 131)))) (J (J (J (V 133) (V 136)) (J (V 139) (V 141))) (J (J (V 174) (V 176)) (J (V 177) (V 187))))) (J (J (J (J (V 196) (V 202)) (J (V 205) (V 214))) (J (J (V 216) (V 241)) (J (V 251) (V 257)))) (J (J (J (V 262) (V 269)) (J (V 281) (V 285))) (J (J (V 286) (V 292)) (J (V 297) (V 299)))))))) (J (J (J (J (J (J (J (V 302) (V 311)) (J (V 317) (V 334))) (J (J (V 335) (J (V 68) (V 78))) (J (J (V 130) (V 134)) (J (V 140) (V 145))))) (J (J (J (J (V 150) (V 151)) (J (V 152) (V 153))) (J (J (V 200) (V 201)) (J (V 203) (V 207)))) (J (J (J (V 208) (V 211)) (J (V 212) (V 213))) (J (J (V 217) (V 218)) (J (V 222) (V 223)))))) (J (J (J (J (J (V 224) (V 225)) (J (V 228) (V 237))) (J (J (V 240) (V 242)) (J (V 263) (V 264)))) (J (J (J (V 265) (V 268)) (J (V 273) (V 275))) (J (J (V 282) (V 284)) (J (V 287) (V 289))))) (J (J (J (J (V 291) (V 293)) (J (V 295) (V 296))) (J (J (V 310) (V 313)) (J (V 315) (V 320)))) (J (J (J (V 321) (V 323)) (J (V 324) (V 328))) (J (J (V 330) (V 331)) (J (V 332) (V 333))))))) (V 674)) (V 42))) (V 9)) (J (J (J (J (V 693) (J (V 66) (V 294))) (V 18)) (J (V 75) (J (V 702) (V 190)))) (J (J (J (J (V 54) (V 708)) (J (V 713) (V 743))) (V 31)) (J (J (V 687) (J (J (V 84) (V 735)) (V 120))) (V 32))))) (J (J (J (V 12) (V 27)) (J (J (V 41) (V 657)) (J (V 658) (J (V 271) (V 21))))) (J (V 8) (J (J (J (V 671) (V 684)) (J (J (V 731) (V 109)) (J (V 125) (J (V 56) (V 99))))) (J (V 656) (J (J (J (V 183) (V 267)) (J (V 741) (J (V 70) (V 71)))) (V 666))))))))))
def n46g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(10,10),(0,0),(14,14),(4,4),(6,6),(19,19)]) (IL [(15,15),(0x68,0x68),(1,1),(2,2),(9,9),(8,8)])) (IB 6 (IL [(11,15),(24,24),(1,0x68),(38,38),(11,11),(0x68,1)]) (IL [(16,16),(5,5),(34,34),(13,13),(15,11),(28,28)]))) (IB 12 (IB 6 (IL [(0x68,14),(19,28),(2,0),(26,26),(17,17),(10,1)]) (IL [(1,19),(44,44),(0,2),(15,19),(12,12),(4,10)])) (IB 6 (IL [(10,14),(2,3),(10,24),(14,0x68),(3,2),(10,16)]) (IL [(1,10),(14,10),(7,7),(48,48),(28,19),(19,15)])))) (IB 24 (IB 12 (IB 6 (IL [(8,14),(14,1),(11,14),(18,10),(6,4),(43,43)]) (IL [(0x68,0x79),(81,81),(10,18),(1,14),(14,19),(19,1)])) (IB 6 (IL [(0,8),(0,19),(2,10),(57,57),(20,0),(19,0)]) (IL [(14,0),(0,14),(9,14),(27,27),(24,19),(0x79,0x68)]))) (IB 12 (IB 6 (IL [(9,15),(15,9),(42,42),(6,0),(0,6),(0,9)]) (IL [(0,20),(0,5),(42,14),(6,10),(25,25),(11,10)])) (IB 6 (IL [(2,9),(19,24),(14,9),(14,8),(1,6),(9,2)]) (IL [(19,14),(16,4),(10,11),(1,15),(14,15),(2,38)])))))
def n46d4:=F Wd 270 (Y n46w 286 512 [0x161ffded4beedd64c8175ae93d4b45f75930c5c4d017bfe])
def n46x4:=(B n46d4)
def n46d5:=F Wd 270 (Y n46w 286 512 [0x1fc361eb92fbb697ac9ee5516b7bcf7e6b0f3c35148f5c72fec9ee5116b27cf7e6b213c3552f593dff359071a8807ac9eeb41b1e91a9fd93dff00c7a4254b4001,0x49eee212a747a9968beeb2688fec9822f76b27bd7cd64f7440b593e785ffdd641822ed641d10235eb0f8af69ea675eb0f8af69eed8ff593dff0e87a46a7f64f7,0xb0c5cdf425f92b03405ee64f4c0bb5cf52fb9bf05eea6b92fbcd5bb3d298c23d6f7531647bb4f75312f594b9b85ac839904bdd6f75312c7ac9ea6b8c81765aeb,0xb215c0f9e8f7594fbd342d76ffeedf8afb990ae0])
def n46x5:=(B n46d5)
def n46d6_0:=F Wd 270 (Y n46w 286 512 [0x44a99b0298cad81ea6256b8f537e6b8f536943eeb8f76d28207aca7c573f1eec051eb27ba98083d206a7f64ab81eecd6425ff00c7ae3de6ac021eb212eb4001,0x86c7ae07bc79ae0ef9d8323d652ff82a3d652ff8223d814c656b2957ecfbadeed5aa7dd715ffdc7d95dcc9eea738f76f3363dd4c4ad71ea6758fbae057ddd35f,0x2d7076bfc0df3d4e64ab81f3ccd71eec5116b8e5fd93dff359071ab5c0f8f39c1df33ab5c7b0ec54bd7076bfc0df3ddce7a7a98423d64ab81eec201eb8f765a,0x495703dd9ac84bfe1b0f593dd4cd8f75312b5bdd4c1e6b8f533ab5c7bb63fa5eb8affeca7deec5af5907b9ec5ac3de799ac9eff9ac838d4523d70397f641ef1e,0x4bd60353fb])
def n46d6_1:=F Wd 270 (Y n46w 286 512 [0xb5c12ffec3e2b0fc7bb987d57b4254e81ea6f39c7aa6acebd61f55ed097739e9ea738f79ab63fd7ef8aee84b992ae07bb359097fc3a1eb133cc391eb133cc381,0x65cc96a2e64b41732598b994fbdda46a7f642b28f753591a9fd93de79ac84bd7cd64f73a8b593ddcc84cf0bffbad1f2fd97a7bb5907bcf0d7b35f12e703ecaa,0x16b7e889766b92ec6e16b81d8c825eeb212e5e260f58975312c7acbf71caf76b212a6b8f532d759097738f7fe09532d17dd6425ebc461eb26e8fec9b63f94f9a,0x19e8298cbd73d3ba07531847ac4ba98b23d703b1507b03a98a43d82555e6bb7deee9e9ffed0975312f593deb5eb212a])
def n46d6_2:=F Wd 270 (Y n46w 286 512 [0x22bba12e64ab81ef5f3592ae07ba205ae3dd48316b82548116bf2c97400b5f96073e8b767a9531b47ae076338f61be1d8cc3d71be3fbfc60b0df0eeba814c65,0x1fda3e2b3a9ffded7ec95703447f64ab81822f738f528b99094c0bb597a7ba7a7b6ae704bffb7e089fded0ade22abda8ffe0ed5b5fd894f8ba9aca7c4a505afdf,0x590aca07bc7bb0d16425dac84aabdd653e25342d64f4c8b59d4fdcf4afb9be8484b9bec7f61f])
def n46d6:=(n46d6_0 ++ (n46d6_1 ++ n46d6_2))
def n46x6:=(I 64 (B n46d6_0) (I 64 (B n46d6_1) (B n46d6_2)))
def n46d7_0:=F Wd 270 (Y n46w 286 512 [0x89761a88187aca7d573f04bb0147ac8571eee6425d4c041eb25594faafd59412ec031eb255c12a73825e6acd625d8bcd703dd9d5ac84b0dc4043d703dd94a011,0x594b1f75cd7c4fee072bddcddf5590160353fb81ea66b81d8cad703dff8254c4ad71effb8254df9ae0953695ae07bb0a843eebba13fb81eea66b825db4a081eb,0x1766b12ed5ab589762f35c7bb7e6b81eecead703dd94a9f75c184564ffdc13657732122b8f7539c12ede66b825d8b62d71effc12ea6256b8f7fdc12a6756b8f7,0x2c9565eadd2304bba0352a66b12ec1e6b92edf8223d64254cd703b195b04a9895aca5dce4a9bf35c9536973eeb825d81c3d674f])
def n46d7_1:=F Wd 270 (Y n46w 286 512 [0x5ae3ddbf35c0ec356b81ecead71ec5aa97ae07bb9c0f75335c0f76528847ae07bb35c0f76756b81eeca50c8f594bfe0b0f592ae09760a8f5cf89766b297fc141,0x129f13fb27bb35c7bb1296bd6750573d3dd8543d64ab81eec291eb8f76140f5c0f76118f5c0e5fd92acbd5ba86015c0df0ae3005eee703d4e703de3ccd61eec1e,0x60976f30f47afcb04bb0f07ac95704bb0e87ac95704bb99097530d87ae7c4bb0d47ae3ddcc82b0d48ae3dd4cd825d4c4ad625d4c1e6b8254cead704bb63fa5eb,0x2ddff57e580580d4fee07a9ce07bff04a9bce725d002e71effb8255357381cfa2cebd7e5825dce7a13fb81eea73825e6acd703dd9d71feb])
def n46d7_2:=F Wd 270 (Y n46w 286 512 [0x2e3dd85ffdd641eed73d3dd86bd703b194823d704bb1007ae6be25ce09b2bb5c136553587d57081f56fe1f561ff56ef1f56ed1827f7061f57e58057077cf7675,0x15a2fbae097af31187aca7c7ec8d7ec9b032e65fb29fb21fb8e57bb592aca09753590979e6b297ef3590973a8b5c6e8cfee2d47f71662ee86a4571eea66b212ee,0x1fe09508bbaea2b3d09fe07ba9897ac84bb5c7bb56bd6425dae095317bae0976268f5c12ec5e260f41a91587ba983dd6425dae3ddce09532d761be25d9ae0976,0x2de8304bb9c12a617fae09762e8f5c12ec581eb81d8a43d704bd79aedf55fe31586f89fd9d415cf4f])
def n46d7_3:=F Wd 270 (Y n46w 286 512 [0x197520c5ae3dd042d725d48016b8f79ab5c0ea3e8b5c0f78f35c12e7216b82555e6eb9ea5dd04ba98da3d7750573d0fdc0ab17740ea632f5c0ec611eb81eec601,0x52a2d6425d262d6425d242d7ef8aee84b990353fb255c0f79e6b255c12f5f35c12e8f16b81ee703dd1c2d704ba345aca7c4bf79ac83a285ae07bba0975379ae0,0x4857e582b2f425ce7a7b9c107d5bbe4abda55bc47d5ed4566be052f5280d0ac836067f64ab830fab77fd59402b83b57ff03db5fdc0fb2ba9ac85704b992ae097,0x5c0fb2b9c12a5173212a117355909500b99094d8bb5fbeabba])
def n46d7_4:=F Wd 270 (Y n46w 286 512 [0x17320bb17320ba17320b917320b817320b517320b417320b317347c56745fbb7ff6f119fb2f5fb29f15cfc1fb83b5fd9d415cf4e5fdc1df7ee06f9ee73d3db576,0x17eb0a155c1c55702155bfc556fd155be048568faace957efaaee95703129f15bd4456f3115ed0addc3057ea4ac7289be2b8de11593744564db11f94fab3f01a9,0x16425d0c3d6425cee3d6425ebdd6425322d702bee6fb11587c5])
def n46d7:=((n46d7_0 ++ n46d7_1) ++ (n46d7_2 ++ (n46d7_3 ++ n46d7_4)))
def n46x7:=(I 128 (I 64 (B n46d7_0) (B n46d7_1)) (I 64 (B n46d7_2) (I 64 (B n46d7_3) (B n46d7_4))))
def n46d8_0:=F Wd 270 (Y n46w 286 512 [0x2c0b1eb81eec0a1eb202b80d4fee07bb9c12a66b825d895ae0976fc1f75c12ee704ba98103d704bb01c7ac84bb0187ac95704bb0107ac95704bb35c12ecea021,0x32ec111eb212ee704a99ae0976256b92edfb3eeb3a55dd2ac84fee07bb9c12fde66b825dbf35c12ecea9f75909fdc7bb9c12ea66b825d895ae0976758fbae097,0x1212ecd704b3a8dc7ac84bb0d47ae09773825d4da5eb213fb8f766b825d894b5eb81eec2a1eb827f700ae097bb297ac84bb35c976fc161eb212ec141eb805701a,0xb92fde66b825d85ffdd703dd86bd7e5805701a9fdc0f773827f704ba9ce0976f39c12f35675eb825d4cd704bb3ae3fd704bb35c12ecea3c1eb])
def n46d8_1:=F Wd 270 (Y n46w 286 512 [0xf59d7abba8ab9e84fee07bba097539c12fde625eb825dab5eb825d8bdd60d4fec3ddcc4ba9cc4bf7983dd704bb2d7590aca0976b86a7f705703ddce097537e,0x16b81d142d703dd122d704fee07ba1c5ae097430b5c12ede6b825d042d704bcd5ae0973b8b5c12e7616b825ebcdd704bb1b47ae07632f5c12ec2ff5c12ec5b1,0x172bdce07b6ae704d95ce09570b9c12a1176bba82b9e84b9c12b0173255bbfeaca0160353fb81ffb826caea6b255fab2825e79ac956504bf79ae09773825d48b1,0x2e0598b99d4fdcf5fb8e21fd90ad5706155941fb80d7ee0])
def n46d8_2:=F Wd 270 (Y n46w 286 512 [0xaaddf55bfc557eaca7d56f2155bc4557e582b2f42bf586f8ae6be2b8e0115c6e88fdc7108ac956501afd92ae06c0cb9c0ba17381702e702dc5ce0fdc12b5176,0x5a3eab3a55fbeabba21594f8aedf15c20557071])
def n46d8:=(n46d8_0 ++ (n46d8_1 ++ n46d8_2))
def n46x8:=(I 64 (B n46d8_0) (I 64 (B n46d8_1) (B n46d8_2)))
def n46d9:=F Wd 270 (Y n46w 286 512 [0x16eb825d897ac4bb07bae0976fdd704bb3af5c12ec371eb825d8b5eb825d85e3d703b0947ae09760b0f5c12ec121eb825db3eeb825d93eeb825da3eeb825d83e,0x1642b3a55dd2aca0ae7a15c7108fdc06a5ce0fdc12f73825602ed704ba9ae097ef35c12e891])
def n46x9:=(B n46d9)
def n46d10:=F Wd 270 (Y n46w 286 512 [0x2e0976])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 11:=by
  have f4:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 3) rfl rfl
  have q4 : L n46T 4 n46d4:=(f4 n46d4 (U 256 64 [0xbd]) (by decide +kernel))
  have e4 : 6 = n46d4.length:=by decide +kernel
  have f5:=S n46cfg (nx:=n46x4) q4 e4 rfl
  have q5 : L n46T 5 n46d5:=(f5 n46d5 (U 512 56 [0x7d92c54bd5e8b058391c942b159ac2fab358170bab0bd289beac39349a0582a0556c155a401b6ae8537d69107c36a0d8a68341a4da82529a0d0013422cde50,0x14aa50703aae2cab0b2b6fe7f255fac26130984fc7e3e5f8fb]) (by decide +kernel))
  have e5 : 53 = n46d5.length:=by decide +kernel
  have f6:=S n46cfg (nx:=n46x5) q5 e5 rfl
  have q6 : L n46T 6 n46d6:=(A (f6 n46d6_0 (Y n46h 342 512 [0x251963ef76bb14776bb5daed84963ae8d6d57131ed1c8837b5cf11f89ae009b806e03f12b1f7efbfaabfc00d3fe8baceb1fabfffa42e1a637b7ed5bfddad081,0x9465376bb5daed76bb5d9febfdbae4689febfd2222225ae4354a1ac068d1b5c1b300d1a3468d881da2076881a7220dee2148dae86c4471c0eddca3bb5daed76,0x5bea752dcd4ea752d1b46dc575ffa7273386c6ec66c75bfd6be69cef9acefacfdba6fa6de6e0dd30c34f43229cdc4fa4e20c93d22220ddaed76bb5daec525376,0x1affccebaebed77e9e98eba7a6318cebf4fd3b70f8f87d5bf98eba7a9e98c69fa39d7be6310400002095cf98c63ae632040800002d9fad7cc631d732040837be,0xd83e63ec8101900000204063187c6b5feb5f4144261620c820ebcde071e0ec6fa6aefeb9f5b0418afbeaad83313faf7ebff5575dae573395575dccdfd7f5673,0x386fc0ed110b6f83f98c810187d339ac3fb07d87b8d02b8cee99d3338c7cce33d87e6318cebf4fd3a9ea7a61f5bbe75cebd6fe631a6024ec5f3000018c3e31f6,0x365f9f7c79ab27cd3003935997b2fec9f34699abf7cd4ca4e5ebf5d449defe72d3f7ead8ff67fce22230ff]) (by decide +kernel)) (A (f6 n46d6_1 (Y n46h 342 512 [0x1b5f07c1f07c1f0b5dcbaf6c425d77c1f08c6d771dc77185d76166fa0c2fe7f82585d760cc27ecdfbaf75fb9a667a34d67392c88a9c74e32091787a71d38e2122,0x16edf0e9bda3edc6b753786eaddbb76eddbb71add56af86d3fa37b57db97b47d4eadacff53ab66f9d9a3bffed1f5befcbdaf85d7b6212ebdaf85d77c2211f022,0x11f0f8f57c7db57d021f620247c63e33ec7d8c7824ebeaf8fb6afa043ec404b76e412c1f3ec7dab9f31f6ad7d02b8ee8d01002e086fbf471b7b57e1bb76eddbb7,0x2fb6df9af37ea6bdf4c7d34f66699a669ce739db7e43e23538c6107c3083086bef8613a10dc63ee841f7421d71f0f882104e843718fba107dd0939de093ec3e,0x1711587e73ae3e38f8f5dfbed9befd3f56ff9ceba7b5bfdc7e9e8f87cfa7b6fdf666999d6ff9a2220ce6b9df4d79bf5334d3d99a6fb33af334e7334cd39cdf4d7,0x3bdb7b1ae799a667fae3469ceb2fdd37560973fd7fb39bfd7fa75dfa7e9d3469d746f4ebd93e3e1f5bfe9ebaea7afd3f4ff5fe9aefb334cc68d5707c3eae1c9d,0xccd3671ccd3339fa7e9ce4f4ce327a64f5cfd3f4e39ce74f4c64f6669ba6699a669b38e669987cfd3f43e1f0f9fa7eb7b6f674eea7aea7bfd1cebd5fe75edff,0xbb7b6f69ccefd3f47327a64f4c9e993d749fa2391c93d2314cd334cd334cd367191a643e0dfa0cc9e993d0d3d306ebf4fd3a18f87c1a7a6327b334cd334c3,0x1b97f6b6bc7e9c3870e5d3f73fc4e30172fdd3fa9bafce5cbf73fa0202cb141d73b88830d3d711114e619861ce61869eb9f5c4539ce6d825ce74ddbd9dfd1eb1f,0x16f74fb760dcedeb3f6fa96eddbb760c1fba96eddfafd6ede3eb52ddbb76e8080808068d5dbe69fa109a3556fdcff509508ddbbf5fb10d5dbe69fafd7e9c38fd,0x16031cd5354c6cc6cd5318e6c26a346b6b6b68d0421864579fbaf1f75e7e7bc7d777fb03b03bf752fdd49d830d4dc0ddfadeedfb80edd8373b06fee36fa96efd,0x188c3fe30e9c09c3a6edfcb870e5755d574fdaeb3b574fd7ed7470e1c21c25f3e0e9fafd074dce1c397af9494d06ac6ad431a86350d1a31b0e0307d60346b060a,0x17860180a46018060783c0a5e0f0783c1e17bfb3e67d10c6e57d30a328ca4a53e9e40404040783c0a4a6baae888f3c8f88c3ab8438dce37886edd4346a95c09,0x251ddaec9f59a80808080cf8a4a41d5f3e520e9a3afa7aef5da368ef9f68f4b8bff753a9d4ea5b8dc6e372be9b8dc6e149632c658ca4a6f9f29d2e14c6fb409,0x4a3]) (by decide +kernel)) (f6 n46d6_2 (Y n46h 342 512 [0x73b2020202014949e783a29be7c1d14ddaed10c61edb9c525376bb6a7535f4dcbb36e714658eecdb9c525376bb14651b909eeee3b8604b3eee604f72c651963,0x269f035b5b4f86d1a7c0b6888b688d16d11a770d6d78ee7869dc8ed45dc222fe8d1a34edfffe8d1a9accd3b77ed7f59dfbe70e4ce1c399d96da28ca36fa294fa,0x83aa080ea825fff63fa38efdf38519c296070e30da399a7183038346a8e669c53872f5f3977fdfbf69f9cb3fc69c1a7368e4c6d70e6d1c39338346aa2f8e1c,0x1f2739b76f39ce739ce780f84d1adadaa09410d3f5bb73468d6767ebf4d44bb7cd3f4d1a1f18f8c37c1be28241d7b194120e8e1c4fa3633871b9ca0941282504,0x2bfebfae070380bbef1a706a94e1c551a35581c607180d1ac182b0581a706c0d1b0346a8d51b03580d00c17d84ee3fbe65f03ff2669dc3f7ced9f9ace731b3,0x55be1d377d6e35bb06eadd61bc3781ade06b756eaddbb76edd6b1a356b7bcbee5f2f80908bfebfae07017c06213d8c20c20af857c346a96f56ae5f72f97c0484,0x8edc01d876e00ec3b0ec3b783b3f5fb103b3f5fa3b0707f1ab1ab8341a068d337c3a6f70371add83786e686f0dd5034c66ef824cddbb76edc6a86a95555468d,0x389fdf79b0b8448080808068d5d723444588f8d58d5c1a0d034699b89096f70371add83786e686f0dd5034c66fc424cddbb76edf803b44295c01dba848ec8e3,0x182091975d2098afc1d7bef31a28093209c104]) (by decide +kernel))))
  have e6 : 175 = n46d6.length:=by decide +kernel
  have f7:=S n46cfg (nx:=n46x6) q6 e6 rfl
  have q7 : L n46T 7 n46d7:=(A (A (f7 n46d7_0 (Y n46h 342 1024 [0x12223848882e4fcae84916b1916424faf1ad57f9e1e3aef897d7dd7b6212ebda8426ebdd7884884220c3b6db6db40021b6eb91c109b6db557ad4c1731f4e9bef,0x621c557c1c4310c82468d1adadadada35690644445b4468b6888800b6888d111170888c88d1e6b6bcf3c356c63122228c4f8ed4625e317a3128aaff78e9dace1,0x64b8ad7dc41911112af8958f949709c41242e0644122314c9013d1111111061906b0e9d8ffebfaf3cf159fb718c48889b886378718863158ce3e47c8c62512,0x55555546a8d560b7ac33580d1ac182b0581b036068d81a3546a8d81ac06a8d51aa51aaa35546ab051aaeaeac06c28d573e4b4547c7e5104b8adfffafe84b925c,0x6a36e61acf55f0d58d5c1a0d1036069982deb0573ec068d60c2181a06c0d540d3186801261b03580d81b0357034d0360c361840d7fff704301bdc40d1b5c1b5c,0x317968c6312980d1a88b57fe749d39b12fb5eafffbd23dace7b4e75af809b6d00b4f4a5bc04861db6916109b6db5c1861abdf0ea3a06b9bcff803f0db6dabbf,0x2bdf6d7dae751dfd529fdae57267ec1335554d31ccea51ac3f34519fdf6951233d60f9476f7da5a313be978226379e5acee1a5bc773c34ee4568bb8444f425dc,0x9ee3fc84b987de7e12b17ef597f1e94c6b757df09f02562f9111111467ac7f2c679e79111fdc8aba2222223c94a4161fd7147ae294751d4a50d58d578a60c0ea,0x1da3458cb1c435e7975d5ef886af583e6962fdf6886961f9a345cb9a3468d17885cd1a4c7797bdebcd263bd47dd963f9f76ee79e7de142557b679edde7a9ea3cf,0x76b6b6b68d5a4191111772345b444400445b44468888b844444645dca33cf28cf28ca32c679e79e7da7f734519a3d64ff73cf2e79e79e79e7b412519466b690,0x18cd774eeb36f1a36f60c17b2f61b1036f5f155731e635585551bde6351b7d164fba25e337b7afc3a96ef72b4c7958feeb79e786ad8ad122228c6318c62468d1a,0xc40d81ab3fca4a6855d4420b37e222180d603568fbba775f84bc68dbd7b442f61a358300123c86ede2215b8dedbc0d59bf48c45cd554336fbd7b3060bdaf8588,0xf91221c8872276a706f673b1b9b1168fb74edb5bdbe91b2131a77188885bd59feee86bba1b10346de346deabda216bfc2deaf65bd60c3f08ee9dd0091111e98,0x261ac206f6c06c0d81bdc40d1ab57ca8b12d3f228854eca21494c4cd60ee9dd30dadacd41830bc68dbd7b66e6af6774ee967fe6c45a7eb37d0fc20d5abe36244,0x2a35468d51a3557b0d551ac06b01a3546c0d1a3563570683440d81a660b7ac169fb01a35830860681b036fbc698c3400930d81ac06c0d81b03606ae068d340d8,0x6704cd6735982f5a8f7d977d97305eabd6a60ce827a0957becbbecb1b78dbd57b2af6bd5583ba619ac068d60c1582f681aee86de346c0d1abd86a8d81ac06a8d,0x1a5154b05260a52914a528b3be0f852d5a85e96d294171d08a9452e52942daf5cdaf5c52947528ea3a94a1ab1aa5298303aab95cdafb5dfd529fd5c12765f1e67,0xa9817613007c0c06ac6b0613030bf8034b8d5b3e346ac68dbc6f006cc03580dbefbd43468d51b78d58d98180d60b1a35636fb0d1aa52d9f52a85d6a17a5b4,0x9e6525385c222225b7e688a4a4888b9111112d72f3c3e24444b1eb2d1588a318c6315a3e1774489b88621c6912f10c7c8f918c4a23545c6a8b93b172f7ae3e0,0x4888f2ae96b911111139ff22223c8e739de8cf467a33d19f49f113e5b7e47391ce4627a299a6699a6699a66234c9bcf9c8e7239c8e726e7e63988ef4623188f6,0x1344b6fcd1111ae4440045b4688888a0888a01f911f765bbe7dd94f3cf8858553d5b3cf6fb9ea3d4f3cf71f0e630f3ddbfa9e7d755d11111111149eb77ca4f3cf,0x5b2e5cbb6db6db6e739cdb8fee7976cf6db73a21c56022225388256020917d130422222220ca84e2225bfea222ee27f488888828080808068d5d72344622222,0x188713e918944b7fcc444627104832a118824809e8888888bcfa2a5071a4432a1071897]) (by decide +kernel)) (f7 n46d7_1 (G 649 n46g (Y n46j 342 1024 [0x2b42c856a0a15a0d6935a5af83ad5bad76e1edc2723942688481020421edf6e1345b7b5b5b5b50fffffffffb76cec6f70ff0b70c2dd171bdb7b441d8dee175b8,0x15a5c185c2b42e17e1c395a175f09a86dbdd259b8774fc32616bbb0ad49856ab8700bc2d2c2b526be1621d21028895c3ba4e1bc5e2116b578bc0cff615a5a761,0x15c58303d98258f43ebdae4dc452adc417c62d9a1f391c9f7d7c60c345b7b5b4ffffffffffffffefef8c8dee1b7616e8b8dedbda20ec6f71ac3dc3f08b843e961,0x97f370febc9178642e5f793075d98bdfd645e19751f7648c18397aeed217ca1f88a3a1e4921850d347d0c7d572e89af10ac85b763b80a16a5c5bb5cb9306143b,0x19281fea929ea4a7368e0d768b6db6db768b768b713697e94d285ffa9cff5726724a7a929c5e5b8aeae5efeb237a46f69a4a1e50f148fafb244fb22eec2b216d,0x45eed4b98927f2a6721842e5b54392abd87c8e1cfee2d345cb973e8b35c4cfe7217a6e44c7d0e677339ed7b6e58e790c2bfab4a7eae6d1cda39b473680e4a694,0x3bebbebcf641140a6b13ea2512c8e0447642e5f595eed5f9ad4bb8ae96db6ccb5722eb3ac8912e689e1c1d90c8e7b20daa505395fdad150859adb5438b97c6,0x32064be4f19332498c4962461f46a8a313390c2330acbdb0754395c997441f6fa18e8345075bebde247df55cb970101762c5f63f631063ad8c14e5141d77487,0xfeafd5cb514da368e4cda3d62713e8bf4a6942ffd4e7fa9de2293393368da24a7a928aeae5f3cc1e46f48ded34926015a5f3e7f2306cc4523ebec913eb04cd7,0x763b8db85f76a868d1057408ddb08dde45032131806020c55457cd992e8c2b21433ddc06dc4505a0aa2a62aa78c1d898c1317c8c48bbb17d9493c3b97e9a4c2f,0x17d020f123ebc5d33b5cbf37177252e7d0f123eb6a5d33995cf6c2b4e8877107dbe9060583776dc2cd77b71a17b5f585ae16be31a5c69745050513e8cc975604,0x218f5e33a75e668e5347c68b627a2c7a3a334e69334d3ae18e818863a705624d3442166b6d94e4a5d6ae42e91af201015aa5b8b293f9526572ba74143b9345dc,0xc4c1ae7b5cc5bb1ba93b526f0b4c98ba3726bb17b16375b1f0b63e232f88cad9195b23332668f8729a2d9a3ba4c8ce93266911d77c75ce5b3ae18bbd70c633d7,0x1edd621ba517b61d85ae16c331a5c6a2828288d1a04d8dd498bed3789b6edb975635c9aeceed8968dc50c51628bee2ecd0a683edd17a55ca8b5c2c534b8d44d7,0x8ad7ff53c79fd79557faf2f8562ac558f6467b232ac5f0f87c5b10f85631110ac5f111198cad878f2d8f848563b57c244a1c0c43e00bb1060898bee2ecd26683,0xfa48fd478f7eae6d1e98b60d79ed0bcd22e13b5f5e9ce6348e1fa053d7a02181ff557fd45b64994926515155562fea2aabfd555622aa8555194329feb5ea8b99,0x673cbccf314c1bb9dc78f0b02bcc0edc04f013c043f405dc04302afa7f0325058148480c0860433c1817edb373c05dc04100ea9203021a47a5e7813ebb00f601,0x1daed5ec67a9bb347db5e3b577b36af0331ec057571e9398c06b07d6fb1cc03715fe6b3949d267d8d6e23e2a750d1b22d6318dce32c499f6479629a14e19dfc6,0x1dadbd835ec7d906366e2a77a19ed605ef2af59a3c2e1736b5b5bf20b9a3eb1eb7d8afb5daac0dd85fb5daabedd8af617f6736ac7b7631ccc8331add8c636d43,0x7fddd6e862d2d7fb08d8c2b4b505ba842130ad4242b4aed4efb5e5b6f66d76aaf62bd9cb7b313b5f5ebd0d6dc4ed43daed796f63eecadbd96f65bd9cece763bc,0x339b175f09a86db852120852e1370ee9f847b28c3e552551926dd6eaf47ad2d2d570e15f2da5856b95f0b10e90c88c2970b7c3ba366d970a61ff7fd1b11b11b1,0xbe7e9ffcfe5bb77cfc9525096659bce19b6383695b5b6f86bc2be57cd7282f2fa05d1ae7e5d6fd6fc3509655aa132a92a8c9b6eb74195a5a645a19548569f870,0x12fe323dcd172ceb24d0371a92c92dff133ac8b86d4eda76508f1b7242e6cfc9cb4311e9284b34c6ce19c6389b0e1f6619f284beb66e1259c5d7bfd9a5b4edb,0x8155d80aa04303c4875212229a164b50d234f25fa09ecdf2dbeb44dc922eeb23a30d16f2a2a65830edeef33aeeb27133cd3bbec5f24bdf33ccc6322ee56ffef5,0x1689bbff989bfd224e8d13454fa4ede6dbcd814053791196fa3eb40cdf2dbeb44dc922ef3225454dfa30d16581685830290d3334ac9018148484848485e6059d6,0x18a829f5b9df5b5b5b6a596d6cdbd364ceb73beb66c5452ccd3e0a82b4d3bfe631ad3df5cae572b95cae51ebcb50dcb44cd78832d0b49e3267bef327b93b72cc,0x511e8e04402a29f8a])) (by decide +kernel))) (A (f7 n46d7_2 (Y n46h 342 512 [0x108421087343a0f868150602a16c15084210c431a1e1886218843a5f862188681506218c621886318f80245eb5debbd4eddbdeb78dbb76ede79bd7dbb765c7f9,0xc438d22ab18863167918b6f2318c4a2518871fa9fb8f7042e6db57042da9ee778e7ce8946316e318b0a318c62b3bc779a8f913a2518c6318c6234df880e93e1,0x5b8dda33871b8f5d8306e4089be6e376e746ddbb7352dcbb5d8f5ce4ff1587b0f3d996cf3dbee7de7aa9e7f67ea79e79ee3f2e61fe29f158c631f08888a2dc4f,0x9f63edaaf98c6d5fcc6417cfa04081020408107681020408134c8102040810204081a34df3d77aed1b72044df371a368d7fe9d1b7353a9d5fdebea753a96e37,0x19cd0cd52a73d77d539ace79b3daf3ae4d537f66b359ce739acfc9ace739cfd1ce6000000006318c631b59f318010204081061be810204080c81000000000104,0xcea756ea76ea652539bebff93acd38ae7109a9c5f97ce4d675126699a73d77e667d35df75bf991a646bcdd9cf7d31f4e67994cd3234cd334cd39988a6634e73,0x19acd72b329714651b9d3727d39cedafca3739ce739c5253373a6e29292965f6d7daeed87e83ae8deb2fab873d71fd75d7f76bed79d4ea753ada7f67f9d4e9d,0x2ace49fd25222229acd66b359acdfd25557996566eae6d7739fd572bfaafebb6bed775714aae3faaafeba6e9e7399edfeace66fecd6799e67359ba6b359acdfd,0x199a7334cd37d993e9ccd3318d399839ce7334cd334cd39913fae222273b79f3b88a730cdc5d55cdaf5c57f55fd57f55fd74b6b9570944fe92964b259ce4b73f,0x4e6b98c6318c6313e227c44f88e462313e988c627d3118c463118c473118c6318c6318c63188c631188c6311cd799a7330739cf5ff998efb331af3766699e73,0xccc51ecfe68d1a50f87ca39bbf73ecbe19ce19cfb1f9ee8c9f0f8e3e39ce472cc7dd7761f393e31e6533188cf4f461f0f9f437d38645747747adfbeccd331cd7,0x5fd57f5555fd555573fddafdcff5f4d77faff5f5dda7df5d27ceba4f8d1ab6fcd11a21e93ec8fc7c3ed87cc7994cc6233d3d1bdebaff5febef722000035df666,0x13ccf3318c631a66998f334cc631a682669a034cd332ab9b5eb99ce739ce559cbaafeaabfaafeabfb955776bed776b8a557339ce5fdbf7d555fd5555555555555,0x98caae18cfaebbb3f9c7c3e3aab8751d4aae194a328ca32946528caae18ca518c6318ca328c739ce7998c7998c7998c7998c6318c6318c6319f5d75f4e739cc6,0x10cc63066318c6318c774fb6fba674d87f98e67d75dda7df4e7d8fcd7dfbe98d733a6d7fcc7318c636bbe67d30f8e3e39d4aae1d4aae673951946528ca51955c,0x5d6ff98c6718c6319c6319c6318c6718c6718c6318c630f831f067306630673066318c198c1866318c1be9aefa6b863e1f0619cc63066318c6318c60cc63066,0x1decf467a31cfb6f9ddfe8e4fab1f27db0f9cd7dedbd9a4335ce1ccd33061800038d774fbafb8e675c3e6718ce718ce318c6718c6339c6bbaeed7ee7d39f65f,0x5bb5b6db72e14b6d9e6db7daf94b6dfe6fa6db3db0b6e6f7ffdf7f81f6c3138fcb2c44def7f05be58b8f9d38f87c3e3baededbafbb7b06738670e66998336f6,0x5baceb6fdb7812e7ffd76fa96eadfd1b76e73b740404040891383f88fd085a11a11a10d70be69a10b9759679648256df7f6b6a25d65965bd3e93db739b0b6df7,0x43800a08084213f67edfba97eea7bd49f52aeddfadf83f576e76fdb7576fa9fd76ffaedff5ff5cedf89f3feb9dbea7f5dbf0ffa96edff5dbabb76eddfadf7ff,0x6dd4edd4e244891225f12f9d44b4f69e71389db38c046020f6db0783ce7c4f9f010b415a0f0beb470da13da13cc2b5015a0c06adf0f03e70da1bce60cc269a0,0xa02005ce0ba737067ee9ce1025ce739ce777eeeee8080300c16be77d7d309308efafa2448911d746f7d7d160c77e7dce2580be9d74bea612612753a9d4ea753a,0x848ab7d5beadf6d72bfb55be596596896d0bd2e5d65965a8e59c8a945d28d8746ca254c874a4e7de9e53bc4218d29c6fb61710b8f91f3f1feb59640720200c0e,0x15295e6a5aa745d16739ceba516b5ad6ba516b5ad675ad05683cafad2c340aed09c270ac2b0e9d83c6fe4340df4304e131d0056140b084217c1f0410fdfbf201,0x1b66ab67c6d706aab8a18d431d7068d18d0e07010ae20346aab831a9431e7d4f3ea6a1aa9f2feacfa1b318d5350c73cfa9e7d4e6a9aa6b0355350d9a94a98c73,0xcca4a7a7f783aebc1d5775d9abe6dd65e7a8ba2e71385ce93542a150aa52150a9cf97f52a2d7db5f6da52db6738b556c4d53566749df434e7334d04d534113,0x1cd5aeb5d6bad759674e11d384384ee7ca5fa70853d5f94e509d7a5215965acffc26d7ced8bf84dc2575cdfd75708ebb8ffe12ebaf3d3a9d4ea753a9d5ba9b509,0x24db9cd936dab6db6aadb6db6dab6db61736455d575af709fdbbbb8ee0bd17bdc5eacb77eeee3b851f7eb7cb1f7efdc2b2cb5755d115755d5755d737f5d3f6ba,0x3c0b63e0306184972fe9f4fa7d2fd7efa5fafd7ef37efdb848838dce37f47e8fd1fa36eddebb060f5fd2ddbfa7a9f6e3f5fbfdfbf5fadc7eb76fe5c387220f8,0xb796db6dcb852db736dbebfca5b6ff37d36d9ed85b737c0f4c470381e9e070309b84f4e13e92f32f301004010049cd539aaf58de00dbeff4df6c7c0e07fbfc0,0x188fdbf6582b0620215528a55883c61d2aac366cdb5eafec10fecb2daf70926db26db739b6f2db6dd0a36fb1f2c6db6db61737e9f4936e7364db7ddbb5b6db,0x10c49b736abdebd5555555637d9af3dd0fe6dea55eaaab197b317e6232aaab198caaaaaaaab18c55555555f4fa4f2e7fcf23c8f2223cf399e7c62f11e7c6239df,0x3188718949fe79e207c55158911144a313e31da8ad18ac63129b739b6445126e21c6919c671f23e46312894709c2631739ce8c436e8dab736d8c6db6de36dc5b,0x2a]) (by decide +kernel)) (A (f7 n46d7_3 (G 649 n46g (Y n46j 342 1024 [0x40a6b6db68b6a1213a6d20a0535b5d46b572e5cb975b6ab572e952a54a952b92a54a952a5705d3442166b6d50e4a5d6a5d235e40202b54b715427f2b995cf641,0x88dd5620e234ab4ab57af90f5a108c02521180480488d5c4714230091188c0244623ac4623ad26f62893a0caede5774d9bc236f10711d6de9ff588dbd0508c5,0x120e41dd562f20fcb4de1be946a37458fd67f3f9ff232ea372336d68484013590748092b6d9083f27fc85cff6fcfcdd960d612573c2492c6c2375988388d5d6e6,0x314aeae176f2bba6cde57579d9ceae3fca2ab4220f23b0d5907d9d93b9dd220eeb32441d249235235612fac25f156122d05802545ad08fd6475dab3f549cd2d9,0x8f36ca01e6dcf63406cdc02d7a6e4b7b7d6ef384d6ef733ac4443b8d113c3dbebd5bb319e3a8d19e37ab9e15d5cf078575777195e7875745e7d628a8a578a8a,0x2cb0cc121f6fa1d5089af10ac85b763b8aa1ce41058e7b622ed7408d01b76b971827b5c9bbf47eac13d7bac01c07f980680e5b2cdb7b7c545454571e310901b,0x205502a81e5a06d03c03cb40bf4cada06d036a4700ba901810c0fa03e80f00f00a424712034857adbeb6f4912fad1491491d1f21dbe826bd24a092aac06f97cb,0x40e240fa480c0ba91e80978607d01f406d032538901819891681d2b6fadbd2ad14914912a2a6f57ad22fd0bd12f4788ba3580df2f96cb7373b6db6d02bcc0cf,0x8140537abd7a568b7d6dec2359be5b7f2eb03ef0300d8fad27b5a8264447a23f9447f9428aaf3546a351a8d40af303300cc02a810fd01c4810c087e80bf6c9fa,0x2ff6706810d0becd769669f9df9c55cff3f62e74b4b346a7ecd4eb4377ae8477def5487d1eadfe2b29ad7cfdf791249e75bb5bb5bb5bb5bb5bbbff9effe74ef5,0xf3707b92a54a5d6a5cb883df7a9d395b7e14a34135a24422608d28910a8a9bcdb2f96cb16ec29ee880058fc152b62e0b6c38173c5053acbf3d33d33df85be6bb,0x7046947944a8a9bcdf2d962814d6db6d16d952a54a95c9484842814d6d76d952972e5cb975b6ab654a5cb8f1e95a688484040569ee3bc3dc952a46bc8040569e,0x2f231b799a1377a7edd0b0720340b6c06cdee9b060270e0366cde426b87fdd2bd1e366f795a16fbdad185bfb85bf47ca25454df59b65b2cdd04ba8e15a34a244,0xa504a02f30c3c6e7881e74551dd3415458d633ce8c3cc03106659aef1b0a2a9cae745b4f73707a7eba33eacc324a0ea507528250179179443bf0ffa8877d387,0x574ba4c1a0396cb8695d5313e7ea40d933a7881e758867595aa2c6b19e7461e60588334d0504f233bb7021ee6e0f0b34bab3ecc69358d28362cea5018d53250,0x409b2ec700a414829052a0295009d2a4e33f35d3203201b373b136461b08799e7a27a1ba25b2d13d2119b6a51a5e564536598e11a512a2a3414a80a54ff27fe,0x1dd4339c479f74b4421e142b42c3ba87b87f3a5633f1be33749fbfd39be33748390520a406e902e9301b366cf33cc60c843ccf364c98879b26508ce3520a5e66,0x1a41fea41480dd20160160366cd9be53a72946946947046946944a8aab46944898234a2442a2a6f37cb65f2d96fad53c2213c2b30cf3652fc38012e9af869869,0x80e40366f0570d9b4db57faffd39a1ba12dba734b6946946947046946944a8a8d01a96a05a8380e0380d01cb65874faa4148290600a41482905203f520ff600,0x1ee1e482a0a57829bd0537a0a82a0a992766d64b976bcf6476a19bfdcb871e6eee772d56a68341a0945823f82520a4148300520a41482901a8d4aad5fc00807f,0x86592664f1b0ac85e978b66cde99a763d2dd926460db6ac2f0d22be28aedec5d5dbcde6f6298a2babbdecaf651bcde6f379bd315d751bcde6f3d2cde6f4c6f4c,0x1effdb993664f2302320dcdc101669f4d4141395cbc5cada31072b95cb0504e5728f5e47af38a629a712f0c8645642a735776b2433d82a7c76a5fc5696217a19,0x43315153adcecab2dd7bf3c6eb65c3be93edab2d0fadadad0fad9b7a19651aba523c02f45bbba5d0b12045452b8c420a82b10f16dd050510676ebd7c1af76e7d,0x5c567b59a361ecfb603f01f5bd6c88f651e8f28e0a8fadea6447b2f923ca23c9551efb79f8a8a591a36e75b9daf3bf25f5b0babbed4b1afad85e29f8a8a829f,0x3c78debe0d7bc5c16e3d9c7b38be22221f0cf36d6200ca084da5cb654616f4879e07ab8f577a9ea7b19ea2fa7ca9651f7a3ce0792aa3dd1fc1f2e3f9e4e630f,0x1163fb58d65eb58e135eb58190cf09acbddaf1ece3b5e3b5e37bc7b2f5f0f09dabdecf8e2f8bd7c71729c615266d6f7b38f12fdaaecdd8f8735a23b3f87ec88,0x296cb6f0a2f2b428bbf77ee5332bbf65654920cb2b2f958360b7865aecacacb7a97e4deefddfbbf1eefd96282bd82bd65658a8a371514190cbe0d7b10977a19,0x2fa5b2b2867fdfe5b49f20ff09f3f1f96e0a0ac1b04dde86595959596f52d96a13ba799b74efddfb94ccaefd95df86595960a089926796cacb7a1965656565bd,0xcf0dfafcff3824eff39ca7161aef0ce96974c34ad1c2d1c421a8e1a614ba6bc14c34c33d33c21d3feff2d0b845c3badd2d107f84ff08825c24a0175ef9a7edb,0x910895f5e6f90728f3ff7c5bfe92e125845d780d3f6dbe97ebfdfe5b49f16f8b7cfc7e0404391c811fc129869869869869869867599d667f57e173db738b9e9,0x2b5346de21e2effe648f51590b6f67371d93f7d636afbcc9ee489cae572b95cadfe3d636dcb5eff35ef93731158faf5eb5d7e1ceeb97ca96be5f4af95c9b])) (by decide +kernel)) (f7 n46d7_4 (Y n46h 342 1024 [0x5d8dd8de61763aebaebb3766f3aebad1d0e9ebbd76e1c38dca1d371a36e3d760c1b9ec743a6e1c38d1b46f7fda37635ffaddd8dbb7353a9d4ea5b9a96e37d4b7,0x5b8dc6e376e3789f03a5cbbb7ad77aab799e6dd72ec6571fe5d75bb764d999f06739ce733ccf39cd3ebbcbbfef5aef59cd5e79e7aa0979e78bab9f5de63c7d7,0x150c6318c6318c76c76c76c73b639ddeddeddeddebf4e1cd4bd760c353025deea5b9dbea752fdd4c0977ba96eddfafd556f1f4df531f5a9d4ea5c3fddeea753a9,0x3338af3c1e7864e97978fbc70e30bb1e1df3cebcebaebaecdd9baf3aef02f55e0172e31a9431cd7318c63bc68d18f8031a8639cd577b37b7b09bd6031cde8c6a,0x25f27cdf51d4735577ea73cd4eb7e3eb3e426423ac7588049d6b57567eaef1fd0093c01273bd3bdbe77ccef4e77a72929cd1df3c5de05d5de1df5eb5deaa7267,0x2ddbb7580002d6b0000a8ea33adf9facf3857be639e66c84c8474eea07502d7fd1ee056bf703c9f62be73bd3bd39dedf33bd9b6df39de9ce0000b5ac00017300,0x13b03b739db9cedd6c16dd83f752fdd49d830d49e043dc0ddfaddf0fdc076ec1b9d844376fee36fa9f46dfd1b73fa33b89f3fa36edcedceddabfea5bea7f5dbb7,0x2a87efeb858855785789aa6a58dae0d5571546a954aa54d535ae0d1aac380c1ebfa984d7360c16346a983053050126024d539ae7350d9ac6cd6631cc049b09b0,0x8c6c380c1f6e06135cd83058d1afac183eb018c049809372fea012735cd53bef1b78c7318ef980936135a96acd5cd552a955d5d5d5d4b5a955d5d5cefc66c263,0x46361c060fb70309ae6c182c68d7d60c1f580c6024c049b97f58093580835acf8c7318f3ea6024d84e6a9a9635635f8fad606cd7350de00c7c018d66e352c68d,0x174cd3339065d941941069cf281c0000e39ce734e66419ca074dd3bf396dfe6cce7999a68104f282799e6735ae6b5ac6ac6bf3f5c40de00c7c018d66e35ac68d,0x4b33312040594044444b0c00399a669c19730f28328034190e0d39e503a0000e86b58669ccc83394199e677e436e3e6cce7999a68104f282799e66e000074cd3,0x42001743686d0cc260e428321c86fce4d30ccc140803940108421380001e6699a6699b2832832832820d39e503a400472394188f3240592c964afce5b9f9b33,0xd160145b9c600745286720cbb34a20832036503802d75b4a5b6c5a6b736a0751d4bf3431a99351020a6505334b696805a799a669db3365065066db5041a73ca0,0x135b9b5066799df9a1a7399a68104f282799db3a00517334cd3a4cd9419419a51041a73ca0b402d76da52db67335b9b5066799df9a1a7399a68104f282799db3,0x2eeee6ebfbd9ce739dbd9cdb6db6dcfbd46db6b6db6dba3751b751d47908d9ed9e7b9ce736ea00517334cd3a4cd9419419a51041a73ca0b402d76da52db673,0x241209777389c4de7cee738d77061ce61d281ce7334dce40f4e39df5c1209777389c4ddfcee738d772909754751cdce9ba9474e8b73aa3754751e423bfa3ab7f,0x8421085675ae0866b4dce5967172e13c2e59ce736db616c27b9b885b0d0219e7c4213fc084f2e5c21705b8862108482d8427711074a073984d373903d38e72,0x17207a71ce15a0b82412705c1eee71388eec038eeb5d3b66813409b8f6da80e40c038e81399d003686d0ad05c1985002b41403fba3b82e09e6199c380400a07ba,0x555555f7faaadab5ab5b4a5b6adab6adab145a914a4528b45a2d16914b68db6dd221d1b6d66db6cf1b59db8862d939b739c7b5c10874a073409b88d37390300e,0x2b45a2d16914b6945d0f3ce73d74a2fc5f87f94a2d7e2fc3addb636bb1b6348db1b63e47c89e4a5c252e509742391c965e1448a345a8a559655a515565956945,0x159e7d28b3cf3ce79d6b3d67771dc0c37722f2fddc89f2e3971acf17186b20c21d15452aaaad28aaaaad969455555555b5db5db694b6d5b56d5b5629148a52294,0x10015f000afa9451aeb554751861aad4751ad6b5bf1f3ae57cbfebfa2842842845dea0000a51625c39ceb5ad677c1f00c30c9e6f8652e3971ae5c62e31719ceb,0x9dcb75294a4c3a06674cd30e20ce7207a74404824e7389c5ddc6719ce802c0174a2cd7a8ea30c331aa3a8d6b5adf9f9d72be5ff5fd1421422ca1152424e75add,0xace1084824e7389c5ddc772dc10d2841d033ba669b96e7207a72ce1084824e7389c5ddc772dc454a043a06774cd371d6b73903d3967220904a57cb739c4e2eee,0x696db39d476aeda8dd374d6ebea1e7399e6ba8e751ae6ebe9db39cd6ea0740e7399a6e7207a7294fae0904a737138bbb94e53821a5083a06774cd372dce40f4e,0xa8542a1084219ce8ba3a81d039d47374cd373aa35b9c81e9cb3b9f6d704824e9ba6e2717771dcb7517474ea39ba749d46ea8d6e5d2951aea39ccf51b9f6d75b4,0x267eff1060ad0568340da180982f41340602a8a18c18304c60bd1821084345514aaaab4a2aaaaad28aaaaaafd7d5542fa17d0d0368542a150ac0603140c502a1,0x5d1d960761d961d79e7476597e8e31d98bfc0ecfefc76875d75d9c197b33827066704e0cce08cce08cce0cbd99c199c19a2e8b8341a29433d19e8cf54a1a0d06,0x5745c1a0d14a19e8cf467aa50d068319fffc4182b415a0d036860260bd04d0180aa2863060c13182f46084210baf3c3b0ecf3d03b2d7f87fbe3b4672f4e01d9d,0x199a7399a682266ba09becdf66739cf389c4e27075e0ebc1e0f0789ccf0fa4f889f403f239c8e7282994113e26f7e5017caf391ce46994cc4820a80940444454,0x15a742b4e0da1b42b415a0ad05d705c1bc8c36f6133e85f4c140e870080210842e39dd389ba7138743ae3c1e0f1399e1cebae39ce789ce21f5f61d374ef3cce7,0x2e76d739d75cfb6dafae75d7602db5dc0601dc03eba1]) (by decide +kernel)))))
  have e7 : 307 = n46d7.length:=by decide +kernel
  have f8:=S n46cfg (nx:=n46x7) q7 e7 rfl
  have q8 : L n46T 8 n46d8:=(A (f8 n46d8_0 (Y n46h 342 1024 [0x178f5c56ba2ad713ad62cf1b45b78c8fb8b8fe0b27d7df158f9f18c48a25189f13e246f1c5748c55afc4f1f23e4631289f13e218c45e38f91f23ee4624651be31,0x13ae0b2b592d792f716447f82ca8ba1e79ce79d745d17e2fc3fca516bf17e1d6476c6d56ff15ab62ba46d8db1f23e44f2fc0bf0a12e8472392cbc289145007bd1,0x1916d5a42d28ba2ce739ceba2e8b5ad6b5d28b5ad6b3ad57fda56ab9f25ad5aba2cad2b4ad2b4bf02fc097f850e7239c96b25ac8888a7cfad64ead64b5d216b2,0xf7114a2a8a555555a2d15555569455555558beaab6e6db9b6d296dab6adab6ac522914a4528b45a2d16914b699aab479568a5a2aab1568aaca473f8dfeb6ad24,0x2f467aa50d06831963fc41ad35ed587f6d296db169ad7ab4d148a2a2863520d431a8f46a452da4f7f88a3b1145c5220d934520d9a475f8e3f16c5285fad45b14,0xdb45d2db4f69ed5dab751d45cbda1cf439e8b5d16ba4bda5b47816e5ae90b5d0eb8a4cffcad6ba26ad6bcd235fdaba2d5aba34cbd5d28ba2e0d065c44520cf46,0x18d236c6d8f91f227941450a284a4a4a5e1448a39a7ac5e3d62a5a2aab3c58af8c8f6b1c92c60962ead6ba2dce39dc75d1745b96b72e945ad6b59d6e76d72cdf,0x16e318ad3fef189a6e247de2ba462b3fe278f91f2318b644512891448db8ad1cd8c48f91f22d318df18944a34550f3d54f55a2d17c5f0ff29455f17c55b636c6d,0x1a775f8bf0eb6e36c6dc76c5748db1b63e47c8b64e6c8e84ba11c8e4b2f0a2451235b6b5d156b89d6b1678da2dbc6448d71c92e2802cc5a5bef3078df8b47e31,0x1416cfa947511294751d44a23d4d27f77aa8ba2af22bfcf2f8db6c4ea9ef8ee9d4759cd55b36552a67fc26aaa5ce24733aac5bef46db39db3f7a2e9ddb5f8df94,0x4f25bbe79773cf3cf23cbf0fc08afa50f51e73d70fde7f8bf0f3e36db1fc0f6cf3dbaa4f83fd27e4fd7a79e7b8ffc1c46d9eb3e2e9e7adb89d4a5294b6fd4a,0xf7be2b5fe26a3e47c8addf3c9a5a488fb92e7fda25b3e468bc092f0a2451233de8bc467c649368d448c4351f23e46f8bd1ec8fb8c495bfc48ca384e12104adff,0x159ceb4c6a751d7d9ce75532f3ad319d97df7df939d698cf959fdfb9e7b4b49a5cbe7a1df690daefe34b4f8dbe3fcdaf3bb6fbc35e2e3f6df4921f791f78ae9f,0xa0b3aaf5abf7df6bfbbef3df7ad6a415d0575c7e85fdde75df7aba8e73aaf415ef5bffbe3bedbe3eef59d77adbf51ce755fbe35d7f7a1be357df1a633bcb78e7,0x9ea528f3fbbcfa2e879ea3d4af2ff0f3cf5cbe79fdcf3cfb636c54751cf25dbe4d9e7b6a3d4f2e7ab67acf8919e7ab7153db1e79ee3da0972ef5de751d47bd6a,0x2b23b4ad5cfe4b92d25d165695a5695a5f817e04bfc287391ce4b592d64444446b593ab59495ae8b25ae99285ac8eb82cad64b5e4bdc596564b223fc165923cf,0x1553aab18c66739ce739ce72aab9556318cce739798c63cc632f6333d56318c6459f8afec631882bb18c6658c6658c6517459ce739d745d16b5ad6ba516b5ad67,0x4fb4fb4fb4f6e8e6e2948a5168b45a2d0fa5b4ed5b52d15558aadaab1b8abf6ab725aade68adc515bbefbef5555555bd558c632f6318c63158c79e79ebefbef5,0x18b696d17dfe6e68172fa52f588556cd9694b6d3e1e33cba888cf9e66210c4a20bb8c2869d8616346fbd1b6d55b5ef45a776d55bef4a775555556cfb5bb694b6d,0x1885eff119abd7e299b488a52fa52f55883c7a55561b366d342557cfdb68172335b79e6cba8efdf31193e3d27ba21ddb70b14efd30add1e3888885e7f1082f1f8,0xc4cdb7350b76b68d1ab6dbe94bd4e7556cd94a74e6af5fcd88bffd78fa005ca301fa36b2cdc489dfbbde78f448c45a22d123dc7b55a9daddac6859b10bbc477,0x1bd77e6ae6af77ab05fbd50cd417efdeb5deabbfd055eff19b1ddf0c0fd77ac42af3f8423b5ed7bed4bf97b55ed5d7bed6162faf70a5253de244ee52531222fdf,0x183418cc0fe20d69af6afffb694b6d8b4d6bd5a68a45151431a906a18d47a352296d3b88a7711492b8a451714cd220d934520d9a776c53bb62998a453b88a668b,0x9e7cbd97b6d2da3679edf7dcfa2e879ea3ce7de7acfa52db4f3c9c67c1ef19f9f3c3e210c48f97a4d313d616da427ae2dd1745c1a0cb88a4520cf467a33d5286,0x54a530bf529473a94a3a8eaa2a8dbcf37df755174577a52f52af3edb4f3a94a51d673556cd977049ff01e6797b35552e6db4cceaad9ef19e7cc1300f7cc27dce,0x2bc9cebbec7cacf51e7a94a51e7da7aad6cf3dbefb9f45d0f3edb6f3d479e7a8ea39f4982879ea3d4f51ebe787c4f3e2b13d67b681e7ac5b23f68492947539ca,0x1bd6b54c0f3d7dbbbd675de98d4739d57b07f982f75e7a77dddeb3aef617ea39ceabe77cedec27e77d304efafbef79e7954759ceaa65e75df63b2fbec73ad5ce7,0x27a2d745ae92f696d1e05ba4ad745d16f533485ae875c532b5d16bcd1a6d5d16ad5d32ba2e8d32f574cd1ebef79ebef3bcf28f7ad4c47d6755ef5ef5fddf79ef,0x159ed2b5d28f51745d1745d174b71aeda2ed5d28ba34d294796b7a8b738e771d745d16e5adcba516b5ad675b9db5d6e3b68ba5b69ed3dabb56ea3a8b97b439e87,0xad1545d260b696ae945d1a694a3cb59ea2cf3d658f3ae8ba2cf5963d74a2d6b5acebb71da7dad27afbb6d3ed3ed3ed3cfa2d461bf4a2e943d0f45d1743e96d3b,0x15172e5cb9759cbacb9752d54a2d4b52cb97623e75aad2f6cc16e3b68ba5b697b556aed534d0bd187fd28ba51542f45517498296d14a534a974a3d45a2ad54597,0x1fc05f818bf9288e4a4d89804c026028e4c67cec0392936222229acd66b359acd4a45926473cdecff65df64a2393d7f5ed4bb6ca4aa59222c91eddce8f28bbd4,0xb0180c0601128f39eb399ec77d4ff3f7879f13cf8973db3cf6fb9fe93cf63ddc9e7a6ebd3cf3cf92e3cf843ec03dc806cf39f174f3cedc4ea3a9b2b656cad950,0x18b1bf3c9e10b944884c7fcd1317f88510b96697851228c43de8bd10f89a891886a31221789e46279158bd1696989189448c3df28fa7d27931bf3ca0f3cf3c8f2,0x139c8e79ccbfc9e1649ab39f25105272723950df601cb247972e79f10b9788797345cd78f085fcf633fc35e4489e17f2244c71c87c489a8ab15f891885d63e47c,0x2db8f871ce73ce271389c6023010783c1e2733c3ead12d31ff239c8e7285a83ce0a09689804c023b00ec67cec0991e6728120a1804444536fce7274e7239d64b,0xac59e368b6f191558e4989fc61ff966279e7973cf2e7973cb9e5cbf85fc3db3d92fb67973d5b3cf56e310a5cf22e4da079e79db3fb9ea3cb9e5cf90f3d4f53db,0x9e5d4baf85fc3fc5f150f0bf882a07c4f7848aa3e7d15589758f91f2279172647ea2657eca7c990fa9205c94bc289147b3de8bc79e37a9715b27fbe2a5cf1397,0x6617d3385f06cb7ce17d399e6799b8e27017d30be985f4e6cf9cf374e79c406b5ce64fe4f0b9a6acebccdf4e79ad1cf39393ccf3cf42f8f3cccf2e5cf3cb97,0x159acd66b3539e6aae54cf37abebdacfb6cb343b9f7dcf339cf33fefbb99d61ad97f87389c2e217380d70b80e1619e2733c3ebebebe8675adf4389ce216b80be,0x19cc7fc9e1734d59cf99be9cf35a39e7272799e743fee93cf33728ee72b673656cae75d728e752b66cae9ba774a8f366be7ba4f359b69dd33ba673795e9ba6b3,0xb192315d8cce73971cee7620f3874e270e875c783c1e2733c39d75c739cf139c43ebec3a6e99ee93b35f3dd3399e6799af138ba6774cee99c438e75cd673cce7,0x1ce56f6cc6cc6cc6ccfcbe317c3d8f1f7b2f679e318f3d7deaaaaeac631b366318c6315d8c8e72b96672c6164b3979e79ebefbef5555ed55d58c6366366cc6cc,0x5acfb57fcb49f5ca10ad1fd996b7f96345f43282be657fb53f79e79e683ecf7efbceab7ced57efbd355a8fa9f31f6757cc6aaaeaeaec63339677ecdfe20fb4df,0x3e322c647250246042cc583fdef5f98d5e5bd77faa0a57a2f9917cf32f65ecfdf9505779e69fe85f7a0af7ded0fd55d731abe635562bb15d5d8c772f65a5fdf9,0x2af7c555d62af98d62c57f22afe322793c5025e5024085022921050230bf7850244bf147d8cf7a2f1fec71bef5c5753a6f8fe5fca789d5f31ac7b621e368b657,0x17615e665dcb1dcbb963197de779e7afbd54ef3cf2abcf3cf3caef3cf341f7b3975e79ece4fbde3cf578fbd54be45f33f787f8cf19fbc678833f1f13fd8e37df1,0x13f31193da1d10e40370b0175d856c2f5ef5ef2abcab7e6ab67f52bcc63cf3197b2f666bcaf3cf3d7ad5fefabf35782365fe08ac79e63af65e7b2edf975dcbab9,0xa635752aabaa6aaf7df70aeb127e1621b4fc47edfb41f07ac15831010aadb54ab11dc67655586cd9b6bd5fd821fd965a0afb70f3af436d3de220ffc8131dcf,0x180d07f5c5b0188364d0183642780e430180e4298d59aacd5cd552a955d5d5d5d4aeaea5687eaeaeaeada7e336131aa1b5fa63858855785785755755752bacc1f,0x125a25f95a6bdadb7e0d068b6d33d19e8cf56da683418cdafe20c15a0ad06d0db0b51018305e82680c0551063060c13182f46084210ca7f880bb10194bf28fe2d,0x2b2d7f598afc48ad15965967faca422456558acd9655966ebeb373f6f7e44dc7d66dfeb2d0da0b2cb48dac47dd65a48fc8df5968c5ef3c59a62b2d1165a27596,0x56555956585968888888585555555585968916559e5956eef5555a73fa9555655562aacaac59a50559563aacab6555685559b59bcfb652b14a08377f43356596,0x10d3e0869f043287d69d0bab4b41f7168385a384e780e569615af215ac390d3e0d3e0e42a596520ab2caaaaaaab2caaaaaaaaaadf7d555659659652ca595055,0x421c87bbe742b37ed0ed6ffe19df4efa1db686bc02f001db6878059d6fb800ad05696b56ac2b4184e7385682b0ad53e0d3e091d3e0df69f04f4f8380a7c15d3e,0x175c820820e75d77e77f3bfbf3bf9075c17047a3d08f47a11e847a11e847a10bc7bc17048cf2309e1c719f8e309e13c278f640c4c8e90320640c8191d0c920721,0x10918f47afa3d08f47a1c00f423d1e847a108f421895a746dfb5615dab4185a384eb5018a3f95a75614d5ad2d643ddf3a19391e847a1a23e3d5a0e42e75d739d,0xc7c8c62513e27c5e38bb3f8863e47c8b023140a278c5cedae73aeb9f6db5f5cebaec05b6bb80c03b807d75d5a75d0ad382abfed5a0da17d5a5a0ad05682eb82e,0x557c5f154f89f15455158ac7c8f913ca0a20a20949494bc28914734f58bc7ac6f558a9562aaacf162be322c058c297907c48a25189f13e2a8b8bf8aac628447c,0xba245128c500dc626e8f8f78b97f8b91f8e131f23e463128862f1c5dafc5cffc46283c718b99ff231fde463ef631783e517a313d4a3cf553d5557c5f0ff17c,0x108426e9bf1bf1c9fc62dc63de2e57db8f78f78b6ff8e131f23e46316c88a2513124044a3137db8f78f78c47fcd8c508918c43ff231fde462ec6398c4a3e38ff,0x213c2784f09e13c27842f04210c2110e77e202e6fe313c2e848de3085defbb7f08631c87c0c42188421084210848241cd0b91f0ab5f0a90888556216c15084e1,0x5b8c5a4f8c7bc48e2846247c8f918c7318bd18c98c6263128b77ce8fc31743ee8c62f185dcf8602f18721f0311e8421cc42108421084212091ba3e2140371,0x5d4fc5cdfc48c4423e47c8e62f464c4c98c6264240ff3cf1091d18c87c648c91923247c8f910c5e3891c622f1c7c8f918c4888a25244a319312783f128c4df,0xa046e374ef83a5de3be3a3a7c77c74bee8f64711c5d5fc5b8fc508f91f2312e2897144c4944c49449449449785189c93bff2cc5d0fb9e8bc6e8f891ab7f8c9bf,0x739cb8672aee19cc4ff747ef3af3b9d2e3fef78ceac7ceebfef78e22fab9df83bc7d9d078d6199677ece7e58fbadf66739cb82bb839d75ce374ebae9fdc82f1f,0xb63dce83d84fbc6ebc6f1c3c70f1af3f841e38772ee5e3cbb1fcfe3fd082bbaeba5f41e3415de357878d5de38cb45f41057cb865c32e0e197070cb8465c2339,0x621385c5f8561a9d821084f3cf83cf78cf777e7c1f11e67c3dc7ba7f71e1886311107c93c9e1f9f047b8f73679edf73ce7a9e5cf56c2c4fcf8cddf3c2adc54f,0x1ce72f318c798c65ec632f63189aac6318c85bec6315d8c6658c0ba13cf3e3178c218f021cd4ecebfc2ea7c310c6310904821084210e9d82e5fef0842ba448de3,0x27cd66a453f26aab39ac67399ed39df7df7aaaaaaadeaaf318c6318c63158c79e79ebefbef555793eaac68fec63199ce739ce72f2fefce72aab9556658c63199,0x18825252222225c929292aaaaaaaaaaaa92ac8aa4a4ab25554a1566b39bcdf9aa19aa54c966539bcff54e65329cf366ecd5354e6c0994d664b359ace739ce6b3,0xa94a52aaaaaaafe02fc04a251292920a4aa4a4a4aa4aa4c052828288827bbea]) (by decide +kernel)) (A (f8 n46d8_1 (Y n46h 342 1024 [0x2a39d4bdcca6aa4ad9b2fbd7626262625f1fbe1f898928851313133899b6d2b14ac108d94f7cd91ffdc89ef3c7a14fc735691642309fe33559654fad358ac4c4,0xcdf3faa226b99f6b1359aacd5671389e6cd55e9aadf35554d55566c9aaacd8a84d555e6ab0b3714bd3f7149494a0ebd1f41dfc0ebbf816cfa0c5fe214421efe0,0x5c32ae197cbf9570cb867355d552c5f597fea55fcae0aaf37d5d55d0570ee14a52bb9aaf735554d5553555555555555541d7505294a55ee7dcd5555562713888,0x188873eff54439cb972b95cae5743a1cae557955caaaaae5592aaae55555555855617ea754eabaaa552a0ebaf47d4b6fd052b49f415c32e197053865f5fbe9f70,0x1518ea528c67a7a328ca3767528ca55e6bd4a3194aeef3194a35e631af328ca3394a75d2ae572b9caae555572aaab9d9aebaf4fdca5294e643eaaae5555739ce,0x2632699e7f99f4c3e38f8e752947529511075194a31d4a3294a329463294633d19e8cf467a33d3d18cf4f46328ca319f4fa9467d35df5f0f9c7c3e3a94751d4a,0x13bf1f66be731df7f9996f9cc77dbe67a33d19e8cf464d32698cfafdf3fa699f4d77d7c7efa73bdff3319f39deef98cf4f4635cc6b9b3d7b7e63f669324c9a6,0x1ec3dcc3240640c1ec13d827b1ec70bfdf39ec70cce13cc3018084f60c810a002f2412f0500fd7ef0aceb0dfda84f338566c0b6fcd82c8c85427b06484e709cd7,0x2c08282828b01441580982111114164a0b24a52956088b058182304b012945057c2a2f28541fb3f7389c4e271fa3f477078ee3b9cdfdff7fa240c817f3f204e1,0xbbbf7744ef13bbbde7c7dc8cbb91eb191195fdc8fbde51247131608b0304b0304b04582c1608b06b196b1945820a3b8b01304225f4413b1051160cd820a2c192,0x23a5c3a67c71223fff7758dce93bac6eeb1c4289109d2d6321eeb1ba1b9ff65dc482cbb3e329f1cf8f25ef5d2897144b8a24a24a24a24a248a248a24b2512592,0xabbc2a3b8ee1dcbb9fc69b04be75d7ffe98e3befb8cb4bf25f65c32e19708cb846739ce5c32e19eefeefee2fed57e6fbf3ddfddee1db839a5d89007dce6975d,0xd822c10ecd822c19739a5d7600fbac1116087323f8d6388758182304b039ce74581d10e8765d0ecbac0e608e87439ddfbbac1de3bc3afeeaef7bac1dd8277577,0x340d521386a90ac21aa432042800bda7678280807f90ad59fd161937d534509ce70aa0c0b65b60b3f643786a90c90ad61874583b88ba61d11607581823a2c160,0xdf354d66c9b65369b2109a9524d4a5aa6c37e8f1d08de33a0740f4a1d7f97f974a2ff2ceb43f48190301fe40c940c8f184e1902b0c95486a90d53458604faea9,0x55389c4e29388542a154a42a1539c0bf52a104104148528a544e710a5417532ea6aa2a7037d45d527354d539c4e265d4cba9a026f29e9a9599ac5153937aa8b3,0x13dbcb723726264b6dc4b4ba2088f3e0f6cf3dbee7e127c1f93e0f3cf3c8f288883dd0e2251e73d4f83d54ff1b7879f13cf8ac4f40f6dd3cf58b707b0ffa2a8a,0x24e97ec5ddbeedb75f6f096dd6f5eb7ef5d289ee51312512512512512512451244dc4e48210b2df76fbb70e7dd6dd0846e18f8e908475b1d2e8e96dd291b91d,0x739cdfe93ba776ff4ac1fd27f4ac42ff63b975da13eebaeb32ebaaeebaee74baf3cf775ebf84f7eeeebdee3a75ebbaf607fbbdd6ef9413ffd8bf6637e5047ff6,0x179ef4fa5e7a3d2bdfe20cffa61d7b2ebd9f4e5dcfe3761d75e7a07fbbe95bff84fa5b4fc7a60bffa632ebb97b3979ece5c1c32e0e19708cb846739ce5c32e19,0x3e9cfa7d305ffd2fdfdbf6823ebe3fda220f83d60ac13d8f63d9c7b382155b6a9df4ba70b670fa501e96e1dfabf6679fa561afaa5096df9b6bd5fd821fd9659d,0x4fee7ac158354baa9755354842efeceac2dac2ea03f66ef5d0fa7779ea39d50dfefaa12b5af5edffb043fb2cb36ebde97a0dfb7e9efe9f4f73cf4df4ebdcfa5d,0x1529d5cdb5cfd2a5377ae9104d157fa54bc099e7e9552c412d96d8684ae136db84972edbaf7ecf41df6ff63cf3cff4c7a635ee7f6cebdc27bfed04ffbfeddfbf7,0xc55d3c4eeac59e368b6f19189763927a3ef4b316de79b69f4c477efde3bc26fa75ee7d2efa73e9f4c19ff4f0309c27f63fd27e13e92f32f32e9c5d38ba2ea73,0xf8ef87f8ef8e9909f1df1d75d3e27bb1fda3fb47f68fed1f23e44f2f7a5ef7de97bdf7a5ef4bde97bd2f0bdec4bde94649ef45e3f31eef75d5c674fadd76f,0x3e47c89e4c026028980c02994c94bc260449805184be7bd178f84ff1bd4b8ae15fdf1599e279ac59e368b6f191558e48f16016627bae9e7bae9f84af9fc26409,0x2f67612fcec26c265730bb099d84cbcc7997b2f6423f562c2ff63c7f6433f6659961eacd3e6b33e6b35f17c3fc5f150f27341503e27c29f8a951fc0a8aac66b1,0x15888892aaaf2aaf77aaaacebf52aaaaaab17f2aaaac2ff62abc5f555915572aab0aab1426f7afcd5796f552d972cb8f3d0c7ecb97ae1f86ff7ab1df86bebb099,0x1601301804c0601ca86f9d807299c8f32828240889804739294a53aaaaaaaaaa555555555555555575d75d873eea94a52aac3bf5555558888888888555855555,0x1cb67ecfdce271389c16fa0b7d1dc1e3b89cfb843f017e087be5d91ca0a6505f80900fcfde278e84a00afed64b3de4b3391e6a4c86c4d8b7cc252c9492601421f,0xe6ab679edf73c3e8f59ccf53db1eaaddfdd6dafbdedaccedbd356d8ad9b6cd98de69f23721f09fdbba5b9dd2e6ee9ef3ba6e99ce739acdb4cf9dd333b799dd33,0x2b9acf7cd6679bd359b21b4db66b2682124e44109e6ba6eba6774dd279d0ff3dd279ccf33ce71389dd33ba6673cdbefddb6d566adcd67ddb56cdf756ddf35673,0x1550aaab1542aac0c90a84e150c0603101880aa86142a15084210a872180a85dd9dd389ba7138743aeee0f1dc4e7dc39d75dd9cfdc4e7108210aeccde75d33bfb,0x430138721880e6c06203101550c285542d942180c810aa854a5295550555555555555555555588beaaa140280541505050aa8542b9aaa179543ddeaaa1a0bea5,0x2108423d6f211e872d91ab3550b0b0b0ad95b2b656cb0b0ab127e214320640c81506480c285b055010f05e880f77c440683fae22f0aae4310a162b60b66cc0c9,0x189feeb66e8f0c4df6c2784f09e13c2784f8940377f75b6bef7b6ae37ced9c3e95b63ad9b6d4be6372423d6de0e5b1eb611eb9b1ef708f47a11e847a11e847a1,0x2dbf3032423d0bc1c84dd382e1e847a3d1e8688f918f47a11e8f4280f423d08f4211e86408641e85befddb6dd75beebefc3ebbb6ebadf77697dddbbea5f3b4be,0xaab18ccb199ce72c665996318e75d739d75c820820e75d77e77f3bfbf3bf9074323a191c190320640c81902ec4bb2179c3d0de46b0ac8ef0aa0709d050b1d6c1,0x128914591c964991befbef5555555bd558c63cc6318c62b18f3cf3d7df7deaaaaeaac6318c5763cc631e63197b18cbd8c67e56318c620c66739ce739ce72aab9,0xb32c630fbef3cf553d5557c631b787f8cf18be33c630f89f1be37c5562aeb167916de45e3d9178f646f63237b19156318cf3f3227964b392ce4954b2a4c6167c,0x2c6318ac63cf3cf5f7df7aaaabaab18c6324631e6318f318cbd8c65ec633f2b18c676ac6318c6318ced8c6318d98cce739ce739ce55572aac6332c66739cb199,0x189448a3122891def5e82bcb7aa96491e7a492f924bd64915e63ccbd97b3f2b150648c918ee5ec91df98a3e4795cc2c99932cce597df7deaaaaaab7aab18c798c,0x562be32282c5b27371dca20954a1494bc2891456392825894b7e37e2118b718f78c46e3de3de2ab18a1123e47c8c628371ef1ef15a3e47c8bc246278c5b22222,0x438f61c450974880cadb731193c2a14a828251a20c6340701b7dfbb6daab7dd57bb6be37e2f9dd7c5f155b89f1ef1545562ab1f23e45056efeeb157758aaab3c,0x2b88288364d0506c91e0a0a09510f77cd062883118c4f462222282c941648fcd39e751d4450b0b068378be2bd19e8d11244f1511cad88b5f61d840385a457485,0x125861fb8195a1da1da1da1d030c3230c320c8e1ac30c30c30c339ae78a7f068341a0cf467a33d19e8d0631a0cb44b44b4472834142d4189e89f6209d8827d882,0x12f7032f7032f708e5ee1785ee44bdc28df1c97b8598da1da1da1da191076da1876da1876f81876da1ace1ac38ac3b435864b0ed23db6876874f830e9f061e43,0x43f28b9e1e1dbe07747e1fc8c3f7476c6d8ad06b8c67f5ad5b1b4f13db1f23e45c3fdaf45eb62efc6f5a0f3192bf703be2b69e27b562cf1b45b78c8ad713cbdc,0x12b49c4fdae93b6c5ff2a7cb41c5a723db059b564bb724b597b85ee111fb81bdfff708fee15d1fb84bf70bdc22f708bdc2c97b8592b43b433e8b873df43b5f6d,0xac4b12c4b1648888211b226c8a3177ff1228a022451312b43b4339af8f197df43b5f6d0d66be5dd1876da1dd1aceb8c7f747695a4b41aca34fad6adb4e47b4ad,0x63efce9e8fa13a4224e9e9d3af3a5f427482bceb3a5c9fe6dd4abf8eff9b74b39670e98eff2364512e26d625896258962f0889c44b12c4f146248a2e258962,0xabc4575789124bfc4578883cd3fd0415de575757be21d68f9e3ffdf11befab77f40f13b3a1115063cd07d9ffcb7f8f7ec79e79e81feebc1c6f4e9fffc49d483f,0x5cf4fca5c82038211b748bf73652e6fa73a7f3dc879f39b739bbecf3d12220f3c821117efc4422447838de7a3cfbd11e903ef7efdf95d5de79e577a22e3f410,0x4a4a50296ca929292a5beeb97cf43cf8f29887c4887c8db25f3d090f6ca4f6fa3fbb7ddb6f3e5276ce8446e46cedf7dc8db652db7d368669f007fbba44fc87f,0x1b6d707e1acba45745a2ef871ec3235d0974927fd865073c656bcfbd762627bf723ef125dc9f0fc48e9898989890e243ee5251f7eedf76d06929ee52df5dd029,0x1eeb77258bbc93f757eb77a2d46d659b73aeb889a643fc4cd899afabffdf48da474f8f78f601dc03a3a63efdaebb6acadff6a326d2d15a5cffb45277f69688d1a,0x944c494491449144964a24b24dacb36db718addfbacb775bbf8b79de274c7ffb565ad59e5a322cb4574ff78ad134b5b6deb2cb2e9123ef15bbaddd6eeb77596,0x569ce93ab4ead2b9f293feb44b4c7fca4cfad13a4b443d5a7385f703eb25c95f8bfe50defce477d82cbab25e0325ef5d2897144b888e2625f1fc4944c490e989,0x191cb12c4b12c4b12c5ef5d2897144b8a2624a2624a24a24a24a24a48922c91649cebae72bd75d913ee7d587efb217dcaf5d7474bb00ee01d1d380770120fdd,0x4d2d77f3f11688b2d7885cbad7fcb5ff2d772beb2cd08e596739059641c820820efcb2df9df9dfcefefcefe41d91cf13d22c4b11948b12d10a22c4b12c43d,0x9a2f1165a2172e68b9a8910bfefcb2dfbf44346a24488b2d122448910b9792ff13f44c71c8b2c6968913356558bacb116fcb7e823ebe3597c6b2d78910d499f,0xc922d234ad7acb4ffbad791f75bbaddd6eeb77827fdd6695bbc07f91691617a47df6a4efed7740d1a17bfb6b685ef7596ee6965a22cd2f4459e5a22cb4435116,0x91f774a7f2372ba1cae6ce40379766bb2d9ee59cb3cb3cb2cd3dd6588fbc847b5dd059643bc434b4458d77dadaefdff2cb7eefb4b2db5df6b6bbfeda35b487e,0x16d56595beeaaeedaacb2b7dd5b77fcaaa82aab77acb6d6b5edaac76de595b62cd9b6cb31b91b3e43db58f58f5a21f1163d63d63cedbc7f67c4b7057db766b9b,0x8f646ef596dad6bdb558ed9d656d8b366db2cc6e46ca43db589625896258962cb6f1492896e25b28973713dca2624a24a24a24a24a25bc944965b22226d659b,0x2c2712c4b12c4b12c4b12c59278a4944904e9713a24a2624a2624a24a24a24a24901124f07c88a249b5966db4165906fba08776ff2cb7e6fbbbfbbfefcefe41d,0x1ce72aab955631996318ccb32c63339ce5cb2ce72cb39cf980fb9f177ce596776f9dedf3a3a7b7cef6fa55fba3d7649e74495eb2c96b5e4ab1c8eb293166c4d96,0x58c6333966599ce737df7deaaaaaab7aab18c63cc6318c62b18f3197b18cbd8c6152ac6318c79e79e8f3ef5f7df7aaacadf556318c631aefb15d8c66739ce739,0x1ce5ece737e7393e739fcb95ce5c233955772cce5996659195ce72ebcf3b7aebf9bdbe16259fc2e72ceff2af9ce58d6ff39cb339ce739ce7397cbeb95ce72aac,0x155552eaa5d4baaaaaaaaaab0ba9762a08172e820a5294aa5fb2eaaa817572eaaaaab05cbc4444442a9782eaab92f05d5555562221dbdebe15e5be165afc2bb9,0x273aceb8c3e7eef3acebeef4c70739e32d5fdf72e1970cdf7dfddee17e737e72fa7d4e1193c2b37e739bf2e1970ca8b97529752ef2972eaaa2ea752f79755517,0x5599cb1d8fe4609c9d6f1de5cb9f39d7dde75f77e7393c1e0e758beb58ed675ac1ef607eb88987eb3aa2f772ee5b0f9d993ad99eefce4f7e72b5c3ebaec7df57,0x2b7dffaf55eef55eab7b05fbd56fbd56f65ecbefbefbd8cbd8c55ea304bcf481fbef3de7befbef3df7df7a954752b2fbd8ee5ecdf7e727bf39befc9efca97278,0x170c9ef7af3abcb7f6bda95e63ccbd97b3f1fe55779e42f39ef5753f675620aec70cbd970bf2e07cb82e5c21599cb1c32e193df7def5f7de7befbefbd8c6295e,0x5c32774f2efcf0783ac7f898be78772ee5b1fe4f9fc69b0faebb20fdf4e78c7edafe0f2f7cf196b3efb970cb867b70707d7ef9fdc232e10e19797f9ce5c32e19,0x13fa37f7fd9fb3fa3793ffaf2cfff5d5fd1abfa33f67ecf0783f71d9e1dcbb9ef27cfe34d841d750ece7ed5e0fd9e32821970cb865c1c32e07cf6e119ce72e19,0xae61faefbf3ea5afde800880087ecfd9fbecfdf67ecfd9ced97c87443a95bfd9cfdf6d7ffb5757575792feafd9cfdf6afdababababc17ff47904fa3efb3cbdf,0xbd9eefccc7f3e5eafae7b856672c4328656a5a988faef5f77f7da9b3fdf7dafef3d55f7df7a082082ba97dad57a0b5f77de8217c19f012fb00902fd4bed6aeef,0x9ef7af3abcb7aa95e63ccbd97b3f1ab15c1883cf2179cf7a9ceac41063b9]) (by decide +kernel)) (f8 n46d8_2 (Y n46h 342 1024 [0x58c7bc631ef18cbfc632ff18c5f18c5f18c633c7bc7bcbfcbfc55f3b5f19e7ef15fc678cf3f78dbc6799ce739ce739caaae5558ccf99f18c6333e67c633cce7c,0x2af31e65ecbd9f8d58ae0c5779e42f39ef5753f675620aec772f67bbf332fcf97afeb9ee1599cb10cabe6fbefbd55555555ef18c7bc632ff18cbfc6317c6317c,0x7bbf3337cf95cc2b33964999327bdebceaf2deaa5798f32f65ecfc6ac570620f3c85e73dea73ab10418e197b2e17e5c0f95cc2b33963865c327bdebceaf2deaa,0x597b3f1ab15c1883cf217ad77a9ceac5ad8ee5ecf77e668faf2b9856672c432864f7bd79d5e5bd54af31e65ecbd9f8d58ae0c91e7a4bce7bd4e75649231dcbd9,0x2a50d4355555550d54355555550d8aaac0df735f73435283555550cea7550d55560380e030e030d543850d43c8701a86a1a8701c06bbdebceaf2deaa5798f32f,0x1c86fa6bbec85f0d6b0cd10680cf07880ccf4f4680e035406fb7cd060e20c1f6680f21c0724d90cc60de8c1c0701a83506aaaaa1aaa95433aa86f2a877a86a1c9,0x16caf467a34446632d321ffcf8f39ea39d56b29fb63bf75778777728d10680e0331961ac38341a03832e20f1019e2033c071067a33d18333d070631a0d01e4d06,0x267a7a339ce72a21f7f9a0ce8833a1d9743b2e319cf46743a1cde6973979abed9dca3b9ce883c1752eb06831e198f865d68dae85d436fb0e228e5d2203744365,0x555d973b2e5736743a1ce57ae9e6bfba1d0676220d063c3999fc439710e88338cf4e7a33d1a0c6341a1d9341b2e72bd75d913ee7d39e32f9a20d0e657f0b510e,0x7b2eecd75412e3dde7ce7172ee73c5de2ee2f05e0f0e2ee2ee882ee2e5dcd95b2c362e5e15d92e5f2e7205cba0e51cea82e5e1c8172f0e56cd95ce73a21d10e5,0x1397ee76d4b9cbab6d972edf739fbb66d85db17637df65cbf7db681e7a0df73ce78f5b40f78f56fb3cb9fe7c7f9f1edb9cdf7ddd36fcee403797201d96decff6e,0xb6c2ed8bb1b882e5e21b40f3d06fb9e73e1b40f90f86e0f2e7c1f07c36e87371ddd10e56f2e8765b8717743a1c7ba1cd972ed9cedde5d6dacbded9db2e72ed97,0x1627e5e42f0e52e5d55b36582e39ce87443a21caae55717572b9b39e1fc3a21cdf65cbf6d9e1bbcbc36b2f7b70d9782ed9782fdf2da9782eadb65cbb7de23bb6,0x273fbafdeebf7ba93dd49ee9c5cbb8eecb9e743af2f0e597bdce2e5dc5d4bae5ca5e0bab9c5cbb9b2b656ce6176c5d8e852e5e15d05c2e5e45fb94bb7dcf950e,0x1efbba71f9dc806f2e403b2df6e2eefcefce3dcb3bb39fb39ce73f67efb39fbfdfbf7eefb39fbefb39fb924924ece7ee492493becf387cfee9fbffba9bffeebb,0xb7dac75bb6cb9cbf73b6ab1d656ff37f96fcb7e6fb9cfddb36c59b2cc6fbecb97efb91b90f90f91b58f58f56de3e43e25b58f58f58f58f837edfba72f8ddee9b,0xcbdf3e021682b41933eb470da13db101809e70b5015a0c1ec13d8273d8eff7ce7b072138649f213cc33387010183d821084276fb58eb76d9ceddeb2db5ad7b67,0x86a90d521c8561c86a9a057409c270ac2b084210da7b4e70abd74e738670fce3f39ce15dab09ed9c4e276ce0e79e0230107b6d84d3acf90ac3337cf983c1e73,0xcdb4cba9db3585e5bc19cbeb5d174235ad7439ce73ad42b0aad74a2d6b5adb2d816c162d74a2d6b5aceb23091864df91de1c85619210ae8123b42709c2b0aea9,0x569359adf359aa6b39ad26aad95b2b66cc9b69b15b528aa554e72ffd4a5b736d91feab5735cd56daba5156db39adadad52ea65d4d53ccd73ccd549ae939ce735,0x16ddd946d4677ef4a775ad6b3aed76def25aba2e916fedb694b6d3da7b576afbd09c74271d3347a99a138e945d287a1e8ba2e84e3a5b45cde53d3529745514a5,0x10c35ac35ac35ac30f2b0c35ac359c33d6186aefed0c35ac30c30c30c30c3690c30c30ce1ac3cd2feef524f75d3bd1deeb5d3b9cfdcfdd68ba2f7ef4a77eeb5f7,0x13ce7ba7acf781b0de07377b790de00f2dbc0186f0061bc019c37803586786f006b6c30d6b0e81bc186b7061ad618618790c3c02430d6186f00619ce1ad618707,0x5dbc392f02c3bdb6da5d3cd5f6cedaac9f39d5b690d73cfd61b6d2eaddc6db66d8eb65b1b0d6b0ddc6b3ae5cfbad9e7b7236af7cf90f8bbedb4867ceff586abe,0xb1beeb5f7fcb3ad0fd2367c87b77b6f1fd9f12dac7ac7ac7ac7ac7ac7c1df6dcd2e6d00de5c80765b23eee9f7eb720e3bbf396e3dcb396b6d6dba1babeede5b,0xd28476da7b4f6aed5f7a2d480bf4cd174cd08e945d287a1e8ba2e8474b68b5b6b6d65acdadbbd65ad7b6da0b2c83676d563acadf75afbb7f965bf36d9b62cd96,0x5b57774fff5394e2ee5394e3dc83974bd67a922cba2d423eeb5d3bacb773f75a2e8bdfbd29dfbacb776ddd946d4677ef4a775ad6b3aed5ad5afb5ea2e8476dab,0x12ea2f7b6a6cba8bb77b6a5d45d5b2ea2fddb2e5db6cdb0bb62ec6fba95dd4a2e5d4a6d03cf41b53681f21ea6fb9ea3d47973d47a8f6dd7ce73af9b53797201d9,0x4b97eedbbb28da8cefde94eea52e5d4b697b7baad5d17455b6ae9455b697b56d6d6af7a17a2a99a2e99a2a945d28b42f45a36a3bbfa5b45a9b5365d45db56ef,0x156cad95b2fe5fcab307d0fcb249248a5ad4a73aab66cb07fe33608d5141fd70b10aad9b2c91242e97977a8a2eba17a2bbaad0b972e5ef2eb45514b975a517bf7,0x10d73c7d61ad06b07d5ffad4edf8bfe1b6df39e29fbab5baf0383781c1b4bc01bc01e437803c86fc7de00cef006ee378035bc01bc01bc01ad4b51d4eaa552b6,0x3439c273856b0ad61084215b9d0dd5ad6b76012e86e57ae9e6bfb997f86b9ebeb0ce1c2cbf39e0372bd756ee3706b586b0f2ead790ddc6b3ae5dfbae75d737ff,0x215864ad7439ce73ae02b0c2d74a2d6b5ad6bc8561cad74a2d6b5aceb5a0ad064efad2e9f05615d0319fd6b5684e1385615d521aa43027d7548721585790aea9,0x561cad74a2d6b5aceb5a0ad064ffad2e9f05615d234fad6ad09c270ac2baa43548604faea90aea9a1ce139c2b5856b084210ac2ead619f7eb5d1749dfeb5ae99,0x1b6d5d28fb6db39c5abb60ba9975381bea2ea799ae725599a95454e7354d513854cba9db3585d5ac33f7d6ba2e93c7d6b5d0e739ceb80ac30b5d28b5ad6b5af21,0x13cd71385ccba9db35cdd52e73ffd4ba2e93cfd6b14ccd7392a5d2713859e6b9ad26b585c2e1356b5666b9cd1f5e6174a42e1739cc3f3ae2d7db5f56ad5cd737d,0x571149c4e1679ae7145c42e1709ab5af335ce69faf30ba52170b9ce62f9d716bedafab56ae6b9bedb6ae947db6d9ce2d5db05d4cba9c0df59753597543ce73,0x57357aead6b9d01fa07eb5ae8ba4f5f]) (by decide +kernel))))
  have e8 : 159 = n46d8.length:=by decide +kernel
  have f9:=S n46cfg (nx:=n46x8) q8 e8 rfl
  have q9 : L n46T 9 n46d9:=(f9 n46d9 (Y n46h 342 512 [0x1ee439d0916bfd60ffe0d3f811f6bb27d7f857fe73fe0104ad7f811fe127e04646d2b2323af7d7248b233f6becf5cfac8d7f97f979eafbefb93f855feb232392b,0x31df6d2bdf766faf7dabbed7b5fcbdae7abdf722f7dd73eb262b3f5ee24aafb5f67693d8fe81d682ceb695b6f96b5af3d59d762fe7a47211c961f91f727722fb,0x645c8475efae4cbd402da5a64ad6a5a8ea75efb576aed5b2b656cad97b5ed56d5fef3d543350b4fd4b5a94e7556cd96d1f8cd8ed516bfae162155b365b3fe10,0x12a48da48da5a7b5dc7ebec8ce7b77c8d6b2a5a65eb4cbd69ed770fae5edb7e73cbd1ef96b97b6cfcbd2397bdf7db4b4ada4fdafb3d9beb695fe5fe5952b6969,0xa0c09181e0ff7d9da7becfd9fb3f67ecfdf67ebffadfefbece9bfbbefb3a1df72581d9f5bfee49da7beda57df67693b4b49d772faceb695b4ad6b5952b3aedff,0x1939ed89b992c3f67ecfd9fb39ce7fcf09fbd8fb39fbefb39fbed091092ebf43b39fbee4efb3f7dc9fa4fd74fb01e1181df67bb7cec0b9ffb3f6760408c0fcc0,0xb1b31b31b33bfcbdaf6cfcf3c85e73dff94fd9d58d9b31dcbd9eefca69f29ab9ee1599cb10cfec952dbb634b6ed9db6ed9db6ed9df6bd0fa6f6c41b76c91b76c,0x13defe7ba6f5fecfd9ee9cdba4a76ba50ba50ba63aefbecfd9fb3f67efb3f57e54f7df674dfddf7d9d0efb3c9df679374f67d7ffb9273def5e75796fed7b52b6,0x29bf8ff7e34dfd7d7fddfe4defa1f4d4dfdfbf7efc7f937f19fb3f6d3df7d9fbece739f37373737b39fbefb39fbed041043b39fbece7ed0410423aba736e9efb,0xbd233bbe4611dfdb105ed9dac8cfd23249249399189b992c2a7bbebf7ddf5fb2a7befbeff5f5ff153de7bfbbfddf6826fe3bebfe34deff1a6a6fe34dfc7dfe3,0x2b22fe5917befb93122ec7f12548ef7af415e5bd54af31e65ecbd9f958a832479e92f924bd64917f49249248c772f648efca691e5730acce592664c952f48c69,0x554ad95b2b656cbf97f2ae07e87e592492454922bb93befb9155b365c07e33608d5182f91c2c42ab66cb24491c8fc922b4c922e7bdc8a917dff23915daa122fe,0x246463dc3fc8c7a80f501efe1efe1ee1bf20f64907b1d49277249211c9dc8849dc9dc9249b7ffe9249244dfd2492492492491ec926cff2491e91ab355daf6aa,0x1ed0ed0c4ff11f4d4dfdfbf7e4d4d93264c992491919191a082082082087efdfbf7efdfbf7efdfbf21f9a64924924924239249249109249249249248e87ad23d,0x190dd498ffe3bf211c84722122127e93f4993264c993264c993264c993264c993264c9924c993b2fe37ed26e9a4dd20315fec8eaffab7fcdfc97fb23d87f19f,0x3aefe6b4ab4e6a017b5567ebe7fabb593255357f2fe54d5d57f29f91644313f593dc5b3e466e88d03748647e859fe811fe375f937f26fe234dfc87ec87d370df,0x1566aaf5fed7bccfd54aa56cad95b2b654d54d55cc7f2ff4d543350cb7d55ffa0a5b9ffbef2bf556cd964c49892a9319bfe6bf264c49931dc49556cd964c498,0x28092d327b69ef41f4d69694d4d4defbcffd348da48f3df23efbcefc8d348d364c993264c993264c993264c99325a7b69efbefbed37b4dec8fb23ee4e7b26dbf,0xba9a9aec99325a64c993264c993264c993264c993264c993264c99327b750080f47ddeda759f77b4076ea0101abfa6a01dfcea6fe4d7535dd4fdd910123a80,0x1ca6a6e5730a9accfecb3f664ca6b24e7f664b1a5d75a63a75d8e9a6d1fd47da5d75d75a5d4d753535d4dd2fdd8ea3a75dd27e3a69b07f4ff69c07ee9fd37f47f,0xdef5e82bcb7aa95e5a12cfcf32f65ecfcac5db7d923cf7ebff497afe916467efdfa493f3cd2cfcf152ceefcf59fafed9f97b676bb5fb24919fbf7e772f6536f,0xc8829091522f7df7276ad9b2a0834aa086e7ebdaab9f5415dac922a0bf97f2ed7ebdf7de8ff19b19dfaa377fdd7e32bf5842155b36542248c4fd64c211254a9,0x2d2d3a4fc75131d34c4e7be4713c4ff0bf1396fc4a1123a627f44e3ff8efc4f17f244a0317f9313cafefff2626ddf566abb5ed54aa56cad95b2b654155505910,0x3f88ca9fc87ee07ca992469696992492c3f23e3fe42392ebf438df91093f49fa4924ec8ebdfaeffd9fe1ffb23c27f07fed0ed0dcff71f2a4a9fdfbf7e2a4a969,0x1924e2fe492492492492492492493264c993264c993264c993264c993264c9932499324993264c992d246d2468474d28707f1d2169fa047fa3a69fc54c75f8a9,0x2e194dcb8313592729b992c4dcfec91919191a082082082087efdfbf7efdfbf7efdfbf21fa491a64924e4fe4ee42392493b92493b93b91092493f49249fa4924,0x15ed9dfe52a5e69634bc54b3bbf3d667b7f6cfdf97bed9f9e78a9bf3dfd7fe5eff76a83135b20db6df648cbf7ef9f93f6d7ec772f6536fca6a6e535729b0a9ac,0x14369fd2fdc038dc33ffedc3a3fe77dc331fcbfdc3a5fedc327f70e67dc321f7041c0a9bdebfb5796fcf573d52a6b60e36071b62a59db6cf589adbb626a6fe,0xf7ff0a805931e2fc49556cd9723f8422dffec38fbec38fbe6ffbb57fbea7fbeefff0e30e3e5ffbb2ff9ffed35353500e34381feec5f43bc0fd0efa7fed042fbf,0x3daacdf5f77d5dab4b4ab656cad95b2952aabcdfafe52a57f2952a84759a8707f1d2ac7f414bdf6b22de3f77fc886e7eaad9b2c7519b1a0faa3bdfeefe333f58,0x63b8ee3b1fed363b8ee23a5fed361041043b39fb923b3f674223b39d08841089312624c989278ee4c7712624c988888931261a559aaefb69569efb52a97befb,0x64d37cf65f19eddf67f2fce7b673fdc93f67927b76739edf8f6fc7b487b487b1fb3f7d9da63b3f87f1d9fb8ecfdc76783f7ff0783c499309b105c8ee0f09bdfe,0x5a7befb3f8ffe4ff7df67ecfd9fb39fb3f6739cfdf67fdfbf7eece7ed37bfddf67ecfd9ff7fbbefbece7e9ffbfddc9249271bf27673f7dc9df7df67ee4ee4924,0x14d236923e17e423abfd722f7bfde7f3deec9f5fc7ebcf7b2339f75f235ad364c99327b93273dee4c992b93264e6bf24e79325364ad7264c9932649fb3f7d9e3a,0x354c954a016d2d2d2bf57fd3fb87d6af7b57abcf7b932567693f77fd9eb3f5f6bedfcf9e9ed7f5fcfebcf4eb695a6fe5a6aff2d3569ab4d5a6ad3569ab3af9df,0x140e75acebfcbfdf9722e45fe5ad6b5fe59d687e924924e3fe4efbefbee45f727721cf248b5c9a7fd52d354e87f2495c8b935491f6bf8fd754a073d53f96baa64,0x50424576bed6829482d7da9473a94b5ab51f2e9a4bad17d5257dae4abb52fe7f5a9473a94b5a902e902ea45b4c922fd7f92e3f5f6b23ee42359d03a1d9e45f6b,0xc9cdfe4c993264a6c993264c993264c9ed6d2aed7edfaae5f5a97dabbed4751d5df6aed5dabbed4b52d49bdfe576aed5daff79ea94a52bb576a5753fde7aa410,0x2af55efc3f7bfabd57bdefde7f5affd3fdcfa6abd57a9a9a9a9a9a9a9a9a9bd1fa6e1feaf55ef13f85fd63ff2fefbf82fddbfe5feefe9a9a9a9b264c9939ec9,0x6b7f]) (by decide +kernel))
  have e9 : 27 = n46d9.length:=by decide +kernel
  have f10:=S n46cfg (nx:=n46x9) q9 e9 rfl
  have q10 : L n46T 10 n46d10:=(f10 n46d10 (U 512 56 [0x3ed5ede7d100783d26101f4407dae082b420b4da2be1e0f598fb56b71f6bd59b6596ba2010592c60d0f036c47d06dc2da0db0836d60d10034400db0036ce0d,0xac0783c7dad8783d6a]) (by decide +kernel))
  exact hh4 n46B q10 (by decide +kernel)

def raw : Nat:=12912936577012838382
def wit : Circuit:=⟨[⟨.or,[4,0]⟩,⟨.or,[3,1]⟩,⟨.and,[3,2]⟩,⟨.not,[8]⟩,⟨.and,[6,1]⟩,⟨.and,[10,5]⟩,⟨.not,[11]⟩,⟨.or,[9,5]⟩,⟨.or,[7,6]⟩,⟨.and,[14,12]⟩,⟨.and,[8,0]⟩,⟨.and,[15,13]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh72 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=n46T) (V:=13) (p0:=2) (p1:=14) (p2:=46) (p3:=62)
    (by decide +kernel) (by decide +kernel) n46B n46L h hlt
end PEqualNP.Outside.V_meta_128491__k13

theorem PEqualNP.Outside.V_meta_128491__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12912936577012838382 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12912936577012838382 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128491__k13.upper, PEqualNP.Outside.V_meta_128491__k13.lower⟩
