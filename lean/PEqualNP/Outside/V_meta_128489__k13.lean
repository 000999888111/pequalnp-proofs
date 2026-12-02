import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128489__k13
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
def Wd : Index Nat:=(IB 280 (IB 140 (IB 70 (IB 35 (IB 17 (IB 8 (IL [0xf0f0000,0x30f0f0f0,0x33ff0000,0x3fff0000,0xc000c000,0xcc000000,0xcc00cc00,0xcf0f0000]) (IB 4 (IL [0xf0f00000,0xf0f0f0f0,0xf3ff0000,0xfcf00000]) (IL [0xfcf0cc00,0xfcf0f0f0,0xfcf0fcf0,0xffff0000,0xffffc000]))) (IB 9 (IB 4 (IL [0xffffcc00,0xfffff0f0,0xc00cc00cc00,0xc000c000c000]) (IL [0xc000cc00cc00,0xcc000000cc00,0xcc000c00cc00,0xcc00c000cc00,0xcc00cc00cc00])) (IB 4 (IL [0xcc00f0f0fcf0,0xeeaa0000cc00,0xf0f00000f0f0,0xf0f030f0f0f0]) (IL [0xf0f0cc00fcf0,0xf0f0f0f0f0f0,0xfcf0fcf0fcf0,0xffff00000000,0xffff00000c00])))) (IB 17 (IB 8 (IL [0xffff000030f0,0xffff0000c000,0xffff0000cc00,0xffff30f0f0f0,0xffffcc00cc00,0xfffff0f0f0f0,0xffffffff0000,0xaa00aa00aa00aa]) (IB 4 (IL [0xcc00cc00cc00cc,0xf000f000f000f0,0xfa00fa00fa00fa,0x500050005000500]) (IL [0x50500000f0f0000,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa,0xc0000000c000000,0xc000000cc000000]))) (IB 9 (IB 4 (IL [0xc000000cc00cc00,0xc000c000c000000,0xc000c000c000c00,0xc000c000c00cc00]) (IL [0xc000c00cc000c00,0xc000c00cc00cc00,0xc000c00fcf0fcf0,0xc00cc000c000c00,0xc00cc000c00cc00])) (IB 4 (IL [0xc00cc00cc00cc00,0xc00ffff0c000c00,0xc0c0c0c0c0c0c0c,0xc0ccccccccccccc]) (IL [0xccc0ccc0ccc0ccc,0xe0e0e0e0e0e0e0e,0xeee0eee0eee0eee,0xf000f000f000f00,0xf0a0f0a0f0a0f0a]))))) (IB 35 (IB 17 (IB 8 (IL [0xf0f00000c000000,0xf0f00000f0f0000,0xf0f00003fff0000,0xf0f0000cf0f0000,0xf0f0000cf0fcc00,0xf0f0000ffff0000,0xf0f0f0f00000000,0xf0f0f0fcc00cc00]) (IB 4 (IL [0xf0fcc00cf0fcc00,0xf0fffff00000000,0xf0fffff0c00cc00,0x1155000033ff0000]) (IL [0x1f001f001f001f00,0x2020202020202020,0x2222222222222222,0x2a2a2a2a2a2a2a2a,0x2f222f222f222f22]))) (IB 9 (IB 4 (IL [0x3030303030303030,0x30f030f030f030f0,0x30f030f030f0f0f0,0x30f030f0c000c000]) (IL [0x30f030f0f0f0f0f0,0x30f0f0f030f030f0,0x30f0f0f030f0f0f0,0x30f0f0f0f0f0f0f0,0x30f0f0f0fcf0f0f0])) (IB 4 (IL [0x30f0f0f0fcf0fcf0,0x30f0ffff00000000,0x30f0ffff30f030f0,0x3232323232323232]) (IL [0x3300330033003300,0x3322332233223322,0x33ff000033ff0000,0x33ff00003fff0000,0x33ff0000f3ff0000])))) (IB 17 (IB 8 (IL [0x33ff0000f3fff0f0,0x33ff0000ffff0000,0x33ff33ff00000000,0x33ff33ff030f0000,0x33ff33ff30f00000,0x33ff33ff30f0f0f0,0x33ff33ff33ff0000,0x33ff33ffc000c000]) (IB 4 (IL [0x33ff33ffcc000000,0x33ff33ffcc00cc00,0x33ff33fff0f0f0f0,0x33ffffff00000000]) (IL [0x33ffffff30f0f0f0,0x33ffffffcc000000,0x33fffffff0f0f0f0,0x3c3c3c3c3c3c3c3c,0x3cf0f0f03cf0f0f0]))) (IB 9 (IB 4 (IL [0x3f003f003f003f00,0x3fff000000000000,0x3fff00000f0f0000,0x3fff000033ff0000]) (IL [0x3fff00003fff0000,0x3fff0f0f33ff0000,0x3fff33ff00000000,0x3fff33ff0c000000,0x3fff33ff0f0f0000])) (IB 4 (IL [0x3fff3fff00000000,0x3fff3fff30f030f0,0x3fff3fff3fff0000,0x3fffffff0c000000]) (IL [0x3fffffff0c000c00,0x40004000c000c000,0x4040404040404040,0x44000000cc000000,0x4444444444444444])))))) (IB 70 (IB 35 (IB 17 (IB 8 (IL [0x44cc44cc44cc44cc,0x4c00cc000c000c00,0x4c0c4c0c4c0c4c0c,0x4c4c4c4c4c4c4c4c,0x4f444f444f444f44,0x50500000f0f00000,0x5050505050505050,0x50f050f050f050f0]) (IB 4 (IL [0x51550000f3ff0000,0x5454545454545454,0x54fc54fc54fc54fc,0x5500550055005500]) (IL [0x5504550455045504,0x5550555055505550,0x5555000000000000,0x5555000005050000,0x5555000033ff0000]))) (IB 9 (IB 4 (IL [0x5555000044000000,0x5555000055550000,0x555500007fff0000,0x55550000cc000000]) (IL [0x55550000dd550000,0x55550000df5f0000,0x55550000f4f0f0f0,0x55550000f7ff0000,0x55550000fdf50000])) (IB 4 (IL [0x55550000ffff0000,0x5555050544000400,0x5555105010501050,0x5555115544000000]) (IL [0x5555400040004000,0x55554000ffffc000,0x5555440005050400,0x55554400ffffcc00,0x55555050fffff0f0])))) (IB 17 (IB 8 (IL [0x5555555500000000,0x5555555540004000,0x5555555550500000,0x55555555cc000000,0x5555cc000505cc00,0x5555f0f04400f0f0,0x5555f0f05450f0f0,0x5555f0f074f0f0f0]) (IB 4 (IL [0x5555f5f530f0f0f0,0x5555ffff00000000,0x5555ffff04000000,0x5555ffff04000c00]) (IL [0x5555ffff05050000,0x5555ffff105030f0,0x5555ffff4000c000,0x5555ffff44000000,0x5555ffff4400cc00]))) (IB 9 (IB 4 (IL [0x5555ffff45050000,0x5555ffff5050f0f0,0x5555ffff70f0f0f0,0x5555ffffc000c000]) (IL [0x5555ffffcc00cc00,0x5555fffff0f0f0f0,0x5d0c5d0c5d0c5d0c,0x5d55ffff00000000,0x5d55ffff0c000000])) (IB 4 (IL [0x5d55ffff0c000c00,0x5d55ffff0c00cc00,0x5f005f005f005f00,0x7070707070707070]) (IL [0x70f0f0f030f030f0,0x75f5ffff30f030f0,0x80000000c000c000,0x80c080c080c080c0,0x88000000cc00cc00]))))) (IB 35 (IB 17 (IB 8 (IL [0x8888888888888888,0x88aa88aa88aa88aa,0x88cc88cc88cc88cc,0x8a8a8a8a8a8a8a8a,0x8c00cc000c00cc00,0x8c8c8c8c8c8c8c8c,0x8f888f888f888f88,0xa0a00000f0f0f0f0]) (IB 4 (IL [0xa0a0a0a0a0a0a0a0,0xa0aaa0aaa0aaa0aa,0xa0f0a0f0a0f0a0f0,0xa2a2a2a2a2a2a2a2]) (IL [0xa2aa0000a2aa0000,0xa2aa22aaa2aa22aa,0xa2aaa2aa22aa22aa,0xa8a00000fcf0fcf0,0xa8a8a8a8a8a8a8a8]))) (IB 9 (IB 4 (IL [0xa8fca8fca8fca8fc,0xaa00aa00aa00aa00,0xaa88aa88aa88aa88,0xaaaa000000000000]) (IL [0xaaaa00000a0a0000,0xaaaa000022aa0000,0xaaaa000088000000,0xaaaa0000a0a00000,0xaaaa0000aaaa0000])) (IB 4 (IL [0xaaaa0000aaaaa0a0,0xaaaa0000cc000000,0xaaaa0000eeaa0000,0xaaaa0000eeaacc00]) (IL [0xaaaa0000efaf0000,0xaaaa0000f8f0f0f0,0xaaaa0000fafa0000,0xaaaa0000fafaf0f0,0xaaaa0000fcf0fcf0])))) (IB 17 (IB 8 (IL [0xaaaa0000fefafcf0,0xaaaa0000ffff0000,0xaaaa020a020a020a,0xaaaa080008000800,0xaaaa0a0a8a0a0a0a,0xaaaa20a020a020a0,0xaaaa22aa22aa22aa,0xaaaa22aafafa32fa]) (IB 4 (IL [0xaaaa800080008000,0xaaaaaaaa00000000,0xaaaaaaaa0000aaaa,0xaaaaaaaa020a020a]) (IL [0xaaaaaaaa08000800,0xaaaaaaaa0a0a0000,0xaaaaaaaa0a0a0a0a,0xaaaaaaaa20a020a0,0xaaaaaaaa22aa0000]))) (IB 9 (IB 4 (IL [0xaaaaaaaa22aa22aa,0xaaaaaaaa80008000,0xaaaaaaaa88000000,0xaaaaaaaaa0a00000]) (IL [0xaaaaaaaaaaaaaaaa,0xaaaaaaaacc00cc00,0xaaaaaaaaeeaaeeaa,0xaaaaaaaafafafafa,0xaaaabfff00000000])) (IB 4 (IL [0xaaaac000c000c000,0xaaaacc000000cc00,0xaaaacc00ca0acc00,0xaaaacc00cc00cc00]) (IL [0xaaaaeeaa0000cc00,0xaaaaeeaa0c00cc00,0xaaaaeeaacc00cc00,0xaaaaeeaaeeaaeeaa,0xaaaaeeaafafafefa]))))))) (IB 140 (IB 70 (IB 35 (IB 17 (IB 8 (IL [0xaaaaf0f0b8f0f0f0,0xaaaaf0f0bafaf0f0,0xaaaaf0f0bbfff0f0,0xaaaafafa0000f0f0,0xaaaafafa30f0f0f0,0xaaaafafabafafafa,0xaaaaffff00000000,0xaaaaffffb0f0f0f0]) (IB 4 (IL [0xaaaaffffbbff0000,0xaaaaffffc000c000,0xaaaafffffafa0000,0xaaeeaaeeaaeeaaee]) (IL [0xaafaaafaaafaaafa,0xacacacacacacacac,0xae0cae0cae0cae0c,0xaeaa00000c000000,0xaeaa0000aeaa0000]))) (IB 9 (IB 4 (IL [0xaeaa0c000c000c00,0xaeaa0c00aeaa0c00,0xaeaaaeaa0c000c00,0xaeaacc00aeaa0c00]) (IL [0xaeaacc00aeaacc00,0xaeaaeeaa00000000,0xaeaaeeaa0c000c00,0xaeaaeeaa0c00cc00,0xaeaaeeaaaeaaeeaa])) (IB 4 (IL [0xaeaeaeaeaeaeaeae,0xaeeeaeeeaeeeaeee,0xafaaafaaafaaafaa,0xb0b0b0b0b0b0b0b0]) (IL [0xb0f0f0f030f0f0f0,0xb300b300b300b300,0xb8b8b8b8b8b8b8b8,0xbb00bb00bb00bb00,0xbbaabbaabbaabbaa])))) (IB 17 (IB 8 (IL [0xc0000000c0000000,0xc0000000cc000000,0xc0000000cc00cc00,0xc0000000f0f0f0f0,0xc0000000ffff0000,0xc000c00000000000,0xc000c00030f030f0,0xc000c000c0000000]) (IB 4 (IL [0xc000c000c000c000,0xc000c000cc00cc00,0xc000c000f0f0f0f0,0xc000c000ffffc000]) (IL [0xc000cc00c000cc00,0xc000f0f0c000f0f0,0xc000ffffc000c000,0xc0c0c0c0c0c0c0c0,0xc0ccc0ccc0ccc0cc]))) (IB 9 (IB 4 (IL [0xc0f0c0f0c0f0c0f0,0xc400cc00c000c000,0xc4c0c4c0c4c0c4c0,0xc4c4c4c4c4c4c4c4]) (IL [0xc800cc00c000cc00,0xc8c8c8c8c8c8c8c8,0xc8fac8fac8fac8fa,0xcacacacacacacaca,0xcc00000000000000])) (IB 4 (IL [0xcc0000000c000000,0xcc000000c0000000,0xcc000000cc000000,0xcc000000cc00c000]) (IL [0xcc000000cc00cc00,0xcc000000fcf00000,0xcc000000fcf0f0f0,0xcc000000ffff0000,0xcc000c000c000c00]))))) (IB 35 (IB 17 (IB 8 (IL [0xcc000c00cc000c00,0xcc00c000c000c000,0xcc00c000cc00c000,0xcc00cc0000000000,0xcc00cc000000cc00,0xcc00cc000c000000,0xcc00cc000c000c00,0xcc00cc000c00cc00]) (IB 4 (IL [0xcc00cc00c0000000,0xcc00cc00c000c000,0xcc00cc00c000cc00,0xcc00cc00cc000000]) (IL [0xcc00cc00cc00cc00,0xcc00cc00f0f0f0f0,0xcc00cc00fcf0f0f0,0xcc00cc00fcf0fcf0,0xcc00ffff00000000]))) (IB 9 (IB 4 (IL [0xcc00ffffc000f0f0,0xcc00ffffcc000000,0xcc88cc88cc88cc88,0xcccc0000cccc0000]) (IL [0xcccccccccccc0000,0xcccccccccccccccc,0xce0ace0ace0ace0a,0xcececececececece,0xcf0f00000f0f0000])) (IB 4 (IL [0xcf0f0000cf0f0000,0xcf0f0f0fcc000000,0xcf0fcc000f0f0000,0xcf0fcf0f00000000]) (IL [0xcf0fcf0fcf0f0000,0xcfcccfcccfcccfcc,0xd050f0f0c000c000,0xd0d0d0d0d0d0d0d0,0xd500d500d500d500])))) (IB 17 (IB 8 (IL [0xd555ffffc000c000,0xd5c0d5c0d5c0d5c0,0xdc50dc50dc50dc50,0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00,0xdd55ffffcc000000,0xdd55ffffcc00cc00,0xddccddccddccddcc]) (IB 4 (IL [0xe0a0f0f0c000f0f0,0xe0e0e0e0e0e0e0e0,0xeac0eac0eac0eac0,0xeaeaeaeaeaeaeaea]) (IL [0xeaeeeaeeeaeeeaee,0xeca0eca0eca0eca0,0xecececececececec,0xeeaaeeaaeeaaeeaa,0xeecceecceecceecc]))) (IB 9 (IB 4 (IL [0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf050f050f050f050,0xf0f0000000000000]) (IL [0xf0f0000030f00000,0xf0f00000c0000000,0xf0f00000f0f00000,0xf0f00000f0f0c000,0xf0f00000f0f0f0f0])) (IB 4 (IL [0xf0f00000fcf00000,0xf0f00000fcf0cc00,0xf0f00000ffff0000,0xf0f030f030f030f0]) (IL [0xf0f030f0f0f030f0,0xf0f0c000c000c000,0xf0f0c000f0f0c000,0xf0f0f0f000000000,0xf0f0f0f00000f0f0])))))) (IB 70 (IB 35 (IB 17 (IB 8 (IL [0xf0f0f0f030f030f0,0xf0f0f0f030f0f0f0,0xf0f0f0f0c0000000,0xf0f0f0f0c000c000,0xf0f0f0f0cc00cc00,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0fcf0fcf0]) (IB 4 (IL [0xf0f0fcf0fcf0fcf0,0xf0f0ffff00000000,0xf0f0ffffc000cc00,0xf0f0fffff0f0f0f0]) (IL [0xf0fcf0fcf0fcf0fc,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300,0xf3a2f3a2f3a2f3a2,0xf3ff0000030f0000]))) (IB 9 (IB 4 (IL [0xf3ff000033ff0000,0xf3ff0000f3ff0000,0xf3ff0000f3fff0f0,0xf3ff33ff00000000]) (IL [0xf3ff33ffc0000000,0xf3ff33fff0f00000,0xf3fff0f033ff0000,0xf3fff3ff00000000,0xf3fff3fff0f0f0f0])) (IB 4 (IL [0xf3fff3fff3ff0000,0xf3ffffff00000000,0xf3fffffff0f0f0f0,0xf4f4f4f4f4f4f4f4]) (IL [0xf5f0f5f0f5f0f5f0,0xf5f5fffff0f0f0f0,0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00,0xfaaafaaafaaafaaa])))) (IB 17 (IB 8 (IL [0xfaf0faf0faf0faf0,0xfafafafafafafafa,0xfbf0fbf0fbf0fbf0,0xfca8fca8fca8fca8,0xfcccfcccfcccfccc,0xfcf00000fcf00000,0xfcf00000fcf0fcf0,0xfcf030f030f030f0]) (IB 4 (IL [0xfcf0cc00c0000000,0xfcf0cc00f0f00000,0xfcf0cc00fcf0cc00,0xfcf0cc00fcf0fcf0]) (IL [0xfcf0f0f0cc000000,0xfcf0f0f0fcf0f0f0,0xfcf0f0f0fcf0fcf0,0xfcf0fcf000000000,0xfcf0fcf0cc00cc00]))) (IB 9 (IB 4 (IL [0xfcf0fcf0f0f0f0f0,0xfcf0fcf0fcf00000,0xfcf0fcf0fcf0f0f0,0xfcf0fcf0fcf0fcf0]) (IL [0xfcf8fcf8fcf8fcf8,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff00ff00ff00,0xff0aff0aff0aff0a])) (IB 4 (IL [0xff0cff0cff0cff0c,0xff44ff44ff44ff44,0xffaaffaaffaaffaa,0xfff0fff0fff0fff0]) (IL [0xfffafffafffafffa,0xffff000000000000,0xffff0000030f0000,0xffff00000c000000,0xffff00000f0f0000]))))) (IB 35 (IB 17 (IB 8 (IL [0xffff000030f00000,0xffff000033ff0000,0xffff00003fff0000,0xffff0000c0000000,0xffff0000c000c000,0xffff0000cc000000,0xffff0000cc00cc00,0xffff0000f0f00000]) (IB 4 (IL [0xffff0000f0f0f0f0,0xffff0000fcf0f0f0,0xffff0000ffff0000,0xffff0000ffffcc00]) (IL [0xffff0000fffff0f0,0xffff0000fffffcf0,0xffff0c000c000c00,0xffff0f0f00000000,0xffff0f0fcc000000]))) (IB 9 (IB 4 (IL [0xffff0f0fcc000c00,0xffff30f030f030f0,0xffff33ff00000000,0xffff33ff0c000000]) (IL [0xffff33ffc0000000,0xffff33ffcc000000,0xffff33fff0f030f0,0xffff3fff0c000c00,0xffffaeaaffff0c00])) (IB 4 (IL [0xffffc00000000000,0xffffc000c000c000,0xffffc000ffffc000,0xffffcc0000000000]) (IL [0xffffcc000c00cc00,0xffffcc000f0f0c00,0xffffcc000f0fcc00,0xffffcc00c000cc00,0xffffcc00cc00cc00])))) (IB 18 (IB 9 (IB 4 (IL [0xffffcc00cf0fcc00,0xffffcc00f0f0c000,0xffffcc00ffffcc00,0xfffff0f000000000]) (IL [0xfffff0f033ff30f0,0xfffff0f0cc00c000,0xfffff0f0f0f0f0f0,0xfffff0f0fcf0f0f0,0xfffff0f0fffff0f0])) (IB 4 (IL [0xffffffff00000000,0xffffffff0000cc00,0xffffffff0000f0f0,0xffffffff0c000000]) (IL [0xffffffff0c000c00,0xffffffff0c00cc00,0xffffffff0f0f0000,0xffffffff30f030f0,0xffffffff30f0f0f0]))) (IB 9 (IB 4 (IL [0xffffffff33ff0000,0xffffffff3fff0000,0xffffffffc0000000,0xffffffffc000c000]) (IL [0xffffffffc000cc00,0xffffffffc000f0f0,0xffffffffcc000000,0xffffffffcc000c00,0xffffffffcc00c000])) (IB 4 (IL [0xffffffffcc00cc00,0xffffffffcf0f0000,0xfffffffff0f00000,0xfffffffff0f030f0]) (IL [0xfffffffff0f0c000,0xfffffffff0f0f0f0,0xfffffffff3ff0000,0xfffffffffcf00000,0xffffffffffff0000]))))))))
def n0T:=0x3e3e3e3e3e3e3e3e
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 5 3 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0d1:=F Wd 561 ((U 512 56 [0x36374]).take 2)
def n0x1:=(B n0d1)
def n0d2:=F Wd 561 ((U 1024 51 [0x1aa649748c5aa5d030]).take 7)
def n0x2:=(B n0d2)
def n0d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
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
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh4 n0B q3 (by decide +kernel)
def n1T:=0x6a6a6a6a6a6a6a6a
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 4 4 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1d1:=F Wd 561 ((U 512 56 [0x2950a]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 561 ((U 1024 51 [0x5d2335290a8c5744283f]).take 8)
def n1x2:=(B n1d2)
def n1d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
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
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 8 170 [0x306a]) (by decide +kernel))
  exact hh4 n1B q3 (by decide +kernel)
def n2T:=0xacacacacacacacac
def n2R : List Nat:=[0,1,2]
def n2E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 4 4 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2d2:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 3:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n2B q2 (by decide +kernel)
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
theorem n3cfg : Cf n3R n3T n3E n3t 0 3 5 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=(J (J (V 266) (J (J (V 402) (V 562)) (V 561))) (J (V 426) (J (J (V 577) (J (V 87) (V 139))) (J (J (V 309) (V 330)) (J (V 372) (V 396))))))
def n3d1:=F Wd 561 ((U 1024 51 [0x1aa632314d50a]).take 5)
def n3x1:=(B n3d1)
def n3d2:=F Wd 561 (Y n3w 577 1024 [0xa54dcc9bc8b])
def n3x2:=(B n3d2)
def n3d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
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
  exact hh4 n3B q3 (by decide +kernel)
def n4T:=0x1ab81ab81ab81ab8
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6204) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x462) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zNil))))))
def n4C:=(BC (C 65536 14 4194304 23 [0x84011c9004604010a100232401121002104010410022040086000002000010000000000180000]))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 14 7 9 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (J (J (J (V 477) (J (J (V 459) (V 564)) (V 399))) (J (V 87) (V 401))) (V 561)) (J (J (J (J (V 403) (J (V 577) (V 42))) (V 228)) (J (V 562) (J (V 218) (J (V 48) (V 68))))) (V 372))) (J (J (V 266) (J (J (J (J (V 84) (V 147)) (J (V 213) (V 226))) (J (J (V 381) (V 565)) (J (J (V 49) (V 83)) (J (V 100) (V 140))))) (J (J (J (J (V 143) (V 211)) (J (V 219) (V 229))) (J (J (V 332) (V 374)) (J (V 383) (V 455)))) (V 563)))) (J (V 479) (V 426))))
def n4d3:=F Wd 561 (Y n4w 577 1024 [0x1f8cd94fa5967d24b3e0c5])
def n4x3:=(B n4d3)
def n4d4:=F Wd 561 (Y n4w 577 1024 [0x4cf8e82af6fa1f18ca3f8e58fe29b1fc3ac18b51fc52c7f18d8fe2af8ca2c7cb41b3997ac6162af8c94f16911f280b1fc6d63c51ea3f89ac78a1d407c55f1462,0x2fe14fe0a7caa990fd600bafe3afe1d7db7af95ebf5b94fe2d])
def n4x4:=(B n4d4)
def n4d5:=F Wd 561 (Y n4w 577 1024 [0x583f5f0b18eafc651fc5a8fe2eb1fc511fc42c7f1f51fc5d4f8e2])
def n4x5:=(B n4d5)
def n4d6:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 7:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 16 128 [0xa]) (by decide +kernel))
  have e3 : 4 = n4d3.length:=by decide +kernel
  have f4:=S n4cfg (nx:=n4x3) q3 e3 rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 32 102 [0x100400e03a0a5109a0020873c5c0480e00c0a0090e94c0a00986f0040e2ac094ad404b4897842228c01]) (by decide +kernel))
  have e4 : 35 = n4d4.length:=by decide +kernel
  have f5:=S n4cfg (nx:=n4x4) q4 e4 rfl
  have q5 : L n4T 5 n4d5:=(f5 n4d5 (U 64 85 [0x10410410c01040290824c10410c00820920840000820830c20aea020a00810900810420420800840820830a708108e30f301041041041044104104104101101,0x1a02301824096200110155e0410420810041000410c3653bea7c308210000400010000098208010070004049734d0830833964155030041000c3082741053503,0x20830820833e40420a109e1450800020821000045ec003b401000110400041000041000040010010490006c20800c3000c2b000040589909041041041041241,0x2102002b02]) (by decide +kernel))
  have e5 : 11 = n4d5.length:=by decide +kernel
  have f6:=S n4cfg (nx:=n4x5) q5 e5 rfl
  have q6 : L n4T 6 n4d6:=(f6 n4d6 (U 32 102 [0x20425e6420e43c0c2e206b60bc340c423]) (by decide +kernel))
  exact hh4 n4B q6 (by decide +kernel)
def n5T:=0x6aaa6aaa6aaa6aaa
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,10,14),(3,6,14)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0xcccc,4,[0,2,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zNil))
def n5C:=(BC (C 65536 4 131072 30 [0x8023c011a00880000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,3,5,7,9,11,13,14],[0,2,4,6,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 4 8 8 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 4 256 [0x39500000]) (by decide +kernel))
  exact hh4 n5B q4 (by decide +kernel)
def n6T:=0xacccacccacccaccc
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zNil))
def n6C:=(BC (C 65536 1 2 512 [0x0]))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 1 8 8 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6d3:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n6B q3 (by decide +kernel)
def n7T:=0x88f088f088f088f0
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zNil))
def n7C:=(BC (C 65536 1 2 512 [0x0]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 1 6 10 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7d3:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n7B q3 (by decide +kernel)
def n8T:=0x788078807880788
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zNil))
def n8C:=(BC (C 65536 3 131072 30 [0x4011e00880000]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 3 5 11 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 4 256 [0x2400]) (by decide +kernel))
  exact hh4 n8B q4 (by decide +kernel)
def n9T:=0x7888f8007888f80
def n9R : List Nat:=[0,1,2,3,4]
def n9E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,3,19)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xaaaaaaaa,7,[1,2,3,4],false),(0xf0f0f0f,5,[3,0,1,4],false),(0xffff0000,5,[0,1,2,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x86421) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x82064) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n8B n8L (by decide +kernel)) (zNil))))
def n9C:=(IC 16 (BC (C 65536 16 2097152 24 [0x803404019c2008e1004508031840188200841004108011040084200c010043080202000000000100000])) (BC (C 65536 1 131072 30 [0x1006b])))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[7,8,9,10,11,15,19,23,24,25,26],[0,1,2,3,4,5,6,12,13,14,16,17,18,20,21,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 17 11 21 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d7:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 8:=by
  have f7:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 6) rfl rfl
  have q7 : L n9T 7 n9d7:=(f7 n9d7 (U 32 102 [0x10001ee0004d1304b5000529128188e6104200042108422084410842108421]) (by decide +kernel))
  exact hh4 n9B q7 (by decide +kernel)
def n10T:=0xbebebebebebebebe
def n10R : List Nat:=[0,1,2]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 0 6 2 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d1:=F Wd 561 ((U 512 56 [0x3908b]).take 2)
def n10x1:=(B n10d1)
def n10d2:=F Wd 561 ((U 1024 51 [0x1c85d10a8c5aa4288b]).take 7)
def n10x2:=(B n10d2)
def n10d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4:=by
  have f1:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 0) rfl rfl
  have q1 : L n10T 1 n10d1:=(f1 n10d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n10d1.length:=by decide +kernel
  have f2:=S n10cfg (nx:=n10x1) q1 e1 rfl
  have q2 : L n10T 2 n10d2:=(f2 n10d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 2 = n10d2.length:=by decide +kernel
  have f3:=S n10cfg (nx:=n10x2) q2 e2 rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh4 n10B q3 (by decide +kernel)
def n11T:=0xbeeebeeebeeebeee
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n11C:=(BC (C 65536 4 131072 30 [0x8023c011800010044]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,15],[0,4,8,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 4 12 4 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 4 256 [0x380555]) (by decide +kernel))
  exact hh4 n11B q4 (by decide +kernel)
def n12T:=0xe8e8e8e8e8e8e8e8
def n12R : List Nat:=[0,1,2]
def n12E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 4 4 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n12B q3 (by decide +kernel)
def n13T:=0x1818181818181818
def n13R : List Nat:=[0,1,2]
def n13E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 0 2 6 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=(J (J (V 426) (J (J (J (V 456) (V 563)) (J (V 577) (V 48))) (J (J (V 210) (V 402)) (J (V 562) (J (V 84) (V 85)))))) (J (J (J (J (J (V 87) (V 99)) (J (V 146) (V 218))) (J (J (V 226) (V 309)) (J (V 399) (V 433)))) (V 266)) (J (V 561) (V 372))))
def n13d2:=F Wd 561 (Y n13w 577 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n13x2:=(B n13d2)
def n13d3:=F Wd 561 (Y n13w 577 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n13x3:=(B n13d3)
def n13d4:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f2:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 1) rfl rfl
  have q2 : L n13T 2 n13d2:=(f2 n13d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n13d2.length:=by decide +kernel
  have f3:=S n13cfg (nx:=n13x2) q2 e2 rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh4 n13B q4 (by decide +kernel)
def n14T:=0xbde8bde8bde8bde8
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x5555,4,[3,1,2],false),(0x3333,3,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[1,3,0],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,5,[1,2,0],true)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x2640) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x4026) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x1426) n13B n13L (by decide +kernel)) (zNil))))))))
def n14C:=(IC 16 (BC (C 65536 16 4194304 23 [0x84010d1004348850f100428000010000000000310021c0000310047c4011580000c4010f1004120000280000])) (IC 16 (BC (C 65536 16 4194304 23 [0x84008726741c981161004144010624123c9a48c1004604011f10040c9891210023c995031002004011110021])) (BC (C 65536 14 4194304 23 [0xc4011b2202188850f26a2249048f22120c4008f10022c9910524321c90d0b26640c9a48910023]))))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[],[1]],[3,5,6,7,8,10,11,12,13,15],[0,1,2,4,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 46 10 6 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=(J (J (J (J (J (V 151) (J (J (J (J (V 314) (V 332)) (V 48)) (V 227)) (J (V 228) (J (V 68) (V 85))))) (J (V 330) (V 483))) (V 266)) (J (V 372) (J (J (J (J (J (V 137) (V 146)) (J (V 215) (V 362))) (V 564)) (J (V 565) (J (V 139) (V 212)))) (J (V 477) (J (J (V 394) (J (J (V 334) (V 65)) (V 63))) (V 402)))))) (J (J (V 479) (J (V 562) (V 561))) (J (V 426) (J (J (J (J (J (V 210) (V 306)) (J (V 337) (J (V 66) (V 120)))) (J (J (J (V 122) (V 140)) (J (V 143) (V 149))) (J (J (V 198) (V 220)) (J (V 308) (V 339))))) (J (J (J (J (V 384) (V 386)) (J (V 392) (V 395))) (J (J (V 403) (V 450)) (J (V 454) (J (V 67) (V 82))))) (J (J (J (J (V 86) (V 142)) (J (V 144) (V 150))) (J (J (V 204) (V 208)) (J (V 311) (V 312)))) (J (V 456) (V 566))))) (J (J (V 396) (V 577)) (V 563))))))
def n14h : Code:=(J (J (J (J (J (J (V 27) (J (V 29) (V 30))) (V 14)) (J (V 24) (J (V 2) (J (J (J (V 36) (V 45)) (V 33)) (V 16))))) (J (V 11) (V 7))) (J (V 9) (J (J (J (V 15) (J (V 12) (J (V 3) (J (V 31) (V 43))))) (J (J (V 28) (V 38)) (J (J (J (J (V 26) (V 39)) (J (V 41) (V 42))) (V 6)) (V 8)))) (V 17)))) (J (J (V 0) (J (V 10) (J (V 4) (J (J (J (V 22) (J (J (J (V 5) (V 25)) (J (V 34) (V 35))) (V 20))) (V 18)) (J (J (V 13) (V 40)) (J (J (J (J (V 37) (V 44)) (V 32)) (V 19)) (J (V 21) (V 23)))))))) (J (V 1) (V 46))))
def n14d2:=F Wd 561 ((U 1024 51 [0x1df630e38c58c38c97]).take 7)
def n14x2:=(B n14d2)
def n14d3:=F Wd 561 (Y n14w 577 1024 [0x1c38f52ecbab82e89a5c7b0d2894349e9db4cce3d6af333d2bfbecf47571e8571f151282b3fe7a7606b810cdb70e8ae8006dc222a2038fae403c3707a29e80de])
def n14x3:=(B n14d3)
def n14d4_0:=F Wd 561 (Y n14w 577 1024 [0xe972209f4a271f4b5037d2e4456900f0d2794f5f49e514a85bb8696a3afb8514aca018fa5fd2bdb87f7c9e8a54b3abfa7d4b38170e7dc036ded2d0414a88490,0xb52b756a19c1a5a99bee1a8a5a60a566bed4069f4b5137d2db78a7d6a0237d2e724fb87798b5da5c39fcbede2b9ccd2f3ee7602974fb40866da5dfc3515a8006,0x12b33d2b3d2159f338baf959ccd23fda2f7cace9aaeb348fb50f15a9415a88cafe99a2765])
def n14d4_1:=F Wd 561 (Y n14w 577 1024 [0x15c3f97f7cb3ff8691d70ef971ff6175f2bce852d2677ae1a8752d24d7a9492df34b3d2972230d2d4a1a5a86c5fa5fdfc3511b4bfa76d2d7681f4b50cfaeefe40,0x97f273ee1a87d2e3d4b63aff96c6dffc2c59ff2f2ff2d83bfe5c5fe5aeb7a52bcea5a54af])
def n14d4:=(n14d4_0 ++ n14d4_1)
def n14x4:=(I 64 (B n14d4_0) (B n14d4_1))
def n14d5_0:=F Wd 561 (Y n14w 577 1024 [0x535be29f76a014b5219b696a036969104fa5a44f0d2fe514b501d4b51b3869518fa5a95ed2fefe1a8a5a8c14a86d5ea7dda8052e36ded2d637ca4452d4192f90,0x5a4461a5a88da5a9db4b2baf96880fad432efd3eee59cc7ddfd334baf9f769115a9d81a5a9a7d2fe5a8a7d2d493e973fe162b17758b837b98b2baf96939bfe5a,0x4bbbfbe5b217fcb3fed85bd29776b194bf9691d4b4a7dea5a52ef52efe162e62cf4852d39d4b50f34b9af9])
def n14d5_1:=F Wd 561 ((U 1024 51 [0x77dc48cde3775aa8cde36a9925d10a]).take 12)
def n14d5:=(n14d5_0 ++ n14d5_1)
def n14x5:=(I 64 (B n14d5_0) (B n14d5_1))
def n14d6:=F Wd 561 (Y n14w 577 1024 [0x3898b9fcbf9296b194b489a5a8c34b501f4acd40696a36d2d470d2d4ded2d490])
def n14x6:=(B n14d6)
def n14d7:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 8:=by
  have f2:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 1) rfl rfl
  have q2 : L n14T 2 n14d2:=(f2 n14d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n14d2.length:=by decide +kernel
  have f3:=S n14cfg (nx:=n14x2) q2 e2 rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 64 85 [0x11911451464bd1bcd451351ba434d44945145146e46b4585d144d45144d451]) (by decide +kernel))
  have e3 : 25 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4 : L n14T 4 n14d4:=(A (f4 n14d4_0 (U 128 73 [0x352ecd1806a60b816a399b422450012005a1122cde8162c808a22443b02311411224183d3c78c1b3060e1e3c7822f30444ae5e10c1122b8c1112604953024000,0x3b9e3ce9d8e3c49122f1e8904a08c084287311c4488e22cd83f74e5c0e50a073e1c25e9842e038912d84b71e000090ea870e0e1c387026cd190824d176804089,0x1e00123506ab7eac6917741f070edebba1a25591724489122444873a46d0b8e447912244891]) (by decide +kernel)) (f4 n14d4_1 (U 128 73 [0x13a764113a4489116444bc22448bb90709a8506d9281c448b48c448ba22062113c84f183010c183060c437a4618e0316100020421130890c100115007b55e0d,0x2c0a142a54800070c1022448117f01cc68640890220408408100a58c75e842005ec5001c8912244891]) (by decide +kernel)))
  have e4 : 99 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5 : L n14T 5 n14d5:=(A (f5 n14d5_0 (Y n14h 46 256 [0xa10f1d0958d3a1cc25b7f63420321061ccf9971ab56841878c8660e88cb5c98731e8435b6ad5a6db69b38d437684eeeeeeeeeee5e85ef9f9ad2ee88bf9c2a939,0x2844416d66b337e596d7d9b69bdf6d535ed533e6dd086d57a3ab992ad58b00016ac321063cdbd6ccadd80ba5922c5a3fbd72c866a5bcf68421084210aa8421ad,0x1291d1fb56a35ab6d1bb5a2745fcde65e36b6e2bb43ede2073fed6dbefbbcde715d0f7f3f2a54873879d1ab2e9db2a7dae0c0a71ce7e03af810a854260c08a855,0x1490093661d5e58b22f1d4c00d52669b2f1b5a36d86af3a9fd5abd6e8d5b5b6a93bb5f5f6de36adff513353984bc661d2fa3f494124f4ae99360f18644e9281cc,0x15ceb5fad49fa9fa9a9354bb7eb6bceb4d39fedfadaf3ad26932f1b5f66da6c32da8729932cb6b46de361b697d37a491f3bb7d533b5a376b554c98c7a6f4c927f,0x2d46acc3f70198f8d084061bbbb913a3fe9b3b5f6aeaffb175cf8bd6f969e6edd95eb9d27aefb4e30cb7c959889811d302abd5baa758eafd1154e616b46b6ab5,0x1303dbb406830f492492249249c24e6139f97d85871b8f581c71a10caf93e067e0926ef050492c38577c1862034323c317938b1257840c092cc5939cc37536f,0x496cb6d68db6678d38738d46bf0effafbbb9b7cdb688db46f9b4619ad49a924d25a49249c24e6164fd95ba75e54c068421063e34157c153a8282aee325f82ff,0x14492f21c99f67d3985aaa8ad436661b07b88ff70f5d10886db76eafd416795367d143abb74efd87b313db5b6bddcba10dcf978d35becdb6ccd196dcbf6475b8f,0x557951bb40f1ddfbbbb76edd00b3ff2c05dccbb1b0158b5d61fdddc8bd45f4dab5978dadb61f779bcda8aef9afdf9f84e66bed6dce0b49c3382dcc6b556499c1,0xf2773e81ee83b40e63a3688d978dada4db6cde03f73e82edb34576d0bc6d68db49369865b42cb6bc6d9bb23db519dadedeaa1f71f5aa17563ec9ef5ffdebb75e,0x2db6730b6db84eab793f8734777378e666c240f6d9db7b578beefdbcde6df3e249555524949224e12924ae7bb4735d110204a1ed0398e8d11b3f68e820fa0e4e,0xb5ac574e5eb05fc37724e160b511a58666c324b06c7e9f]) (by decide +kernel)) (f5 n14d5_1 (U 256 64 [0x9130909090909090109090901080707081b261b271b1b7f1c1b080e58091b09b01c4d1b000707021b3a1c1b1be6e31b0202361b09030209b2091b0c1b090909,0xb13130b100113010b1001100b01090913]) (by decide +kernel)))
  have e5 : 67 = n14d5.length:=by decide +kernel
  have f6:=S n14cfg (nx:=n14x5) q5 e5 rfl
  have q6 : L n14T 6 n14d6:=(f6 n14d6 (Y n14h 46 256 [0x1455554665ccfd636f58d7a2221a7431ed4dfab298f2b16aaac5d1a446bfd134b6b642ef6d6c61d1110bfa256cad92249249255bca596d98ad8a4499ba4952492,0x5a98f695d5a0f42e9927a6481d23f4a92aa6513e3c4c5cff43e8d11b9ff69355538492492511109384a2221d771e79cef9270965e49524a24b0724a56ac8aeb3,0xa474d244e1c249387092edccfabf51e70e1c24c2f52fd2174a9d1267b925092b7c92a49c25d799756ea1e13a96e907a53ea4b995e53f952e7330eba64c8bd5a6,0x2d7d87a6492492f1cd7af75de49270a492492af24c7724a1252f925493849df1d1d5aeac75bbf56ab3da43a8752492692a537ca58f310e9721e3fa49b874493,0x492492ce156ac92f7c9684bc2c9384c4730ed3e77b5565a2d9c968dbad5775ab51b2745527df1e5d2d55a88d43a8fbac7eeaef697f449ced6e5d5567b3fed1ef,0x1555564e8aaadd5ff66ffd97ba7754aaa9637a2222257555553cec3159cae318c155539e8aaab57eabaaab0c2a9bf55554929f54ec377614574dbd2a475554952,0xe66666663cf36edfd8fe2afc8ceac7a49e9bba2b9db3b154edd915157b765555]) (by decide +kernel))
  have e6 : 13 = n14d6.length:=by decide +kernel
  have f7:=S n14cfg (nx:=n14x6) q6 e6 rfl
  have q7 : L n14T 7 n14d7:=(f7 n14d7 (U 128 73 [0x18070f11e870edde2f72d99330ee83b57cba2c162edc34]) (by decide +kernel))
  exact hh4 n14B q7 (by decide +kernel)
def n15T:=0xe888e888e888e888
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x6142) n12B n12L (by decide +kernel)) (zNil))
def n15C:=(BC (C 65536 1 2 512 [0x0]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 1 6 10 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n15B q4 (by decide +kernel)
def n16T:=0x780078007800780
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xaaaa,5,[1,2,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6421) n13B n13L (by decide +kernel)) (zNil))
def n16C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 13 4 12 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d5:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 16 128 [0xcba98765432100000000000000000]) (by decide +kernel))
  exact hh4 n16B q5 (by decide +kernel)
def n17T:=0xacecacecacecacec
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 9 7 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d3:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n17B q3 (by decide +kernel)
def n18T:=0x8ffa8ffa8ffa8ffa
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n10B n10L (by decide +kernel)) (zNil)))
def n18C:=(BC (C 65536 7 1048576 25 [0x90023100422692290021100218000000000]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 7 11 5 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=(J (J (V 479) (J (J (V 563) (J (V 577) (V 403))) (V 266))) (J (J (J (J (V 484) (J (V 42) (V 44))) (J (J (V 146) (V 218)) (J (V 219) (V 292)))) (V 372)) (J (V 426) (J (J (J (V 404) (V 456)) (J (V 480) (V 564))) (V 561)))))
def n18d3:=F Wd 561 (Y n18w 577 1024 [0x23bcfaec81c83abbc759])
def n18x3:=(B n18d3)
def n18d4:=F Wd 561 (Y n18w 577 1024 [0x109b93b21eaef1dd4f8ee27c7763e3b91])
def n18x4:=(B n18d4)
def n18d5:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 6:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 5 = n18d3.length:=by decide +kernel
  have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 16 128 [0x81010328101060101cb59f01]) (by decide +kernel))
  have e4 : 7 = n18d4.length:=by decide +kernel
  have f5:=S n18cfg (nx:=n18x4) q4 e4 rfl
  have q5 : L n18T 5 n18d5:=(f5 n18d5 (U 32 102 [0x1e86ac200000008000002079c52e6280100000]) (by decide +kernel))
  exact hh4 n18B q5 (by decide +kernel)
def n19T:=0x2e2e2e2e2e2e2e2e
def n19R : List Nat:=[0,1,2]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  zNil
def n19C:=(BC [])
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 0 4 4 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d2:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 3:=by
  have f2:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 1) rfl rfl
  have q2 : L n19T 2 n19d2:=(f2 n19d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n19B q2 (by decide +kernel)
def n20T:=0x8bf88bf88bf88bf8
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,3,1],false),(0xff00,3,[2,1,0],true)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x6240) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n19B n19L (by decide +kernel)) (zNil)))))
def n20C:=(BC (C 65536 10 2097152 24 [0x2008e261440802204008c4d44610021c00004000010000000000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 10 9 7 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 479) (J (J (J (V 63) (V 68)) (J (V 100) (V 362))) (J (J (V 434) (V 475)) (J (V 477) (V 562))))) (J (J (J (J (V 563) (V 577)) (V 561)) (V 266)) (J (V 372) (V 426))))
def n20d3:=F Wd 561 ((U 1024 51 [0x1df76e336c9aa5d10a]).take 7)
def n20x3:=(B n20d3)
def n20d4:=F Wd 561 (Y n20w 577 1024 [0x4777e3bd593baa93bb293ba2])
def n20x4:=(B n20d4)
def n20d5:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 16 128 [0x85]) (by decide +kernel))
  have e3 : 2 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 16 128 [0x1042b790126a3]) (by decide +kernel))
  have e4 : 5 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0xb232c33d2ae203302002100000]) (by decide +kernel))
  exact hh4 n20B q5 (by decide +kernel)
def n21T:=0xe8a8e8a8e8a8e8a8
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xff00,4,[0,1,2],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x1642) n12B n12L (by decide +kernel)) (zNil))
def n21C:=(BC (C 65536 1 2 512 [0x0]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 1 7 9 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 5:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n21B q4 (by decide +kernel)
def n22T:=0x18b818b818b818b8
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,5,[0,1,2],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6421) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x462) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n13B n13L (by decide +kernel)) (zNil)))))
def n22C:=(BC (C 65536 9 2097152 24 [0x190047c80226000020000190040c80116400810000000000]))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 9 6 10 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22d5:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 6:=by
  have f5:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 4) rfl rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 16 128 [0x1661655665811706606501040302]) (by decide +kernel))
  exact hh4 n22B q5 (by decide +kernel)
def n23T:=0xe888e000e888e000
def n23R : List Nat:=[0,1,2,3,4]
def n23E : List (Nat × Nat × Nat):=[(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0xf0f0f0f0,5,[3,0,1,4],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x82164) n21B n21L (by decide +kernel)) (zNil))
def n23C:=(BC (C 65536 5 131072 30 [0x1006a80344019a00c80000]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[13,14,15,19,23,27,29,30,31],[0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,20,21,22,24,25,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 5 9 23 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d5:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6:=by
  have f5:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 4) rfl rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (U 8 170 [0x8d1]) (by decide +kernel))
  exact hh4 n23B q5 (by decide +kernel)
def n24T:=0x8f808f808f808f8
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6421) n19B n19L (by decide +kernel)) (zNil))
def n24C:=(BC (C 65536 1 2 512 [0x0]))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 1 6 10 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d3:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 4:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n24B q3 (by decide +kernel)
def n25T:=0xaac0aac0aac0aac0
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zNil))
def n25C:=(BC (C 65536 1 2 512 [0x0]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 1 6 10 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d3:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 4:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3 : L n25T 3 n25d3:=(f3 n25d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n25B q3 (by decide +kernel)
def n26T:=0x8bbbf8888bbbf888
def n26R : List Nat:=[0,1,2,3,4]
def n26E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x55555555,5,[2,3,1,4],false),(0xaaaaaaaa,5,[1,4,2,3],false),(0xf000f,3,[0,4,1],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xffff0000,4,[2,3,1,0],true)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x84260) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x48621) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x40062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x14268) n24B n24L (by decide +kernel)) (zNil))))))
def n26C:=(BC (C 65536 10 4194304 23 [0x6401ad9006764019190046640115800008000008000040000000000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[3,7,11,12,13,14,15,16,17,19,20,21,23,24,25,27,31],[0,1,2,4,5,6,8,9,10,18,22,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 10 17 15 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d6:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 7:=by
  have f6:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 5) rfl rfl
  have q6 : L n26T 6 n26d6:=(f6 n26d6 (U 16 128 [0x93314331414114441833716511441033010011001200000]) (by decide +kernel))
  exact hh4 n26B q6 (by decide +kernel)
def n27T:=0xaac0eac0aac0eac0
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,14,30)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0xcccccccc,4,[0,2,3,4],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x86412) n17B n17L (by decide +kernel)) (zNil))
def n27C:=(BC (C 65536 1 2 512 [0x0]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[6,7,9,11,13,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 1 13 19 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d4:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n27B q4 (by decide +kernel)
def n28T:=0x2c2c2c2c2c2c2c2c
def n28R : List Nat:=[0,1,2]
def n28E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  zNil
def n28C:=(BC [])
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 0 3 5 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=(J (J (J (J (V 388) (V 394)) (J (V 402) (V 577))) (V 372)) (J (V 426) (J (V 561) (J (J (V 84) (V 146)) (J (V 218) (V 266))))))
def n28d1:=F Wd 561 ((U 1024 51 [0x1aa6123162974]).take 5)
def n28x1:=(B n28d1)
def n28d2:=F Wd 561 (Y n28w 577 1024 [0x1526cf6d76c7])
def n28x2:=(B n28d2)
def n28d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 4:=by
  have f1:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 0) rfl rfl
  have q1 : L n28T 1 n28d1:=(f1 n28d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n28d1.length:=by decide +kernel
  have f2:=S n28cfg (nx:=n28x1) q1 e1 rfl
  have q2 : L n28T 2 n28d2:=(f2 n28d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 4 = n28d2.length:=by decide +kernel
  have f3:=S n28cfg (nx:=n28x2) q2 e2 rfl
  have q3 : L n28T 3 n28d3:=(f3 n28d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh4 n28B q3 (by decide +kernel)
def n29T:=0xbcbcbcbcbcbcbcbc
def n29R : List Nat:=[0,1,2]
def n29E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  zNil
def n29C:=(BC [])
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 0 5 3 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29d1:=F Wd 561 ((U 512 56 [0x3548f]).take 2)
def n29x1:=(B n29d1)
def n29d2:=F Wd 561 ((U 1024 51 [0x1aa5d0d28c5aa5d08b]).take 7)
def n29x2:=(B n29d2)
def n29d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 4:=by
  have f1:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 0) rfl rfl
  have q1 : L n29T 1 n29d1:=(f1 n29d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n29d1.length:=by decide +kernel
  have f2:=S n29cfg (nx:=n29x1) q1 e1 rfl
  have q2 : L n29T 2 n29d2:=(f2 n29d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n29d2.length:=by decide +kernel
  have f3:=S n29cfg (nx:=n29x2) q2 e2 rfl
  have q3 : L n29T 3 n29d3:=(f3 n29d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh4 n29B q3 (by decide +kernel)
def n30T:=0x6e6e6e6e6e6e6e6e
def n30R : List Nat:=[0,1,2]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  zNil
def n30C:=(BC [])
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 0 5 3 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30d1:=F Wd 561 ((U 512 56 [0x2e8dd]).take 2)
def n30x1:=(B n30d1)
def n30d2:=F Wd 561 ((U 1024 51 [0x174428da8c57442830]).take 7)
def n30x2:=(B n30d2)
def n30d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 4:=by
  have f1:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 0) rfl rfl
  have q1 : L n30T 1 n30d1:=(f1 n30d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n30d1.length:=by decide +kernel
  have f2:=S n30cfg (nx:=n30x1) q1 e1 rfl
  have q2 : L n30T 2 n30d2:=(f2 n30d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n30d2.length:=by decide +kernel
  have f3:=S n30cfg (nx:=n30x2) q2 e2 rfl
  have q3 : L n30T 3 n30d3:=(f3 n30d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh4 n30B q3 (by decide +kernel)
def n31T:=0x28a028a028a028a
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  zNil
def n31C:=(BC [])
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 0 4 12 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31d3:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 4:=by
  have f3:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 2) rfl rfl
  have q3 : L n31T 3 n31d3:=(f3 n31d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n31B q3 (by decide +kernel)
def n32T:=0xeee2eee2eee2eee2
def n32R : List Nat:=[0,1,2,3]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xf0f,3,[3,0,1],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x2064) n2B n2L (by decide +kernel)) (zNil))
def n32C:=(BC (C 65536 1 2 512 [0x0]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 1 10 6 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32d3:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 4:=by
  have f3:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 2) rfl rfl
  have q3 : L n32T 3 n32d3:=(f3 n32d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n32B q3 (by decide +kernel)
def n33T:=0x2acc2acc2acc2acc
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x4621) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil)))
def n33C:=(BC (C 65536 4 1048576 25 [0x10046100420000080000]))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 4 7 9 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4 : L n33T 4 n33d4:=(f4 n33d4 (U 4 256 [0xc854]) (by decide +kernel))
  exact hh4 n33B q4 (by decide +kernel)
def n34T:=0xbcfcbcfcbcfcbcfc
def n34R : List Nat:=[0,1,2,3]
def n34E : List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x6420) n30B n30L (by decide +kernel)) (zNil))
def n34C:=(BC (C 65536 5 131072 30 [0x1004680224010a00800000]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 5 11 5 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 5:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4 : L n34T 4 n34d4:=(f4 n34d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh4 n34B q4 (by decide +kernel)
def n35T:=0xaef0aef0aef0aef0
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n29B n29L (by decide +kernel)) (zNil)))
def n35C:=(BC (C 65536 4 1048576 25 [0x90043900400000080000]))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 4 9 7 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 5:=by
  have f4:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 3) rfl rfl
  have q4 : L n35T 4 n35d4:=(f4 n35d4 (U 4 256 [0x14e4]) (by decide +kernel))
  exact hh4 n35B q4 (by decide +kernel)
def n36T:=0xacecff00acecff00
def n36R : List Nat:=[0,1,2,3,4]
def n36E : List (Nat × Nat × Nat):=[(0,20,21),(1,16,18),(2,17,21),(3,0,8),(4,2,18)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,4,[3,4,1,2],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,5,[0,3,4,2],false),(0x5050505,3,[1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff0000,4,[0,1,2,3],false)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x84620) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x42861) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64812) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x21468) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n17B n17L (by decide +kernel)) (zNil)))))))))
def n36C:=(BC (C 65536 10 4194304 23 [0xa401901006060000300000a00000000004000038000020000200000]))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[8,9,10,11,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,2,3,4,5,6,7,16,17,20,24,25,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 10 17 15 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (V 500) (J (J (V 563) (V 577)) (V 372))) (J (J (V 426) (J (V 266) (J (V 158) (V 370)))) (J (J (J (V 408) (V 478)) (J (V 561) (V 562))) (V 479))))
def n36d5:=F Wd 561 (Y n36w 577 1024 [0x2799238f6ce7aab39cd])
def n36x5:=(B n36d5)
def n36d6:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 7:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 16 128 [0x202222002223229822222101]) (by decide +kernel))
  have e5 : 4 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (U 16 128 [0x626d5522c056607732b373630373a1214016105101401013]) (by decide +kernel))
  exact hh4 n36B q6 (by decide +kernel)
def n37T:=0x2828282828282828
def n37R : List Nat:=[0,1,2]
def n37E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  zNil
def n37C:=(BC [])
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 0 2 6 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37d1:=F Wd 561 ((U 1024 51 [0xda34a3115030]).take 5)
def n37x1:=(B n37d1)
def n37d2:=F Wd 561 ((U 1024 51 [0x1aa428d28c57442830]).take 7)
def n37x2:=(B n37d2)
def n37d3:=F Wd 561 ((U 512 56 [0x6aae90a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 4:=by
  have f1:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 0) rfl rfl
  have q1 : L n37T 1 n37d1:=(f1 n37d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n37d1.length:=by decide +kernel
  have f2:=S n37cfg (nx:=n37x1) q1 e1 rfl
  have q2 : L n37T 2 n37d2:=(f2 n37d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n37d2.length:=by decide +kernel
  have f3:=S n37cfg (nx:=n37x2) q2 e2 rfl
  have q3 : L n37T 3 n37d3:=(f3 n37d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh4 n37B q3 (by decide +kernel)
def n38T:=0xaefcaefcaefcaefc
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x6420) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil)))
def n38C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 2 11 5 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38d3:=F Wd 561 ((U 1024 51 [0x1df775aa42a3177daa5d097]).take 9)
def n38x3:=(B n38d3)
def n38d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 5:=by
  have f3:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 2) rfl rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 4 256 [0x78]) (by decide +kernel))
  exact hh4 n38B q4 (by decide +kernel)
def n39T:=0xaf80af80af80af8
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n19B n19L (by decide +kernel)) (zNil)))
def n39C:=(BC (C 65536 4 1048576 25 [0x10042100228000000000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 4 7 9 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 5:=by
  have f4:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 3) rfl rfl
  have q4 : L n39T 4 n39d4:=(f4 n39d4 (U 4 256 [0xd904]) (by decide +kernel))
  exact hh4 n39B q4 (by decide +kernel)
def n40T:=0xaef8aef8aef8aef8
def n40R : List Nat:=[0,1,2,3]
def n40E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x6420) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n12B n12L (by decide +kernel)) (zNil)))))
def n40C:=(BC (C 65536 12 2097152 24 [0x801144008c2008010043880208400862004310043800000000010000180000]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[[]],[3,4,5,6,7,9,10,11,13,15],[0,1,2,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 12 10 6 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (J (V 372) (J (V 563) (V 484))) (J (J (J (V 151) (J (V 63) (V 434))) (J (J (J (V 139) (V 306)) (J (V 369) (V 435))) (J (J (V 450) (J (V 43) (V 45))) (J (J (V 46) (V 69)) (J (V 101) (V 153)))))) (J (V 562) (J (J (J (J (V 291) (V 308)) (J (V 313) (V 362))) (J (J (V 400) (V 432)) (J (V 449) (V 453)))) (V 483))))) (J (J (V 426) (J (V 561) (J (J (J (J (V 457) (V 458)) (J (V 475) (V 476))) (V 477)) (J (V 565) (J (J (V 482) (V 485)) (V 152)))))) (J (J (V 266) (J (V 564) (J (V 456) (J (V 481) (J (V 577) (V 68)))))) (V 479))))
def n40d2:=F Wd 561 ((U 1024 51 [0x1e46cd0a8c5e42603f]).take 7)
def n40x2:=(B n40d2)
def n40d3:=F Wd 561 (Y n40w 577 1024 [0x3f353c6a7d45b86a6640d791f57dadb6361b95425cf263b4e6933236e7eb61892])
def n40x3:=(B n40d3)
def n40d4:=F Wd 561 (Y n40w 577 1024 [0x10de77954dc84e6e44737225372038d7907f4beebed90ded2984189790214bee4de9790774b9d7e20d88317dae74f3aefafe453384e651b726249790674bc83da,0xfb5b6f7b4b676d33cbbd74f5d77d7d357fb97cd2fb72fe4bf5c5392e])
def n40x4:=(B n40d4)
def n40d5:=F Wd 561 (Y n40w 577 1024 [0x1f696c77dd7db21b919c6bc8312f20c52f20fed794e41a4bc835a])
def n40x5:=(B n40d5)
def n40d6:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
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
  have q4 : L n40T 4 n40d4:=(f4 n40d4 (U 32 102 [0x1350c530003c8a6088861184351002208de00d8610042890421d4920b8461504320ce80a32641846108000032231ba11c040383561700631d941601e0]) (by decide +kernel))
  have e4 : 40 = n40d4.length:=by decide +kernel
  have f5:=S n40cfg (nx:=n40x4) q4 e4 rfl
  have q5 : L n40T 5 n40d5:=(f5 n40d5 (U 64 85 [0x5c10c304236208000050000e2d32c00000110520400c02c13c10100c10c10010c004104b0c1a01b410010410818410c10410430430c10019c1041081801,0x57420000020000410c10430c1001b0104124104298155b10439c08278209d68208200da800430c109e0430436820420418c1b81001a410410810005c0000556,0xc001c1b2183183180000cc00000170170000030430540100007c2bc26f0031082600bc05b00d90c10e49411c74f278278208234cbeb0310800c10c1000cc0,0x30c30c0000]) (by decide +kernel))
  have e5 : 11 = n40d5.length:=by decide +kernel
  have f6:=S n40cfg (nx:=n40x5) q5 e5 rfl
  have q6 : L n40T 6 n40d6:=(f6 n40d6 (U 32 102 [0x1e0a806c1c80e6d86088a8200a6080862]) (by decide +kernel))
  exact hh4 n40B q6 (by decide +kernel)
def n41T:=0x88f8ffa088f8ffa0
def n41R : List Nat:=[0,1,2,3,4]
def n41E : List (Nat × Nat × Nat):=[(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,0,3,4],false),(0xcccccccc,7,[0,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,5,[2,0,4,1],false)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x64200) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x86204) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x60284) n21B n21L (by decide +kernel)) (zNil)))))))
def n41C:=(BC (C 65536 9 4194304 23 [0x19006b6401a590046000001800008000008000040000280000]))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[],[5,7,8,9,10,11,12,13,14,15,19,20,21,22,23,27,31],[0,1,2,3,4,6,16,17,18,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 9 17 15 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41d7:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 8:=by
  have f7:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 6) rfl rfl
  have q7 : L n41T 7 n41d7:=(f7 n41d7 (U 16 128 [0x8070333306333044144101403131252505202323145241]) (by decide +kernel))
  exact hh4 n41B q7 (by decide +kernel)
def n42T:=0x8ad08ad08ad08ad0
def n42R : List Nat:=[0,1,2,3]
def n42E : List (Nat × Nat × Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0xaaaa,3,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f0,3,[3,0,1],true)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x4621) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2164) n19B n19L (by decide +kernel)) (zNil)))))
def n42C:=(BC (C 65536 9 2097152 24 [0x90047480222400892004090040400004000030000000000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[4,6,7,9,11,15],[0,1,2,3,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 9 6 10 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42d5:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 6:=by
  have f5:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 4) rfl rfl
  have q5 : L n42T 5 n42d5:=(f5 n42d5 (U 16 128 [0x1817232332123306050104032033]) (by decide +kernel))
  exact hh4 n42B q5 (by decide +kernel)
def n43T:=0x8ad0d0d08ad0d0d0
def n43R : List Nat:=[0,1,2,3,4]
def n43E : List (Nat × Nat × Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,17,25),(4,9,25)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0xaaaaaaaa,4,[1,3,4,2],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[3,4,0,1],true),(0xff00ff00,6,[0,1,2,4],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x64821) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x42186) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n42B n42L (by decide +kernel)) (zNil)))))
def n43C:=(BC (C 65536 15 2097152 24 [0x6401ab200d190066c803264011f2008990062c80306401032004590020c00002000020000000000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[4,6,7,12,14,15,20,22,23,25,27,31],[0,1,2,3,5,8,9,10,11,13,16,17,18,19,21,24,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 15 12 20 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43d6:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 7:=by
  have f6:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 5) rfl rfl
  have q6 : L n43T 6 n43d6:=(f6 n43d6 (U 16 128 [0x3333333331e1d13132c2b2323a21299080703030106052044]) (by decide +kernel))
  exact hh4 n43B q6 (by decide +kernel)
def n44T:=0x880088008800880
def n44R : List Nat:=[0,1,2,3]
def n44E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x6421) n37B n37L (by decide +kernel)) (zNil))
def n44C:=(BC (C 65536 5 131072 30 [0x1004280204008a00400000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 5 2 14 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44d4:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 5:=by
  have f4:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 3) rfl rfl
  have q4 : L n44T 4 n44d4:=(f4 n44d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh4 n44B q4 (by decide +kernel)
def n45T:=0xacc0acc0acc0acc0
def n45R : List Nat:=[0,1,2,3]
def n45E : List (Nat × Nat × Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
def n45Z : List SliceD:=n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x6420) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n2B n2L (by decide +kernel)) (zNil))))))
def n45C:=(BC (C 65536 5 4194304 23 [0x1000000000008000080000180000]))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 5 6 10 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45d3:=F Wd 561 ((U 512 56 [0xefeaa1441]).take 4)
def n45x3:=(B n45d3)
def n45d4:=F Wd 561 ((U 512 56 [0x1dfd564ee90a]).take 5)
def n45x4:=(B n45d4)
def n45d5:=F Wd 561 ((U 512 56 [0xefeaae90a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 6:=by
  have f3:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 2) rfl rfl
  have q3 : L n45T 3 n45d3:=(f3 n45d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4 : L n45T 4 n45d4:=(f4 n45d4 (U 8 170 [0xb13]) (by decide +kernel))
  have e4 : 1 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5:=(f5 n45d5 (U 8 170 [0x4584c80448969201a492]) (by decide +kernel))
  exact hh4 n45B q5 (by decide +kernel)
def n46T:=0xaac0c000aac0c000
def n46R : List Nat:=[0,1,2,3,4]
def n46E : List (Nat × Nat × Nat):=[(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,6,22)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[3,4,1,2],false),(0xcccccccc,6,[0,2,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
def n46Z : List SliceD:=n46z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x86420) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x42861) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n25B n25L (by decide +kernel)) (zNil))))))
def n46C:=(BC (C 65536 10 4194304 23 [0x4401a11006744019110047440111000000000008000080000180000]))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[],[14,15,22,23,25,27,29,31],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 10 8 24 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46d6:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 7:=by
  have f6:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 5) rfl rfl
  have q6 : L n46T 6 n46d6:=(f6 n46d6 (U 16 128 [0x109811760054114400444444444422113222003222222222]) (by decide +kernel))
  exact hh4 n46B q6 (by decide +kernel)
def n47T:=0xaaeaff00aaeaff00
def n47R : List Nat:=[0,1,2,3,4]
def n47E : List (Nat × Nat × Nat):=[(0,16,17),(1,20,22),(2,18,22),(3,0,8),(4,1,17)]
theorem n47B : Bp n47T n47R n47E:=by decide +kernel
def n47z0 : List SliceD:=[(0x3030303,3,[0,3,4],false),(0xcccccccc,5,[0,2,3,4],false)]
def n47Z : List SliceD:=n47z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : hh0 n47R n47T n47Z :=
  (show hh0 n47R n47T n47z0 from zCons (mkMap (m:=0x64002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n35B n35L (by decide +kernel)) (zNil)))
def n47C:=(BC (C 65536 7 1048576 25 [0x90067900459006390060900218000000000]))
def n47X:=cutIndex n47Z n47C
def n47t : Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[],[8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,31],[0,1,2,3,4,5,6,7,16,18,20,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 7 17 15 n47X:=hh2 n47B n47tp (hh1 _ _) (by decide +kernel)
def n47d5:=F Wd 561 ((U 512 56 [0x1f4efeaae90a]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 6:=by
  have f5:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 4) rfl rfl
  have q5 : L n47T 5 n47d5:=(f5 n47d5 (U 8 170 [0x180a40201023081]) (by decide +kernel))
  exact hh4 n47B q5 (by decide +kernel)
def n48T:=0xaeaacc003cf0f0f0
def n48R : List Nat:=[0,1,2,3,4,5]
def n48E : List (Nat × Nat × Nat):=[(0,48,49),(1,24,26),(2,0,4),(3,18,26),(4,10,26),(5,4,36)]
theorem n48B : Bp n48T n48R n48E:=by decide +kernel
def n48z0 : List SliceD:=[(0x5555555555555555,8,[1,3,5,2,4],false),(0x33003300330033,4,[0,4,2,5],false),(0xf0f0f0f0f0f0f0f,6,[4,5,1,3,0],false),(0x555500005555,4,[1,3,2,5],false),(0xffff0000ffff0000,7,[0,5,1,3,2],false),(0x55555555,5,[2,1,3,4],false),(0xffffffff00000000,5,[0,1,3,4,2],false),(0x22002200220022,3,[4,2,5],false)]
def n48z1 : List SliceD:=[(0x4444444444444444,7,[3,5,2,4],false),(0x8888888888888888,8,[5,3,4,2],false),(0xa0a0a0a0a0a0a0a,5,[4,5,1,3],false),(0x5050505050505050,4,[4,5,1,3],true),(0xa0a0a0a0a0a0a0a0,6,[1,3,4,5],true),(0x5500550055005500,7,[1,5,2,4],false),(0xaa00aa00aa00aa00,8,[5,1,4,2],false),(0xaaaa0000aaaa,4,[1,3,2,5],false)]
def n48z2 : List SliceD:=[(0x5555000055550000,5,[1,3,5,2],false),(0xaaaa0000aaaa0000,5,[5,2,1,3],false),(0xaaaaaaaa,5,[2,1,3,4],false),(0xc0c0c0c0c0c0c0c,5,[3,4,5,0],false),(0xc0c0c0c0c0c0c0c0,6,[4,3,5,0],true),(0xcc00cc00cc00cc,4,[0,4,2,5],false),(0x3300330033003300,4,[0,4,2,5],false),(0xcc00cc00cc00cc00,6,[5,0,2,4],false)]
def n48z3 : List SliceD:=[(0x444400004444,3,[3,2,5],false),(0x33000000330000,3,[0,2,5],false),(0xcccc0000cccc0000,6,[0,5,3,2],false),(0xcccccccc33333333,7,[0,3,4,2,1],false),(0x44444444,4,[2,3,4],false),(0xcccccccc00000000,4,[0,3,4,2],false),(0xff00ff00ff00ff0,8,[4,0,1,2,5],false),(0xf000f000f000f00,5,[1,4,5,0],false)]
def n48z4 : List SliceD:=[(0xf000f000f000f000,6,[4,1,5,0],true),(0xf0f00f0ff0f00f0f,7,[5,0,2,1,3],false),(0xf0f00000f0f00000,4,[1,3,5,0],true),(0xf0f0f0f00f0f0f0f,7,[0,1,3,2,4],false),(0xf0f0f0f000000000,4,[0,1,3,4],false),(0x550000005500,3,[1,2,5],false),(0xff000000ff000000,6,[0,5,1,2],false),(0xff00ff0000ff00ff,7,[0,1,4,2,3],false)]
def n48z5 : List SliceD:=[(0x55005500,4,[2,1,4],false),(0xff00ff0000000000,4,[0,1,4,2],false),(0xffff00000000ffff,6,[0,1,3,2,4],false),(0x55550000,4,[2,1,3],false)]
def n48Z : List SliceD:=((n48z0 ++ (n48z1 ++ n48z2)) ++ (n48z3 ++ (n48z4 ++ n48z5)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok : hh0 n48R n48T n48Z :=
  (zAppend (zAppend (show hh0 n48R n48T n48z0 from zCons (mkMap (m:=0x6a4820) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x840602) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x42806a) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x804620) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x418a62) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86240) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x186a42) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x620401) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n48R n48T n48z1 from zCons (mkMap (m:=0x482610) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x264811) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x428061) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x428160) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x864121) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x481620) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x261841) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x804621) n7B n7L (by decide +kernel)) (zNil))))))))) (show hh0 n48R n48T n48z2 from zCons (mkMap (m:=0x614820) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x218461) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86241) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x642018) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x624118) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x840612) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x841602) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x281614) n18B n18L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n48R n48T n48z3 from zCons (mkMap (m:=0x602410) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x610402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x416812) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0xa648a2) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x164812) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0xa29864) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x641028) n21B n21L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n48R n48T n48z4 from zCons (mkMap (m:=0x621148) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x26a684) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x614128) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x8a6842) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x186142) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x601420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x411862) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0xa6a842) n36B n36L (by decide +kernel)) (zNil))))))))) (show hh0 n48R n48T n48z5 from zCons (mkMap (m:=0x61240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x161842) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0xaa6842) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x16240) n1B n1L (by decide +kernel)) (zNil))))))))
def n48C:=(IC 192 (IC 96 (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x90000044000016000002100687c000026000015000008800004000001600000f000001100680400000c00000300000310044])) (IC 16 (BC (C 65536 16 33554432 20 [0x24803192401809200d0d0000034000010000017000004800008400000040082000000a000003000000000000400000100000])) (BC (C 65536 16 33554432 20 [0x1400002040080520088ba826431103596401a0c4d64089006881453028a2980c200d6e00000688011924010c920081300000])))) (IC 16 (BC (C 65536 16 33554432 20 [0xac8022229a08c551e884245402123a010a208832004002ac2028803410a1500c200403800002522214c4008c551889400000])) (IC 16 (BC (C 65536 16 16777216 21 [0x42452102ab20ba8e22628d208a81682a8e4442456042476042856002b0204a42449a866a49004402ae20428a21ba8c20])) (BC (C 65536 16 33554432 20 [0x9400003000001120046010069008035a240086b00000500000013490009ac811442d04247222110a2a2a310c055240422247]))))) (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x21202384a09a04564d042406221312018a208084c0804286401152b408a99a012004111002009344004a01a17200c8c80000])) (IC 16 (BC (C 65536 16 16777216 21 [0x928c44428a60428543428e4342424742426262892042604202af204285424247428a2368ba8a64428741428c4102ad20])) (BC (C 65536 16 16777216 21 [0x91004402b220428a6322846822876802b320426047d28964226884426022428660d28e46828a204a4463428960226887])))) (IC 16 (BC (C 65536 16 33554432 20 [0x1103590a091c85028e428045011034808823e15188842856b21413590a09a005184049002321451110a3084851042b90067])) (IC 16 (BC (C 65536 16 33554432 20 [0x988032344019042010801008f84802200aa63c42010ef900644c8032044020a6200cad100658080302840180020118110080])) (BC (C 65536 16 33554432 20 [0x31351026a299905124131002030803518881a90440d6826b2040803580a3c81751c40d10020988033b44019cd2008e410047])))))) (IC 96 (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x2540b22e8810574824121004431471018a2880250cd07900200934422e400802508d102826851413412a2884951046ba8267])) (IC 16 (BC (C 65536 16 16777216 21 [0x628c204a63474a63444a8144ba2061ba6120ba20624a41674a4367424342ba8a204a41644a4364424045b90022ba2042])) (BC (C 65536 16 33554432 20 [0x880421240104c4d04082206885461012a05a0c5164002208c41341012885a09200435244835d31102e90880c51e404a2368])))) (IC 16 (BC (C 65536 16 33554432 20 [0x1480324c8819da440ce12a68230803420401a21200401100867c80345200001d0000101006834803426401a14200d0410068])) (IC 16 (BC (C 65536 16 33554432 20 [0x5c802112a198db20108b900435c802092a19817200d709008c7946b52e401a09514c84a86682480321c00000d200ce410067])) (BC (C 65536 16 33554432 20 [0x2532202ea190d7200d4b900408520462e401897200c2a286405d461112991097200c64a64435142a02e40180c440d04a4064]))))) (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x5d44b112a288c9510435100442543202ea05a97200d24a8e442533a11299d0d750cc64a406724803392a059c24d10c4a8a67])) (IC 16 (BC (C 65536 16 33554432 20 [0x2523b1c2aaa317502d6928e4424802392a051c9488804a63462480231298d1492008a4a40445d46a1049a20a155118ba8a62])) (BC (C 65536 16 33554432 20 [0x8551461240088951c444a63235d4135929a08db2010e4a8e23254590928858e154318ba826a85504612a28809200404a4743])))) (IC 16 (BC (C 65536 16 33554432 20 [0x6c00001ca05a0e200d049004225472112a1908950e824a84412542a012a158e32008849006b254335bc9aa349514c612b168])) (IC 16 (BC (C 65536 16 33554432 20 [0xa800001ca298ce200c7010043508021c04010142008118000039453012a2980e200c10900409880333440199200001380000])) (BC (C 65536 4 33554432 20 [0x3880219c40102051880a28c40])))))))
def n48X:=cutIndex n48Z n48C
def n48t : Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[[],[2,1,2]],[4,5,6,7,12,13,14,15,20,21,22,23,26,27,28,29,42,43,46,47,49,51,53,55,57,58,59,61,63],[0,1,2,3,8,9,10,11,16,17,18,19,24,25,30,31,32,33,34,35,36,37,38,39,40,41,44,45,48,50,52,54,56,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 372 29 35 n48X:=hh2 n48B n48tp (hh1 _ _) (by decide +kernel)
def n48w : Code:=(J (J (J (V 362) (J (J (J (V 557) (J (J (J (V 71) (V 102)) (J (V 116) (V 517))) (V 408))) (J (J (J (V 353) (J (V 15) (V 33))) (V 552)) (V 479))) (J (V 564) (J (V 566) (J (J (J (V 491) (V 418)) (V 361)) (V 546)))))) (J (J (J (J (V 486) (J (J (V 184) (V 560)) (J (J (V 410) (V 420)) (J (V 497) (V 327))))) (V 266)) (V 562)) (V 426))) (J (J (V 500) (J (J (J (J (V 549) (J (J (V 365) (V 554)) (V 356))) (V 343)) (J (J (V 323) (J (J (V 230) (V 315)) (J (V 359) (V 468)))) (J (V 495) (J (J (V 347) (V 438)) (V 166))))) (J (V 561) (V 563)))) (J (V 534) (J (J (J (J (V 372) (J (V 567) (J (J (V 107) (V 508)) (J (V 60) (V 259))))) (J (V 235) (J (V 489) (J (J (V 541) (V 9)) (J (V 93) (V 299)))))) (J (J (V 254) (J (J (V 54) (V 475)) (J (V 538) (V 540)))) (V 565))) (V 577)))))
def n48h : Code:=(J (J (J (V 57) (J (V 45) (J (J (J (V 94) (J (J (J (J (V 173) (V 205)) (J (J (V 92) (V 144)) (J (V 147) (V 151)))) (J (J (J (V 156) (V 218)) (J (V 299) (V 302))) (J (J (V 304) (V 364)) (J (J (V 164) (V 195)) (J (V 238) (V 254)))))) (J (J (V 27) (V 34)) (J (V 168) (J (J (J (V 272) (V 296)) (J (V 308) (V 314))) (V 142)))))) (V 12)) (V 1)))) (J (J (J (J (J (V 6) (J (J (V 44) (J (J (V 220) (J (J (V 349) (V 358)) (V 13))) (V 282))) (V 203))) (J (V 17) (J (V 128) (J (V 54) (V 268))))) (V 63)) (J (J (J (J (J (V 181) (J (V 74) (V 78))) (V 20)) (J (J (V 18) (J (J (V 126) (V 158)) (V 98))) (J (V 43) (J (J (J (V 297) (V 315)) (V 39)) (V 242))))) (V 19)) (V 96))) (J (J (J (J (J (J (V 162) (J (J (V 85) (V 131)) (J (V 177) (V 234)))) (J (J (J (V 361) (J (J (V 369) (V 79)) (V 110))) (V 277)) (V 32))) (J (J (V 169) (V 241)) (J (V 143) (J (J (V 300) (J (V 112) (V 184))) (J (J (J (V 82) (V 84)) (J (V 104) (V 113))) (J (J (V 129) (V 138)) (J (V 141) (V 166)))))))) (J (V 8) (V 245))) (J (V 25) (J (J (J (J (J (J (J (V 170) (V 179)) (J (V 190) (V 227))) (J (J (V 233) (V 286)) (J (V 341) (V 366)))) (J (J (J (J (V 68) (V 105)) (J (V 108) (V 115))) (J (J (V 116) (V 120)) (J (V 122) (V 133)))) (J (J (J (V 134) (V 165)) (J (V 196) (V 208))) (J (J (V 230) (V 248)) (J (V 250) (V 283)))))) (J (J (J (J (J (V 289) (V 290)) (J (V 292) (V 303))) (J (J (V 307) (V 335)) (J (V 360) (J (V 355) (V 51))))) (V 140)) (V 167))) (V 99)) (J (J (J (V 37) (J (V 150) (V 64))) (V 5)) (J (J (V 185) (J (V 67) (V 81))) (J (J (V 127) (V 187)) (J (V 301) (J (V 118) (V 217))))))))) (J (J (V 55) (J (J (V 11) (V 103)) (J (J (V 36) (V 160)) (J (J (V 267) (J (V 35) (V 91))) (V 223))))) (V 53))))) (J (J (J (J (J (J (J (J (V 274) (J (J (V 337) (J (V 256) (V 75))) (V 183))) (V 88)) (V 101)) (J (J (J (J (V 244) (V 23)) (J (J (V 159) (J (V 87) (V 263))) (J (J (V 271) (V 363)) (J (J (V 86) (V 172)) (J (V 191) (V 193)))))) (J (J (J (J (J (V 209) (V 240)) (J (V 253) (V 257))) (J (J (V 258) (V 261)) (J (V 275) (V 368)))) (V 26)) (V 21))) (J (J (J (V 139) (J (V 38) (V 66))) (J (J (V 148) (J (J (V 370) (V 371)) (V 30))) (V 62))) (V 106)))) (V 4)) (V 0)) (J (J (J (V 2) (J (J (J (V 237) (J (J (V 31) (V 281)) (J (J (V 132) (V 137)) (J (V 201) (V 255))))) (V 95)) (J (J (J (V 24) (J (J (V 280) (V 367)) (V 285))) (J (V 163) (V 251))) (J (V 239) (V 22))))) (V 100)) (J (J (J (J (J (J (V 180) (J (V 265) (J (V 29) (V 119)))) (J (J (J (V 125) (V 225)) (J (V 284) (J (V 58) (V 73)))) (J (J (J (V 90) (V 124)) (J (V 178) (V 213))) (J (J (V 260) (V 266)) (J (V 270) (V 317)))))) (J (J (J (J (J (J (V 9) (V 72)) (J (V 121) (V 136))) (J (J (V 145) (V 155)) (J (V 157) (V 194)))) (J (J (J (V 211) (V 221)) (J (V 224) (V 226))) (J (J (V 231) (V 232)) (J (V 243) (V 259))))) (J (J (J (J (V 276) (V 279)) (J (V 293) (V 316))) (J (J (V 319) (V 321)) (J (V 330) (V 357)))) (J (J (J (J (V 65) (V 69)) (J (V 80) (V 117))) (J (J (V 153) (V 171)) (J (V 182) (V 206)))) (J (J (J (V 210) (V 212)) (J (V 215) (V 216))) (J (J (V 222) (V 235)) (J (V 236) (V 249))))))) (J (J (J (J (J (J (V 287) (V 288)) (J (V 291) (V 294))) (J (J (V 313) (V 323)) (J (V 325) (V 333)))) (J (J (J (V 334) (V 340)) (J (V 343) (V 344))) (J (J (V 347) (V 348)) (J (V 350) (V 356))))) (J (J (J (J (V 359) (J (V 59) (V 77))) (J (J (V 83) (V 107)) (J (V 174) (V 175)))) (J (J (J (V 214) (V 219)) (J (V 228) (V 252))) (J (J (V 278) (V 295)) (J (V 298) (V 305))))) (J (J (J (J (V 306) (V 309)) (J (V 310) (V 311))) (J (J (V 312) (V 318)) (J (V 320) (V 322)))) (J (J (J (V 324) (V 326)) (J (V 327) (V 328))) (J (J (V 329) (V 331)) (J (V 332) (V 336))))))) (V 56)))) (V 15)) (V 40)) (J (V 7) (J (J (V 198) (J (V 264) (J (V 186) (J (V 176) (V 247))))) (J (J (V 102) (J (J (J (V 114) (V 135)) (J (V 161) (V 362))) (V 262))) (V 10))))))) (J (J (J (J (J (V 49) (V 200)) (J (J (V 89) (J (V 109) (J (J (V 61) (J (J (J (J (J (V 338) (V 339)) (J (V 342) (V 345))) (J (J (V 346) (V 351)) (J (V 352) (V 354)))) (V 111)) (V 41))) (J (V 188) (J (V 50) (V 93)))))) (V 52))) (V 3)) (J (V 204) (J (J (V 14) (J (V 246) (J (J (J (J (V 149) (J (V 123) (V 130))) (J (J (V 152) (V 154)) (J (V 192) (V 207)))) (V 197)) (J (V 189) (V 269))))) (V 42)))) (J (V 372) (J (J (J (J (V 97) (J (V 28) (J (J (V 76) (J (V 229) (V 353))) (V 48)))) (V 47)) (J (J (V 199) (J (J (V 202) (J (V 146) (J (J (V 365) (V 60)) (V 33)))) (J (V 70) (J (V 71) (V 273))))) (V 16))) (V 46))))))
def n48j : Code:=(J (J (J (J (J (J (J (J (V 2179) (J (V 251) (V 2203))) (J (V 22) (V 2172))) (V 4)) (J (V 55) (J (J (J (V 180) (V 2206)) (J (V 2226) (V 2228))) (J (J (J (V 265) (V 2221)) (J (J (V 29) (V 119)) (J (V 125) (V 225)))) (J (J (J (V 284) (J (V 58) (V 73))) (J (J (V 90) (V 124)) (J (V 178) (V 213)))) (J (J (J (V 260) (V 266)) (J (V 270) (V 317))) (J (J (J (V 9) (V 72)) (J (V 121) (V 136))) (J (J (V 145) (V 155)) (J (V 157) (V 194)))))))))) (J (J (J (J (J (J (J (J (J (V 211) (V 221)) (J (V 224) (V 226))) (J (J (V 231) (V 232)) (J (V 243) (V 259)))) (J (J (J (V 276) (V 279)) (J (V 293) (V 316))) (J (J (V 319) (V 321)) (J (V 330) (V 357))))) (J (J (J (J (J (V 65) (V 69)) (J (V 80) (V 117))) (J (J (V 153) (V 171)) (J (V 182) (V 206)))) (J (J (J (V 210) (V 212)) (J (V 215) (V 216))) (J (J (V 222) (V 235)) (J (V 236) (V 249))))) (J (J (J (J (V 287) (V 288)) (J (V 291) (V 294))) (J (J (V 313) (V 323)) (J (V 325) (V 333)))) (J (J (J (V 334) (V 340)) (J (V 343) (V 344))) (J (J (V 347) (V 348)) (J (V 350) (V 356))))))) (V 2167)) (V 198)) (J (J (J (V 2205) (V 2207)) (V 2170)) (V 2149))) (J (V 42) (J (J (V 264) (J (V 56) (V 186))) (J (J (V 2215) (V 2231)) (V 2160)))))) (J (J (J (J (V 49) (J (J (J (J (J (J (J (V 359) (J (V 59) (V 77))) (J (J (V 83) (V 107)) (J (V 174) (V 175)))) (J (J (J (V 214) (V 219)) (J (V 228) (V 252))) (J (J (V 278) (V 295)) (J (V 298) (V 305))))) (J (J (J (J (V 306) (V 309)) (J (V 310) (V 311))) (J (J (V 312) (V 318)) (J (V 320) (V 322)))) (J (J (J (V 324) (V 326)) (J (V 327) (V 328))) (J (J (V 329) (V 331)) (J (V 332) (V 336)))))) (V 176)) (V 2197)) (J (V 2222) (J (V 247) (J (V 114) (V 135)))))) (J (J (V 102) (V 2177)) (J (V 109) (J (V 262) (V 2210))))) (J (J (V 89) (J (J (V 2211) (J (J (V 161) (V 362)) (V 61))) (V 10))) (V 52))) (J (J (J (V 12) (J (V 2164) (J (V 2198) (V 2208)))) (J (V 246) (J (J (V 2216) (J (J (J (J (J (J (V 338) (V 339)) (J (V 342) (V 345))) (J (J (V 346) (V 351)) (J (V 352) (V 354)))) (V 111)) (V 41)) (V 188))) (V 2169)))) (J (J (V 17) (J (V 2158) (V 2159))) (J (J (J (V 2188) (V 2209)) (J (J (J (V 50) (V 93)) (J (V 149) (J (V 123) (V 130)))) (V 197))) (J (V 2157) (V 2166))))))) (J (V 372) (J (J (J (J (V 14) (J (J (V 2218) (J (J (J (V 152) (V 154)) (J (V 192) (V 207))) (V 76))) (J (V 189) (V 269)))) (J (J (J (V 2202) (V 2220)) (V 28)) (J (V 2171) (V 2156)))) (J (J (V 199) (J (J (V 2200) (V 48)) (J (V 2190) (V 2204)))) (V 204))) (J (J (J (J (J (V 202) (J (J (V 229) (V 353)) (V 146))) (J (V 2199) (J (J (J (V 365) (V 60)) (V 33)) (V 71)))) (V 2151)) (V 63)) (J (J (J (V 2162) (V 95)) (J (V 2163) (J (V 70) (V 2201)))) (V 46)))))) (J (J (J (J (J (J (J (J (V 2217) (J (V 273) (V 2229))) (J (J (J (V 173) (V 205)) (J (J (V 92) (V 144)) (J (V 147) (V 151)))) (J (J (J (V 156) (V 218)) (J (V 299) (V 302))) (J (J (V 304) (V 364)) (J (J (V 164) (V 195)) (J (V 238) (V 254))))))) (V 2148)) (V 3)) (J (J (J (J (V 2178) (V 2195)) (J (J (V 27) (V 34)) (J (V 168) (J (J (J (V 272) (V 296)) (J (V 308) (V 314))) (V 142))))) (V 16)) (V 1))) (J (J (J (J (V 97) (J (V 2180) (V 44))) (V 6)) (V 53)) (J (J (J (V 200) (V 8)) (J (V 203) (J (V 2183) (V 2227)))) (V 0)))) (J (J (J (J (J (J (J (J (V 220) (J (J (V 349) (V 358)) (V 13))) (V 282)) (V 2234)) (V 128)) (V 2)) (J (J (V 2161) (J (V 54) (V 268))) (J (J (V 2193) (V 181)) (J (V 2174) (J (V 74) (V 78)))))) (J (J (V 15) (V 2147)) (J (J (V 20) (J (V 18) (V 2191))) (J (J (J (J (V 126) (V 158)) (V 98)) (V 43)) (J (V 2185) (V 2225)))))) (J (J (J (J (J (J (J (J (V 297) (V 315)) (V 39)) (V 242)) (V 162)) (J (J (V 2196) (J (V 85) (V 131))) (J (J (V 177) (V 234)) (J (V 361) (J (J (V 369) (V 79)) (V 110)))))) (V 19)) (V 96)) (J (J (J (J (V 2186) (V 32)) (J (V 169) (V 241))) (J (J (V 2194) (J (V 2219) (V 277))) (V 2154))) (J (V 47) (J (J (V 143) (V 2187)) (J (V 2224) (J (V 2214) (J (V 300) (J (V 112) (V 184))))))))))) (J (J (J (J (J (V 40) (J (J (J (J (J (J (V 82) (V 84)) (J (V 104) (V 113))) (J (J (V 129) (V 138)) (J (V 141) (V 166)))) (J (J (J (V 170) (V 179)) (J (V 190) (V 227))) (J (J (V 233) (V 286)) (J (V 341) (V 366))))) (J (J (J (J (J (V 68) (V 105)) (J (V 108) (V 115))) (J (J (V 116) (V 120)) (J (V 122) (V 133)))) (J (J (J (V 134) (V 165)) (J (V 196) (V 208))) (J (J (V 230) (V 248)) (J (V 250) (V 283))))) (J (J (J (J (V 289) (V 290)) (J (V 292) (V 303))) (J (J (V 307) (V 335)) (J (V 360) (J (V 355) (V 51))))) (V 140)))) (J (V 2175) (V 2192)))) (J (V 7) (J (J (J (V 167) (V 37)) (V 2181)) (V 99)))) (J (J (J (J (J (J (V 150) (V 64)) (V 185)) (V 5)) (J (V 2184) (J (V 2235) (J (V 67) (V 81))))) (V 2146)) (J (V 2143) (V 2145)))) (J (J (J (J (V 2155) (J (J (J (V 127) (V 187)) (J (V 301) (J (V 118) (V 217)))) (V 36))) (J (V 11) (V 101))) (J (J (V 103) (V 2150)) (J (J (V 160) (J (V 267) (J (V 35) (V 91)))) (J (V 223) (V 274))))) (J (V 2140) (J (J (J (J (J (V 337) (J (V 256) (V 75))) (V 183)) (V 2182)) (V 94)) (J (V 88) (J (J (V 244) (V 23)) (J (V 2189) (V 2232)))))))) (J (J (J (J (V 100) (J (J (J (J (V 159) (J (V 87) (V 263))) (J (J (V 271) (V 363)) (J (J (V 86) (V 172)) (J (V 191) (V 193))))) (V 2165)) (V 2153))) (V 2141)) (J (V 57) (J (J (J (V 2168) (J (J (J (J (V 209) (V 240)) (J (V 253) (V 257))) (J (J (V 258) (V 261)) (J (V 275) (V 368)))) (V 26))) (J (J (V 139) (V 2233)) (V 21))) (V 2144)))) (J (J (J (V 25) (J (J (V 2173) (J (J (V 38) (V 66)) (J (V 148) (J (J (V 370) (V 371)) (V 30))))) (V 245))) (J (J (J (V 237) (J (V 62) (V 2212))) (V 106)) (J (J (J (V 2223) (J (V 31) (V 281))) (J (J (J (V 132) (V 137)) (J (V 201) (V 255))) (V 24))) (V 2152)))) (J (J (V 2142) (J (J (J (V 2213) (V 2230)) (J (J (J (V 280) (V 367)) (V 285)) (V 163))) (J (V 2176) (V 239)))) (V 45)))))))
def n48g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(57,57),(0,0),(45,45),(46,46),(0xcc,0xcc),(0x64,0x64)]) (IL [(3,3),(53,53),(4,4),(7,7),(1,1),(2,2)])) (IB 6 (IL [(57,0xc8),(57,46),(19,19),(96,96),(46,57),(0xc8,57)]) (IL [(57,0),(0,57),(0xcc,0),(63,63),(55,55),(25,25)]))) (IB 12 (IB 6 (IL [(40,40),(57,45),(16,16),(3,57),(0,0xcc),(49,49)]) (IL [(57,0x64),(46,12),(46,40),(0x65,0x65),(40,46),(0x64,57)])) (IB 6 (IL [(42,42),(14,14),(0,46),(57,40),(0x64,0),(3,4)]) (IL [(42,53),(4,0xcc),(57,96),(46,0),(0,0x64),(57,63)])))) (IB 24 (IB 12 (IB 6 (IL [(12,46),(40,57),(45,57),(3,0),(3,96),(63,57)]) (IL [(0xcc,4),(12,12),(57,3),(4,0x64),(0,45),(45,63)])) (IB 6 (IL [(53,42),(96,57),(57,0xcc),(0,4),(47,47),(4,57)]) (IL [(0,3),(45,0),(0xcc,53),(0,42),(0x64,4),(57,42)]))) (IB 12 (IB 6 (IL [(42,57),(4,3),(57,4),(45,0xcc),(3,0x64),(0xf5,0xf5)]) (IL [(63,0),(0x64,3),(53,4),(96,3),(10,10),(7,17)])) (IB 6 (IL [(94,1),(8,7),(8,8),(15,15),(1,47),(4,0)]) (IL [(0xcc,45),(97,97),(53,45),(63,45),(95,1),(0x64,46)])))))
def n48d2:=F Wd 561 ((U 1024 51 [0x2254b409]).take 3)
def n48x2:=(B n48d2)
def n48d3:=F Wd 561 ((U 1024 51 [0x21655d3e4b2317bdaa5911e8c6226a96a442317d16c508fe8c616751b93ae31894eb0f009]).take 29)
def n48x3:=(B n48d3)
def n48d4_0:=F Wd 561 (Y n48w 577 1024 [0xca88527fa6f0af4de285e5e82e41d72f8ba145553d35c08a9dd47ad32094fa224437d31ea3f7d052c6d65d72a771e88f9f2973b49771ee701bdaf044bc05f,0x16bc127faf981569e064fd35f02205bda4c40bd3effbbcffb8587ad05814be077b58aaa7037dac84c3e8814f9e98952afa6424ff4d7047be82bc2bd0af142f,0x393865edf987a849edf987ae51ac8f9e99094f83fed6b823df4f03b7c1df6bc130f06fdaf03cbc1af6b3be7a67253f4f4a897d3abe3dbe9d5f1ddf4f03b7c19f,0x5e1ea1f7b6a1c977d547928fa7824ff550e47be99c85fd08daca84a84bd5478f6fa0af27a7a52271dadaeeb6a62953953ef4e1dfb59c89795dae00f])
def n48d4_1:=F Wd 561 (Y n48w 577 1024 [0x23afb4e1f3a91a174a9c71f6c3dfbc33fa5ebead553d3321e7cc76bc3d469f6fcc3af357af62fac91af03dbc62f6b23e7a0b8155e76b23e716fdaf03dbc50f,0x229e0a4ffab5b5c0a3f6b6b9ab4daec527bdadae6ad36bb149df6b67d784dfb5e94888df6fc20b909ed7a54e40fb5e089fd08d9f30f5ac3d483f1fbdac487ef,0x7af357af62cb4f4aa6fd3d2f8a9f5455489adae05bfb5b5c0b6f6b6b816bed6d702d3dad9f02cfdbf0e055fb7e41fecf9037b1e918df8f67c7b7d9f02dd796ff,0x5ec594aad67032bdaf094c9f6bc25323da42c0c3f6b6b8185ed6d70307daf2f1e0c0f6c33f84a5cfb61efde1bfdec7ddf8f38543dfbb5f7867f0])
def n48d4_2:=F Wd 561 (Y n48w 577 1024 [0x1077fb5e673c1dded788b29d9ed7007f57536b9ab4daec5a7901d69b73fa5a645953efa60eb554ed6d73569b5d8a74fb5e22f5ec594e7f6fcc3a175e75e6aca55,0x1213ef934e5b3ef0bb5b3e07e7b5d8ecf816ebcce78a781d4f6f690b03d3dadae14f056be9e22f5ec594f3f6bc0eb4f11653cbdadae078fb5d8f81e1ed799bf,0x146bdadae08cfb5b5c118f6b38229edf858eeb8227ed7a544bdace088fb59c10ff6e90e0877b59eab73f4dab9ffa9be7ecbf8a775075a64ebe2a656cf50bea19f,0x5c19e7253ed78261e93fb5b3e0917b4858243ed6d70483dadae08ffb629fde1bfdf485826e177853dae1550ec5a381d51ef6b6b8239ed6d70])
def n48d4_3:=F Wd 561 ((U 1024 51 [0x22d859f45a9308c6167d19a5a92f8c61b7d1aa5a92e8c6167d19f8ce167d19a5a92b]).take 27)
def n48d4:=((n48d4_0 ++ n48d4_1) ++ (n48d4_2 ++ n48d4_3))
def n48x4:=(I 128 (I 64 (B n48d4_0) (B n48d4_1)) (I 64 (B n48d4_2) (B n48d4_3)))
def n48d5_0:=F Wd 561 (Y n48w 577 1024 [0xb38183f421c3af0948a98f30f5a670273e84665d671771e8e40c20a97e9c3d7acc9c7b9c06f6bc2522a782779e9e055067c05f6b381153387a809ed784a9c01f,0x34d7097709584152fd20b95f294cc8ae0cfd3322b831f4eea25d781e7fd60aa7eb121fbfac272b82df73b5974bcc52a6703cfe99c0edfa799bf09e99c0c4fa,0x83cffac4a9c494c8907df55196332cbac82fd6427eb20dffeb329238f4c84e1d7d10285fac83cffac4a9fac822eb23d7a4494857a6254fd224a40cbe8e05c28f,0x21489125f4c8910bf4c4b2eb20bf5909c7efa384877fa20ab08aacbb84a9d494cf8a5d787ac929912143e99])
def n48d5_1:=F Wd 561 (Y n48w 577 1024 [0x7af1158176ef2063d8b2f591e2eb1295eb12d553d36b81d3f4cdd41bdf4ce062fd33817ff550e1d784bd641522a6cf8759057d6829ddb5c09efa6d70277ee7,0x214ef44106337857acde285fd0a455654cdd47591e2f1e99bab0e5afc74e61c2f3a70567fac8f1768886102854bd3c253cfe99c0effa66eac0a776d70ebc15af,0x1aaca9e12a7a38494806fb591f3d3212afa65b7f637dbf76cf75632da7b0be1f98cb39ec0a776d7231b565fc742cc0b0bcebba897ac8527fac9158ce2b1997c5d,0x1670297e8e05f294704e9403bdac8])
def n48d5_2:=F Wd 561 (Y n48w 577 1024 [0xa7a357c3a702a455f0e04f7d3c13bcf47022163e9e09dc7a381115d28d64c425442c100fa7dfcee5e7fdc85817a6703d7e885827a216055a67022a6e1c3d40ef,0x34d9f0437e9e9376fc7eededfddbd1fbfc0b0957c3bbbae05ebe38d7798f58874460aa7a781522a6cf8137f42312ebc0b8fdf4f0222b82ded6702a829edf870,0x699abeebd2a7a66afbaf31e1295699abe2bfe99abe27be99abe26be99c5face2a95e99915c1ff067dace22ca99c3c7a6702f4ce073f831ed6702e0bfb59c3e7,0x167045fe99c10dfa64159532245706bdacd5f22df4ce08afd338225f4cb9dfa54cd5f17a66af8fbf])
def n48d5_3:=F Wd 561 (Y n48w 577 1024 [0xf59054ab4e0cf32eb20bf5909fac82a95c1ff6b6b823bf4dae149536b817a6d703e7e9b5c13d33bb6b81d3f4dae057fd36b813df4dae04ef83bed6d70277c1cf,0x1cc39a7f63cbc78e85c252f4739cc7978f057fd3abe1d7815f5a787a8b1f4f0f52be51ace05e99c0f7fa6704f4ce055083da14eedae1d6478a54f0953d3c25,0x654f0948a9e95398f4cc8c779c32f6bc0aca9e12163c29f6d43875e12f590564147b59ddb5c24137b7e1c0b849ed670f9e9ae70407e82eff1c6b9ddaeedccf,0x170679c55a2161d784bd641b3e454c2c3d69c19e7135f4702ea4a641779e9905c5bf2bb5c01e7759075eb213ef])
def n48d5_4:=F Wd 561 (Y n48w 577 1024 [0xd546775e953d54671bff4ce0455519c57fd3387ad546713dee3b6a33bb51931759953ef953398c988170efdac8c59075ed67044fe990759532cffb193102e57,0x58587a8b1ed6702f4ce057f8a1ed670909ded6704e257b59075953c252212359c0b87deda8ce4c7e99c130fa12a33d0acb1b5632dcfeeb7a3f09554677446417,0x122a670f5a644879fa38175253d2a731e9e121abde7685384a9e12a716fdace90e5e2d7b585af254cebc2f4cebc2bfc59f6b0b5e4a99d785e885811533af0affa,0x111e1eb246b3817a6702bfc62f6bcbc784e30fb59c24307b59c242ffb429c254f09538bded0a1663cb87895053817a0af0ebc292a7a670ebc25])
def n48d5_5:=F Wd 561 (Y n48w 577 1024 [0x167040bebae702e367b61ef7219f3a5eb3d5aaca9f574bd7a5aaa731dace086fd33878f4ce05e99c0aff1a7dacec5437e99d8be3d339abd676297a676295ff24,0x654e3afb61ef71aee433e730e697d875884a8f570e9c0a9752359ca0fc872f685387429d2c871f6fc38759d8b21c3dace1d675e486ef6b38213f4ce058f8dbed,0xb59d2c881f688c4b2a11967c3817a11909e99c08a9e1d7815f5a381720fc7ef6b12a7df21f3dac890f3ed0ae1c243b7b59c83ac82bd6455654ce05e99c3af0,0xb387ce4a7b59c0888df6b387ce447b59c2443fb59c24437b44644a99c0bd33815fe42fb59054bd320aa7213dbf0e1d1082a5e8e057d483f])
def n48d5_6:=F Wd 561 (Y n48w 577 1024 [0x111c0af770a7b567c21615519d8b4ce07527bdb44e08e057bb857f770a7b5c09df6b67d32e7f4e0df2ca26cf8137ed7a4ddd8e59f085853833f4a4d7b59c094f,0x34ce1e2a1196381bf7f87761605699c136fa67035bfd5ad7670293da73b38145ed63c632d5feeb3ac40a1f6b6b8141edf8ce04ffb629f721bf7bbd26eec72c,0x12a7daec738151ed6fdf9c0a7f6895370bbfcdfafbfc70e771aecb1b898dab18f18d9d8c2abb1dd7759cd3ff59d62eb3989f14ce0d5a670c5a670543e99c148f,0x2ce0a4f95fed704f9c0acf6b38152afdaf48702abdae00f3a5])
def n48d5_7:=F Wd 561 (Y n48w 577 1024 [0xb381c3f4f097ac82a6cfd3c25347e99c0cffa67033be99c0cdfa670327c89a14e0597b7e10b02c3daf49bbb1cb3e10b759cce7f59cbe78a6703ad3cb87894aff,0x6c5d67303fd672fdfd7bb3978f14ce0d5a670c5a11c0af70b77d5ddb87f98f6463cc3789699c14dfa670523e99c3c54232c65c3f610b0ebc252b4ce1d784b55a,0x1688ce05ffb42b38505784a5f7b7e3385338152f7da73b38179edebb38177ed6bb38175ed39f76beff1c39dc6bb2c6d5842abb1eecb99ec66ebbace69fface,0x16730fe0d9f6b38193ed66eb818feda8ce14f094c1f])
def n48d5_8:=F Wd 561 (Y n48w 577 1024 [0x160578744625aaa7688e057bb853dae074fb5c1be7039fdaf49bbb1f76fc7967c216eb39a0feb399ef14ce0affd3382bbf4e13fc25a709f9054aad86fd9c0dff,0x1cc79a6f63cd2fb1eb1302e9e3047918f2f3e3a15ebcebcd5ebd8bd0bbbeae14ebc0eb2d08c8523e9e97c54231295a78154ffe9eef0953efa78279f4232c7d5,0x2cf842632d77ee88cb4ffd119b1742bd93af2f3fd8a7de5e3c55467356aa33b1699c0eb4e00fdd6e07b219fde8ae7c7221f721ef73aee35dc867deedd3fddbff,0x2df8f2c11c0af770a7b5])
def n48d5_9:=F Wd 561 (Y n48w 577 1024 [0x5aec7381f5ed6fc79c0f8f6d4658cb3eeb388a299c3169e129e7ed119632d5feeb3ac429e129dfeda9d7de29f7224f7223f7221f721ef721bf7bbd26eec73827,0x10b07d3382bbf4ce075af8731e5c3c7429d79d67357acec59699c149fa1190a47d08428bf427c2c0a70eb3af0ad33af142fa1191552ed7a4381fbed6733de0fbf,0x7e1098cb9bfba7351fd67339fd66aec65d2f31744a872759cbe7f59cb7ff4e5afc5053ba14e1795f0e0d5a67059be99c165faebb8ce0b1fd7c71ae7014a89fce,0x310feff206fdde937763eedf8f2c0ad59f0bdbec])
def n48d5_10:=F Wd 561 (Y n48w 577 1024 [0x1aac9ace0b37a13edf842c2be1c05107f6b399cf0837b59c0eb4ce22f59d8b2f8ed67058fd02f6b5ce02880fb59c168fa670597cfff6d42d7ff629fde27f3817,0x3bb0b62f42b5c292d08c8527ebaec8523e9bdbf878a8485ff7700fee23fbe58cbe5e3a232c616bceb20ea5684658c2d78a17d33d51d641d7ac91654fbe99075,0x16bb169b5ccbf8a53833ce57fe9c19e72bbf4ce633901d69bedf82b5f4ce22ab1f4cb73fbadf6fddb3e22f5e9376fc7eedf2fdfe05875b5dc285af3ac2cd5eb67,0x2236acbff58597cf14dc4c6d58d9d8eebbace5b3fadc5bb67c2f29eecb56542166ad3dd9])
def n48d5_11:=F Wd 561 (Y n48w 577 1024 [0x16fffeedfefdfe3fbe59d7de19fddbf5fbb7cfdab197bbd8e06f7b7d8e0af6767c2131ab5bfbae13f2d07f5aecb3ffd709f967bfad7658dab1b5c62e88dae412,0x90b04a7dace093fb5b3e983a45ed6702a89fb5c13e70a6703ad3388b2a1bed67339e10cf6b23cc10bf6b803cf57536ad7ff5c17fbb823f77a4dfe409fbb80bf7,0x61bf6704c7daceeb3b204c3dae03f2c642c299c05299c25f9daf0952af6b])
def n48d5:=(((n48d5_0 ++ (n48d5_1 ++ n48d5_2)) ++ (n48d5_3 ++ (n48d5_4 ++ n48d5_5))) ++ ((n48d5_6 ++ (n48d5_7 ++ n48d5_8)) ++ (n48d5_9 ++ (n48d5_10 ++ n48d5_11))))
def n48x5:=(I 384 (I 192 (I 64 (B n48d5_0) (I 64 (B n48d5_1) (B n48d5_2))) (I 64 (B n48d5_3) (I 64 (B n48d5_4) (B n48d5_5)))) (I 192 (I 64 (B n48d5_6) (I 64 (B n48d5_7) (B n48d5_8))) (I 64 (B n48d5_9) (I 64 (B n48d5_10) (B n48d5_11)))))
def n48d6_0:=F Wd 561 (Y n48w 577 1024 [0x1dd8584a99c0fffa6702f4ce1d784a9e8e1252533849e7a61612067c05f6b21612a6702f4ce09c04f6b38759c0ac803f6b381ffe017b59c259003ed6703ffc00f,0x34ce1eb4ce050fd1c2441fd1c24a4a67093cf4ce1216fe99c1389299cc6764938f4ce1207fe9e09c16fa384812fa216dd9c818c82b2e9c0bf59c13dce037b5b5,0x58ceece31319cccfb04672319ccb78eb0b097a2320aca99d9020df4c8f330e9e319d90759c25eb38152f4ce077fd08ceecb57f98ceb1319d9075e12a7a67022,0xb2d7fb210f71fdf3bb2e2dd97c3f7659f72de7e63399ff63399cf63399bf])
def n48d6_1:=F Wd 561 (Y n48w 577 1024 [0xe5299c240d7d3384819fa6709031f4d9f06320acbaf04fd6448ae0b7d1c2408fd320ac92973b59c0fffa6702f4ce09c08f6b384807f6b38217f4cba3fb24806f,0xc83afa644839fa6fb79dd967dd90831918ac640a31912cbac8f1fac82fd64272bd32259065f4ce12e9d3072e147d3c2412fd543831e12b190565d3817eb22457,0x1a67486ffa67090d3f4ce121a3e99c818cec59759c3c7eb3817eb382792532cfbb2450c6462b1912cbac8f1fac82fd6740e79ff5909fac89490494c8938f4c8,0x59c25eb20aa7a659f039fe99d307317e99c08a9b3e983f59c3d699121fbe8e0c384b25253384873f])
def n48d6_2:=F Wd 561 (Y n48w 577 1024 [0x8418c814632252bd644b55953384be3d1d32e7fda23bb2cf98ce463388a3ace18bd380a759c25eb20a97a6703cfeaa33bb2cf98ce463388a3ace18bd784a9ee7,0xb7196bbb23cde882cca8ce463396bf1d67319c2f3ace075eb382b5fd670567face0ac7f59c45637dbdc0a5c6cee30b6ece40c6762cbd670557fac8f176899dd9,0xb2f3feed1c8584a99c100fa6e1c0bd33827a67096528e124a01ded67096406fb59d90480cf6b38480bf6b38480af685a65cffacdd5815c704fb903f9dd97cbf7,0x2f090b1f944a35befe77])
def n48d6_3:=F Wd 561 (Y n48w 577 1024 [0x9718581595338153ffe99c0a97a66af98f641d784bd6702a9e8e0454702b220fe99c24f3d30b09759c0fffeb3817eb3827163e99c24e3d338272bd3c0acb2894,0xc815f6b21612053dace1204fdace0564087b68ae0573e390ffb9d73bb716edaeec79bb67dddd70eb382d1fd6706af59c165feb3862f59c148feb3878ba233bfc,0xb3bb2cf84818f6b384817f6fc476bb3bb716ec79bb67dddd7319d621d119dd8581595338152f423c3af02a9e9e0454f090fdf4c2c25d6702fd78272b82ded670,0x1674a494ce1212533bb216915e99c240ff833ed])
def n48d6_4:=F Wd 561 (Y n48w 577 1024 [0x2d670903ded6e32d70903bed6d709039ed6709035ed677642abee88dc709f9dd96b3f319ccf7b19d90759dd8598c2c259533817a6703efe99c13d33815419f,0xe054bd3c3d69e12c9e7a6702e2c7d338172be51aceec8584820f6d46e3833ce1d65c61612f5908159533817a6704f4ce055a6709492991212533bb210915c1ff,0x5bf19c24127b4e76709047ed6bb384822f6857bb5dcf88e73a3b5d9ddb5ddb99f98ce69fd8ceb131e5e3c744470adc7d5c25e88c82b2aa87766af875e12f59,0x59c3d42ff6bc2414fb59c24147b59c2413fb44784a9e05c25f])
def n48d6_5:=F Wd 561 (Y n48w 577 1024 [0x8a759c252f4c85875e12a7a642c0ab4ce0454ce1eb4ce125253224f3d32242df95dacebc906bed6709069ed6709067ed784a9e99c24a4a674b231e991279c32f,0x699d29238ed673193109077ed11912a6702f4ce09e99c0e0f0e7dace120e3dace120dfdae0cf216eb7f7ce63362632cffb19310eb3af3ac2c259532161d670,0x699c08a99c3d6991279e991216fc48d6d70908ded670907ded67759c241efb6a33bb519d93a232c86fd9dd90b765b8fc3ace9654ce633b202f4ce09e99c0dff,0x16d7095543817a784a9c4cf6b38484af6b384849f6b384848f6b6b87590a47f590a2fcaaa33875e12a7])
def n48d6_6:=F Wd 561 (Y n48w 577 1024 [0x642e7b59c259533817a6704e2dfb59cc670bc90b3eda26161d675e4aa899dd90b02f4c85827a642c0ab4ce0454ce1ea2c7b59c3d451f6b384850f6b38484df,0x9c3d648d67090c5ed672f1e2430fb59c2590bded0aceec858759c053ac2c18ce1497ace0aa7ca99c3ace1297a670eb719c254f4ce1252533a5918ef3b59c159f,0x65aaca843817a7a54e63b5ec83af0964357b59c2434fb59c24347b59c2433fb68a8fd76731e677d823390759cd5eb3b17acef14a846702f4233827a67022a7bb,0x9c3a7094bd3c254ea46b384873f6b3a4397b44674a99c5c6ff6d159c2436fb7aece121b3dbd738759eae97ace])
def n48d6_7:=F Wd 561 (Y n48w 577 1024 [0x1688cb3e33875e12ca99c3ace054bd33827a6709107e3f7b59c243efb59c3ac8517e43e7b59c0ac87bf6b38759c2590ebed67ab8742c25eb3815eb385564a4,0x2cec8299c25a6702beada26cfa60e4dfb59c3d491f6b387a915ed670910bedf8ce1d2160565470eb4738152f4ce0553907ed6709105ed670f14880f6b38487ff,0x43977ed11ca8cb084c66aec65c3fdd6764eb3987f14f76709699c0ad3381b3f4ce068f91359c0aef6b3815bedeb9ddb8b76cfa60f4e0ff608e54658c263357dd,0x2e13fddc19e58c8557c298584b4c858152ab59bae06f7b59c0c1f6b3817fedebb3a6])
def n48d6_8:=F Wd 561 (Y n48w 577 1024 [0xe41d798f014969e12aa9f4ce0a47d33878a99633828bf4ce0a27d08cb3e33bb2161d784a5699c3af096aa9dacb8b03abdaf765ae074fb591e60747b5967c0e7f,0x596ac6478c659d8c855763dd9733d8cdd7759cd3ff59d62ebcceff44659519d93af7672f1e299c1ab4ce18b4f0573e84702bdc4470aceec2ddb8cf5731e9e31e,0x2e06f3bb2161d67014eb384a5699c2aa5dacb3e983d3381e7ed6703bfdacb7bfda2b8254702b9f1c87fdc39dcebb8d7658cb898f7])
def n48d6_9:=F Wd 561 (Y n48w 577 1024 [0x3d672f1e299dd670bca6706ad33862d3382c1f4ce0af7d3382b3f415c111c2b3bb0b767ab84b4ce0a47d33878a99633828bf4ce0a27d08cb3e39448ff19c0a97,0x9cee75dc6bb2c65c4c7bb2d58c8f18cb3b190aaec2eb7b19733d8cdd585adfdd67353fd6734ffd6758bace687face67ffacb19c62e88cb28a8f519dd9747f64,0x30ffb3820bed39d9c104f6b2cfbace228a670c5f1dbd767040bdad7670407dacb7bfd65affed138254dc2eff37ebef45702b9f1c87fdc])
def n48d6_10:=F Wd 561 (Y n48w 577 1024 [0x4aa7ff4c8eb3bb384a9f7d3398cec813dfa6704f3e99eab02b38744644b559368ace084fb42b385056709508f6fc670af8ce05507f6b23c632d5feeb3ac4106f,0x1642c3ace97c54232145faa2119608dc709f9098151e17f6e3d238e04f71bfbe7765edfde89b9f0858759d79d119029d119dd8584bd67051bcad33af142fa670,0xb19d626053a78c119c8c672f3ec7970f1d0acebceb39abd6762f429dd9eae14eb381d65a67055be99c155fa0a7767ab82a9f4ce0a4fd08cb190b0523ea23f677,0x2e13f0b761757765d3fdcb7ffbbbae6339a6f6339a5f])
def n48d6_11:=F Wd 561 (Y n48w 577 1024 [0x1a677642c15dfa6703ad08ceecbabf82b3f4e00f2c706785bacb81ec867dca2a3fc47887d1e1ef47eba3b5d1e19f6776e2dc2b6bbb1e6ed9f70ae088e158584b2,0x10b06ad5151d9cc67640b37d3382cbf5519dd6bb3bb2cfbb21618b5d74767058fe9b5dd0ae7c71aee7c476bb398ceb1014a89fd9c160fa642c15ffa89bd9c15ef,0x2ce5e7fb14fb3bb0b2f1fd672effd672dffd6fb79dd967c45eb396bf1423951c0acb184c66aec65dafdd111c2b3bb0b765dafc2f2aa33bbf19dd9])
def n48d6_12:=F Wd 561 (Y n48w 577 1024 [0x214eedae9e74465a1feb216683fa232cfff590b33dfd67339fd11ca8cb19abb1974bd9519c62e895196054787fd1e1bf6776d764eb6b997feb397cfeb397af12,0x58cba1ec65cdf6309ccf632df7b196efd8cb75eca2775632dafb196bbd950b5bec6478d5fee88cb53fd67351fd1196321669ffa232c6faf9dd91e6ec85ac5d,0x139d1d97abd944f7a88fd76e3837cb3b1ae8ecbd1ec65e7f6057bd15c12a3815cf8e43fee75dcf88e73a3b5db8f48e3b1dc6fc79ddb5098cbb3ec65d3f])
def n48d6_13:=F Wd 561 ((U 1024 51 [0x2167d1f18d2167d1f08d2308da2d8da2585a3585a158d616852358b637896168da16851f47be3488a37859f47b634859f47b2348c2168d62d859f47adaa5a90a,0x23585a128d6168463585a0e8d61684e0c8d6168263588a1681a3585a058d616806358b5fd8d6167f235859fb8d6287e635859f87d234859f47ca348c2168d628,0x1f18d6167a5df6a9738ca28859f46be338a21c8d63086a358a2188d62d85e358be368ba368b2368ae368a63689e3689a368923688e36886368823687a3686e16,0x2167d1aa5a92b8c6167d1aa5a92a8c6167d1aa5a91b8c6167d1aa5a9138c616]).take 178)
def n48d6:=(((n48d6_0 ++ (n48d6_1 ++ n48d6_2)) ++ ((n48d6_3 ++ n48d6_4) ++ (n48d6_5 ++ n48d6_6))) ++ ((n48d6_7 ++ (n48d6_8 ++ n48d6_9)) ++ ((n48d6_10 ++ n48d6_11) ++ (n48d6_12 ++ n48d6_13))))
def n48x6:=(I 448 (I 192 (I 64 (B n48d6_0) (I 64 (B n48d6_1) (B n48d6_2))) (I 128 (I 64 (B n48d6_3) (B n48d6_4)) (I 64 (B n48d6_5) (B n48d6_6)))) (I 192 (I 64 (B n48d6_7) (I 64 (B n48d6_8) (B n48d6_9))) (I 128 (I 64 (B n48d6_10) (B n48d6_11)) (I 64 (B n48d6_12) (B n48d6_13)))))
def n48d7_0:=F Wd 561 (Y n48w 577 1024 [0x112133e99c2424a670915e99c2594a6709039f4ce1205be99c2494a67095ce037b59c3ace12ca99c2494017dace12013dace124a005ed674c1cfffa670925000f,0x25e99d3074f4ce124a011eda24711b8e15f71bebe776479bb216ecb57f98ceb1319d3c633b20eb398ce029d67097ace05654ce0837d33817a6704f4ce918f4ce,0x1a670918f4ce1292532cfa0763225d6740fe3f59d0397eb3a074e24a6448af4ce983c828fa670974e98397ca53384816fa6709252e76b384a99d3073ffe99d307,0x164159533878f5445c659f4cc674c81face05e99d3073cfe9967d3319d3207eb3827a659f4c1ce7fa674c1c8a99d307f5])
def n48d7_1:=F Wd 561 (Y n48w 577 1024 [0x1a670909299c2457a784b28946b38480ef6b2f97b94416983f59d32e7fda247a8dc707fb8df6f3bb2cfbb2166333c633918ce228eb3862f59c053ace12cae7,0xb59c24097b59c2408fb68a8fd72e37138d9f4c1fa223d4677616ecd5f319d90759c25eb3815953381fff4ce05e9e9b207eb3827a3a60e454ce129253384858f,0x34ce122be51aceec8584a99d3072f4ce983a7a674c1cab4ce81e42407fdb519c254ce05c1cf6b3bb21612067da233bb0b0eb38159533817a7827a670915c16f,0x1111ea33bb357c3af097ace05654ce05e9e983fad3384858f])
def n48d7_2:=F Wd 561 (Y n48w 577 1024 [0x59d34840f6b398cec824e3b59cc674f04839f6d133bb2161d67014eb384b2a6702f4ce09caed670964197b59d307f50bfdaf4c1e414fb59d3079051ed784825f,0x9cc67641213fdb519c3ace12ca99c0bd33827a67094904cf6b38484bf6d4677642c3ace029d6709654ce05e99c13d33a60e454ce983fad33848c7a670949048d,0xb3a59533817a6704e63b59c24357b44677642cc674f18cec83ace149533817a6704f246b38759c2593ced670eb380a485bf6d133bb21612a6702f4ce09c58f6b,0x2ce1ead674c1fd491f6b38759c0ac883f6b38759c0ac87ef6b38759c259291ace90dfed119cc67641d])
def n48d7_3:=F Wd 561 (Y n48w 577 1024 [0x5acb8b4c1ceaf6b2cfa60e73fb5c27e74c1e990b02ab59d307307da233b90b4633a387fbace9b207a670a674c1cd9f226b3a60e577b446776169bace9b207f5,0x13a79d676414ce0294ce12d338152ed674c1cf3f6d151faeceecb8b7659f4dd7a6677fa233a640f42395196321319abeeb3a79d676414ce0294f76709699c0aa7,0x4e983a05ed6746bffbd7728a8fd767765c5bb2cfa30e8d6feeb3a66a7face8c674c62e88ce8ca2b3a6c81e99d32e7f544e08e547bb857f7707f96321319abeeb,0x167094ad338281f4ce1d67096ab26d159d307427dacb3e983f8edebb])
def n48d7_4:=F Wd 561 (Y n48w 577 1024 [0x4e0acfd088e159ddb8c85bb3d5cc674f18cec83ace63380a4b4ce1d6709554fa670523e99c3c54cb19c145fa670513e84659448ff1b8e06f3bb2161d670142b2,0xd151ea33bb216ecba3fb2759ccaff59cbdff59cbc7f59cb778a67759c2f299c1ab4ce18b4ce0b17d546774467765d8fcc67640294ce0b07d3382bdf4ce0ae7d3,0x1833c84ca2677642abb1975bd8cb99ec65bcf63375632d6feeb39a9feb39a7feb3ac5d67347fd11965467765d7fd3ceb39a1feb399ffeb399dfeb2c6718ba232c,0xb])
def n48d7_5:=F Wd 561 (Y n48w 577 1024 [0x1a2b9448e254702b9f1c87fdc39dcebb8d77218f7217f7bd470afeee10fdc4707feee07fddbfbfbb7e7cb197131eecb56323c632ceca27b888f51b8e13f21612,0xb3a60e8dfb597cbf7a26e2de89b9d7659f7a2a3f5c85a6e88ce8d4ff446743107a119dd85a65cfe996f7facb5ffda211c])
def n48d7:=((n48d7_0 ++ (n48d7_1 ++ n48d7_2)) ++ (n48d7_3 ++ (n48d7_4 ++ n48d7_5)))
def n48x7:=(I 192 (I 64 (B n48d7_0) (I 64 (B n48d7_1) (B n48d7_2))) (I 64 (B n48d7_3) (I 64 (B n48d7_4) (B n48d7_5))))
def n48d8_0:=F Wd 561 (Y n48w 577 1024 [0x17190b4cc6749e319d3207eb384a99d307f1e99d3072f4ce983a7a6740f212533a60f2ca533a60f24a5ced674c1e54ce983c928047b59c24037b59d307925000f,0x16b384a99d3072e0e7b59c240b7b59d3079025ed1197185a6633a6c81face12a674c1cfffa674c1cbd33a60e9e99d30790929e983cb28946d13476fb7971967,0x1d3640f213fdace12a674c1cbd33a60e9c4cf6b3a60f212fdac85a60fd6709533a60e5e99d3074e246b3848aed119d307eb384a99d3072f946b2e3216983c81ff,0xb8e15f3bb2169bace9a79d674d903d33817688ceec85a6eb3a69e759d3640f4ce09dac85a60e556b3a60e44d674c1fd5ace1231dace1292359c242c7b59d3319,0x3448e23])
def n48d8_1:=F Wd 561 (Y n48w 577 1024 [0x1119d279d674cceff59d18ce98c5d119d194565c642d364eb3a6657c3d33a65cfea89c11ca8f770afeee0ff2c64263357dd674f3acec8299c05299c25a6702b2,0x2ce8d7ff688447a2a3f5d1e18f6e3843dc6fcf9dd9716ecb3ef44dc11a3b84fc85a319d1adfdd674cd4ff59d3347fd])
def n48d8:=(n48d8_0 ++ n48d8_1)
def n48x8:=(I 64 (B n48d8_0) (B n48d8_1))
def n48d9:=F Wd 561 (Y n48w 577 1024 [0xd12388dc70af9dd90b4dd674d3ceb3a6c81e99c24d674c1cbb59d3074ed674c1e4267b59d3079091ace983cb28d674c1e40e7b59d3079251ace983cae7])
def n48x9:=(B n48d9)
def n48d10:=F Wd 561 ((U 1024 51 [0x859f477daa5d10a]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 11:=by
  have f2:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 1) rfl rfl
  have q2 : L n48T 2 n48d2:=(f2 n48d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n48d2.length:=by decide +kernel
  have f3:=S n48cfg (nx:=n48x2) q2 e2 rfl
  have q3 : L n48T 3 n48d3:=(f3 n48d3 (U 512 56 [0x6374]) (by decide +kernel))
  have e3 : 6 = n48d3.length:=by decide +kernel
  have f4:=S n48cfg (nx:=n48x3) q3 e3 rfl
  have q4 : L n48T 4 n48d4:=(A (A (f4 n48d4_0 (U 512 56 [0x391c8e6e839258c451791c8c49639bbb2ef0c0658c6ec31ba5d2e9741f0a87a2e]) (by decide +kernel)) (f4 n48d4_1 (U 512 56 [0xbb8e6f1785c0c4ff75]) (by decide +kernel))) (A (f4 n48d4_2 (U 512 56 [0xe47239600c57b785f0b85c39badd86376225d45083]) (by decide +kernel)) (f4 n48d4_3 (U 2 512 []) (by decide +kernel))))
  have e4 : 197 = n48d4.length:=by decide +kernel
  have f5:=S n48cfg (nx:=n48x4) q4 e4 rfl
  have q5 : L n48T 5 n48d5:=(A (A (A (f5 n48d5_0 (U 1024 51 [0x310e42d194398102d0b8280a8540b0530c4311002e1284a0b82d011756b8395d4c60b4352e4ba5d4040c43f11c375d03d6582e0d8360e42e0e42e194610e428,0x1785e5770117562ce95dc3e5403e628cb0f9891842d0f82a0dd7d5f08f0c5802088f5ec2a2f8cc0e4d9610be0b5760dc2a23c040102e1843d0f861100280e43f,0xe57a0b4ca0a8cc3306a194390fdb92d4396f1800a03e]) (by decide +kernel)) (A (f5 n48d5_1 (U 1024 51 [0x181181fe185f7825800c57f5ddfb0c57e7e4610e6060d43e0b42e0a02a5f8500ac4f0c5e20b0490b42d0f02e5e8be0b4b90e4bd61dce240390fd87730900e5d0,0xcc608b92e4b933000000cc0000084cb8000cc60cda32c2a38ce30b43560c2d3342d8260a0e42a0a03e604390e57e7fc610e60c0e60b195f88297f194650e577,0x40f97960578190675e21819ccc0c4cc614310c43e33064000cc00000000cc618cc85d840b580859866198332c3161582854315ed795fc373317d5f035330b9,0x634350e42e0e42e6442a0a8350a8280a98c63065184390a02a0e576330cc628cc0a8cc0a97c6202a0a8cc354353303e6243e0a82d0a83e0f82a0a8751d03e]) (by decide +kernel)) (f5 n48d5_2 (G 2140 n48g (Y n48j 372 4096 [0xe275419240c64d7ca521c40c3a9593528287cc650797a6599464539463537c6454ec6410c7a9d8c726fe5e0c639106a6f8c72a79b9acb65dc595be31e864155,0x15c6657d2081984330a098cda5c6690d2a7c6d05f46e621d4b910aef0195446a8a804fe2124cd98ca219445b6529102f887d600ca2c019244fffdf87690e3a,0x184c6712e3389f065d0cb25c6650cb29040ba26e8e4f08be5f36593c9e019747904361176db66d90f2])) (by decide +kernel)))) (A (f5 n48d5_3 (G 2140 n48g (Y n48j 372 4096 [0xf2597d1abf458687890d0f13f8d12f87457c36697291961fb60acbbe3748c8d0aa52f1a054ae1045ae44abbc88d2f4911219e4323bc867d19467d0eea630eda,0x8f02063e08691041bf410458e421bd411ac3761f3bbe0d1a2db29501764468982b4f276331b65c636cc6630d122db29502b36db73b198cdaa32ec62a6ca43,0x3a5948cd2e3ce820f2a063e2bf07655c7552a30d2a6c7090dba1b543488261d90ba216507e428bf4020f22])) (by decide +kernel)) (A (f5 n48d5_4 (U 1024 51 [0x656a865195a90e4311946519465194280e4650e5a90d02d7a42e0a1f2321ae6ac390b8390b8396bda869c046980431c390d42e8de1f0b82e25a17012350ba34,0x397a0006d00000e16011e00b1b331c390d4c86c9b16c0396b5ac0e439011790e5aa0c5786b4390e4c80e4390e4310c439320040e5ac0d1ac0de380e44b5dc64,0xb56e83f748390e42a6e0cc0e4631b5b66d86a1b5b61a86d1102d7a82c0c5e60c5c0194000c4310e42e]) (by decide +kernel)) (f5 n48d5_5 (U 1024 51 [0x391902a70c2a70c640a8390a86a0e42a1a86a1a8650e4040e42a0e6140a88333003181c11902a000641902a1902d0fc2a701bf6f5be869be805be7f5bc6e9b9,0x290d4cc358045ec390000431c00001c932c3431cc97103f0d9c870c37719c55e9c60b4390e42e0e439711c50b9c4010600e5bd00cc80e4390e43900cc80e439,0x390e5ca0b42b]) (by decide +kernel))))) (A (A (f5 n48d5_6 (G 2140 n48g (Y n48j 372 4096 [0x350222c8bd31aa0473511725c8a904116108a531889111422224396a3b6d5188750e5a2315ffa456887141321144608841295cbaa2e11721e52085c5f16e001b,0x571d64de3e3e3d38f8e9379745f46d4222edf62f6554608bb6de3e3a0c3c722d41f1c8b1115ac7c7a811cf57d22a410ac22e45288a15dcca51ce444e82221132,0x50c7c7c7c7a7e6ecade3b7d8d654608bb6db78ef2bcabe3f336dd95b6c6397f65a38beadc7336a55218dd252f30dcae66f1f9bf1c6570eba6b0e2a1d75f8e9a,0x76328eca21b4fdb182572055dea563318cac65d8cc65db1a343a886ed0ec243452a97ff5b84fff576f1c6890e9ac7])) (by decide +kernel)) (A (f5 n48d5_7 (G 2140 n48g (Y n48j 372 4096 [0x41f636db78efda63f63beb123c286a55d6ea0c01307850f02f90222e3be86a530394b120d300312c6257bacf3ae36a54f01982632422884129483d721a19072,0x10622d76d4abe2576eb63789c4e271304c1086c6490f2a6fa7829609b0d8bf2ecc4f6395b6f0ef0efee6006db6dbc4a957e6006db6c78d0f12bae2478d049f804,0xd6c19343e297c76db6d863da9807d9cdfb4c0420188b06d84])) (by decide +kernel)) (f5 n48d5_8 (G 2140 n48g (Y n48j 372 4096 [0x15f2d7cb5c631578df2cbafcb278efa5f2d7af17f59635497af0e123f487b92fd822db1dd58fa29741d65f0f424079d683aa87bd0e9a52af8fa354bfa01f45f4,0x124cb278f1a1f45960c932c9e4f1e243e6b2c18e0acb099622c26584cb091fb4300abc9e132c9e3c097cb5c27b3b35416f1a643f8bb3b07b2c2425784cb2784,0x72c9e3d697cb5f2d709cb0024cb001f64484f06dd7e58e02001e6413960db2427800f2a24cb1bf596003c897df804af09964f08be5af96c3601926592600faa,0x15db1dc4fda943b0302838d525ebebfb09fd899d812c83d89b20043fe87f92fc797f04ec241a44402bb0188b4c098778775f5fd95f5fcfb2bebfb2a8dfacbaf,0x23ceb45c248010f6a5c21588b])) (by decide +kernel)))) (A (f5 n48d5_9 (G 2140 n48g (Y n48j 372 4096 [0x1183413918241250ade3308c8c8320c40d3c38c1b6fd905ae320a5c6412bb01a63f6989e16902209964f00cb006d8600fdb0c1bf6d800f520e003d2b4618f4200,0xff206e5990371f591efd9938df46f3a3198cc6db46ceb3a3572da3791f65d9a347d5723e8a71f34308b9607452b7dcb2b320564b2b7a08ede523929655bd679,0xae36d8eca528ebae745c75920be8b8eaa5c9d71b6c75168a51d34a5e4b23a5fd361915f8c8afc6b14e3a4966e59])) (by decide +kernel)) (A (f5 n48d5_10 (G 2140 n48g (Y n48j 372 4096 [0x11fd501012e47e12ed8fb2f8907d5723e8b99c7dd4e3e6bb07ae30c86150fe2d87ed2957c00fc29c7dd72b3b77efa376633198cc61bcf3b6dee4f3e8c66331b6,0x235ab99d133f39fe279c45849e71cb5707ee1e9f7e610855109a9e71cd43f4873d10029e71cc43f287390ffa08432a01fe4b90d2])) (by decide +kernel)) (f5 n48d5_11 (G 2140 n48g (Y n48j 372 4096 [0x2462ae220438ebe191410422074406976c80577efdc4584efefef52c232f9b9dea59e76e79dbef0856430bbfbd4bddba8c009684b469d1c0f608b08350878d6a,0xf31902646c862d11c2190019d4b91926c68530336bbc1b18a436a981c25b0dba2a0c4aafc50f2ebf2c9e0c265831a04c0cd22334d8c4260a832a97006db6db])) (by decide +kernel))))))
  have e5 : 747 = n48d5.length:=by decide +kernel
  have f6:=S n48cfg (nx:=n48x5) q5 e5 rfl
  have q6 : L n48T 6 n48d6:=(A (A (A (f6 n48d6_0 (Y n48h 372 2048 [0x71b8b42b516dad6be35ab6dd09902644ae7b99c9f67e266d1332e371899999026557895cf72946cfc844ae25d1c6a6b422710e64026dcc89ee5fc3ca51b2709,0x60b5e20c15ec20c10252135a0f39cd04e735b4f29978729472ae72eee21804d1ff1b4361e3c3f710e719757686db6b714c89fcae6a54f36da1b30609767686e3,0x19912b9ee653c4689999990000ebe644ae7b99494213a1a00f5060c800057002d876343e00b4000e083830609787830609797104410ebe0b98783c3065060c1,0x19e34f196b9993d990d993da67b9494d1b333e999e3683d0c43db790e5bdb77ed4899999902644ae5732a1a5578997ec26644ccc8132b0934733333333203af,0x18306506ba0a0e783583060fff060db6c183060c182bd6b533a9999acf7a99999fcccf1803279dc4a5e9cbebea2799e47217c75923ead19d1f2cbebacbe397b7,0x19ce682739a4ca51d1955ef331f721d19f748b46948b82f4e5fdf197e7c7a49ce739efb3138ce739ce339ac26131c7d7a1d1912c9a383060c10f94a08f1a0c1,0x320c79dbd6f4baba2711a0c03ffff90d2263c78f1e34c7ac60ac6c3dc63c7fd630c35f1b0e7c78f1da31e3fe3c631e91273a9c6739a639ce693c7a449c89acf7,0x3041c183060c182d788305debdb060c910c1ba210924609d1258c78c3c64214bff935b765328bb3a26f6430ae885ede480a0520281498d10140a646e0c0bffff,0x1d6b5ad3be7d3bf7d6b5f4d07e8c23a18370fefbd3ac7efb780fa30cf6ddebb77efad76c98ef9f41f502b502d07060c183060c1304e31b410f821e1f05cbbc1e1,0x6619817300e933f42a273cca2e488bc6b5991bdf6fa9d6b45a2cbeb97e73d12fa5e4e364918d87c189fc8284be3a497f8be7d20a14d6b5060a263d6878c42,0x1ac887ad26b5ad189744d6abb5aad751ad75ad7ffad5b6eb535a35aea3359fdb35a351359fda5fde3591d35aa21cc8c6da1039910d63b923e8fad5e74cf44bfe7,0x2bad7bef4b5ae73300e34c7aae9ceb3ace739e3499135910e671a4c844636349913a14886b5ce71e96b9d5739f739ce739ce3359fdb3583fe789ef358c338a89,0x2bd2d6b5eb4b5eab55afbed7a5ffb5aedb57de96b5eb4b]) (by decide +kernel)) (A (f6 n48d6_1 (Y n48h 372 2048 [0xcf848990001322572f79e4f678309621200015005b0d00f1f005a00999902644ae7b99caf67e266d1332b9050ccce399300e61de66273cca572b9449fa4cc0,0x3262ad69b1a3821e1f07ff95b6da635ff0461186098a731cfb0a36ce5c565a3075b12fc4c4c5b0ae67b9999aae6569999fccc655a33904cc81322572fdde528d,0x2258ad0eac9193ccc83c56874c0298e7201931ef15a1d343ce875f1ce4619946b2430f3262dcc63c7d5a33963258a3173475a9a3314e631e52d87616262b2562,0x36a617324f13bef5a33913039ec7b1ec64dcc8b99273d8f63d8f63d8f6993dbbf767b1d073d8f63d8e3d8f600c8d4ff6ff6dc6656e31957322e9b0a36ce59a57,0xaccbbc8f039dc78e36d69a5ccabcc5687227afa995705ab1b35995f8a67615b12d898a6573a95a7ff99b6d99ac8c32651cf63ceebabb6989c1c9937b25d685f,0x272d6b322eb599d759c665d1b6bed7d9d47597ad6b3dae8db5f7dacf7de5ad6629ccdb99a746d9c7278e53fadadbdb09ec7d87ddf61e1f9a34ce3f8cf39967,0x159ea7d84c7bf88e46d9e973d0eb396641fc47236d16c6ac627612787599d748ad8d84661d666dcf03c578db5969d9d6b391b6b59d675c56b59c72fbed7436,0x268dce344e71a1744f2e31340fb09db09d5ac6318c6318ad6719e75acf43ae2b5aced856b5a7875ad6b5ad7292d6722d725c56b59db0ad6b5ad6b5ace46d9eb7,0x15aceefb5fce5ad67b2d7259d2922d6b597ace7bad72efb5ffde5ad669dd88d33ca471c9eb6b6384fed8761efbad656db69a77a6d2354eb8af45e9cd2399f7,0x75ad45656eeae1e662b56ef43686255dbcc8d4ba497ad5ab9e95e255d3cd92db7b41e2d1ad03a518d65259de73baf25c96699cee3c57a5a9075ace92d7159d57,0x513bf7680224e68118c10d739967358e6adf8644e731315a27b8fb35995b14cb1316c2bf12e64619acae7ff99b6d995a75315abb7578e22b1a10c4ea4cfbc7da,0x32352f2332e6ddce38f63d8e44949bd6f59138370ffffe41118db828145d5fc3dffffc0c5b9b1738d839c6bdd1231f2f61d84af8c6318c6329198735aec644,0x3a56956d2b6c86c86b61f788e6f5e7bb244653292524376f2374e669cdcba21c76c3b0b29952ffe488d55c84422ecea4286f5cdc3ba87b1ec88deb7a92917b7,0x4d339c47624392feb61ad0d078b674ce05a631ce0ba5b5b5b1af7b6f5b1b97ad1e431da56c3eb6b6b60fb6b6b64b6b6]) (by decide +kernel)) (f6 n48d6_2 (G 2140 n48g (Y n48j 372 4096 [0x1a78f8ed098ea7848257d784ec19b438286ad0e2a1974380a16146e94b7cb7cb7cb7cb78f57d7f61c8acb1c3413781c644f174471cb2dbcbcfc019e0a0639897,0x6d3a7413f9e2ae385e3f8d9d78d7a83c45742ffcf8e178e147110d0ae325f8d42754bf9f1f3e3e30ec9f1ceb3aa64eb0a38ea9e31c65c76f1f1bfc0f0d0e1ae3,0xcb66f25b292c58b482c58b7e58b55de7fc7c7c634eb8c6350e6219c5c67fe36759d52fbaf19e22e307c7c7c6784b8cf0d71fdfceb0a390a9e31bc5f8ddaa78d8,0x197cb4f21d64a4a33a873542709b1fb1fce8e3e7c78fc8907c6bf1d34eb758c9a477c1696fe63d252370f5d735e32487390be21cd5f962c586c116eeade80dba,0x184e1384f6a799d727f89e607ff6784f92db161b854b31ea2f84e13fcb162ddc5f55c3448b2b7a04bbcba92c58b7c58b16f8b16abbce65f2dc96598eb3acf25b9,0x478d621d74362868d6c380a040257331b32dfcc7f68ff16e1feae464ac765560047492ccf00c771dc76567158b1dc5e613e679f109ce3a4b91d15b0e72e613,0xb650893e0d521dc47e0f7a473d5238492f4bea8eea1de44a3aaa91da5a51d94364a0425b07397e3b4bf81096c40b47db239a96bfc6b50eda1b14d91c1502042,0xc339fe2450580cb7f790754ee597c75d0e2a862261b980cb7da82890714ef812796f4194826bd6f8346ae1e54d91c456c0842b9c00e1a414568f9cfed68cc,0x47855df03b2b96c8e8a42b56cc337f330597ae9ffc58cff5228a6636471d2e840a60844b97cfdb23a0a18166102bd74ffe2c683ea608449eba60238c907120ea,0xec3b4a73e97ed38746f3c28f221a8500d2242e2be5b23a6bf87f599c789730bc877e216ef81d8538e92e61385854bf69d0bd16f3b2738de6085ab967383d27,0x33e976d2ce36886fd08bda7dc4405c8dd09d69675e9f0e5e75163338ca2e7e07913646d50e4243fdc2be7703a84c87be3650ff703b6fadf25139e271e25c8f0a,0x8eda9c6d90e4a1b35b1c4f3ee4e37984fc72f3cf0ad943f0f72292fdbffc2c2c2c2c2e974ba53f0b0a97a5fcf9f43fd7bf3eced9428e7eb60ca29c6ff03c6b9,0x19812738f3804e575bcaac008f12599e01d6fd6f978543452b167773fdc6390f02824c3a8a91ca485297a5e37cb98f4a1ea43d087ad0eb2a799e79f03cab9f8,0x45e3fcb67894cee517edaeee07c50be79e0f788c4f3a2679deb38f72f81f043de97e18f982112e5f03bb81d7c9e76e7dc1bcf26180c79c027dc9db9f706f3c,0x32291f44f118788f118788c159bf21890c0fdae47f172379e48e64734d51f143f09bf78bc52123ec98788f118aadf61d471b7f8ede309b71de2034c1f94b8f92,0xf31fd42fe47f54f247c489e9e581f34f11e26d3ee0446f3c6648e41d3c8f929c7e94f3e244f23691cd23ea9e23c4da7dc088de78cc91cd5e4ac569122448aadf,0x123131ae45ff03fc87f152f1179dcb38bc7ed52f13944be4e2f1fa54bc4e512f93b7fd7eb5e407d62f1f842f61e20fba603a1d])) (by decide +kernel)))) (A (A (f6 n48d6_3 (Y n48h 372 2048 [0x2811c7fe2db6db6db6db6d4121212121fffe6735e320272947466531991c946cca774697cca500b8fe763ad848200702189a76c739949ff71f16f7eec482647,0xca4800f8400e2400000a803b007809000e0018340020271f12000006848708941003c3c4182020105af002f60022067f8408fa121c69c3ff03ff0805cffba057,0x1133393ecbf87c73333393ec8a663999c9f65fbbe3999c9f66a5630353297e31d3994f266348cad5e724e72e2499a4ca6538d24be6533a34f8ba7c205790ec77e,0x666622667b994ccc899999902644cc44cae5732a1a6565a65578997ec26644ccccc81333311339999991333204cccc44ae6665332b002d70c015026bd0077398,0xccc899999902333322573399975e26666b333280dd033c666661e3cae672e2714ccc899999902333322667533322666408cccc8999ee67e1a4db133322666409,0x60a4e739932e34c7a8c67333989d6633dce73f89ced8739e340eff878f125c435cd6bc7a5cccc4eb2b9f7339fc4e76c39ce533994f1b8e44ccc8119999135999,0x19ce73d4d600b46c68d0b3fed3d68d908bffe865d3abf7da77705e9dbb314f5821e1f583060a08768d8d1c141ef06b060c1ffe0c1b6d83060c1830508d83060c1,0xa46d07f6c183060c183060c1a58d8268e5234668e44234642410e42418ffffedb6db6db6db6db7f6dbfb7f6fdafb6db6dfdb6fcc5ba0a7c6825f468e73c78e33,0xa46d2424e825fe91b17f877e2fe3629bd461ad6b534750f83583541af6d6dad7f5fca441ab5835835ad6bc354236a631d06bc18358268e0a10782a383060a0c7,0xcebf59694905bfff2fccc3d7186310061186a68cc73d673c6845eb5fd71cd759cfb9ce739cd073c66b9b261c829d06bc0d7f40c781cf1f5abce34684dcd1a177,0x33b61ce7542ae84df1fd093a10788cf333888f315b88eaa147ae3fa0f788af33399c3975bfb7abf5aa436956bfafe66b5efb02b5afe73c72c78ffac733a9ce73,0x932e3440e270d94210fbcc0298e3ebd0e8cc4b3139932e3438f8f5f99989d6633ee739fc4e76c39cc09e3436e30cac2189e3434f5afe6662759acfb9ce7f13,0xc300684e63407ea008634262189a9279320e4cb8d10be3d24c4c996739b1a1ce339ce739ce339a1f7]) (by decide +kernel)) (f6 n48d6_4 (Y n48h 372 2048 [0x669a4d0828a1c41d229744c78f43c6feabaa3f5835106dbbef407c6b56dba0888824899c2257440e89dd12488889f44f8ffe5f05dddbcbf7da077014c6a22d7,0x80218011338167c004010c00402895d6fc8868802217456f8f1c911113f33f1ffc97f7d9781f088b1e88b9c24c4e68a9f1a63d4f1fe69313d4de43cfb9ce76e3,0x100cc9971a00666758f7d9c019932e3400cfb9c387efbf4c996719cfbf4e64cb39f6f21ce98044eb221e824e73139932c30022870263f39cc4e738ce739e80,0x2b572af15d0dfb43ae15ab1312307462f2931317e6662b598cfb8ce633f8943b61a33704ca804e6891d15ba237452f0e1932a2c78c5153a2f7400222744eeca1,0x30ed87a016b19951ebe65cca8ddd1e3a357470e0e66b96b0332acb572af08ede1bf6868f9c0002367474e7239715cb9ec43efbccb29491a3c81ccd72d60665ae,0x1128963ebc431ad4c30020012338017d8021889c905ce480e9ebc08c7d7c33a19cbee315a318896287dd2139c8fdc087dcb5ad4a5ad4666a2bdc89ef53aea7f1a,0x6dbf7adb08c496c0312457480f6c8990c7695b0fedbba8af600d5b07ebe34ad2adb74a07b221ec88049223a3f7486e89244444fa77f1fec00dddf3b67640efe,0x19d57218f48efebe2909ce412c7b9c2375918c8921c048ae2711ca910d23ba44710d003921bf81ec7b21780905cbdc94e925b69f992f05fdc80f61cbcf4bfe2db,0x138bfeac9cbcc8ba4d744b0ff4b8e9d1fbefddfd473f7ebc03ebd263faf494ff99a8af7227dc6718cfe125bc3b618947af492e25afe7b10d8923bfaf89c8259,0xbd57fb5e3ff0649d12cba4f72ff17fde8b97f1a72222222224e749ae941d27bfffffffffffffffa7fffffffffffff057ffffff4aa9ca524e7ff644a8ff2ff676,0xbb6edbb6edbb783676e65db5bf675bb783676ddb76d9b6edbb67c9d3e959d283beb7efbfbe87efbf1937060c183ff6060e52d3ca537ffedffffff81ffffe7bf,0x274cd74945d2a38118a8d471a4aa351ad30d0a3518d0b56fe0cbf434fbad4eadfa53701d7e8f8d02de3045ed5e73b612bbffb0ff64aae9419dbff6ff676ddb,0xe81eaba0612bb8307d8181330d9e1abd72e263aebabb42ae5ab9578ae86fda1d7099ae994959c0ad6bdfbbad56de30ad425578ae3daea4469cbac571ed7564c,0x19d4ccca5a7976d69ae9aeae5d757015d3292dbd6a25accd7bf7759ceb5b7e965e1fbc3c78adc474cdbf4a4e018ac434e9b7eca4b0e2586eeb7f6f4890651c183,0xd66b5ad5732b3473268cf56b3db7ffffd7f5ffffffff33ffad7fffffffffffffe666dfa5d710f1e62b711d336fc45621a74ccdbf13586eeb7f6f4ccae67f3a99,0x7d7a31316c3b0899a8acc84effd8c319acb4fe121db0c4a26535ad226b4266a3f5d4ccc7bef53aea7f1a876c3d0999acccd5699d54eeb66d99fcfe648356b335,0x47c01240194bc800db03e18d3805001732b49944c6eb5a6474b6653f6ad7fb7f6fec99f9c65ace31c638c718e31c6fda71adfccfaf4626244c4ec4985fd7a607,0x1f8937a00ffc0]) (by decide +kernel))) (A (f6 n48d6_5 (Y n48h 372 2048 [0x20e0c1746ee71e0c1e182e31e0c18305af1060af61060996709a1fb45a2e8c65dee995d333a6a706b01f7d067d9733e826579cc43002d73989ce739adc7546f3,0x38e735ad739ce7a5af1e97ab9ccce626b35cfb99cfe273b61ce6b0b5ae7310c00bd5ce6673135cfb99cfe273b44e665df85333c1e183060c18299dc4110439a7,0x518c7d9af079e659ceb8d363e3d2d738ce62739ce719e34d6f8f4bee7349ea739ce67639c6755aeb59ce6b5d6b25ce7db99ce173d673fd673ace73fe39ced,0x2cae35956dbb47b46dc9d9ebed1da935d37b99976f4140a6f414deb7bec7df68deb2676f590386f7fffb7a1bd6f78d6f57a38790ffff7908330e9b5e3da2d27,0xc183060b5e20c18aef6c1828fdfb440e9cdd393a6f7c63b6f8e045673fee9c9ccd3b29043a7176510994caefbf634e0fb4688ca6536576c4eca6535d7ffd94ca,0x14d6fda3da72f9a95da45974daeb4d8fdd46c3e3bf81161d203f7a0f4e4f8fb1dbb3702d336fc21f07860c183060c1829c5ea36821f07c0e0b9d783c3060c1,0x1ad6b5ad6baafff5adb6d6b55aeb59ce6b5d6b25ce7db99ce173d673fd673ace7398ce73fe39cedc739aea361069c43482fda2173d4def8fb1dbef7022d399d7,0x33ee673f89ced8739cd213b285373a737021d63dce78fb9cd2711de7fb56b9ea735af1ea65739ce735d673c69d5eb59c3979d6b39ce735f7aa9c9d1eb54ac377,0x1f6abbb15a8b6efbd6b5f1ad5b6e82d6b9cf4b9ad78f4b9ae627a9ae7dce73b71cd6b5ce7a5cd6bc7a5cccc4eb35cfb99cfe273b61ce6bad66b5d6ab99989d675,0x1ad6b5ad6baafff5adb6d6ab5ad6b5ca4b5ad721a8b5afb92e2b5afc4196b5ad7292d6bc72445ae67b0bf85f7dc97afe16b58f458444d4b5075074ad2263c7a4,0x662759d67dce73b71cccfbd618006a73a842aa00862b1acd3ebd6759ce78d3d3d6a933313ace359cfb9ce73f89ced8739c6ba4f8f5ad755a9c9e5eb54ac377,0x207c2764ed175d3b28c7001e88b8e801ea685eb5ae9423882a0dc41ad540ba76ae34abb67a8fd60d441af7dd40f8ad6db6a0d03d66a09c4eb3c69dab549b747,0x1988758d673df71a769ce518d5068deb3514e271ace738600506e0039ce62739c6739ccd13a8572fcea19c0b6edbc78d3fba764ec9d93b27649941ff82fefb2f,0xa80750ce9f9d423efaa21d11413a8d7002d58d6a5fdd45bd6b5a90d942bd6b5aa56b5af71ad6be20d5aa877acf7d9e34ec9336e8f179e3513df71a76f89c4a7,0x6311ad03a188680e00208621849a4c4f538ce334133a1ce28934989ea719c678d31ea621cd26662759c67dce73f89ced8739ce7be8512fbe88c4d23a8b7df77d,0x3a0748e92fbad53dd18ce78f1eb4b58580b5c30043b7589884f2000b08342c00017534af5aeb556528e7ad44cd456671ad7beeb59d753f8ac3b61d4686846314,0xc1003c418200781040000932bf6fd956a8f7000b6d46549956b2bff696eca2132adb6db7e24de8f803ff0001240194bc8003e18c3805000051886005ac00273,0xc8004c400b08342c00016b0218004107006b417dd6a748e92614b0a3141b84b614708e38e3aa2d0eb9c0784778e699f8652b6005428f700000030e79c6838c7,0x1e1822db42d77b1ab5ae43548bae6409a85f7dccc2f6621c30b0b5ac43002e6400b1dccc2f66000b5ac43002e6400b1dccc2d30005ac2c05ae18021dbac4c437,0xae56b5ad67d81ad617105c4c990ad658870c2d6b5af09721b2445bea75ad6edcce91ab5a03e1e1e1060eb5060c1833bc0f8787860f087c170ef078785d53b947,0x19]) (by decide +kernel)) (f6 n48d6_6 (Y n48h 372 2048 [0x10537ade8ffc7c02a407c7fe00f8f80104835e031d70de8f800d43d6b5526ea51eb513351fad6456bdcd675498870c4cad6b5c86a2e67b15a85f7333efd310e18,0x152ee42216d190b68c859db309c72210884d99db1b9091ac3b577217edf90885c690994cab484cfded49cea55c140a790829e420a38eced985014c9dd07fe38d,0xc327951a997efb52cea61d46a307320d475aa8e73ad7f8f1fcf54c3ae8d7caf325f28a55cecec3e0bdf83852ee76761f16ced1c297752ae70f8cecdf5c2017,0xf722dbf04b695b494f3eb48990c7694896dddb0ad46b5ab6ef434ab428d4e3a8d4759d66a69d4dba8d460e641a8eb551ce75aff1e3fce739cd4759ed31ba997,0x173ee0e0c1821fc30787845b68014600d6876a89e3c28b4dfb9e18a657542e0d60bce7da29f79cd4f3ce71aca17c8bd35b97b929d24b6d1264bc17fc1797d4a2f,0x10a89d54b8052bb404ea316d6c14652b5a54ce52b218e4b676ef6c1e2dabddb00356ddd469568542ea9de0c12f0eaa1f860f0c151a8d52b94a294528e3819747,0x1ee732aab7e18a8ce294aa5d543f0ccc6520e294045626a81d4739c573556f99414a9a8d53baa075809b1cbdc94e548e52adb2949325e0bfb007cbfb2f16d94a,0x8050050fffe3e3e07c7c0ffc02a43ff1f1f000082400632e1bd1f0001ad2b17564ea351899415913d77fed4719a8fb98870c0002b075188a8e5156bce6ab1e71,0xcc87a0fd87ead1a1d8e171afd8085215fb7e42000b6d421491afb484d31d94ca217ff6db6db2352eacde40a0502815205028140a057c7c7c7c7fe3ff080a00a4,0x12bd0a4284c4e18403b985e815006abaac6a7dd56a57ab67d6a6673efbad4fbaad55a3ab57d6a6673d475a354e57a15a021802731dd41eab678987a3559bbe47,0xce33006b5ad2b97574fad6a644e6a343b8cf55910e189ce1803532273d0ec4c56400342738600d4c89cf43b131590005b50c6a6446ab6be1b0c0d4c891041d72,0x418306a85d333abe757ae0c183060c183060c183060c183060c183060c18374ae0c183b41da0c1ca4834273860003b130bd001cd2739aa079ce70c4c684e7313,0x5739fc365852c297bbe1a07c37bf77853202bf757cf135d5fba0d57af079e83506c2c2c296144c8992c2899849244c2447c6f848f3dcbd308be64ef03060c183,0xcd66b35999ad6b6cdb33f9fccd6a41aba9958eeafe67eb995afebfdbffffffffffffafebfa1532857ffff9ead67bfffff32b11d62bce35999c2586eb09e73852,0x4faebc18b6d1ee4f74a67c52f778bdc9ee4f77ba7327d15a89a77eefdd19fa64438612651732b5c972449944632222222d689329294a4b31d6b53ae88893359,0x29e4000ff601513859ce283003a360000000625207419d789006adc183820c1c107041c13e9f418e8d818060c1838305c4bb88707c2e91f84183820c1830ffc1,0x8a0d4180a0d4187fb26d7ff659af20020440881020141a830444444444a0c2d]) (by decide +kernel))))) (A (A (f6 n48d6_7 (Y n48h 372 2048 [0x67327d159135aefdfbbe18cfd3310e18e15aeeb51f438786727b9d1673c227ee63015fb0003e803a36000060c19f40335af39acd78fa67d5ccd63ce623c2b,0x1139e876262b30008c844041a21803532008c40ec0985a600083506c6518992c4e91d24c29246283565b0a264a71c71d1f4497e1e1e15b2fc2b61f856b3f0ad57,0x1001b075c8e5e104b886170380000932002f1d8f0f80005bceb8dcbc2df7f9af75c4fa1a0b85c01a1a006876342a00016f38d44afd6ab3a122bd0ad4e70c01a99,0xeb5a998cfba8d77227aacc43862312bcaf414eb95caf2bcaf5c8e57ae272bcaf448c7dd90620da057c6185c6fa991a9362eb95d06ce339ce738634273989ce33,0x573baf1adb5e35b68bc6b6cbd743b88bd74be3b6edb5a5e338a7d5b79c52c2a4db0906cb0a58529cce10ad4462837bef0a33c2998870c4e6837d322bd0ad15f2,0x15e34e1e3e117e117ec6d2d8da45f85845f2444444b6f0930adb4444444442fc24c22f444c2b6ed3bc885eba1cbd74b9797fa4bcbcbf6365bce5f22f2f2fc22f,0x207c312700a007c4a407c7fe1af000f89200cade407cc0189b86f47c01ad1b275dcf5aaec75dafad4e6633ad46bb98cffad4cea21c313c289c8ba5e738c673,0x58a39b7762ee0a05029bd6f415245cee5d5d953b28762ae8b81c2df7fffec59c02814deb7a763e378df8f8bccebedd7cbc547c07e252007fe0003e07d048368d,0x5bd6f648de8ffc37ade82814de829bd6f5bd0578eefbf8f8f894801f412007c0f84fee0a1f0000001f12901f1f9200cade400280548e1bd1f1f0d780000024f7,0x10537ac7de4cb1d1101480a0502be0af8ffc841419b68edbb663d13fffa2220440888881014814aba6f7642ec51fff1ff8f81f03e3e3e3e1283b2176f4fa39f57,0x7ffffffffffffffdbd97dbdf8fb2576f42237adeb7adea37adec814deb7ac71e4cb1d59bc9bd62eff790fc7ce3878eefb790c8152f82be3ec91c1411db76d1bd,0xfffffffffffffffffffc0783063297a51980f39c7783063257a519ce3bce7060c644f4a339ce73ffffd3f294a5ffffe0a0502815f057c140a0502bffffef8df,0x1b6d4b6dc76da42b4856fd6bff6bed7feffdfff25ae5fffffeefbf7fb5f76fffdffbfffbff7dffbeffdffffffe5294bffffcf4f4f4f7ffffcf4f4f4f7ffffed,0x1e378d3b1b427692ed01ed6b4f6db6a25b6dad0dd383b42744657edffedb6d5e4e422134074b6db6db5956dadcdf68edb6d44b5a0ba227edffed67ceca653407,0x428f7b6d69ee0c190adfdbfb52524b484a99d94ca68cfff80bd85b6da2db6db6db6d408ed21cdcbb4a7418ed1dc84ca651090bb3b64745c2fffb4672110994ca,0x242b4856db683374ed51c18306609c840c190938b909a3b832f2ed4dc1aa574ceed45da2bdb6dad7b5e0da1bdad41ed682f6da42b6d8d1b6b4e7b6d90b5a9383,0x3df76dbb476ed1db6db216894995ffda92925acaffed69ee42502e4268ce01c2db45b6db6db6db6fd112db7f6ffc9b5a422132994d65d12d215b6a5b6dadcded,0x1b6db6db6d40aed81d947d9d948cab7ecafb5f76bceca6532884426510994ca6510bbefc73447b768edb6dfa3292dffed6525b6db6dad41c84ca6534d7653497,0x120c424b485f217db0b90a5246510994d71cddba222109108442c28848898b1a63f407406d403ff01100b7ff6a4e022052ee9c9db03b487b47edf8f8fdb68b6d,0xa5b6db687da1e1e1e1ffb6db6db6db6db6db6db6db6db6db6db5b43f38ca4fb2bf29232994ca6523299522132994d59cc1ba49aa3b29a539c8768d3befc7106,0x351d8af62a056a1b8b8f016815b6b6f7eefd6f75eedaa18476e0e96db5ab6f7b7ddf7eff76f76db6f75eedb7befbefbb7bb6db6db50de3b6e74b6db6d40f0f,0x144443eee9f0124bf6113be766c0ec85cef80911dbb38060c22670895c676000300055e00f86a4e0c00000024376eae8dedc20776fce1a43b147c62b515001be7,0x3da77ff8ec7680019dbbedbc3c9bb3f6dd5f68fb3bbede43df7df7dfd13eedbb7fcedf1f55f9d8779dbb6f4e8800cec33b2737cec88a999d90140a4]) (by decide +kernel)) (A (f6 n48d6_8 (Y n48h 372 1024 [0x10abc2af0f01e1e01890f890004a40472fd8060c078781f412149805a00035a1a000d7610ad680d684861ee05a00025f12005b016dd89010dbefee240e02d000,0x1a0de0c18307457104411040822b515000ec57b1502b5121e02d00006381700dbf7e09c188e1f80700c1878783063e1e1e1e03c3c3c3f6170601aaf1498abc2af,0x1830608383d0bc10f83060c183060e8ef11b410f8274116c11ab6e19c6a0c141dc3802d85468ce00000701f837af5e0c1e11e0c1e15f860c1820e0f40f04a541,0x7bef5df6898f1e9342d16d6c1fe835f8b7f5d4e89713f0cfdf7ef694f6af38e20c41adbd6c9ad6d4fc6b8adbc9d7b8d76ae3487c7c6b82fc5b87c18307860c1,0x1b60fb60fb644444438e3911134a44d292d92da56c64b6c1e1f6c1e1f6c96dde856a2dadbbb60fd226431da522695a50b427935060f7da6abb43f5835e1dc41b6,0x75ad6935dd3e857b00775d6b4c77e368ed0b4384fed7841e31c41efb4d772fa1fac1a8836ddf7a034b7e4cc78f42d0888888881e1e64a64a1e1e96c96d2b6325,0x83820c1c1820e087c10f820e0d3cf07860c183060c183060c1820c1c1060e0c116c1820c1c183041c183041c1ab1e0f0c18a1e0c18304188220882041b6e35c0,0x11290a0dc4101f04756e07bb0041f0106a34f70000000003060c183060c1c1070418383c83838353bc1e3de0fe0c1b20c1060c183060c183060ed820ed0706083,0x60f094ae183c2bf0c1ad75173e35a2d07c63e37bc35a0056d80e1060f87878608d060c183821f041f2ce0e0f36f065f65f4183b45a018338e711f957063a271a,0x7879570fd56d571d8ef867b46868007dd6ab8fa05a0680915f840306228710407c10018020878107e352706000006bc0000e17bdf841c1835f3f1ee1f07860c1,0xf43787a1bd0d3bd060f0ae8fc3ccbb8afcb383060e087d9c9bc10707907070418307041c1aa1f847aeae8d1bb63da2d0f75e35370ebdd7875eebdd7bafd0d0,0x2881e1e1e1e80fa24243e7d01f604408810204082d02d038608de1e1e1e107c21fc21f0787927e1820c1f0f16f6a3c1e183c3c1bd6bb7bf0da2d6bf846a8fd0d,0x10a351815518d5dc00001aea1f507927d41efb3ee9c5a15a8b6efbd77deace2998f1e85a35d3bea0f22fa836da3ef7ed0ad45b77deb5ad55ea563c7a168444444,0x6b2954e20d5a8a8a8a11c3ed1c36dc36d5838ea5c5b05180f0f0f0fb6e1e1b61f5187d835879868986cc346943845a05a00780f0a30a302d94610776e00b61d8,0x22b51ad41cfcbbeb56daef5adbb266431da50b4769ef77ea8a8a8ec22227bbefc255af0ee110220ec762d02d01020adb57beeb2ad6b54efbaf2af5e19edadb5,0x102bd815ec0ad40ad46bce0000015a8a801ca7a8ec57b1502b51aeb802d000f816dd6bf7a715b0ad45b5b0787db07db769ad71c88dc863b4a168b6eb1fbb60fb6,0x40b602dbb0c40683c480168007c001f874f81253f622970fd81ceeea2a3bf77e15ec078787878fd6b60f77dfb5f7de30de36f185a05a0763b01e03c545454540,0x806abc5265a05a03c2af0abc2af0f01e1e2b8570a8ae000aeae02dbb00c18aeae02b5c2429300b4003e0003551a000d7610ad680d54480168007c0000c350308,0x79d7b7677b45bf7f61b2bec4efecfecfedef0ad454003b15ec540ad4480168007c002b8762e01b90fd938311d3f60e01830f0f060c7eb83ec01e1e1e1fb0b83,0x22df8868d99f63710d10d10d38e02a2a00eedbbb6efb2d1be0fd07ea5de3b173cf6ed0f68b7f21204db90187c51b146ddf751515af76dddb77d9f755dad6a0f7,0x3083f42f6ed6f68b7ee21b23b89c4e2711c7015150077aeedbfad6abad215ad6b5ab7568d7f4252d4b43c6b6b6a8a8ef5ddb5b5b7b5de83c3c3c3c3c3edda5ed,0xf748602baa2a1fd8b8ae00c776dddb392f2aeeadc19f6b5dfaed03d03d573afb76d7b45bf909075f215d2d01d01d6aa2a2067ebdfbb6eedadad8fbdd76b5a,0x3dfbbaf7544440f0fad43c3fddf7e44ed13bf7bdeefbefdda769d8151500775eeb5a87d6baaf44f6d6d15fd44a55388356dbbedc55ec9fbeb5c3fa87dc1d36e7,0x1b6df05edb66532adadb6db7f6db6e956db6e956dba55b6db6eadd5a8e5bf80e96eb56a6885ad5bad77afa216885ab6db6dfdb6dbad5b6db6db6eadb7554aa77e,0xe3e35cd72ff27b6fdcf8becd7f35cbfd2f59c7c17fc446c5fe53a209fcde4000bc27610c0000005b93788fce72db6db5956ccab6b6db6b6db64621fc574b6d,0x32fc9c1797e62fc6e2ce5fe4fb1c17fe2e3147]) (by decide +kernel)) (f6 n48d6_9 (Y n48h 372 1024 [0x1efb38e38e3b177b578e8d1d1a5fe7397ad71312e972fb8dcbff272f2f2f5af1e3c55dc56db8adb7138adb739cf7cc7bb5e64bd2448d2ff17f9ce974bc97e3,0x50be64bcbc17fc1797f727a5ee4a7492db44b6edb1e09ef791348d4efb44499d234bc7fe0be7b2fefbc78e489e4080bcbcf7d132267aeb744ba1fce74b91fca7,0x3c99c99ee4ce4ce4c1c98111248887a88887a7a7a7a885fe7ba17c8be45e7a5e7a5e71c7491111111112db4f25b692442f2ff3dd0bcbe45f22f3d42f3d3d2f4,0x100c1800f44c8127a07c430035e000059ceb2f00f8c5fe83805e7a9325e0bfb00765ff2f7253b1977e35b6fc6b6c3f1839efe03bed26507fe0bfbecbc0c78f187,0x3f44499c1b013f05fdf65fffe3c7ffffff1f129b897a8e0094c49002a970b0ed8860075e000001f07be9bcad6799093df94f246f437e253700ff2924a44375ff,0x12f99c78f1b7a9552aa554aa95e1e1297ffdf68929fd1e7d97405ff05e3b2fefbc78ffffffe3e252ffcbcbd265077f05fdf60bcbf1e3ffffff8f8741d11306c9f,0x7ff05fdf65f338f1fffffffffffc7c7bd132662656cfe9bf7da44c9714fc0e83ff05fdf65f338f1e38e298299e14c14c380a6099ad5fd272f2f49941ff82fefb,0x4000003ff9907f5ba4f3325afebfc81cfc4f20fffffe9b75afcb7b7ffffffffffff5fd7fffffff83745e5207299332980fffffe9875afcc7494c975f3f0ba0,0x7ffb6fffb6edb1f05e5ffffa489df72f99e857f29ce38e38e94a522ff17a4887f1f33d28f321268673d52353b012a382f08827f5790002f1d807a3fe10c0130d,0x7fffdb7fb6c7c7ffffa17a17fcbfe5e8889ffffe5f3cbfcee5f6fffffffffffedbffff6dfffffa17a17fcbfe5e93204fc179797ce8ff439797cf4e7a5ee4bf,0x42c4cf732b05eb132b2f2f5f65eb3b1e764cb6d76d8582f917fd264bc17fc1797979e8ecf4bdc97fffdb7fb6c7c17c8bfe9325e0bfe0bcbe7572f2f4edd8725,0x108b5a7bbefd20020b7c3cb09d8f761020992f5f732b05eb1325eb597affffdb6bb6c2c4aaeb5ccafb5cb8a56b05eb132b3d2f597f6b2f59d8fb911b6daedb,0x3df7eefb4ed3b959c24c800760bfb00f47cf443006f180000002d26400ea3f8760bfb108b809dbe218c81c002f47000f8000323560191bd8ed17eed61f46be8d,0x1007c0004c8f89f481325e017f6240438e7a218c89c003c001f0007e9d3e0498fd88adcf72173bb5a2d3bf77eed7dacf4f4f4f516b4f77dfa49da2776fbbf2fb4,0x1c31c00abc2af55e157ac1e83d12bb8313207c4baf90264496017f6018307a7a07d04319238002af03e42001f00099fcc89905fd84290a9009f10c646e001c468,0x19ee657dca4cd4a9f69fd3e9f64cefecfecb99fcc8991d82fec480869cf443192b8001c001f00095dc1cfdcf21732b11e3ac0307320c183d3d07ab59e82855783,0x23b995caff3f999493d99050cca652949733f991dccae57e9943d959e9d2749d93b886886ae67f32371a647732bee6567b33ee3ca665e9f4fa5292e67f322587,0xc9d29497333f993d912d3cbb73323b995ae6572933f9fca65326665f21994ca5292e67f32259799fb1fb995ae656933e89933edb9d2749d943b89c4b99fcc89,0x2e271389c56dadc4bb6dc5da37b46b8b71a647732b1b8dd8b09e67dd707b1ec3ddf7ef7bd94b8009b609b7d8f7609b609b6267f32247732b959eccfbef293a4e,0x15894a64cfc4ff0b876ddb1298b5f9af9e3baf75f95b801d7875eebc3af5875e256344baf33f6bae656b2f597c4c99f81e26424f133d672f5acbce38eca9dc4e2,0xf7dffbff732ebe665db9990b995cccca64d06976e5db76ddb76d732e29976e66657332b5fccf3331327097132690d321b963d21a90cb969ddb99fb9c2e6561db,0xbfb3fb2d16b4ed7dafbf77e45ad0f4f4f4f7ddf7ef7bd24ed13b24be4efbf77eed3b4efeb5ffbf2fbf2fbff7f445feceb4ffffff77dfadfffffefffeffdf7f,0x1071d335bbff6f18a4ca0ffc47bee3338ea51d52a271c71c0e133f99123b995f7361bccff4f29b67d33e912949733f9912dbcf732bee5266a54ff2f6cfa67117,0x32b959ecca1ecacf6d93a6710710d10d5ccfe644cc408f624043af43610c1c00168007c0023149941ff88f7436ee318ccd0dbfc78d0da319938f4e6236271c0e,0x333a99123b995fe75333a9d4cdb3299d6a67f323b9]) (by decide +kernel)))) (A (A (f6 n48d6_10 (Y n48h 372 2048 [0x524bf1db733a9913235d842b53989ea70c30f7000b4003e07732b1aec4ccce91ab3d9f739cd7db0e7efb1d8efb99ee65634b133399ecfb9ad6c35d9331af1858,0x3274cd6b2acccfe6557c89991dccae572933f9fccccad994cbaf91297c007f9248861d7ccfe644c007ee6572b49914c97fef6c9d32e297130b77138965f6af2f,0x1138cf739ce1801c3b813027a07c1f855fbce73135b8fc339ce1801c2b8004784ebbcd77bccd453c301c23ad77e15caf5edc1bccd66448ee66b3558af33005ed,0x9a6192992add7927b7806e9a1e3011e329481b897903390e48a68780af11a9ad39844f3710e88938cccc4d6719ee739e34c7a988739d44d67a12e10739ce3333,0x1999ea759a8e739e3796f8f53c78e6253994dc53a22222221a6192992ca318c6318c6318c4e38e390e38e38e438e38e3a318c4183060cd30c94c94d31252434c,0x604bc5273716a04b9d97814f39f7307333d4eb351ce739fce73c6f31f1ea78f1cceef12771596c3f972bf71716eb03830e20dbc46d3a80ce761e03bce75983,0x1403cdd5d68f8edbcf0a66733c7c6bcd7d47d039f0a66729c7c6c7c19438f8d8f9224389892f3c7c6c0c78f92223e14d73c7c6c7c21f389c4979e3e353239da7,0xf089ce7dcc1ce73139ce339c30038c70231325c2c294916c2c23b8ee4c28e14631947b89c71c71c98471c73cf7438e489063ba053aee789d6af4c0e8913ad5f1,0x33a1599c75dffbd6a75d4d99bbd17d6a18862310162bcaf8a44af8f7138af39e839ce35e241a2578d2e673f1b503df0a678f931233af47c4e25bcf1f26681dc7,0x3571ee3529ac9a5e013cb8e73ecccc4e33ee739c3004c099f672bd99cc4e33ee739c3004c09e8039ada75b6f31355af39ce18004d573932eb477de08beb5ad09,0xb937d41573ece73ace67539f739fce78de9be3c6e49f58f504dcfb39ceb39cccf538ce7319cf1bd27c78dc8beb1ea093aca79ce60e7a9ccf1cb1e3720fac73,0x319ae6e65d683ae738cfb9b98759eeb8ceb372ee939b967d556cbd7b8b95724dbb728e340f5ad6b40f4aa9f5ad6b4cd1deab81ab7505de0b39f667d99e3fbd47,0x2b861bb3ac1f1a3846b9b7d0970ce6260e626935cf867dce7301cd3810c4c09e81e07e1df673989cd739c44e735ef739ce1801af022b]) (by decide +kernel)) (f6 n48d6_11 (Y n48h 372 2048 [0x1d000ce73139ccce731139ce1801af034252002c2640988110c421801af03401c167001890aadc570860075e0261700c1570730c743740ec060c1ccc310c3af,0x405a72d0a6672986039e7d0d1f6733ecccd693cc30e75f4340fb3580f33ecccd68bccce18861ce3e84a4005a644af401dd4430035e0680382ef049c1c88603af,0x89ad1799989f0cfb9ce70c00e8dc09813d05a7a14cce18744fa1061cfb33eccce670c3d67742fa00fb399f6667338603a07d0e19ac17e1999ad3795c61873efa,0x32aeae74af5c0f407407f657000800d1802188617ab8000307c3c3c3c20c1e26d5ae26dc3c28b5a15f89b70f7df0d6bc32e1e1748f2e1e1e1f77eef41603ce73,0x112cf1b777520f085d3b3c0873ecccc4d44669a5fb8c6023ce63366aef5dd80bba6786218d0a7a14ccfb8e3fc6739feb81d756ab03060cfb5cb26a789af2932f7,0x38dedbcce1634c6f69e715c66b9e8728fb399f6678fef65e7091cfb0f1c4e24bcf1b787d6653ece67d99e3fc667d99989d6719f739cf1bd87c7a988739c23713,0x560c18399060cfb03060c18306b583060c183d5250739cf53596f31353ef399c72c7a139cd64bcf538ce671bff7c7ac739cf53c29ceb3ee671bf97c7a99f1634,0x11318678ea541379f884fc53c752a6670b0a71bfa77baf3999ea7ee99f672bd99cc4eb38cfb9cce37b8f8f5310e60e641ae656b47aeb84ae0c183060c18306b,0x6b38cfb9cce37bef8f5310e73a8ac6a2759cc89c667d99989d6719f7399c6f79f1ea621ce666613bcc26795cac87999999604ee9de664fb33c752a0a3cfc4061,0xcc83060c1dbfb7ea39ace738ce733330a9e614bcc287ee670a666664c7ba879993eccf18a63e07850f055e67743c7133ba78c532656c7005e67539d4fb33313,0x35afeabaccaeb5ad6b59ceaa3aceb35aeb5c75aff50b1e92ccceb029d63bcccfb8e3fea929f666667d99e3fbe17d68f0b8307320c183060d4cbad7025e64e303,0x193ecccced9c733f9fccbe27976ebabbfffacf13cc835ac1ac18399060c18306a71d6b80ce0ed9907f076fed07fb56bfdbfb7f55d66575ad6b39d5475aad75ae3,0x110c4cfe6b330c5e6b3335999ad6ab19e667580ef6ce399fcfe66b520d599fcd666183cd74cd66572b93eccdb38e67f3f99aeae99fcd666183cd74ccd7566572b,0x75a862188c44eb089eb081e2b41f783af13988d1840186b38c1c743ceb1cc46c930930a47d9998ad446785dc62932774b08ee998cf0b09f1ba61612616143,0x124dbb9fa7c32e1e1754f2e1862185180921651c301d4ba8c440990262005be2180261a04424c80223b989af670c00001ad099d0accc77deb5aacea657be47,0x20c1f0f0c66623ba88f733060c936]) (by decide +kernel))) (A (f6 n48d6_12 (Y n48h 372 2048 [0x46651bec2570a25c6fab058430000028e193c66622b511ee675ad7b951fd47366cef95d46a386218a31beec299f709d447bee7f0df86ca4257b3f74bdd286218,0x4e93e6702353caf599122aa29e92c301d5beab59915d2d0c5456b322b30c1e47868e00ec1cc80257a00ae1bec828971beac1610c0000078de19b80160e640,0x1635bfb7e9f44aeaea9fe7aa56b5ad6b58ce673e87ad6dad7f53fcf54ad6b5ad4c4b9a656b58d6b5d1cf9deb5b6b5fd61abd6358d66629f5d6b7f5868f58a8b7,0x9e67ad66409a8acf7513acd9bbbe97ad618862b1ad6b5ad6b5ad635eea6995aeab1b6b6d6bfafce4ad635d6bf5d5aeac36734caeac6b143ea69349f1cd32d,0x158995ad60c1ad60d6b3ec0e18862b1ad6b5ac7baad5ee35a9d2ad6358c3a7ac3c713892e01cde9eb1ad6b5ad635eeb39d635a9d2ad6358c3871f11008073797,0x333273ad78ae2b878e34b07111b332b995c666b8cccc9ceb1e2b5c575ec2ea7326696162ab073264561622b073262d7df6b58132b5ce6b5ca40035ae656b58ae,0x221858876eb0b5f7dad6bc29cd61160c7a680d7635dfbb99accd667bad6333335ac6ab499ee6562b5133dad6b8cd735adf53acc798f4862189995ccae2b4f719,0x199ca55adb58621fea00ad6a163bed75ace173d675aad75a85d6644e7290d7610ad098988898ace1802d000f8026563f55c85ad6b5f73daf0a6b9ad663dd73c3,0xfc43006f1809ccae75a85d7b9eebfaea7359d6ab5d6b6d61887fa8ee6573ad42d627b5ad7ad6a759ad7ad5ab8621fd6273282b512ad6bdd6beaf7596fb5aad3,0x66562b5139ed6b5e11b846c66b9ad7294310c566504ea275eeb2956a26b394ab586218ad6b3204d45675ee35ac6759d75b46fadeb586218a813204af401d8016,0x35878f38617c3b7e79fc6185eeedf5eb35c30256f8e26457099091dd60183f80015843003f600055e056abaf732b15a89cf75ac66bfaceb55aeb5862185afb,0x1998c509bc1879cd9dbc007606eebdd7b3b89c4deddc40684ceb4350c00009915133f1b01db101f0d8600009b604ea18670efb1ce714ce850c1c21b35ac31e7f6,0x19913223d8008135a70c0168007c09938d271a6ba573364d93320e666418302a266a218000878f54c4f0a1e90d5c00d099ae0921c03aeae139c30000ebc0ad75a,0x19995ccc2f79856f3332be5e4308d4c89860c7a4ccd644303d21844c010c2fa76fef3335acc31e7f61322a257b204cfc6c047b0851c09d74e1802d000f81335,0x199ac307086ccd6644c8d7600204eb38600b4003e04cc9c6]) (by decide +kernel)) (f6 n48d6_13 (Y n48h 372 2048 [0xcccd661e3c30fb5ce714cd6644c8588f610ab813ae9c3005a001f0266b32267406bb13989d670c0168007c09938d3a9999f6e67333333ad6a6477100ea183bb,0x101616b5acb58e52c7296b7ecb8621aaf585f8ee01eba6425f7990b868fdc56852f0c3067764e7775d3322b201d7430182bbb172852ae9588800430c11dd83fbb,0x6657fbb8273ecb999ae9990b995cac1c8399860f349666692bf698732abe44cbee790bf9dc0bae656bcca02d6b5acb58e52d6fd970c4355eb0bf5e4b995af328,0xa57684275d344aeaeb58d0c43fa099938d32b995cad695a66183cd25997ed30e6557c899600f2994bcf32257332b5c3375a5699854f2774cacee7ed30e6557c8,0x666b32266a2a95ad457b8d6b5832eb4eb3ac0b7da34ad6dac310ff5041ab33359991dccd66618bcc2c79999ad6a2b3221831e933599133355868479dd3b8f714,0x7328ee3216bccb23eceba7295acb5e1887f90aeaed6bf5d5a8ec6c6287d9cd8c8895d5d599fd56bace6a3b8f604eba6859e0d3895f7bda258621fde33812bb37,0x90da56d61887fa8ad6a30d6b5ad6a95ad673ad6b031eb544ad48356b33facd409f71f4fb993280499402ce5df83dacb9e1887f78ee183bbb47accc57dcd56,0x221fe4061186b33125e6243d61f3dbf7e4e738ab33f9cd408f7113ae9a177836eca1650b3a77e2f6b3078621fde4b8610eed5e733facd4773eebe9cceb5ac0d7,0x1ee6b5dab8621fd635aaccfe73515af75eea26b3ad6a77211b2b6b0c43fd456b19f7125d7dc3a75a123b2858c9eeeb33f9cd4771ee22569b1313178a52b5993c3,0xdb30e67f2264e76ef33f9accc8acf732bac9f666733b661ccfe44cb09776cfdccad759aacb027b5ad6b5af47d9ae6b5dab8621fd62babbb995d66a04f6b5af53,0x33b661ccfe44c98f772f33599123b995cacfb33399db30e67f2265f9bc839dc3ccd66448ee657f9d4cccf536cc399fc899d6a66b323b995cad71f4ccdd636571,0x33333b661ccfe44cbf47976ebaba666b32b48ee65727d998cce66676cc399fc899aeae99acc8ee6572b5c4fb333b661ccfe44c9cee9e67f359991dccacfb3339,0x676cc399fc899ad666b323b99acd7d333ac6d98733f91335acccd6663226647732b9c299fcced98733f9132fd5e430a7776f3335995a44d77732b95c9f667f33,0x6b333335999ad6b33ac0e79999ad48356666b32bd913323b99acd65699fcced98733f91335accd66448ee66bf9d4ccced98733f91335accd6644d7b99acd5699,0x2bb7b5fd7dad6fd9d6edd7574caf6666621bc8ee670a6667324db913263dde3ccaf6666b3323b999f6e6733335accc6666b332b5d749f6666733335d5d331999,0x1fffe0a4eee0a8a6f6ffffffffffffffffffffffffffc5145379b343175bcc28a6cd8a2e6cd0bdd6f30a2afb7235afebaaeb131d75cbaeed7dad6b59f56b5ead,0x36a776dbdd6defbefbef5ddbdfffffb7a5ede97ffe5fff97ca5297ffff97b7ade97dbfb6fffffffffffffb6ffffdb7ffffffffff2fca5297ffff82a40a902bff,0x15ae2cbec350cbec362c3ec37ddfbbf5beed7eed7a3af37ee2dbc557ef837befddf6bc5fbd86f75b6b6f67b1fdeefddd7bae46dac8db5ab6b58aefaf77deadb7b,0x2971d6b8b4fd9ed75fbb5f7eefdb0d]) (by decide +kernel))))))
  have e6 : 886 = n48d6.length:=by decide +kernel
  have f7:=S n48cfg (nx:=n48x6) q6 e6 rfl
  have q7 : L n48T 7 n48d7:=(A (A (f7 n48d7_0 (Y n48h 372 2048 [0x3366099f6e673662e8eb7985179c01b0a2f055b156c5042e61730b03c1644ccc8132264b95ef73329949747133e132949e6528b895ca4c79a1a64266cc133199,0x71eb197973b1ad719e3c73e6dc665b3ea33fd466315bc3633f2fe38e33eb638e332266666409912b95cca869596992ece26788d13294de65283895cae6869909,0x1139af6139c89999990264c1b895cae65399950d2609c4cfc844ca5579949ee2572b994c84cd98265699d4c97b75ccad7a5c7c5333d4f538cd733b1cc97a738e,0x8862621cca17b73a99ed88ad7b3e5c66529f97fed8b67d6fb63f3a129ce6265f9e53f6e673132faf35ce7386002fee04c099429c3871385af3e19ca7349cdaf,0x19ccacb4ce149325871cccca1c796298ae67cb994924293271d33199f4cfa6633271b53260dc2e65634b12a1a665313d4e869ae7f218732605c7c8400601c43,0xae6539959699c29264b0e3999949ee266cfccae5729321336643995a67f3364cfb7332625e5732b310f3e299598779930cf33c67d8d30aec65cc9ae79d4ae7db,0x1c662df58e78cd8ba4e7db99cf53358f35ce73c2b1ce65871ce75d34d0fa9cff59cd32bceb39cff8e73b71ce7f9cfdb9caa64e7f9ccea66573434cccca53292b9,0xebffd6adb75a560fad696bd4b5ad4a5ad24ce96b6a3753d6a78526b1961c7ad576b55aea35aeb5afff5ab6dd6a35d7b7a950cfad46b3a92d39cf539ce6b63963,0x6759aca75ce7eee739cf837b9cfd8e73f4e719cdc3673f4e6753a4d6b5ad226b49a99352e6a1f4b366ebd6a7ad4f0a4d632c38f5aaed6bf59a9c6d4aa27ad75a,0xb51ab5ae6b5a721abc6b5ac56a17df6bf72e9b6170fd0d617a17edae5783ad6bd12b5ae739cf4b9ce6b5e3d1ad75ce7db99cf53d4d739cf0ac739961c739ae7a,0x3294ca52b95ca24b192597ba1ec6a4ae56b45ad6b90d45ae4bd2e666b5a721abc6b5ae55aad7df6bf72d3b5afc72fb5e8eb5ad7a5ad6b41ab5ad721a63dd732b,0x14c283f41e1e1ee7df5fd7f4601f4e61cccbfb5e334e5e5f489af2ff0a4b74eb1ed338f857f49328b995ae4b9224ca23191111116b44444444445a2d11111169,0x2f6dcd0bfe7f2302f2f49d7e9f2cbd3ca222c7e146d5f0ad4b488615ccdba18f7d68cc3a07a0787a6b462df5a32efa0fd07e8cb3a2261485870a96149852615a,0x1d7e7faf6e5fa3afdb97eaebf6e5127ec2bdbc69328b30cf32681d6b92ccfba1ea1eca21ec8f4cf39ead6675cb0e148655e492c2930ac297852d30a43d43d3d9,0xcd69ea7a9c6339fbd39ce719cfd39f4e719cf1b8e733b1ce7a9945ccad7a59a2743d43d949ea7a99ecd732c38e670a4328f8f58f0a4c6b5a4f1e399e9ecbf67,0x1c78ccbbeb1cf1e39ad3870e273b3539c2c79f0ce539a4e7f9cd939fb7396bc4e6bda1ce661dcd1bad39ce735ccc9ba4e7db99cf53d4d69ce78ccebe3d4f1e3,0x65126b4cf53d4d69ae6b24f53d4cc83cd73c698f53c78e73c78e6b24f53d4e273cfdd34c739b1b1ce7a348eb4e739cf53324e939f6e673d4cc8bcd739cf199e7,0x18d6b18834afedd6640bd4d5bc44ca41b60d13c33a1a91a35328b995af4b92226a7a9a4d734c73288c6c7ac6898d6b49e3c7345a65a9d4a572b9b1169a6396363,0x19ad6681d68c64c6b5a2d725d365ad6b5c8e75ad1688b59c72d6621cd33af5a5a4ca2d7ad4b7ddf64b18e731af358da3ad36a34cfbb51a661f1a634df77d15a8,0x1ed6bf797dccae656bd2cd2bccad4356b9cd69ae6b5eec69997c6b5a2d7225d7229d7edae5715cf96b89ceb7e8ec98b59c72d6b45ccad6b5e96932b45ad26b,0x28801167e7e60dc4cc17435ef221c4a252f6e888121b1a1b182e656bd2cd53ccccacc856b5a6b9ce6b5c8699a7c6b5c86ad7241eb55c56b5fbb9f6d73ee5bf57,0xcf53d4f530d0beb458758f58f0ad20075edea75ed89feb5225f5241f52d69fb38d43d4c87a1a99d6b532625d16631d688801491a4749ad3446321614c698f0a4,0xad7df6bd2ffdad76dabef53293332bd2cd3bcb5ad6a7a9ce729161d63d63c2b49ad576b5335ad7eb3edea6453d6bad6bffd6adb75a99d4ca4caf4b34af2d6b53,0x15a67d33e998cccccb479acc8b75ccfbb99f74a90f733e3a656629e5726c9d6b5e96b5af4b5e96bd4d735acb0af1ad7852e4375a5ae683ad7fee7fdafdb5ceab5,0xce399c2a52675a5a67f33f99f6e66665abea67f5995cd6753ffccdb6ccccea64d83cae6656b34ceb4ad33edcce4ee9959a372c338e670a990d9990d336f21ab,0x3cd729796ee0ce0ce3bce713739c91333204c898ae664b994ca4dcb899384ca5679949ce2572929e68699099b304caf6666675333a5ccad69d4cfb7339d4c961,0x633c17366372eb7985179c145e0ab62ad8b345cc2e616ae0bc17366370eb7985e739ce0a2f055b156c59a2e61730bc1b82d2f067060c36ef4a308f9ce7386f9c,0x2925e68699099b321ccaf66633364cc6658a642e65622b1299906262115ae274399370e0e001b7710c4310c431c1a3240622315c5b78c6568c67cbf888cfad88,0x35fd4611869b4a6b2d3ffe58edc65b1bffcc6188c32a09c61384f19ccb14ccae6572992cdd3ccca4c65cca4c5733e5ccca7c52485264e3a6665273899b3f32b9,0x70181c0701e71e369f808ed809c976294ab593131317898988de39be79498988debb14b61d8526589898a31625f96c51c6db112146238e39898ab54cee309bf7,0x1ad461a6c9ad0b42d7fe96db6b1beac5c61394f80fd3301c07e99f4cc051428a14509c47fa622851428a1c0701c0701c0701145fa66038082a816028a1c0701,0x13aceb394e725c5df367c0cf9fb29b9629624ad5189890e3bb11c67386e715d0f6388e87b31316c3b0a314cc62c4bf2d8a2851d8bc4c4485188e38e6262ad461,0x56b3a4fe25ace83f88de3f88e7bf8e5ace6bfbc778e398fe3bc77916b5f9688dfcbf79718c7de396494ef1cbf79674dd6751d6745d65ade259ce7397e397e,0x1a34d8123239f366cd9ae59a10cda34d9a460814d76aaa6cd9a465948c0603018ecbaca06232381819f55badcb2d406abe8fe8c102366c8d3264c769c26119c37,0x2bf797e39671cbf796781febf8c2b3bceb3beeb3b8e72fc72fd25fefe9dc72efd9b36048e6cddf34ba6fecd9b020814d76066cd9b80cd9a10cda351a8c76dc21,0x2b2cb78b5f301e37873950cf4685878a3a9646fa3cef112781e048f7ef3646c4b5ca4b5c8ec3b1311dd7f1cb59db7f78e6238ecbf8ef1de45ad7e5c631414fe,0x5113098d84c64660e87a5e45795f23b0e795fc5262f13178bc5e22a34f13951a785ca8d2a3526531b7e28c7c4bf2fc516262438e42bcaf1ad050d931b7d1e47,0x5ad3f0f73baeba47c60d4b4ac1a7cf77a3063bdab953aebb57124985849294f8a53c52f1789118c888892626248c517e5a46650e3930b0a47d3ec913c4b2de2,0x23b0ec46eba47c7dcab95c7cf9e6e4c2984dc4993cf83cfc07019ec188e7df6bed3c8c8d8330677a46ef5de9ed760cef5debbd8181c0701819f3c8c8efb5f6,0x43cfb39797b6f2fce4296e94eb5ed3f4e721fe956e23b71f17fe37f1addc75d7391cfe3f8f9e3b0ed3c8c8f8fe3cdc6e371b8f7bf1e6e371ba7cf8181fa3fa3,0x36cc47dded90c2b9f9743c2e6f5d8988fa39f37b6398fef1f27b63dee8884850e38e243a57890fb4a24284853def39e73f0ffb6f8c26dded912d9c8b9f570fb6,0x1b75bb86f8eb9c8c8ce63993cd9bb711adce65bb36cdb36cd8fbbb999b66d6e2323fe340dbbe8cd9bb71b376eb71b74ddbadd6e4c9adcc526244f7bde4b63b2fe,0x67def79cc7327dbadd6e3b4f6e732dd9b66d9b66c7e9dcccdb36b74f9ffc6b75bbe8c76b73ae7b726b73996e732dd6eb766d6ecdadcecfb75b88d6e3f0ffc6,0x565eb400e5e8619e64feba1e27948fe3979cd75acfdb979c71c7b5e4922428486db59215db6485090a7bd2f69d00bfe7f2370f288b78ae7f9cf64f4ffb97a7,0x354f1457765c0701f7bef67b95cae59b37deb97caf2bcaf29003fbdf2bca72dc6d024646e523a9cae572bae572b95d72b96aa9ca711d25013ca2797e9459db7,0x15bef78c65f83c633e3a311701145af2e2ad8a085166e03356c51501b8b9b366404eb79b3661701c0701c066d428a28bc1451668b808a2e022b966b9500b9ee7,0x18c6318ad18c6318c568c6318c6318c5265122b8cc56771d715c62932878de52408f139ceb5c6271d32484e38e38e2427462b397138e38ef465f8bc633f8c6631,0x2715cdd3a097410fe230efe240efe237cfe240ce918c6318c4f63c6318c7d189c71c71fb738e38e38f939c71c71d18c4e8c7d18c631]) (by decide +kernel)) (A (f7 n48d7_1 (G 2140 n48g (Y n48j 372 4096 [0x1ebc1fc5d792de3e887cd4b7f5e75e21fa1fd7d7a1ba5c83d5a32d2114b92a12a848310f5e21250a1028482d402eab94484844885941306f2e408865c98cc0217,0x50fd0fdd6ebb82ee3f0af428d8bf2195f9fd0fba1f7f1c6441caeafafb8775106a25d2c2c2e9473d10321eb5f8f52e488972420bfd2e960e60e5ada0902a8585,0x11d14d9833a03fc901f550203c3ceb8116105c18380d2c1301fa580fbd21068be1a41b8fbadd75ba3a7d2928e822075fd6f0b0bfc1cc97e0ff39f1fd47cfbf9f,0xcfa5212506960833a03fe901f650203c3cb30236a811b941057c34b06960e03803f0484142d8841721c1047794138f2220c500e8a820b32503cca161482d41cc,0xc1b862110d2b879542c2906a8075d41823c3c400901e1e1f74841050823c3d4c18307e820c182320c183060c182e438208efa819928d2c2c290aa8399a56cc1,0x4fa2baf5fac5ed7ed6193e8c9f5ad3ff65dbb62ec1664a0949601d55de08f732840787bf4202ea0d91e1ea70180c00c80bb80c041c07010b742a3a0c18326,0xc145850236a80fc50a0641d8cbfb0bc90dae61616179940bc5ff92d3fb65b3fc0312ab720e5f8e0ad2fe3a488211f3efe87e87e80473e7c5e2fe6c74c45f90fa,0x12dfc980e020db02372b59c14c833c2cecc23410478141064c3c09b2d98237e883d69470169482d0e9a810201480fc2407878238f8a420405f07005bbfaf52de0,0x96e442a00eb265bc05bf25bf32dfa1dd6af5acee06989113e859d99391b9c9a15b2d9830b060e96161484d42908a1d450217203c3c11e147a1604bf983b2de0,0x19e74b05c95f23745a5a59d7a7f27fce43b469e146ed730bc9102fe161616ee77530ad96cc2c10b0b0ba5858585d2e974a4a842a10a804785fe16152f4bf9a66a,0xce11c0679d2c516f3b2738dede737f2ce74c9e71c85cc2ce43cb921d438eb9a7e27c00dc6ff0434b9664fa5db4a87284e11e513cc441f947dda9e7019e9e701,0x14ece461a743170162958b0c5cf8ba274ce93b99e16721b5cc2d3f13e006e1df8851e85ce9672185c90babbe082521ca13847944e404b984e16152fda9e701,0x1d875a638af672cd28ab27157a5564e2245173c024369667806775a5e159c1a2958b3a711228a9d8a1a7154e9558012184b33c033880d458ed3a9d9785672722,0x7bf3295ee47f23d797aaf71f56ace45888b555ab548ad55ef4d5ab5794ab4462be7a91922265c9769e696cca07e007af7281f1172a41f3483aa119c56890fa7b,0x3dce26037f8664a08cd772345f83e650e5eff60607f1188ec336f999999878cd9fc7c119fef2ff5fef2ff422ff41f2564863fd1845488a54e45e88c15237a79,0x9c30ddf4705e51976e95db386dfd233670bfc73efdf5defdf7046a86ff049a97eecc26ee208dafbb0cd223226e62feedfda1d87c35c18ef4e9b15a1d88956c46,0x1e6c71046bbddf3bd9193d6474a0ab06babdaed4fa9e472901e5422a7c1d746d96ba46d76e8300266f613099f1b32edb84a4b96db13123a5f5d6db61b665d9b,0x2d8c5f5dbe8c6fbda2236da3b7094d72db6490971363b6da4dbbe838cb6b6bcdf915db80d6dacdf19723363f708cd323211d2db5ddb5dcc208e1661046e99928,0xae81f5f4036f077dc782cf55e8c45e4f4f0bc7edde2daeedb5cf5d91ea178dadb5ddb6bbb6d78e8c6667a7960b0585dddac1ec160b894c4a3f5fb8a3d0317,0x64e3573717ee356f756319b3fdac4b4718cc901358968e31991fa5c8dd11aa241447c88f55c0c0132fa32fa00000000cc794725a57a6e1b74b9284ae1370c02,0x1e61333251cd8e470bb9212b91d7d6efa4a65d8ca65e6089f32ed4f3cc1b85c92c8e645c302b97c0dd7d2851ed5c17146fdbb24053d7777894c6aeaeac34171ab,0x15c2e090d688680085c3fd6611a38dfe3984ccc94736391caee486ae19e48c656ccaf8f8f8f9cc113e65d85d111b61b95c928bb2e49460973492b5998468e37f8,0x16f8d306f2edb935db23441648886e91232d77beba8e23c5c92a2e49157fcd8faeebbdc410484841047cbbfbc2c722488a0ab635e86c770bc2177446407574130,0x1ef6c90136db750dc16e9a8143671b94ae28dcbeb917578bb682ed8c6ccb7d6c623b7095572db6476971363f7b647e9b6db49ae45bbed799616d7a23f2347ee0f,0xfc73ee452be08ddf984db77d776efaef7dc120aefefe62fdaeee713c9dec44cb6f86fedaeec3f67fd63bd286cc0c6ccb7d6f6476e12b25c6f99b18b91b2d757,0x1251938fe5eb3f1b99e51f1f046d7675e9fc9ff390ed1a719111bfc3584ccc9435a8e474bb9222fc667a3d1dba3f7f7f7f7c47919115c6e3725230c1a946e1f57,0x1ef76bb3925abbe0919523c8cf2465c9f7176e361939c4e11c0679c5e46da7a67846e56be511d89e94279c63d672505cee15f3f13f79d993ebb48f233c919727,0x6755d19d3b18b3a4c5121e33a76338024a29667ceab9d3a8e3156459d262e7ce9d8ce009272599f3aae74ea38c55914ac59d9f1674e31eb3928ae7703b38de7,0x4783fb8fb81f2461e331e397bb95cacc223199ea3ce4bb4f34b6650bdc8f5ee503eb9cbcd20ee06118b8ce0092b2599f3aae8ce9d8c50d3a74ec670049492ccf,0xc46e18a5392b30f29ef541f2461e331e397bb95cacc231181ea3ce4ba71cf33004a3f91f771b940fae72f3483a701ea11088cd86ed7246eff6c317b91fc8f66,0x34c79b29e84b8b992da0fa5d093528499907a6c9d33653fb4a60f4a6596a1da136164a0f4e774e9d70629d3a5338845fa63e14fea7f044223291bd3f0336fb6,0x1f99dccd9b33d05f33a7e66de6681f33669ccbe66cee1bd44c2ae0918b41370492da0926044be81b96887f606060603333333337a2344318c992ea1bc46c1e6c,0x74d09815ba43a690a07a8504943c3834eac34c5fa7f53a6117e9ae34a68694d9b3bbe252566ce45d22efa47ccd9c825c520989603366ce887f3366cd9b366cff,0x6e1febd53d64babd64c6ae06e5bbebb01cb443bbe72b95cae51e335ccd74459998b0888b30f19da4c686f91322e1d3a66cba126b5092f2b69b274d921a7a1312,0x799322061f4e6c9fc643bb9930a0e64351a1d32973fb6b4a27e36264afc3a9beb9e7cd20d736277cebc3a23b1ce9403b1f33d509754d509754d52ef5ea83f54,0xfaff8827045008f9f7f581ff4ff427447c646461fc766bbe1834b8be21fffad2090bc5e4b2976b35864fa327d6196ff73e64d283f3bb9f3b83f31eaeabab587,0x742755fe9fe9f9f61d0fba4233f1f08ff5fd0ec0dbf43f5bc617c9f1530d24faac67e140f89d9680e1a41ac0e9f4e07ed0bb8f937a27e5f9f3293ca5c9e17ed6,0x5996b9996f99abcf8b1e1a665a4332c80cd9ef139d3367bcb6eb4f8e0a27f5f93920b27b47e1f5ff0939ab67027a50fac9c542502bd70ac0e9fe84eebf581d2d,0x531d55f2b81123f92b80ac3a632fcaf94e05c9595f77215d5f2b1e57e4ff2b2b21da31595b367496a4b7d68433665894959b32d54b603366cd9ef3e67bc66cff,0xcf4f55aaf1777778b9a80405ddd944a9ebb89e356f6ae0afdc6acac9c6ae278d10bf8ac39587283557cae89446c23b95d5f24abf6dd683abf818157fe252b2b,0xf5b886f66b9788cd7243621a4e36cf4f5b576ddddda8f1359ad606bc63beb47756ab75aaead56c5e2f178b28b556c5e2f17d628f7add6eb237b251e28e4e356,0x7bf56e277e0d834a3538906c1bdfb50deca3defbd473bbf8f7e4c571162cefd5c1a01efa3c7bfdfddefe2f53ac8b22f4d756c89ac6318c6318ca31322318c66b,0x60c1853f0b0b0a8e3edd1d014060145c51ebf26f4522bf287451c8f9f7f43f43f40a2d1f191919f8bfee6c7a45e2f6d1257afd64b2bf6b0c9f464fabc771dbd,0xabb0b7429f820c1289504183f8c622925f9452858529050144283047878a35203c3c51890820a10478786419341041dc107e83060a2528208f820a07d0419303,0x47991920b27cc81cc5140ac9079360fcc70d73b43dbceea52ab99fe65528a9973e7cf9da1d9f34ce62f0fccb21736277cd5de1d70639d3a072b2bbf732e35cfe,0x1d1a343d47a3468d1a3468d1a08cd3232323240a1ed0f6d8442964c8c9fc0a54ebf2a14c9028764d91902f9b9703d6c8c8c9059192ab24102b20f64a9f53d910,0x59b366cd9b3ffe66ccf3d1e7266ccfad52cd99e12f99c8f99a07ccd9edff3367d6eb75badb66d9b66d9d6eb0c06030180c0a616d830180c060301868d1a3468,0x12995685b96d1c8da17042eadbc30b17e70fad0e83a82e057570b8b744340bfd9b367f8e223e7d9b3fcf94e23ecd994d2f8a5914aa29b453281b32984cd9b3,0x1b4a5d5a53cad676fb4306e529a5f60605ae50b72dab9188c46d8885b35a3edfad428432d6f3799ad183cb48d15a1638a8a755a17cedfed2a8417ced64b799844,0x43f3e70287640fcedba94dae60f9fc2f0fcd26573f980f3b0ff7347e5cd89df381438f0effac73a500ec041c6454082765b0284b605b605b423fdb4aa914fa,0x238e8f927f6ff695c0a0cfb8181ffdfb18a717ec62b2b4c150295fe573a3fa47c457b271ad8acae052b1e57e4ff2b2b21da31595edcf991520ff8764f99522,0x79f3fc3f38179da1ca810729d40c383e6c9fd75ff9a8d0e988b98bc3ce900b9b13be688e83ad61d11d8e74a01d80bf8ac395872a550295f257c95878143951a,0x21cb7e7cd1289])) (by decide +kernel)) (f7 n48d7_2 (Y n48h 372 2048 [0x3c14537c3628b3d42d429f278274111b7cc08d02366ef27dd935db65e48e43aaf792cb2cb2cb2cb2ec6dbfb5573fedfdbfb7f6fecfd9fb3f67ecfd9fb3ffb3ff,0x2b6ea69b35d4d9b33a88515da655b5ba65a659b36996997366a65a65753532a6745148dafbb2cf2311b65d7d2308610c21958bebe886d94436cb3c8c46fa3fa3,0x8c566f4a31de738ef39c239fce35c723e715f79ca5e52f1de0ce0ce738b628ab7345166cd5b9b86cc28b991f991eb799593e191e8fcd37323e7a61459eea65b,0x1ee743dbeeffde81cb7e156af39cc4d5b3cd7313568fc335ef739ce70c00addc09813860f29ce213c3b79ce17b89f0ce0c3ce719cdaf139af6139bbc23bedce0c,0xa357aac27ece63fbddfbbaf750fd07eb496deb5582faf07fbddfb4afdf837be0de0defdef77df7debb0fed3deedd1bfbddb9a7affbfd7ddfbddf1bed797feeed,0x3df8f56b588e7a971cf561bf8f7deefdef7bcaf9f837be0de0def837befddf7c1bd9ef68bf76f7dd7eedeb3fbfdffdeefdeef8df7bcbff77eee74bf06fbbff75,0x19cd5ebcd73d4d5e3c673f7739ce78d61be3c6b05f58e7de39ca70f1e70bdc4e766a73e19ce719cff39d939af6736bc4e6bda1ce6a55d6b58afd9cd75fbb5f7e,0x339ae7a9fba739e14f53acd5dbc673f7739ce78d623e3d4fbc73449ce28bc4f79cf53d4fdd39ce339fa73786ce7e9cd31ce6c6c739e96339cf7e15a739d67c33,0x158ceb27174e0f359663ad3f5e01f5febc4ab15c4ab09fc25c7de3e0d580fda09650b8947fe10097c259cc5793ce255e898944a0637d7a012c363431283a0fee,0x35d4eab1deb3aeab5f571f75e0daf6b5d6b25deb5fccff35f56725d6670bcd6b251eb5afeb5ad6baafff5adb6d6b55aeb5aad6749c4bda88750ef1f097b8a5d7,0x15c6718cfcbf59ef8ed9fadb86e3fcd6b5ad6b5e9713aaeb5ad7292d715c5715cd6b3931ad715ad6b92e9b2d6b5ad65ae2b4396b38e5aeabad6b55d7baf755d56,0x1a801b62b0ce8751a5ad16755d6b49d6b5e971449ad27a94e5a9c6335c6770dc6b5ad174b86e3d635a0e98d6b8cf1e39f96b4d65fa724df5f9ff4ae1e715fa7e,0x19cd275bae93f57f3fd57b38d7d3f56338c67e5fad67c76cfd69c371fe71ad6b5ad6358d6b5a98d75bee056b111ac44ce5b0f5ae3ad632ac787a8ad456b5aad5,0x7f66326327c9dda7546cf55b8f53aef15bcf58d6b5aefa639e6b81f7d9ad57d4eab69e718ceb199c371a76c6b65d3b1c371d6ab5dd3b63ad633c78e68b6dfdb,0x1d00b2c00004405e814a1017a06b9ae6a14f50a7c9ea14f7efdf3f7efe6b5c9ea16a14e06edcbb4fe40f39c9fc9f2ed3bb72edc193193e4c64ff67fb39ae272e,0x110e1844c2c2654f2c2c2df708fa7d41b84b616161616122612f708347741b84bdc20761caf15b1a020d90b008600905801763c405ef60540004831f7006831a7,0x1e11df6e3bce0c18b9de9463bce739c239fce35c723e739ca5e52f1de0ce0ce739ce4b0a936a4d8fb84b41ab41a8365852c297b9068ad42eb78a0defdde1456b,0x10e91fde16787ffdb827f7807fbc3e2d168f8e7135ca231d9d4ce8ec9930a614c2ba1ee5261e739c4c9a78ec463b261dae50ed7287675d4c23b2611d93264c99d,0xafc1f33be07f2fc036fc3ffedddbfbc0f7de1f1e0da347c545476765fdeefdf2d1b5ff7e1231eeba9e42cad574b8f77df9743da2da6d8b3c2dec5bd8b45a13de,0xc3002e9700002421eb803420c3cc0596138cc2f405805ecc0007c2c7676dd7eed7fbd1bfff7e125ae43ff1eefbf7bde5cee00a6d8a6df63dd8a6d8a6d87aae9e,0xca58483456a172bc65dfbbf7456bf74bdd2862184f74bdd2f76b53f72d349fb97bee11d1e5ee5ecc7bb1e3f7580eebf08f58d0252005920b002e67880bdec0a8,0x15ad06ad6598f598f580b1500484a3e36002897115e8ec580272741a21803c0014db01100948f2000880bd008080bd03e20cb800800097bb546375ee41ab5a0d,0x62b5e8fae2252582d2570e3e2d168f85aec5d45576bac76bed6b5b18d5ad6bc25ad6837cb8621d36d616b31eba9e493ad6bd90b4ad7ab1245d6b99c4f2b5efab,0xb1e7057eacd15e0af2bf457ada10e185815fed76d15f457af47692fa1681725c96b118ae2116b412fb2fa22b5c650c43909002421886218863cbb07d6bd1188,0x144efdef77df7da769da7bce5de5eaffbb3feafbbf7bb6fefef761fef77feedeedeffdc8af2bcaf4290aa990d4c84af915f245ad384c863df71ad7b38eed434af,0x28b5e4eb494a52f77dfbdef493b44ed3befddf69da769e5cbdfeffef77ef76ee1fdeecf7deeffdfbb4effdd52a89ef7bbf7bbaf75444494ab55e2f2f77df913b,0x41cb878784183321ad4c8516b42bcc863df71ad7865c3c2bc5e5c27767772e11ad0e1e19f0ad37fef3e1f70f71cde14bf0af67d8870c22d689e5fbbf2fbf77e4,0x4015a88d6b5f56b5e0d5ac007aefb510e185ae4baaeabcdd725a76bed72b95af096b5a796776b45f6b5af27598f31e9239d6b5ae4bae5cc990ad6598f598f583,0x5255aca35ac50e439118c756a891ad62721c918c7d5fd7f55ed6c8a57d5f25635802e8955912bf4b6b69dfa8118d6b5ad6b58c4563115ad6b1ad6274ab58d6b1,0x15f0f98730e61cc3984e38ed2bded283c3c3c3d03c3ed9d2b87a5b3947726e1e1ffb6b3e1ea30fb6e343edbdef7c3edd2ad0ffe955925512a918a5631ad6b5444,0xfadb3d3d3d3d43d3d2f7c2e7a85ef25cf7e5ff3d3d2fe34f4bfdef7cf4f6dbcc27bfb6d468ddd46be9fd6deb6f5b28ed83c3c3c3c3c3d46a30f0ff07fbde0fb6,0x402100062018cc8793ee01888818d00faff5e21c30a59d1c3afc75f6fe2ff17f8bfc5e7a7a7a7a7a7a7a7be3df7bc7a5e71c72f77cc398730e61cc3986dbf661,0x151c52651475aa8f5aad7f6dbf51a3a75fcea351a8e86474fe8fa20100ac01580225008940289b2fb744d97d39c89b1d984ecc2be5f30a006513a4717001fd9f,0x2889ee496b529ce6b7ba7ef77b931e3451d0ca351a8d46bf9d47e8a8e2b28d651a8d7eba8e92d755d1ca33946766151e61dd1abf1d46a38eaea3a4b198fe5471,0xb02738e38e3980b9d18c4e8c4e38e392318fa318c7078c63f8c6318c5e1b18c7d18c7f18c6d8c62892922278a529cd1249244f74fdd18ccc83a2231931e3390e,0x18c66a351cf31853cf30a5308760ee528e294714a9175787cf21ad09ce6b70cfdc3c221c309292246318c572bc6318c50c83f893c52f130378abb78c63138e38e,0x4e38e3984b9d18c6271c71c918c669bc6315a318fe318c631b2318fa318fe318db18c54bbb0e70182bb0d7ccaa351e659cd83397d7622ec31f32e65568fc33e1,0x22d168b742db42683c3a67d206bec0f0e0df5e1ed078fff5f168b47c28d1dba8d883c6318ae678c6318e65322f99587be6551a8e7991578f18c6271c71cc2dce,0x23e60f99f307ccf980f41e843d3d0f89cf5035e7a1de39ef878f4f47ffff83d1f307c686848f0bb18790d680787e83e5afd9afe83c07e83f4c5ded16fcc167cc,0xeb5242b28d42b28d42b485215ad2cb4b485496d696d2d25b5aca374857c7c48f13b19790ffc1e9e9e9ec8f7e7bfffcf41e9e9e9e8287e6498b3b157f9807cc,0x8160b241903803437d90b000b55c6960b08600000908f2e008c40f540880bd03c0440a8000d4b485215292152d6a4b2c856bfafeb52d4b524290a42a4854b28d,0x202c06a6008041b70251f000057ca45795e578d6878a4852154d94369b286ada5b5294a50c4308b5a494362b5c631d2cb1259d7a8c44becbea1c720b0f2bb1d7,0x2c61caf2be37b95fa5ec8f4e962bc24ca709dd071e27777eecaf8d6bd9c77605834000a29caf0852142c0027371a582c21802728003e6008804a57900463404,0x426ac1fd204411d2f47b5112d583faf6c7c5a2d1f057f8b4340af2bcaf2be45795ec75d62bd6d15ec71cafd1dd2a9dd53b8af3ba728af8621fcc2bc15ec65caf,0x511c83c913e7db3e87d44702ee01d13c8eadfc88881e89f4b52d4fa26869024a4825ad325709aa1b425ad32471436a86d4a188721db1b26300c61210c4310c43,0x5111111111111249f4fa223ba7772e89e47d8fe44443d44fa79113e87d43ea222248fa7d9207a22220787879f4fac99e41e1e1e1e1e1e888888c644444444444,0x5933c81833ec0cfb033ec0cfb0392c0d6f833efcfa0c1acb0359607115d658183060d112488888c9dd12529490f511110f4f4f4f647a7a7a7a7a88924444444,0x658498492df456a231df6beaefb188df52a9255ebbec426fbbe8870c033ec8fa0c1839481c8fa7d90394a5206b2cb305756aeca5d943c81830720723ec0cfa7d,0xca1dd2c23b98d85858584985858584c9dd30b0930b0a363e127b9255aa41778a77eef0a333d9c77729611f4fb84929261611f4fb2df77ddf77d92dbeadbeca52,0x56fccfa508a14843863f67ec91e8765cf2b3ffb3168edfdacb5ff67fffb3f6fedfacb2cb59ffd8b2cb2dfb6dfe121f708fb2926161616126161496c2c23ba4ee,0x830cd9c183d4f20739039e847d3ee845f9e539224f42d09833ab6766eecd1cfa7d90664f21206cc5e40d8c8c649cc59a07a5803806f009e5c310df86529acb03,0x28887add111247d3ec90c93a2226847d3ecb4257afa1335744444666e888c643e9f5111111111111164f9f7e7d44808f144f27bc8914b111164f9f7e96a5a9f4,0x74823111d2f47f511ed583fa5e8f8b45a3e23a43a8ce7ad474cf9f4d0df51d4f51138eb5a39a03eb50c431a2eefa674f39ea3a8cf5a9ff5ad63c671f6487d,0xc6318fa3a4319acb4f9b7169ae763c67686815e7b1e2d11caf888eb5108374837412f3eb4d09c47457ea9430c43682e29420067ee21886218861345e1c4d47,0x53e9f4445a291f617930a31f2222c9ec2fa5a75a77d11e3b4c78c63a4319ce318990c63369af18cd9f3c6518c70a271cd25da539c7348789c7467380afad33a7,0x1a518ef39ce71de4fe11f2e43ce52f2978ef06706739c49222261246298518e1470a2864dd1110c86464328e161450e4439a5ba22318e43912271d1390e48c632,0x1530ff97dab3ca47b5dac3c973bffed51e4655dabbc98b3b157fb597fb5375eeeaf9daabb527197f2ffa5e5f2ffeacdfed41febd9fed3ddde1191f383063507]) (by decide +kernel)))) (A (f7 n48d7_3 (G 2140 n48g (Y n48j 372 4096 [0x1bb7b76f5fb778e2eef173d766acaad8bc5dde2eef17a31d18a3ab478c160b8a3c51bf5fb8a3c4a14c6ad1ec0a55c160b8a37edd9aa29ebb7edde28f1abababab,0x19e550e45c8b91722dec8b9165245aa877722eeef03781bc09ac2550ef0322ef028e45a3c51bdbde335ee4c9916511e89e7b3cf60b3d8bdeb6c1eec2ad3d3d56,0x12a8e4a393a24cd93373bd9cee8d19dcee773b9d35e47de773b364c99a8e4959333a24a393a24a3928e4a393251c9928e4a3916511c8b478a335b522f1eb4f48b,0x419b32066be819b220732b0ab7596156ab4ce2f178b360556c5e2f17d698fea8feb5681b036acb0c594f29f8b7b32b0584c73331cca3eca33efb27de8d124ac9,0x45e36b29edaca7b6bab7bc5618ac160b00647aae066d08f8f7a36a5f97424c3655f8cb23695f98ba25f4986c68d8917c22bf46ce8d8520207fb7834ca419b02,0x331bd584c7036656053ca794f3665034a794f98e6329f3194f93256131cccc732b0298cce3322f0a1498d1fd5e9428f66663179036068bc47f56d6dadb59b2a,0x11793d3c2f3199bbbb6d78bf6ef16d776dae7aecda10bc6d6daeedb5ddb6b99c7ea8f1478a35863333d3cb0582c2eeed60b081a8decc6f6651fd66381b31c0d,0x606c0d81b0366398e6398decc7319498e0694f98e6329e53ca794f29e53ca79b5281a53e6329fdae637b264cd7b2f02f0997b57333d3c2f3182cf55e8ab7bb0,0x8693321a4cd93361b0d86c3561490d9986c361b0d869b6ad7e1b0d9b264cd4726664ccac248692b0933326664c993264ccc99998dea398d19428f606cc731c0d,0x1a3945afcdcd7f473e7ccaccdc12f472745f9b92fe8e5f28b011b8a36f46d0bf3e6acaea3d3fd1cfb5a8e7dad470d321a675fd7f5fd7d6149afccc99b266ccc9,0xccd5d5c97b27463260b2649e34f1a78d92f6aeae49e36ee4c9e9bf4dfa6fd37e9b9b9a3c6f4de4f4de6392f7264c8b93264c993264b3fdadf3367751cf9fe6c7,0xda0edf9700d71f5b8d2621b1ab0d5749572710d2710d5748fdbb37853d765319b57338d5d59447894ab82e3059ec4d7566b92fdc5fb76fdbb37453d765317bab,0x691f25c66fca9e3a42f8c26d090b2604166f6ad09e3a6da4269fcd210bcab4e9d1beafed33f56fd6fd69bd2b6f1c756d3614b85c2e170b8407a75ab3adb78,0x26509b426eb4257183cb479684da136d6e300973a84718a8e30257309460ea95e938946f4976769b1206fdb79718de7edfb7ed2698fdf33f7cdde23e569be2,0x998a17f471c8e1118422b747148de50c889b1a6f379bcde6f379bcde6f379bc12de096f52de096f379bc32d23f4b8cb4e2d1947cd1c6ab8ba52e32d1969c3a,0x859c32b8e155a13684da7eb7b7eb7eb7fb4c057f76d27edf97fb4f9f3e7d3e7cfda7ed076fdf83ffeb4bc50fa238f47108c99048cba09386470a824b05049bda,0x15cea907a38ca79993b86611caabe8ce670e97e3e7c612b96ba0e121cde92e6ca81bf6af171e7ee757ec3bf7ccfdf33f6fdf7bfb4f9fadc2d1c7edfc26b7b6e,0x1fba1ffc6647ff8cf9f25f89f10e215dc7578ffe32d05f849fe33e7cfa03d3ad59d41cebf7e0fffa753e7c392025c607618fbae339641f8e95d931e07fc38dba,0x1f9839c4736a90ec4ee761d80f4ceef178bc73bc521356a9582693674ffac3febfe95aa8363e601b1f30df6f84b012c743ffa1ff57fe3feeaf1f43e3a6aa3bee3,0xd2b9462fecfb58fd1c63338b4bd1c9d57e13fd1cbe9161239d46f88da17e0c01328e328f4fe018e0081ffcfdbf6fdbf6c324141ce754ec8ad533bfee76cd487,0x23f28ea57e5d48acace557e7cfde3f09fef0565778bc5e0db1048309fbf06128013f7e6d2bf3fe4ffa81f277793ffc9ffe4c27fbc7ece8e319b31e51cf9fe6c7,0x799c7a38d555be6fca936d548363e601b0814fcc1b52fd8fd11cad5511d82b37efe0c5fc1809f9424604fc5778f8ace85049d02092bb8affb09bc5212732827f,0x2f64c90daf8686c361a72cb5f868686cc8699a4285033d97806a4c8f4b273bf983a25cee0ffdcee7757fab3b0ec1cb20e134cee76724a9fc66d1d4afcc61130a,0x64cd0d886c75f0d886d7f10d8c97ec36ee1b0dbb86cf5d9cbad7e1b0dbb93266e30da486e2f761d682c171938c9c666ae6717ebf710c6b0d264862949af86a4,0x10d2710d5748fdbb3a253d76531ab99abab478d5d5a743629dab82d5db3d89aeacd725fb8bf6edfb7673ca7aeca63573357568f1ab82ebf3dafc97bbb266c99e,0x433d97806ab0d886ab82db3d6a775f926b926b93269089b776ddda9d86c361a748b5f86cc9b5a99c665194c4a62243298a766cbc9798d2621b1ab0d574957271,0x275a8c6c89221ac6318cd6b0587d5606b99582c1606b581ad60b0ab0d886ab82d25a1a543921a486a4bba4b431e04f027813aa52a19e066434ce219186c4a14,0xae170b85c2e3794ae29de2e24485c2e379f2e170b8fb78b05832356645eac160636666335cc66b581ad606b644d6c89ac63c58c6f560b0912664418e4464463,0x11fb458edd525a92d4969033aa41d8a904c4a41d82905a9ab22934b5f9a4a34a42f48b1f3a3e3476c8ed17e58d051a02f8b7c7668ebd169120b535501e3524b8,0x9992b86052e7d08f911e0a3bf5479121730b4614a95e93bd475eb999b936f5c6a6976f36de6f37976f37976f37976f2f2176f2f8ede5f1ca6512123b54764a9,0x320ec57e7d1df7ff7e7cc097f7fdfe7fe53e7eb73e7cf9f3e7cf9ffefffbf3ff7e534bee63be4651fc4780afacccb20679482591ccce47d20b0d483b04666bf,0x8cfa3cb57736396aa5a42e5b28b61483ca475e974078d512edabc5d5e6f175794aeaf17c7578be3d0217a04358f9f1fd5f9fadc951c7cfc8ade45d209641622,0x4c8ff9e0681773e4a4a5bb96fcb168ada41e0b203d71f3e7f79b4bfbca779f6d2ffdbc3e7f1f1e9200458f35525a9e62df53f56e370973e54798a8f557665ae,0x583d753bd98d989dd59dc8ef22448912299156a95a455aa6aa9ff587fd7fd61ff58f989dfcc3feb0566fc862431fcbf71e3992fff7dcb6c5a9e65db7c5be3c16,0x1feffa39f3e656677c97a393bafe47f472fb458a8f651d92fcf9ab2473747a3d3fdaf8f4740ff1cfb5a8f47a394daee7b2a7645888b5732767b0bfe64efea7e,0x377ccff66cd9b32525a7e66ccf457ccd9c8912247d219b36723e912244806ccd757ccd9b340f999aca66cd9b366cd9b366cd9fed6f99b3ba8e7cff363d2b946a,0xffe4fc9ede4cf123f91ffcc5db7cc4bff7766cd8d98dbe9dfcc7cce9faeef74866c7cc1e22f99b39d9581b335e4cd8f98f984066c33619b1f37fe6ffcc7cc33,0x191f2f255ca47d22472113dd520f714829c4cc3ea528e648e69e4f4d6c5e486e7d2b9ef76c796bf3e7e44a247f224489123bc869f23c9c809bf93fcd5d5d5bf93,0x991deb579089ef2a59928aa562b4a3993b9d9e6aa6455e69e4f195264e9987d2a50632894f01556f9dbaa537d288e56aa6b0ae62e4476111d82b37efe0c5fc18,0x51e82a8cae800a3faee59b3672867cc08844f51772025c91bbfdb7c65abe91f04422790be3c75f5ccc3ea52866ccbf1773b5548b372b366cd9b3dbedbe66ce9,0xbdbd942850a77e6f7dec5c4f3144f44ed6f46b272c588d6232a406a714eca32a8caac2bb667ce00a3cf4630cf182ccf3c85b60c0619e573c61328f468d1a162c,0x7bee277deceab8a8f171162ceff7fbf06c1a79c9c4837bf06c1bdfcf8373fbf6a1a3d1dfd1dfefe28f1eff7f44d29d69324fb3ef3b9d3cd47de773b9d7b7b7b,0xe8711eb88f74687bdf7bdf47df47df713bee277e0d7b06bdd1a061068c1c4834f3d6d8301877e0d837bf328f468d1a3468efa3d1dfd1a1ef7def7d1f7d1f7dc4,0x4fbcee76efb39dbb9326694c6adec160b8cccdc6695c5ec9c66c97ebf719ddf2b26715c7be5712ab0af7e741b069ea27120dcf2b9fdf2a8f477caf7f12b8e8,0x33d8c15663dfabefc97ee2fdcf7edd9ed29ebb89e26b4aaeae6d5d5a3abab82cf55ba865712b3c54fbc5d43938c99e93364bd2b364957edde39dbbcecf5d9eaa,0x959338ae7ce00cecf009f02599f362cd8b34a1428567239d8ce9ec60ab2ae4e3df92fdc5fb9efdbb3de53d7713c4d6d55d5bdd5d5a3c6aeae7628f18b362d5ce,0xe7c993bbba6b8b1ab121c171598890e4e3364bf71cfc67239d8c5c564e59267158a573e767804f952ccf7b8af715eca1428567239d8c773b1593962c9cb24ce,0x1cee74fad1f79dcecd93266cce8d12744947251c947264a393251c947263b9d8ac9cb20ab319338ae31dc9c64ac93373e767bf73f1cee7e756679f323ef3b9d,0x6aead1d5d5ce473b18b8ac9cb24ce2b262e7cecf009f72599f33166ce9b1712850a1547d9467df64fbd1a24cd2b26695928e4a393364cdcef673ba346773b9d,0xf7b66f29b236208d889c1a76317159396499c1a286cf9d9e013fb4b33e662bdcea4281a7239d8ce9ec60ab31a357464bf717ee7bf6ecfc54f5dc4f17babab99,0x60b1d4de014411f0b1a032f875e974176cde93e3e443e4363c700b1a4c8151fe232850d388334509fea86220d33fe55f0d3ba143f509a12889c8c25b4a99c53,0x3fc1042e0fe1fe1e1f0ec763fe0dd6d8feb6017e0cf858d0d10d3f1ed2dd3f434834b1e9a4363fb407a4138778510711e0f7926e485c90c470ec763fe0b1a6aa,0xda8108819204a1f0d3e1d3af84cd542826a1e1c1a7569d3ba1440509a125e98cb698f8699c422fd31908bf4f43b05a686f6add21d34a6f9387f6ff041])) (by decide +kernel)) (A (f7 n48d7_4 (Y n48h 372 2048 [0x270f331f1b8f8d6defc6c310c2077814f39ad3d4e73f74d69ea7a9c6339fbd39ce68939c5278a0f39ea7a9ad39cfd39c673f4e719cf1bb17c7a9e3c739e3c73,0x891a911d043c157f45473c7d051fd14c6f021d69ad3008944a0144698e5ede533ca37818e83ff0819d3c52cbce65bca07822f11300807d7faf1e63b271e637c7,0x271c73b67768e71cdf5e271d1d2577d41079ce3a431d6a3a8ea7a9ce7aad752d4cc7d52875ad46b38ea71d56a73b373b58f58f8dd1dad6bf6eb4911e06beb5a,0xeb1eb1f1bae36746bb57d6b5fb7539e8bbbea073a457818f18c63ed218c6318e90c569ad39ce2b59dc8d35e2d35e3338c66d0de3331e318ad671d8cec7c6bf77,0x31f7bde3bc77bde3bc73b77f78ef1cdf9fc778ef7a2778e8e848dd6b5a81afaf6b51412f059d6d6a7a816fa9eab5d34e7d6a333fcea3a9a4ceb55ae947aad4e,0xe3770fef63d636fefec7ec7e9e3c73b67fc76e3fce318fbdef29d748cf059e0abadef7bde3b8d1b9dd029cee4c8e774097f690f934863a4291688fa431d21d21,0x4e38e38e700e7462744e8c6271c71d18fe36c631d4b49e61b7bdef7b5af224cc8527a9ea7ef4fde9a22d358c863367afafcffa7fef38fbd3f7a33f7a7ec7e,0x1439dd3a718d390e702e8721c9138e8a4a48918c60bbc6315d6f18c6518c51659165965a315a2b463148c63e8c62cf1e318fe318c631f46315a3189c71c73b97,0x1f6e7359e0d3a4e943afcffa8ce3efcecf466bd5ecfd8fd8dddbfbd8f58dc13fb1fb1fa78f1ced9ff1db8ff349491165916596592305de2cede328ad15a3c634e,0x6943a8ebfa8ea318fb51d59a8e8e38e39de39c71dad38373a318c7471da8ebf1b631d6923bea0cbf9053fbdef2f75af20d9a0d9b1a7d4f5061e7ef4fde9a3467,0x6707de5313618f383cf39ce53648e26c49e7c334f4f39fb739c300384702604e604f4921f506de318c1c78c5763c75a8c56d2dad6b5a8c74b474918ea6bbc63a,0x19cf1cb1e370afac73c78e7310e73c78e7a1a0888835a0934989ea60198066889241145ecfc919aa624d21886818c00410c431310e76cfe2d1f9e8039ce626893,0x658c1eb1b867903078c1e3073c78e73c78e7a06b039cd69ada9cd6d4d69ad35a6c91c4e766a73606f3e19ce68939c53794e7a9b0f79fba739fe73f6e73b2734,0x1023103d502202f44fc0444ea21801c3b800000000f52d03060e52072d6a4b2c0e5afcff2d4e5394e40e539424794d65b4c35e708de7f9ca764ac9ce58c1e3903,0xcd69a249721dd70add14354362b5c63192b875ce4dbae18bc63397d97d94a40dc43c81c310c1c87258106bc2a7005921105c01a129002c0b69c4d60b4e423d38,0x472ab51ca5a7c339cd9bbad7079caf1ca8f0cf33857bdcdff3f0ceb5e177afc3c2e29dc4bf0c310c7bbf760c1f0ca5c3c3c235a1246c818350da6d4d94356,0x8b2c01483f08060c582cb05813d389ac169a20129de4000807b626b00826c41c0947c430bcc000716e02f60006bc000053cf0c9f85143f0c86b4009cd94bc237,0x29e1e223ac0100158ce01810ecd9c1983712a9e1b3c3470b0306e1693aeb00c39c4327165962f321886ef9c2f3035e035edc1daf10c4310c4300016580583400,0x65edcce0fbca749692b1175adfebd7572f62850c436bdfcb82841e0bbbf70509d7b8e7718eebca148a14acb2c06839e1ab830a3de19b8060cd23804183582797,0x57b70c310dafe11c2f01f8785c7bb8d7e1e1e13bb3bb9cec53efa1a5a1cb853ee21b3c3471c25d5f86173a107856eb4969ad642779ca7091e53a4b5d5d495252,0xcf8648db3874350e9f842a0786afc3c3c3c32e1e1854eb70ad3e184cfc33948eead4eee1812ece5f859c3af667e9e1842fc3349942bcee8fbbe1ef4862ff1eb5,0x6cd588851e23ba59ad58893d0927afcffa9e853d0a688b4d6d092766bf3feac9c5823fa7e88cf19fff325a3c7fc6f09ff663d63b3f8ff8ff3c78e76cff8edc7f,0xcf1e39db3fe3b71fe687d07d40929203e9f422cb22c0fab1f42cb2cb22583e7d40882325e8f4a23e7d582cb58250c439090401c83c904310c4310c5a3e2d1f1a,0x676cff8edc7f9eacd59c31e18af75a8cb32cf32ca7afcffa9c633e18cd25edce6c3c4b749d9afcffab2718fa7ee18ce319c2d1e3fe3786ffb31eb1d9fc7fc71,0x194a58d31a4310c6acd59ef7bd66b564872a639529ebf3fea7ef4fde9a4bdb9cd9789ae93b3519ff564e3e5ecfde8cfff9fb1ff1bc47fd98f58ecfe3fe3fcf1e3,0xa47dc9eef7734f74d6bf727b931fbb1fbb1e3f77eee52f76b5ee49493ddeed6b7d94b7d94969ad3df77d64ae255b2b2118cabeaca31124ace4d3d65113523652,0xc969fba6932774a5ee814ecc1fdc98492ad523eefddda452658deec7eec69eef77b93dc9eef71dd9ddfb93dc9eed6a5ee4f74a7345acee94969fba739e124ab5,0x1c729e3c73b67fc76e3fcd6495965a662a3ad2592651732b5ccad725c997bac8888888888b5a319265111265118c888888b5a22227b935eed4bddeef77b93ddee,0xd4ac67638cf1e39db3fe3b71fe72d4b5294a5294b5a950d29ca869cb53d4a7434e869a50df9d9249cb5f9ff4938cbd3f4a33f6e5396396394a58f58e52c72,0xe924bea2bbfba3ee8fbb5a8f8bdb9c5a7f14d8dbea7a84af38c67ee8cd3c5e9fa2cba4d913ebf3fea103ce31f4fdee8ce319bc371d4ac6f15ea53c371eb1b917,0x1d6bc777b738c2e774d8e3ea7a84cf3f7a7ef4d0ee8cf9b7181d26c85f5f9ff5085e71f7a7ef467ef4fd8fd8de33fbd8f58dc93fb1fb1fa78f1ced9ff1db8ff3,0x19c677a4b02de69497db99428c8e93b35f9ff564e2bfdfd3f46278cfff9e98dc7fc6f1dff663d63b3f8ff8ff6cff8edc7f9db3fe3b71fe7a496fa8befef7bde,0xfec97b71a5e567ff63007574f199e033e98db7f6bc87fd9fffecfdbfb7f6fedfd9ab3518dec921778caf2b35ab25497db9c6a7a4b29d9afcffab26bf5e92ac77,0x8863524d2222224b5a92224b5fd7f49a8a7b5e48e9134b26b4b6b4b696d2dafe96d59a4d22222231935a444444b75f4b53fad226acfd9f8d0f6490c3c6b7959f,0x31e1888c547108c4dcdb389b4f1c9d04622315e8fa8e2165965960a3594623c3c315e8fa8fcb5820c6c310de4b8831a261a03947726f30d10c43168f8b47c43,0x211113dd18fba31f747dd18c6324fa7d11231f7bbdee8c51116445965968fbbdd1f7b964f22221c8722318e43912271d1b4efa5a77d0e439150ba8c28e38b8e1,0x20015ac446b11139e53d6b0c4311ad634d8536118c5231118848c651118c511104becbe88c631885c4f15c2f15a2b4620e8621a03800821886223e2d1110c43,0x102cb0540129002c1111f0a8440254bc80017a0440f01103e2c013dbefa02dc700886003800036c0000aa277ac856a235ad6b5ad6b5ac6b1ad4e1b5ad6a6d1f7d,0x1158eefbe8ac6b1434f1edd75d5cb5eafbed632169ac77d09328b5d7576fbbeefbbecb7d59703adf7df56df56df4edf618861b7be838d9e5b9c6ce55cc7a18f4,0xf8ef1cf35fde3ab572cfef46beac4ef1de02a2a00ac6b5f56b58c6b5ad6b5aa56b58c88c456b5aefb5ac5c78d6b13ab0c430dba839e63d6b1ad63bea91b66fb5,0x6ab56313adfdaf39fe77eb5b3f18feb6d6318c7f5b6b18dbfb7f18c7f5afeb5acab2f4aa958d523ef57d5afa4699e3dbc98ebd6b0a9e2b79eb505a38f8ead7de,0x31f5e26636dfdaf3dff67fffb3f1fdb1b7f6feb656c4ac63201eb18af6b1afeb1aa5631f56315ed635fd6358c6a86a1e3e3a595ad918ac87ac7e7ac6318ad47,0x47eb10bd5e88d57a3d588494918f38acaa3d5af9612aad57fee3d0c4390f0f00e5de5e10c43168f8b47c4310c7ecfd891900f15ec7f14352f1fdd2cffec8ad37,0xd6319b6f58c57b58d7f58d631aefa6b1f7d9595ad91592f5ac63189c36beac6275bfb5e83fcefd6b67e35ac631fd6dac636fedfa54550565ef57cbd15f54256c,0x6b1afeb54ac63371eb18af6b1afeb1ac635596596b2b5b231aad58c63eaad58c4eb7f6bd17f9dfad6cfc6b58c63fadb58c6dfdbfad95b2b18c837ac6b1afeb54,0x56932b45ad688b5a1cb396b45a2d6c6431eb5a2d6b5ae9b2e4b5ad6b5ad6b5ae2b8dc356b5ad6b9286ae2b5c5715c5715ace4396b3a2b5c6b656cac63215eb1,0x18cfa67c9328c36f22fde5c9715a47d33e499494a528ad275ad23e3a67def1d329ef1de393de8afcb89de3bcb5c974d96b90ceb922d6b5ad732b5e8eb5ad6bae,0x6d5c6271c71d4d96b92e2b92d725c5718f9715d8b8ae4b8c7eb8c6315c96b94a5f65f6515ae318ace75acb8c4e396b91c71c71d23a2b5c631faed5c6271c71d1,0x56b910eb8ae45bad6b8ae3e5c56b2e2b5deeb8c7eb8c6315a86ad7139d43532ba86c2c78aca75ae318c6e1abf2e3138e5ade939c71c71ce61ce8ad718c7eb,0x15ae463ae2b91aeb5ae2b8f9715f36d715aee75c63f5c6318ad65ad65965968c56b2e318f96b2e3138e5ade9b9c71c71ce65ce8ad718c7ebb57189c71c72a27,0xafdef7bd55d6cac5723deabac6bfad7d58af83562b5ed635fd6358c6b25ae5656b646b58c62b35eab56313ad5adea3fcefd6b67e35ac631fd6dac636fedfaa37,0x229b496b445eaf5725fe9b7d714f2d17ef2d6b5eafdf5a45767ac5c5688b922eb494becbec9115cbad65a2796bf7bde5adeaba7bdef536a6c9eb7df5dabffbcb,0xd425512b89baf540bd5e8aa237f7abe5e8afaa17a235f56237dd6fba0999eb585ee2c070dafeb11ead75e8621bd671e0039a71ef5a3e2d1e56dcff10c4310c43,0x15a7bcb92fe9f5a27968bf796b5f97ef2d22bf7bcb8ad0d6bad688a1b250d9225c356b2e29e5afdef2d69ef7bde4f7bd6fbebb57e54ffbcb5fbdef7aa935c4947,0x5523d4564c384aa2671379ea817abd15f57cbd15f542f446beac42cb2cb2c2ab54447eab56c1ead7de8621bd771e1e01ce3b9b7f0b47c5a3e218862188611172,0x7b39719b8bf70c430925ad13de5c97f4fad13cb5f96b5f97ef2e2bf2e2b445acb45965968a2cb59689e5afdef796b7b0e9ef7bdef27adf7d76affef2d7ef7bde,0x6b5aad62545ee8c1c4a2544128b3e25fc9870255e8ed4a3a93712f84bda012f71ee2251280402b2817500e015802b007d7807d7faff5e0112bd9712b9d7f094e,0x28c6634310d1031914c6a222372744870eabad6b55d7d5eff35fcf7271eb5accaeb5ad7baf75ad56aad5ac677ad25aa8eb5aebd53bbaae357b5aeb5b6b5fd56b,0x3f44b2b912bac00fc7e4eb80457572a60052864128044b211d148bcce744400006223800a0400a04598e014]) (by decide +kernel)) (f7 n48d7_5 (G 2140 n48g (Y n48j 372 4096 [0xe8dfe8de4cffdf8bc607ee1fee661d105fff717fedb671978be8e2ff5a0280a262b90cd7e4fc93397e80a0a217fe7d178cbe7e2f5c5ffd8be92b1b9afd81919,0x15c5ff8bffb17a0c2088ffb02f17faff19ebfb992757ad72b9cacac17aff2b2b9c5feb17a462fd2a16c524b63e7fd67fd7ebffd63ff3e9f465f3fa39f3efe43bf,0x2cdf83e651f7e0dcbfb97bfd81802fff1f1c3a892b142fff9ce2f178bc5ff8bc5f7522f62060fc1eb4050145f5fa542b90d57e4fe96bfd0141547d178cbe7e2f,0x8a101406007632f87b497076bb673c97a41d806380201ba2c7efefefef18cc2b2433f6667b4fdc86d4f2f9e0f032233a342188c686332507cf97f2ee81a99a7,0x4031c0100dd563f7f7f7f796e49c974b145bf316e70bd295e860a1fd17c02f7f6096efe9c2f07e2de0328d724b057d26750b0a86e971eb937226d43d2b92102,0x1ef127a5d2d55bcd68f5c7da317e3718ca43892d15dde499c0a2da6d80cbebb7d7724c9a105a1c25c62eb036fd6d1fd76faedd81197c3db4bec0aed9cfa5e9d81,0x52f515a3ba5ce050508a94b94feaf2f5cbcb8f2b1e563dadcc56bc3175e5e51632f87b897516a2d45af872ea2d73a14740b0e5e9516018e00806ecbe7c7c7c7c,0x2bc8a887af2f2f2f28b5178728b3dd58728b5178728b37758728bc3945e1cbcbc54a8ac9412e9808ad2757315f19700a974862ebc6521d4976ae2ed4b941a2b,0x1be934ae6874971eb93620e3c3a10a5e9e75465f0f792f4aed9d125ea806380201bc2c7efefefef2a5430892f924ea2f3443c92fd24322e4450a92f123b25e,0x9f3e4b4bf1ff9f661e4080a0307e0dcbffd4fe98cd3103f66cccd9a072c00dcac9928a5d30d54326fed8d0e317383861d21e93861d35070bf929a21946c12612,0x479f8d8a3e7cfac0fe3ff3f116711f5965af5a07afc1b97ffa9fd319a6207ecd999b36060606041059b30f19c459c445f045f04985f04985f04e20fa0fcfa632,0x27ffbfe0feff83f661e7e7c79f3e3ff1ff9f88b30f078c5e5efc1b97ffa9fd319a6207ff0f198f1cae572b959b366cc3c67116711fcfa64afffbfe0feff83f66,0x7ee74a27e44a67ae61d9473e7cf9f3b83d21d80ec242ae7cc7f3b438383f35ac3ad60c383e6c9fcbf0ba90e8301d11c3b1cd4687f99b3661e3388b388fe440bf,0x1f27b68c5656cf667b7db0c8079b7db4469ef4f738d8bb4b67bfdb0cfc6c9773e7c9616c3f63ecc3ca7bd507b1e3eaa0f03607b207ff0f198f1cbddcae564cb7,0x14c0883e502e67703e48c3c663c72f7fb0303bfdb303fe022c268aee37f8fb60fb074bd5b15ec56c6cc6ddfb95f724dbbda3fb80683d81b1b7db31dc876da377,0x64d7260441f281733b81f246f9999b3175b20dcacc22319878f5230c88b37a9186733014f25db86e9beb9eff6c33fd778dc8fe4975de34e4acc3cd77ba092a6e,0x143c54f7a6a83a4220f9403ed5f535673df54d5aa746aaf7a6ad582f51e721118cc11088ce66029e4bad99cba71b1746403eee3723f92525e53811199879077,0x13e0556a96e5b9d22abde9ab56abd4aad112ae42295892b5154a2a65ca70ae5285733014f25da46f4f3df994ffa5c00fe57c11656978d3a28a44f5a526a5a5,0xbd4b7c00441da57a2dc9494e948ae19b600225da46f4f3dce36a47995ae3723f945548ac8ca95dca7122318fa858543d54f7a6a83a4220f9403ee5f55ab39f32,0x953a9d289733014e03df0180f72ec997b9a6503d7b91fc8f5e5e807f71f268d0c1a01107ca01f92f9b8468684e7c29b84686837040e953702eb6501e80f3838,0x67ef6ec8f2860f1968fe4228eb47af723c8d685858fef6d3b9107b910883e500fcd7d76e46e9cf895db91b82ce995db91ef75abd6c17a95621b65c8452c9259a,0x28a096b26b4b5a20283bc9b5181a01107ca01fc2f94ba8c829673e747c694aa5d46414a81d3a52975b282d6829579eb6f1b908ec085929a9d2955dccc05380f7,0x339f423e45c75c016e2b2b3a857005ef7005cdf9bee82f52ad42f0b908a5ba4b8455089514e94c928d733014f25d6cce5d6cb67f5ae9e47f34a3025af8d3a292,0x125553a5524a757733014e03dc8894e90ebb95ec8f491d9bc223f9188d2862322bb37f1b923229abb379595805cdfdd04d5201418050883e500fe97d7005bb8e,0xb13a46ae46f3f747b43f91f3a30ae56be56799d6bd96b21dce8d3f93e746a79427447e589cfa573a368c752b46db8dc6e4aa97c563f9088f4be43d2e915522b,0x95f33958dfe03bf1f03f91f3a352e737f249ccf690ee7469fc9ca01f20f97abd673ea5cb18acae09e99e99f51a79e72b9d309157a44ce97eb94bb5ca542f8a79,0x1e7cc79962e3723f945d48bcaee48c640b9a20a839c9ac68340220f9403fb5f5d63509cf955d6350e6754aef25110b90b87ce117ace01799e79cafe44ce980b9,0x5133a269e589d23d225133a2799972e56b9d1ad728cab37cf68741654f284e88fcb00f907cbd5eb3f351b44c032671c8469e64aca74a957521f014f3e4a24e5d,0x1ab56afebdfaf2f55ab56a9f62a6ad53ab54d5ab56ad51e0f2ad5661e7e366938d7ecc3ca6ad506e53eb5f333366c0c0c0c0389f00f59ec6cf3ce89f9133a61a,0x19cb166b7acd6f2a448a76b7f675bcaeb79558563b9f3803adf9fadf4d9f4cb33d1a14769a9b3cae7d36b7ccced6f47adf33f5d6ffaac59f5ecfd4028eb74755,0xc9a4a3a9496b1120125ea06a3321a669118646f6f6928869c8e2869c9caa2869d80b3a18a1a2cea4a4599f3a100a35a599e01998ba4e47151cea42f00c8f42c,0x719c19fb76952a7aee275757573b10d8ce9ec7f08ab9376fdbb4a453d7713c6aeac487573834e0d3a4d22c00a47a599e019d3a928d251a4a4a44ba4b69292886,0xe25e01a2ce0d167633a16d4559267069c9caa2e780530d2ccf9d3a922ce95f9d3a169455914ace4e45173c029629667ce9c6a28a459c1a2e295ea275734a5586,0x7bfa3468d1a3468efa3d1dfd1a27069d8ce0d886b81c058701610cf4352621a4d10d497021a91c7e108fc21a47a474c4570348e1a91e637b49321a278c4d186,0x74687136c7136cd1a245f7e45f7f477f477dc4efb89df83461068c34681841a307120d4e75b60c061df8360defcca3])) (by decide +kernel)))))
  have e7 : 360 = n48d7.length:=by decide +kernel
  have f8:=S n48cfg (nx:=n48x7) q7 e7 rfl
  have q8 : L n48T 8 n48d8:=(A (f8 n48d8_0 (G 2140 n48g (Y n48j 372 4096 [0x1f969e36df4b4f69e81c68b8ce008ba2599f3aae763156455914a158b7dc99d9f173e28baac674dc670eba9c3acb18ab22ac8a562e7c5cf8a5319d48e33a8ce,0x11e30e9a7b4ff95a78c2af95a7b4ff95a78c22f95a7fcad3fe569ebdf28f5e2b943208671860c8a17a5c62a9431aa9e35231c85dd71ac10314862520200c32,0x5ef19c3b0a70eaac62ac8ab22958b9f173e294c675238cebee70bfa17c4328863d0c1217b432686310c0a17e4324862d0c1a5e5e18a4312878bea1e310878c02,0x189e313c6c6d18a0ee8e296b28c54b59462fe15d4cfa317533e8c55aa3a38d18b36668e346763380232a9667ceab9d8c55915645a2567142b173e2e7c519858ce,0x6273afb9d4671c9d467276762b272c82acc4ace2b8d12b89558568e7cecf7ee7e3a99fa8b33c66525b133cae7d17b89ce19758bde35632cb189e313c6278c4f1,0xc54ec59cb22959c54a1559173c02334966780671429438ace7b1564559168959d34acecf8b9f17b5bd9cf6f73a70eaac670df396455914ac5cf8b9f14a633a91,0x63b19c4f63b4ea765e4bc7a9d9d24358b13bf89d2b34aa768b780053bdadea75ededed3a9da44ed2276db81b81b440bdb691e91edd0f6656143918faa4e8cf2,0x4aea4d2b35ecabdbd95dd2a3489195469d2a96552caea15d42a3449ecacd7b2b34a158a9d8a9d4ec90ded23d4ea764872434eb783783780cea921b783783783d,0xf6b466b4ef64a25f676e969d4bdbea764d7513ba86a6ba86a97a8346b6e6a6b35efb2342b75ed3af6340a6bda5a5cd7b624d7a57b334ad1fcdbcd2a9734a9acd,0x5edeeacc8b22f7b59ae6f6b9a6bc58c631bd9bba49e86b12335a34e8cb23598d6475f35ebec898d35f58d7220c70d35c3463910d6b547dadecc9ac94d4c8d6a,0x2c898d921bddddd7a6b1a0534d69d1ab46b31ac89ad9131a6b18f1631bd18e444e8c72237848831c88c88c63548c6c89221ae4418c63910d63509ef5bb5bd7b,0x947a53b5bdab2c58f7b5f7caf6b2bdfc5805eeec5267436091c5465065d4531ab0fb8a7dac31b17ac5644cfcec5cee7c891777753a513af591ab322f59131a9d,0x315eac31b38c6ac5851618d7b34acd8af4a8d0a2bdf2a35ebbe634aac2a637bf9f224e91002533e449133e44599e35c8c6c892267c88573e44efbdbdbd8d3a,0x5899fa8573ff1edee776b7b7b7b7b7bed6f696b1625fe157b2b475003a9368c526e5f9151fe454b59462a5aca317f0aea67d18ba99f462cd7bfc19c4f628d8a,0x11b950149a1b643e01e36e85dd40808036490a60dbe94de82040f673d593962c4b5896f6895a3168951a2456895fc4b2ab0afe67ce00ea67b133f516678d924b,0x64c370a01a642f686f90daa1a5433686f50da28067d551b35026f4023a035c823a6f4023a0354823a6f8104de84080474023d354ae10dda1900c1bc4332a0f4f,0x16251d4fcfc7b7b7b7b1af4f6f6f6f6f63569ed2d2d2d2e8fe3dfe3118937f3f3f11d1fcfcfcfcfc39f9f9f9f9f9f9f833a86690dfa1ba4e43ab546e540346a9,0x158b12ff0abd95a3a801d49b462d18b462ac8ab229cfc2b9f173e2fe45fc8a9d289d289696969696969696f68fe7e7e4dfc4ba3f9f9a8c46231188c4620dc24b,0x71777778bd83d89d0e89d0ec5ece7ab272c5896b12e6d12a50ad12bf89655615fccf9c01d4cf6267ea2ccf1b9496c4cfd42b9ff8f6f739ebdbdbdbdbdbd7b4b,0x356ab2cab2ceb20100f4a149af4ad12b45ed1ab55b16f7178bcfc5e7bdc5e2c6e955b178bc5f5a873d7b7af6f5efb5f5bac804063a312da4f470955a7a7aadd6,0x73f518837692d8945ec6c13d8d627b7b7b7b7bed63529ee8bda028fe454ed1c62a34ed14b9e9ea3f9a97777449b96346260ee274714ec51c15153a9d4eceab3d,0xbdbdbdbdbdf6b4ebdbda768cbca40769da29da21a2fe45b68a5dbf96d1d4b747e2c3f2727673d9c9696b12d62594a3f8348bf3f268d222b44ad1fc4ba2c4cfd4,0xcea3391cea33a716c24ece461a72c8ab22958b9f173e2e89cb09c9d9cf674e5896b12d2d2ca52519a9d2b44ad1fc4efe7e25d1cfd4cfd4623106f125b128bd94,0x18a3ec8e4af9c8b393b38705454ea5c55938ca14559362959d462958a1a7154e9559a9173e70e028b9e011bf4b33c02f715ee776b8af670d8a8b1da753b2f0acd,0x56678e228ed3536795cfa67b3339efd562cfaf67ea0146f4e1c38b16233870a9c2a8ce00519cd0734688b1d591564afc52b14ac5a6cf8b9f2bf1657d1c595f99,0x189e35650ae31475d45c6ae0b8acc4abf71cfc6aeac355c160b8942b577dc9c5fafdc6c8f8d5cdc6aefbaba38c529577de31564e585677656158ee7cecfa6cfa6,0x56053138520b05c6671997ebf7147a0e6c23b3dafe3afcf477128526e334a0cb2c69aee1b8c36ee9b15aa3298cce3b7cc94c51e2571abece25717edd8e329ebb,0x1cfcec5cee7a1dc57c0942989cd1a1ec163b3db0393d3d1dc5e9429b039a072d631d9e9e8eddd35dec0e5dddd3634d774d3d76394a3b4d4d774d774c3928a2c31,0x25726f9f3b3dfb9f8a1de7a1daccf1cc593743b43bcf2b9e87650a3d298d59482e2b31285312855fb8e7e3a22bdd814587dc53ed664de2942b362cd2a32ea294,0x1298c4f189e313c6278c4f189e3a22bdd81459b645db1664de2942a2eaa2942a330a294cf18451867a1dc59a50a62f51e88bb05939641566256715c5195c4aac,0x501007355d4ddb7d348dc8174afa3d11760b272c82acc4ace2b8a32b895585726f9f3b3dfb9f8a1de7a1daccf1cd593743b43bcf2b9e876522738a62531ab,0x117c43a6ae1c85111cf438e87150e8a1ce548dc4a398aea46e888e52ba91ba91ba91ba91b86446c70e92b8aa15d48ba2a6e199432a8a495c3c5d90fb85e90bc2,0x56628dfb763a0a7aedfb9f8c4f1ab1cb55757561aae0b05c7f2ae686aba3577de3166d5d1c62ddbf712a98d5bde356388a23111d244a33487515c38ca223a0ae,0x12b9f8b7b139db0d855ec2278c4f189e313c6278c4f1387229c38731ab2c8ab2ad14ac52b17179f173f17176116876314e635650a635654a6c228ec28b8d5c171,0x1393afb9c8e7519d3901156455914a159d364cecf8b9f14a064ce9af738e1c38b272c82acc4ace2b8bd2b8955856ad9f3b3dfb9f8e2f3f16b33c74955b178bcf,0x62cd2b4629ae7ea45d4cf358ab54653eb166cccd99471671c8a8e70eb28b8c50d3964e5914ac59dd92855667cecf008ea2599e01a462c4e7148b8ce916524595,0x4e154654e1c2ab0acdcf359c6a01479e70d73cd56678ed2db9a9ae795cfdd999c5118dfa0e7d562cfaf67ea0147a229c39462e839176eb12e2a5acdbc5a256fb,0x23bcb22203728eea1e0f198ee219443fb03030300af90c662c35111e33151a18cd48c667271140406666dbe96666d1151c538b36f3b6eb162358726958b36295,0xe8efa3d1dfd1a1ee8ef94d1df47a36cd1df3ef477caa23ef8c3477f3ba3beb5d1a3be5b6b468efb3330efa1970cda1e057330f078bea1f70c1e319a223c76d0f,0x8f88c08080307906df48c1e41a34389b6389b668d137bf37be8fd08d1a3bee277dc4efc1a3083461a340c20d18389068f1adb06030efc1b06f7e651e8d1a3468,0xd5e2eeeef17b07b13a1d13a1d88f0794c9a0383838183c82e17e43c8ae661e415609c201b9478d7ccccd9a072c1818057aa230162288c03198b80c80a314460,0xa753a9d28f6ad564bab25bdeb55ec10080a38d1ab55b178bd4c5ea3dc5e2c7a555b178bc5f5a873d7b7af6f5ec79975a271338f5008f1d18cd40202ad3d3d56,0x2c4a3a9f9f8f6f6f6f63d09ededededec79d3da5a5a5a5d1fc7bfc62310e51fc9b47f01dd1fc4747f12e8fe25fe7e7e6a51fcd4a3f8b547f9f93667f3f13bd6,0x28f41f68f413222635a3413629ba340c11e8cea3d0b547a346de8f4684e944ebd4b4b4b4b4b4b4b4b7b47f3f079551fcfc4ba3f9f9a8c46231188c4620f524b,0x6966667ba3468eb75b468db11bd19c5d6eb68d1b66d9b66d9d6eb68d0304630180c060301ee5b60c06030180c06133a07b568d1a3468d1a3468d1a1ea3d1a36c,0x47cd7ecc3cfc5fd0f92fe22cc7c10c1ec43d687c50f7abc201b947b97ccccd9b03030302c70c88b3150a2a0511662cf54c4598a290c661e31990101999b6f,0x1b81a47a4b43523d23d238f9ab81a470d48f321a66911864731bda42f00c5b4a91001a75c0865818b4d52499b269291c0218a064d24d7b0d247114459a23f8cea,0x11db43c7ed523e9ab56ad51fa54d5aa3f2a9ab56ad52ae54d52c554d52ad548ca4655ab5781155029ab576fa6ad50c9da4a48a1a286b81a4b435c0d2523da4a4,0xcd82c17199938ccc97ebf717bbb8928addc4e4dc75f9e9b8ebf3d371d1261b7737186ddcdc51e3338cce28f11eb438a87f90feaa467d55ab56a8f18043c7f10f,0xe3647c51e21b10d05d7e7b5fc4e526bf8c91a05bb266a3a42032393371933d266ddc36ee1b89ca486e30dbb86cf5d9042d7e1b0dbb93266903a99c666c8f89c,0x3764128fbcee76ee4c9dddd20658d5d91e0b05c6c8f2719b25fafdc49993d9a566e24d689a54d2b3712a93713ee7a6e27dcf4dc7449ceddcdc73b77371478cd,0xd356ad5aa558aa9c1632aa705c2a8c8893eaaa703ea9c5354e29aa708f12b05ec9f7059ec648d0a2b3649547e846893371933d266ddf673afdbbc73b779d9e,0x1abeb5596aa29575746aefbab077577de30582e28dfafdc6aeac60e3218418a91a3556a9c1c1c446a902a181441a882d1022889052ab56ad520954d5889042,0x20226344adf78a32b4712977a98ea5dd0171478cce3338a3c6acae21aae0b8c167b12880c7f08c6ac7956346fbc64bf717eddbf6ec8314f5dc4f1ab9b5757647,0x2568e25678ad1bbecbd7edde3405bba02cf5d9072011280b405bbecd12913c626531298d594c6278c4f189e313c6278c4f19a54e628cadf78fe6252792f14b9e,0x3afc9d7e4c993264c364c364bddd24e45268647246f9a1a6c9d7f764ebfbb27764c37764c37764a3933326664a392f440e255ec17b2f60b3d8952854a7671fc,0x147266c97b251c90cf433dd7f5fd7f5fd7f5fa4d7f5f7b37764eec90d243499b266c361b0d86c361b490d86c361b0d86c348416bf0d86cd93266f5a4f5a4cddd,0x1ece773b9dcee773b9dcee773a4228fbcee766c993bbba51ec9eb493ee49f725ec993364c9cec9cec97b34a949a8e4a3dd927deec93ef764eec9ceeec9ceeec9,0x49484955ab56a908aa6ad521054d5ab56afa7d52a2548ca4655ab549e953547d356ad5ab55ef65e9f7d93ecfb3ecfb3edecd2b364cd2b266c99b266c99b9d,0xd2527e621bf310d4944351a46210a24bd4a34945eca5251a4a38d5d262961a783510d493435258da4d40d761b189c4f1add1ce43ab56ad5abf8c122135f907a,0x17af6f5efad439ee93acf69696f68d2517b623da3f9343230c8c35f61aacf52c325a5bd0c728bd0d3434d7a1a886c5bdd40cc47a191bd990d32f68c355fe06a4,0xaf40530878c8062f41c081f26aa8085326407c018a3d0dd64b7a96f52e91da1867bf8f437e06a4a4a21a8ea3dd47ba949c5b317a98b4bd4215556c5e2e8d251,0x93f21f48fa47af0c88a00fa47d23d787b10e3a2194430a99349a4d02f2f2f2f523e9aa3e04c210a9e810baa9e9842153d0216553e01e8101e80f2994bd0163a,0x11839086111a20f434a889111122045112214bcbc440878c1e3222bcbcbd01b01be4603487d79180d80d8890f2f2301be46037c8af2f14ba1ebc59087af3935e,0x230687af2f7ebcbc45087af2f0e11f9f2275f8e107dfcfa44cbf3efe7dfcfbf9f7fb040ffca2d0f19f8c5efc9f113da5ea7f2d0548f5efc7af207f7fdfe3ff,0x12476cdb0911866e302830d030cdc619bed830233448e6f9b8c3371866fb7a3288e6945aad746d88c91463ee9191924630479bfe4a7c6991152fc81512914a,0xe6e2f1b591ca24737cddb5e6edaf375aad5eedf32b09b33569917932470a648ed4ce2e65b5cc8f6a4651191aa29b6123b614db346d85069d11b22840cb411a2,0x66bdd83d9ec5ecf62f760f760f6ef17b778cc8e4a2932478bad56178f45e122b02445e3d1a8447a9e903a5811d22445e0bc245ee2db5bd6d79bac3376d79bb6b,0x6ad8ec2ad3db64f6c1ef5b61a31d80f327a4809eec2ad3d3d56bb7b77b0c5dddde2f1d862eec6177b0c5dde2e7aec8fd55b178bbbc5dde2c8f13deb11aa29b0,0x12484410a2248e88990c2224b448c88790ee288922a244442c87e5124a2434472901010101036f40404040404040404040d1b07a8f46828f60af67b61569e9e,0xd36272929b1a6bba69ebb24751da6a6bba435c371a60d0d0d4d891d299c664aa62f6f70582e3326bc664363338a3c667146fd7ee2307290c24a442086a91262,0x17b32f519ade8c631bd0c396b1381a0b1d9e8ee272923b8861ab46b24d418d7371461919ca49e0c6b7a18659624a4836c0e4dc63a1b5fc75f0d1dc7406bba6bb,0x26bd7d917a6bed6f4d631bd18de8c78b10231e2d82262c63c5b22319242ab62f166b18c6335c34d78b18e1a31bd35f5badd67b7b7b7ac8b22f4d7ba6b9935a3,0x1d84d7b338a3c66715abd470582e3338ccbf5fb88817a205eb22f5917ac8d5840b2356e089baf4d6f66ee9ac409ad9135b226b9bba51ea335a3102f4d7566475f,0x31dc75fc63b3dafcf6c1ef5b61a319b88f3a7b35eec23b3d3d1dbb7b77b03977774d8c371a6bb86ddec29aee9a7aec9294769a9aee9aee988f13d5862b0d81c,0x61b0d86c349316bf0d86eec9930d9a47ca6ccc94726664ad66a39247a9ec97a503266eeebf275f92503264cd93261b261b2746c06fd1a0e3d82bd9ed81c9e9e,0x66c9472494152140cf75fdd93364ebf375fd7f5fd7f5fd7e935fd7f764cd93baf66eec90d24935069b266c9d7e6c37764cd930d9b0d86c361b0d86d24361b0d,0x1211435c897912c220943c6897112ba227430a897512b221f43ba896d12aa21743f4896512a2dbd01008cd2020202020202020202020202020204ded735186,0x5fb778c4deee26f3d764ae981113789bddc1b77dfcee3137bbceddc4df17b7b7b23458d595482c1712a9dfc4aa4dc4aa628f12a98a37ebf711ee4398897d12d2,0x12af4aa3efbd8360d7a8f147056044f1482cf63346bd77c9894defcdc51f7d1cd46e24f4f77de941975893522615b0ddc58113c7de27dcf30231d1dfbb89bdd94,0x3dfab153efbe7d957bdfed6f4ac1b8becf5a0dc5c1b8bc5c1b8b7120d258556c5e2fbfd9efe77bf8b2b9d2af7bef6f6f653add6eb388e275bbe55e95efcdefa3,0xe2def588d5147b57b0d84d7b371478ec16af51c160b8bdd8759fafdc7ac54a157ae255bb3d6712ace255a6957a55ecdecf7caf7caf7caf7f74a942a8fbe8cabd,0x2f60af67b61569e9eab627de3569e3ee7b60f7adb0d18cdc47a13d9af761569e9eab5dbdbbd862eeeef178e771c5dde76ef618bbbc5cf5d92d2ab62f17778bbb,0x64cd93373bd9cee7744947273a8f468cee773b9dce92e23ef3b9d9b264cd99d046eb44947251c95ae893a24e8928e4a3928e4c947264a3928e4e8d83d47a3414,0xe766a6f9a503266ee91b22924a140c93ee4ac92503264cd93273b273e4a39250aa392f4aa3ece8d07df64fb3ef4494724fb47a34492b24aa39b251c947a26a3,0x2f673d3ed64d8b3629f6b164e58b0fb587deec99b266c57b34acd933649312dd92b249f7373b9f362cd8b9d00ce00e773f3b9dcfceaccf25e47de773b9f364c9,0x519558576ccdd1e773d1c54714981231800670051e7a318678c166792fadb06030cf2b9e30a4747d51e8d1a342c588f415465740051cded7151eec547149a14d,0xa32917468d115ee824519f6b11c54714f2123db162c9cb1623588e69547151c52655d91b1538a765195])) (by decide +kernel)) (f8 n48d8_1 (G 2140 n48g (Y n48j 372 4096 [0x11e3bc87939a1f26aa3e9231446085dd4059289dd1392808bd11721900c27644e2a05e9355e0420b8409512e381082e102434b8807a0407a0b8a604042941020,0x127144e086445c9b936f3932554de726e4dbd1124544889bcde726de726de726bcdea5c9a037a972680de1ef439c89e113aaa46cd404f2a99349a01e30e8793a2,0x8c287450c88490da228945088829444a0d11421e3108794122814bc32223c60f1fb43c9cd116a22c42f485e51652288450089fd0f5e21d4438a91f854942a,0x8f1fc43c9d12f7e44aae19f8cb8a017e436886953fd947a2725fb4f18a4312ac11f9f2565fd820fbf9f49197e7dfcfbf9f7f3eff7fa07f7fa07e3e0860e7a,0x900a1e53689c5405c10578812ba5785c10188123a57900f49a040429410204281085023f253e36a8a417e416894a390ffc6290c4a2914bc44087dc3ca09140a,0x7f807a4d020214a081021fa1f8c1d0430a7152370a029f54c1546403291842a88510cca80b3514f229a526ab11808a50c5a29d451c8885444a0d415601f01012,0x356ad5ab5ba3aa8dca80a9d53564d26aa41cae1900cb8a69409bc6e541f8c622a65f9112252845055807c040087fd0f2a544e4a0f4f43f409617fe9e87e81242,0x7f40feff4023f481f9f7f3efe7dfcfbf8f8a1d145648ac5551c354d52b054d51948ca4abd55ab56ad5aabcbcbcbd48fab56a8fa6ad525954d5aa492a9ab56ad5,0xfe418a22538a9fc7a90f4aa4ad114d23e31e8ad57e446877d444a1d14321ff8f121e143cacd1402fc8610fea2b144eaac77e7c9697f638fb1124a5fedf63a9,0x1b86f51602ba918cccc54886330f1797860f88c44783c62f2f444406e525b5f6de329f99999006207ccccd9b03030302223a4ae2b74322311a447492386e915b2,0x8c662c14cccd1166ab5465311888f291970c922c2570f18cccc51a86330f29ab541b949717db78ca7e666640194fccccd9b03030301987650c662bf4cccd1166,0x484d0df22cb454c88350f222c2453a87af2f2f148a5e5e5e5e5edbc7d23d7a91e803d00790e21de4c8712eaf264388779321c496bc990ef2643bc9af2f330ed2,0x244887811602289556a93caa76fa6ad5aa814d5ab549795356a9262a6ad5ab56a8f69e3c7d10f183d7860f2bb43cae90f1f243a68b3115aaa47af523caa90f,0x1dbc653f3333200c40f9f020dca4bebe6666cd818181814a6fa465354652578a91f343a88b3915b2a6ad5aa54eaad5aa53ea91f4d5aa528a922a43268b2d1482,0x93024637e839f5fafd7ebf5faa31948c45999a2256ea2348c66662ab432e1bf459cae661e115a183c6333314b21852a865c3288b315ccc3c21943fc8ac913c2,0x189e313c68e28f199c68e313c62788de37968a391d8ec763a7341c283808b491439a0e4763b1d8ed35353531cd0729a9a9a9a98a594769a9a9a9a9a99f0333f5,0x33d45efe14a389b5a4ba33d471dba5d19ea38d1fcbbd4bbd47edde3a977a93d7653492d897746eff3120354752ecd68ea5dd1c5ee278c4f60f78d5ec2278c4f1,0xcdc4363d6ab2d6452aeaefbaba35736ae8e30582e28dfb8bf6edfb76538a7aedfb778c4f1ab7babab2a95757562071103054b9e4b82cf6347f1efe63f98d19e,0x43527e06a4a4a47a1a928c5c7f310d48b0351a4bba4d46214f24bd4cf0d9f45ec344f1899540d8bd930aa4a34946ace1cc4355c17182cf6250a6356731a38d1,0xd1d4a49ba86ba86ba9486a6ba86a97a853eb6e6a6b44d690d68cd7ba49bbaf735ec9896ebdd2126a9af69697bb4434d0d45ed8936ac3621aae0b48961a8d24d,0xea06fc7b99fa931a46f68e90e7d7ea8ff1186990df9f88c34c86fc99faa3a3f88e91186a42818a25d24d4bdba5edd2e936f34a067a1a8867b477436dc3510db7,0xa5d225bd0df85a6837e5f61a886461a8864b0df8961bf1e86fc9a1bf2fb0d443230d4432586fc4b0df9f81b5188c4a4623118854092d89f9a81b5037e7e6a06,0x18ea5bd4bd071ed12d3546fba28e8a5d14ba3a94da8f75341ca6d4a64bd42a151da6a6a2c4a27844cfd4991231bf41cfafd51d1fad199faa30c7031c4b4b4b4b,0x86a2fd35bb35c693135bb359ebb2a25b73535bba49ba989a86d40c6b8cd89e313298cdc66d592722937189e313c6278c4f199c51e3338a3c6278c4f146379c4b,0x1dd7b9af6f66bdac59bb44acd2b45ec0335e86c433d82ede7b6f8d26218a6e869b7de21a686c434f069af431cc5186a38df77de3b70c978a586dbe34435f78cd,0x3166ce9af673d593962c9cb166dd66ddb439af4aee9528568957b476e55615dbd1cf9c019c0135cf3535cf35599e54eb6e6a6b9e6a573cd68cd7b9d3775ee73d,0x270ad12a50afe232bf89657f12cafe7e15d4ecb1188c462310aa125b128f668fe6a15d42bf8f6f7d928f6f6f6f6f651ed2d2d2d2e8f668fe232b3257f188c4fc,0x4aad25b128d251fcd40da81bf1ee67b24ca91bda3a439f5faa3a34947f1186990df933f546207b2512fb296969696965689529d92856895fc2b44ad19a56895,0x1465664aa3ddeccddddd0c5431c4beca5a5d22586a254b51062a1a886461a92886a3343512b6343512b7d86a219186a2192c37e2586fcfc0da9d9625231188c4,0x95dd2bd9becacd2b34acd4655ed12a7269c2b44a9af64d4d4408813535353535352ac5b73535d435352ba854d4d66f677777b24cc9eeeee881102f66eeeecccd,0x3551c6a01c6a01ed0e4044f189bd4062807b3501364cd2404f64c4e26204a767adb7ecedf6e20440edefbbeca942a8c40a32b45eedcaa5edd2caedf6f34abd,0xc97b2817b25008046f500703764323c51e3494500f7b33c809eaa9552aa6deaa6deaa201ed5d5df78c9406c10080aa97680bb71ae35c69ab8d3571ae35c695a2,0xd54aa9551655459551008040201ea0100526a024d193d6a280aa97680bb71ae35c6e7b8dcf71ae35c695b2aa8e3500e3687202278c4dea031403d403d9a807b,0x4e679c9c5a28e530067005ee7bda6cfa6599e56ea3b4d4d9e573e986f9c37bd999cf51bd99fabdfaac59f5ecfd4028d00f51e28f10d3830faa403da49d3c809e,0x35649eb19a0ee671478cce2b524148f189e313c6278c4f189e313c4e3d8a3ec8e3d1bf41c5872721ca391d58b272c58f563d2b3bb2382a73decbd2af4aac2b1d,0x1c5014501471fc4ed1c6fbc7f11a768e2973d3d46ec1ddd94c41ddddd83bc753107777a9760ef1077760ee7aecae1790c1d83bbbd4bba20ee278c4c99d620ef1,0x19b8d59282c776671478cce2b524248f189e313c6278c4f189e313c53a3aab12d849dc51a76fbc6696ba398fe417c873c531f21cf4f790f14bc7c873c973de43,0xedf14bc76e192c36df10d3434dbef10d343637de34434d0d4710d3c1a6dd9add9ae26b486b8ea626a1b5031ae26b766b3d76578b6e6a6b7749bb13c6264d0b1,0x3a0e536a5325ea15ea8ed3535162517b33f57a8e6bd5868582d5ee81bf41cfafd51d1fad199faa30c3acb12d941b1461a8e363431cc6fbbee0bb79edbe3b7a4,0x3a06fd073ebf5faf67ebf54747f341cd07341c39a0e1c4b7a96f52d2e3af52d2fac97a0e203f101f93501f93501f97dd147452e8a5d1d47ba8f5894cf589d6d4,0x2576fb739a0e4deccdecdf6568959a568f6519538566959a6a6bd93535d435352ba854d4d4e68386a6a6a6a6a582b6e6a6b37b3bb33d97a8f75608cacc955abd,0x1a6cfa6599e588a3b4d4d9e573e8cd28b04716662ad4a68293338a231bf41cfaac588e8f668cc8051e82ba0aa32a728a3385519538736fb7ecedf6e97b7db954b,0xeef67740337f22e839151c538734454714e25ac8ec54b8b1d58b272c588d61c9a568c59b168f668cea256fb2b44a9ca255615a3a99f4d17522d300670051e79c,0x2562cd8bd9becacd2ab0acdd4cf358ba914d40338029dcf3535cf35599e58cb6e6a6b9e573e6eecccd4716662ad49b523dddd9c4d689a56eeea753a4a2b7562c,0x94b1af7389a914b1af7484a48a3dac58528d2517b0094beefb8a8d3b462a38a0ecb5d27475d4e2d54512d66de2a5c5dbac593962c4eacdb9c2b462a38b44acd,0x33962ca4950e686a3166c5a349467512a1a9291606a3a99f45b22ea45b1a019c010d9e781b1b9f635667966a7c22c6d8dcf0d9f466d8d997b4716662ad49bd23,0x868b3a929161ac5cf9c5a4a2806767804b392ccf00cd8af738a062c9998b33391c5473a90bc037e45461afb8a8e2cda41d8538b59144b58c5b22a5c57c2162c,0x1352cf5b735359bbbbb33f526c48c6fd073ebf5fafd7ebf5477dcea3391ceb1b1674e9c191c50d38b65450d16706dbc559390e94558b272c9b164ce2d4514345,0xa31bce6df6fb7db9cd0737774e6839bbba6a6a6a6a7341c35353535])) (by decide +kernel)))
  have e8 : 100 = n48d8.length:=by decide +kernel
  have f9:=S n48cfg (nx:=n48x8) q8 e8 rfl
  have q9 : L n48T 9 n48d9:=(f9 n48d9 (G 2140 n48g (Y n48j 372 4096 [0x7b5bda5a5f6b4df45ed37bdd17b6276b9bba39e86091ca27060d0bbaa231c97b7a3b74b18ea3e9e300a8a6fd435a26ba89be8ad56a2fa9ee6d1dbe6a6f7b5ad1,0x231cda1eeee8c02a22f4a6d19a2fea88c725d14b18ea3a89bf5137ea26fd44de9bf5137a5ea0bf218e4de9be8a6f6226fa29bdefb5bd8be2ed69bdefb5bd8bda,0x9cb1c3188a5d3ca6de3bb78edd3ee9e3928a4d174534a0bba1765489435a635a6a46915aad4625149a536f9b48945a9417942f086110c0a4b18e4b18e4b18e4b,0x8c32387062d5d3e3b1dba7d35234c5298e1ca6a469a918ed30c52ba7d2348d35234d48d2250a14188452912870e0c3a299378ec74a5225291288774d4c50e1c,0x28c7451c394474d1c3944e0df1d4b39476e9672897039469b50e5135d439456ab51bce51dbe68de7288c2a3870e1c18c4523b74f8e948e9c391d282f0863514,0x11bce681bce25c752e3a97a0e4da3368df77ddf6379ca297452e8ea536a536a68394da94c97a8322a3b4d4d45894670899fa8c824637e839f5faa3a3f5a333f5,0x232aa3b4d4d4d4d4d4d7844cfd4651231bf41cfafd7ebf5fafd51d8e3870e0df1d3837edce0de38c87151c38378eba9a70e0df4c706f353837ad56a378dfb7cd,0x76fbb7dedf76fb3870e1aeedf66bbb7dcdddbee6eedf630a8e1c1bce1c7b1d8ebd38734474e3d179432c9e9cd0723b1d8ec75ed3533d38734531ca6a6a6a6a6,0xedce1cdbcd17a5bbbb7ddf77d9c39bbbbba6a6a6a6a6a70e1a9a9a9a9a9a8cd2db9a9aeeeeeeee8cca9bba70e0cc29bbbbbbbbbbbba396b76fb1d45bb7d970dd,0x26a6a6a6a33eb6e6a6bbbbbbbba33ca6eeee8cea9bbbbbbbbbbbbbe9fba38ea69c9a726eeede6eeedf777774d66ee9acddddddddddd3830c8e0cdadbedf6fb7,0x491cdf37a6cde9b371a64b55aad56ab5dbd6ab55ac763ab55aad56ab55ad3532d5e9428f76fb7dbedf6fb7dbeddb43dddddddddddddd353535353535353535,0x15aad56ab55aad56ab55aad4e0c3a38356a3a48c74918e92270e1231d19d42f686b10d52198470e0d4a2463b1d2469b37a6cde9b37387337a6cde9b378ed30d42,0x2488cf217c436486bd0cca190436286b91224892248e6f9be6f9be6f9be6f9be6f9be6f9be6e35a891cdf37cdf37cdf37dbd6ab51a54b55aad56ab55aad56ab5,0x11a442ea86f50db21a3431e86ed0daa1a2432e86e50da2dbf6f40dbc6b5206dfb7a06de3509036f40dbd036f40dbd006510c421b34360891244912449124491,0x12e1a86ba85c289707b2a8f635c8aa1707b38f63528aa3da5a5954a2f6f7466d15abdcd7b5ad17b62154195431486fd0dd219f42fc86f90dc219a432286f10dba,0x19b4774e513934e25d14ba234286810bbaa23aa870d0e0aa3377480a97b7a3b74b202d138728ea170d42e1a8735298b86a1704bd41b744052e05c28b1289ad1,0x2c4a26b47d3f50d753d3e8fa7bdbd7b1af4f7d3dedebd8d527af69696f68bdbdd19b456af735ed6b45ed88f4e0c5a3838492c80a964054b38971d9a2fea88e22,0x944bf046e8c02a2390a6eed19b452e8a5d19bba3388a1ca270a0e0aa3e084bdbd1dba5f8228a6f1805475317a8f750a6a7a7fa7ea7a7a5ea0dc2f047a7fa7d1,0xd358e8ed30dd23a7d8eb1d4d63a9ac758e7bd61b04f6c750e38706ad3ddbec74d7ab57b35ead469d2d5ed0e7b439ed0e7b439ed0e7b43bac50a3d4bab25bd4b,0x18e9d3ce1c3a7c776ef4e9f56dbc74e9fd6181439a9e8cda38707094d7a32686494d1cc43829e9d3e3b1d3a7bdc5d33da6b1c70e58ea6357b63b166b4d639ed8e,0x11bcd4e1cd070d4d4d4d4d46f16dcd4d66eeeeccfd46c523dbce4d46378deb5393518dfa0e7d7ebf5fafd7ea8ce1c18c4507391c3870e1ca44631147b568ebd,0x19bbbbbba364a6eeee8d629bbbbbbbbbbbbbba378c7238378e921bc6f38706fdbedf6fb7db9c1bc6fdb9c39a0e6eee9c9a70e1c1bce4d39bbba6a6a6a6a6a706f,0x66eeeeede6edf6fb7dbedf6fb7dbcddddddd1c85bbbbba388a6eeeeede69acddddd359a6a6a6a6a6a6a6a6a6a6a6a6a6a37cb6e6a6bbbba6b376f9bbbbbbab5,0x27341ca6a6a6a6a61bf51da6a6a6a6a6a6dbce4d46378deb538b546f8199fa8d9a4637e839f5fafd7ebf5faa39a9be69c9bba7268e829a32c86350eb21cd5b7,0x9c38378de70e0e7238709139b738378de4488e474e4763b1d8e9cd07269c1bc6f1ca470a0c221d6450e68391d8ec763b9b9c3538378de3808e531ca6a6a6a6,0x27291])) (by decide +kernel))
  have e9 : 15 = n48d9.length:=by decide +kernel
  have f10:=S n48cfg (nx:=n48x9) q9 e9 rfl
  have q10 : L n48T 10 n48d10:=(f10 n48d10 (U 512 56 [0xba606fd78bb602fb020d86e041a0c068301a0c06830180d060361abe40830180d06034180c0602418bd848301809062f4120d84836120c04830120d0483412,0x177bae0afe1b8106e041b8106e0579]) (by decide +kernel))
  exact hh4 n48B q10 (by decide +kernel)

def raw : Nat:=12586096410034761968
def wit : Circuit:=⟨[⟨.and,[3,1]⟩,⟨.and,[6,4]⟩,⟨.or,[7,5]⟩,⟨.and,[4,2]⟩,⟨.and,[5,0]⟩,⟨.not,[8]⟩,⟨.not,[9]⟩,⟨.and,[12,6]⟩,⟨.and,[10,4]⟩,⟨.or,[14,13]⟩,⟨.and,[15,8]⟩,⟨.and,[11,2]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh72 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=n48T) (V:=13) (p0:=4) (p1:=36) (p2:=46) (p3:=62)
    (by decide +kernel) (by decide +kernel) n48B n48L h hlt
end PEqualNP.Outside.V_meta_128489__k13

theorem PEqualNP.Outside.V_meta_128489__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586096410034761968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586096410034761968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128489__k13.upper, PEqualNP.Outside.V_meta_128489__k13.lower⟩
