import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128471__k13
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
def Wd : Index Nat:=(IB 197 (IB 98 (IB 49 (IB 24 (IB 12 (IB 6 (IL [0xa0a0a0a,0xe0e0e0e,0xf000f00,0x22222222,0x30303030,0x32323232]) (IL [0x33003300,0x8a8a8a8a,0xaaaaaaaa,0xcececece,0xcf00cf00,0xcfcccfcc])) (IB 6 (IL [0xeeeeeeee,0xf000f000,0xf0f0f0f0,0xf2f2f2f2,0xf3f0f3f0,0xfafafafa]) (IL [0xfcfcfcfc,0xff00ff00,0xaaaa0000aaaa,0xcccc0000cccc,0xddcc0000ddcc,0xf0f00000f0f0]))) (IB 12 (IB 6 (IL [0xfafa0000fafa,0xfcfc0000fcfc,0xff000000ff00,0xffaa0000ffaa,0xffcc0000ffcc,0xfff00000fff0]) (IL [0xc000c000c000c,0xf0000000f0000,0x22002200220022,0x32003200320032,0xaa00aa00aa00aa,0xae00ae00ae00ae])) (IB 6 (IL [0xba00ba00ba00ba,0xcc00cc00cc00cc,0xec00ec00ec00ec,0xee00ee00ee00ee,0xf000f000f000f0,0xfa00fa00fa00fa]) (IL [0xfc00fc00fc00fc,0xff000000ff0000,0xff00aa00ff00aa,0xff00f000ff00f0,0xff00ff00cc00cc,0x202020202020202,0x2aa02aa02aa02aa])))) (IB 24 (IB 12 (IB 6 (IL [0x300030003000300,0x303000003030202,0x303020203030202,0x3cc03cc03cc03cc,0x808080808080808,0xa0a0a0a0a0a0a0a]) (IL [0xa0aaaaa0a0aaaaa,0xa2a0a2a0a2a0a2a,0xaaa0aaa0aaa0aaa,0xace0ace0ace0ace,0xc0c0c0c0c0c0c0c,0xc0c0c0c0e0e0e0e])) (IB 6 (IL [0xc0c0c0c0f0c0f0c,0xc0c0e0e0c0c0e0e,0xe0a0e0a0e0a0e0a,0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf00ff000f00ff00]) (IL [0xf020f020f020f02,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0e0f0e0f0e0f0e,0xf0f00000f0f0000,0xf0f0a0a0f0f0a0a]))) (IB 12 (IB 6 (IL [0xf0f0c0c0f0f0c0c,0xf0f0f000f0f0f00,0xf0f0f0f03000300,0xf0f0f0f0a0a0a0a,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0000]) (IL [0xf0ff0f00f0ff0f0,0xfff0fff0ccc0ccc,0x1010101010101010,0x1030103010301030,0x10ba10ba10ba10ba,0x10fe10fe10fe10fe])) (IB 6 (IL [0x1100110011001100,0x1110111011101110,0x11aa11aa11aa11aa,0x11ee11ee11ee11ee,0x2222222222222222,0x22a222a222a222a2]) (IL [0x22aa22aa22aa22aa,0x2300230023002300,0x2322232223222322,0x23dc23dc23dc23dc,0x2a2a2a2a2a2a2a2a,0x2f222f222f222f22,0x3010301030103010]))))) (IB 49 (IB 24 (IB 12 (IB 6 (IL [0x3030202030302020,0x3030303030303030,0x3030303032323232,0x3030303033303330,0x3032303230323032,0x30ba30ba30ba30ba]) (IL [0x30fe30fe30fe30fe,0x3200320032003200,0x3230323032303230,0x3232323232323232,0x3272327232723272,0x32fa32fa32fa32fa])) (IB 6 (IL [0x3300330033003300,0x3302330233023302,0x3322332233223322,0x3330333033303330,0x3332333233323332,0x3333000033330000]) (IL [0x3333222233332222,0x3333303033333030,0x3333330033333300,0x3333333303000300,0x3333333322222222,0x3333333330003000]))) (IB 12 (IB 6 (IL [0x3333333330303030,0x3333333333330000,0x3366336633663366,0x33aa33aa33aa33aa,0x3b0a3b0a3b0a3b0a,0x3c3c3c3c3c3c3c3c]) (IL [0x4444444444444444,0x4500450045004500,0x4c4c4c4c4c4c4c4c,0x5050505050505050,0x5454545454545454,0x5500550055005500])) (IB 6 (IL [0x5544554455445544,0x5550555055505550,0x5554555455545554,0x5555505055555050,0x5555550055555500,0x5555555544444444]) (IL [0x5555555550505050,0x5555555554545454,0x5555555574747474,0x5f005f005f005f00,0x5f4c5f4c5f4c5f4c,0x5f5f5f5f4c4c4c4c,0x7676767676767676])))) (IB 25 (IB 12 (IB 6 (IL [0x7766776677667766,0x7770777077707770,0x8080808080808080,0x8888888888888888,0x888888888a8a8a8a,0x8a8a8a8a8a8a8a8a]) (IL [0x8f888f888f888f88,0x9898989898989898,0x9988998899889988,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a2a2a2a2,0xa8a8a8a8a8a8a8a8])) (IB 6 (IL [0xa8fca8fca8fca8fc,0xaa00aa00aa00aa00,0xaa00aa00ab00ab00,0xaa00aa00af00af00,0xaa00aa00bb00bb00,0xaa0aaa0aaa0aaa0a]) (IL [0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0,0xaaa8aaa8aaa8aaa8,0xaaaaa0a0aaaaa0a0,0xaaaaaa00aaaaaa00,0xaaaaaaaa0a0a0a0a]))) (IB 12 (IB 6 (IL [0xaaaaaaaa88888888,0xaaaaaaaa8a8a8a8a,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaa8a8a8a8,0xaaaaaaaaaaaaaaaa,0xaaaaaaaababababa]) (IL [0xaaaaaaaafafafafa,0xaaeeaaeeaaeeaaee,0xaafeaafeaafeaafe,0xab54ab54ab54ab54,0xae0cae0cae0cae0c,0xaeaeaeaeaeaeaeae])) (IB 6 (IL [0xaf00af00af00af00,0xafaaafaaafaaafaa,0xafafafaf8c8c8c8c,0xafafafafaeaeaeae,0xb0b0b0b0b0b0b0b0,0xba00ba00ba00ba00]) (IL [0xba30ba30ba30ba30,0xbabababababababa,0xbb00bb00bb00bb00,0xbb88bb88bb88bb88,0xbbaabbaabbaabbaa,0xbbb0bbb0bbb0bbb0,0xbbbabbbabbbabbba])))))) (IB 99 (IB 49 (IB 24 (IB 12 (IB 6 (IL [0xbbbbbbbbbabababa,0xbcbcbcbcbcbcbcbc,0xc0c0c0c0c0c0c0c0,0xc0f0c0f0c0f0c0f0,0xc8c8c8c8c8c8c8c8,0xc8c8fafac8c8fafa]) (IL [0xcc00cc00cc00cc00,0xcc00cc00cf00cf00,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0])) (IB 6 (IL [0xcccccc00cccccc00,0xcccccccccccccccc,0xcccccccccfcccfcc,0xcccccccceeeeeeee,0xccccccccfcfcfcfc,0xccccccccffccffcc]) (IL [0xcccceeeecccceeee,0xccccfcfcccccfcfc,0xcceecceecceeccee,0xccfcccfcccfcccfc,0xccfeccfeccfeccfe,0xcd00cd00cd00cd00]))) (IB 12 (IB 6 (IL [0xcececececececece,0xcf00cf00cf00cf00,0xcfcccfcccfcccfcc,0xcfcf0000cfcf8a8a,0xcfcf8a8acfcf8a8a,0xcfcfcececfcfcece]) (IL [0xcfcfcfcfcececece,0xcfcfcfcfcfcfcccc,0xd0d0d0d0d0d0d0d0,0xdc00dc00dc00dc00,0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00])) (IB 6 (IL [0xddccddccddccddcc,0xe0e0e0e0e0e0e0e0,0xe0eee0eee0eee0ee,0xeaeaeaeaeaeaeaea,0xecececececececec,0xee00ee00ee00ee00]) (IL [0xee22ee22ee22ee22,0xeeaaeeaaeeaaeeaa,0xeecceecceecceecc,0xeee0eee0eee0eee0,0xeeeeeeee0e0e0e0e,0xeeeeeeeee0e0e0e0,0xeeeeeeeeeeeeeeee])))) (IB 25 (IB 12 (IB 6 (IL [0xefaaefaaefaaefaa,0xefeeefeeefeeefee,0xf000f000f000f000,0xf000f000f300f300,0xf010f010f010f010,0xf032f032f032f032]) (IL [0xf0c0f0c0f0c0f0c0,0xf0f00000f0f00000,0xf0f05050f0f05050,0xf0f0a0a0f0f0a0a0,0xf0f0f000f0f0f000,0xf0f0f0f000f000f0])) (IB 6 (IL [0xf0f0f0f050505050,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f3f0f3f0]) (IL [0xf0f0f0f0fafafafa,0xf0f0f0f0fff0fff0,0xf0f0fafaf0f0fafa,0xf0f2f0f2f0f2f0f2,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc,0xf0fef0fef0fef0fe]))) (IB 12 (IB 6 (IL [0xf0fff0f0f0fff0f0,0xf0fff0ffc0ccc0cc,0xf2f2f2f2f2f2f2f2,0xf3a2f3a2f3a2f3a2,0xf3c0f3c0f3c0f3c0,0xf3f0f3f0f3f0f3f0]) (IL [0xf3f3f0f0f3f3f0f0,0xf3f3f3f3f3f3f0f0,0xf4f4f4f4f4f4f4f4,0xf5c4f5c4f5c4f5c4,0xf5f0f5f0f5f0f5f0,0xf5f5f5f5c4c4c4c4])) (IB 6 (IL [0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00,0xfa32fa32fa32fa32,0xfa50fa50fa50fa50,0xfaaafaaafaaafaaa,0xfac8fac8fac8fac8]) (IL [0xfaf0faf0faf0faf0,0xfaf8faf8faf8faf8,0xfafa0000fafa0000,0xfafaaaaafafaaaaa,0xfafafafac8c8c8c8,0xfafafafafafafafa,0xfafefafefafefafe]))))) (IB 49 (IB 24 (IB 12 (IB 6 (IL [0xfc00fc00fc00fc00,0xfc30fc30fc30fc30,0xfc54fc54fc54fc54,0xfcccfcccfcccfccc,0xfcdcfcdcfcdcfcdc,0xfcfc0000fcfc0000]) (IL [0xfcfcfcfcfcfcfcfc,0xfe10fe10fe10fe10,0xfe32fe32fe32fe32,0xfeaafeaafeaafeaa,0xfeccfeccfeccfecc,0xfef0fef0fef0fef0])) (IB 6 (IL [0xfefafefafefafefa,0xfefcfefcfefcfefc,0xfefeccccfefecccc,0xfefefefefefefefe,0xff000f00ff000f00,0xff00aa00ff00aa00]) (IL [0xff00f000ff00f000,0xff00fc00ff00fc00,0xff00ff000f000f00,0xff00ff00cc00cc00,0xff00ff00cf00cf00,0xff00ff00f000f000]))) (IB 12 (IB 6 (IL [0xff00ff00fc00fc00,0xff00ff00ff000000,0xff00ff00ff00ff00,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0fff00ff0fff00]) (IL [0xff0fff0ffc0cfc0c,0xff22ff22ff22ff22,0xff30ff30ff30ff30,0xff32ff32ff32ff32,0xff44ff44ff44ff44,0xff54ff54ff54ff54])) (IB 6 (IL [0xff55ff55ff44ff44,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffaaffaaffaaffaa,0xffaeffaeffaeffae,0xffbaffbaffbaffba]) (IL [0xffc0ffc0ffc0ffc0,0xffc8ffc8ffc8ffc8,0xffccffcccfcccfcc,0xffccffccfcccfccc,0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff00000fff00000])))) (IB 25 (IB 12 (IB 6 (IL [0xfff0ff00fff0ff00,0xfff0fff0fcf0fcf0,0xfff0fff0fff0fff0,0xfff2fff2fff2fff2,0xfffafffafffafffa,0xfffcfffcfffcfffc]) (IL [0xffff0000ffff0000,0xffff0000ffffaaaa,0xffff0f00ffff0f00,0xffff3030ffff3030,0xffff5500ffff5500,0xffffa0a0ffffa0a0])) (IB 6 (IL [0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff000fffff000,0xfffff0f0fffff0f0,0xfffffcfcfffffcfc,0xffffff00ffffff00]) (IL [0xffffffaaffffffaa,0xfffffff0fffffff0,0xffffffff00000000,0xffffffff03000300,0xffffffff0a0a0a0a,0xffffffff0e0e0e0e,0xffffffff0f000f00]))) (IB 12 (IB 6 (IL [0xffffffff22222222,0xffffffff30303030,0xffffffff33003300,0xffffffff50505050,0xffffffff8a8a8a8a,0xffffffffa0a0a0a0]) (IL [0xffffffffaaaaaaaa,0xffffffffbabababa,0xffffffffc0f0c0f0,0xffffffffcccccccc,0xffffffffcececece,0xffffffffcf00cf00])) (IB 6 (IL [0xffffffffcfcccfcc,0xffffffffd0d0d0d0,0xffffffffdcdcdcdc,0xffffffffe0e0e0e0,0xffffffffecececec,0xffffffffeeeeeeee]) (IL [0xfffffffff000f000,0xfffffffff0f0f0f0,0xfffffffffafafafa,0xfffffffffc00fc00,0xfffffffffcccfccc,0xfffffffffcfcfcfc,0xffffffffffff0000])))))))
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
def n0w : Code:=(J (J (J (V 411) (V 54)) (J (V 176) (V 210))) (J (J (V 302) (V 395)) (J (J (V 59) (V 294)) (V 262))))
def n0d1:=F Wd 395 (Y n0w 411 512 [0x26e9c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 395 (Y n0w 411 512 [0x27abf4])
def n0x2:=(B n0d2)
def n0d3:=F Wd 395 ((U 512 56 [0x419a4b0]).take 3)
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
  exact hh4 n0B q3 (by decide +kernel)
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
def n1w : Code:=(J (J (V 176) (J (J (V 245) (V 396)) (V 395))) (J (V 262) (J (J (V 411) (J (V 99) (V 128))) (J (J (V 188) (V 199)) (J (V 210) (V 236))))))
def n1d1:=F Wd 395 (Y n1w 411 512 [0x2ff1c])
def n1x1:=(B n1d1)
def n1d2:=F Wd 395 (Y n1w 411 512 [0xa54dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 395 ((U 512 56 [0x419a4b0]).take 3)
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
  exact hh4 n1B q3 (by decide +kernel)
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
def n2w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n2d4:=F Wd 395 (Y n2w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4 : L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x23000440]) (by decide +kernel))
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
def n3w : Code:=(J (J (V 176) (V 210)) (J (V 262) (V 411)))
def n3d2:=F Wd 395 (Y n3w 411 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n3B q2 (by decide +kernel)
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
def n4w : Code:=(J (J (V 245) (J (V 176) (V 210))) (J (J (V 395) (J (V 89) (V 411))) (V 262)))
def n4d1:=F Wd 395 ((U 512 56 [0x20cf5]).take 2)
def n4x1:=(B n4d1)
def n4d2:=F Wd 395 (Y n4w 411 512 [0x70e23e5])
def n4x2:=(B n4d2)
def n4d3:=F Wd 395 ((U 512 56 [0x419a4b0]).take 3)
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
  exact hh4 n4B q3 (by decide +kernel)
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
def n5w : Code:=(J (J (V 210) (V 322)) (J (J (J (V 411) (V 395)) (V 176)) (J (V 262) (J (J (V 69) (V 110)) (J (V 335) (V 342))))))
def n5d3:=F Wd 395 (Y n5w 411 512 [0x18a7])
def n5x3:=(B n5d3)
def n5d4:=F Wd 395 (Y n5w 411 512 [0x5f327f32cccb7])
def n5x4:=(B n5d4)
def n5d5:=F Wd 395 (Y n5w 411 512 [0x665])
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
  exact hh4 n5B q5 (by decide +kernel)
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
def n6w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n6d4:=F Wd 395 (Y n6w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4 : L n6T 4 n6d4:=(f4 n6d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n6B q4 (by decide +kernel)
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
def n7w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n7d3:=F Wd 395 (Y n7w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n7B q3 (by decide +kernel)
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
def n8w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n8d4:=F Wd 395 (Y n8w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh4 n8B q4 (by decide +kernel)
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
def n9w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n9d4:=F Wd 395 (Y n9w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh4 n9B q4 (by decide +kernel)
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
def n10w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n10d4:=F Wd 395 (Y n10w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh4 n10B q4 (by decide +kernel)
def n11T:=0x3e003e003e003e
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n11C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 5 5 11 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n11d4:=F Wd 395 (Y n11w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh4 n11B q4 (by decide +kernel)
def n12T:=0x1e001e001e001e
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n12C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 5 4 12 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n12d4:=F Wd 395 (Y n12w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5:=by
  have f4:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 3) rfl rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh4 n12B q4 (by decide +kernel)
def n13T:=0x3dc03dc03dc03dc
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n1B n1L (by decide +kernel)) (zNil)))))
def n13C:=(BC (C 65536 7 2097152 24 [0x24011f00000a6144480220000020000080000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 7 7 9 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=(J (J (V 262) (V 322)) (J (J (V 210) (J (J (V 40) (V 65)) (J (V 248) (V 299)))) (J (V 176) (J (J (V 347) (V 397)) (J (V 411) (V 395))))))
def n13h : Code:=(J (V 0) (J (V 1) (J (J (J (V 3) (V 4)) (J (V 6) (V 5))) (J (V 2) (V 7)))))
def n13d3:=F Wd 395 ((U 512 56 [0xa14ae0cb0]).take 4)
def n13x3:=(B n13d3)
def n13d4:=F Wd 395 (Y n13w 411 512 [0x278bc34bfc175fc165])
def n13x4:=(B n13d4)
def n13d5:=F Wd 395 (Y n13w 411 512 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 6:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n13d4.length:=by decide +kernel
  have f5:=S n13cfg (nx:=n13x4) q4 e4 rfl
  have q5 : L n13T 5 n13d5:=(f5 n13d5 (Y n13h 7 16 [0x31eff5f3eaaaaa700710]) (by decide +kernel))
  exact hh4 n13B q5 (by decide +kernel)
def n14T:=0x7fa000007fa
def n14R : List Nat:=[0,1,2,3,4]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8),(4,1,17)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[1,0,3,4],false),(0xaa55aa55,5,[2,1,0,4],false),(0x3333,4,[3,0,2],true)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x64200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x87035) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86246) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zNil)))))))
def n14C:=(BC (C 65536 6 4194304 23 [0xa00002000000000018000040000080000]))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 6 9 23 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=(J (J (V 351) (V 411)) (J (J (V 176) (V 210)) (J (V 262) (V 322))))
def n14d6:=F Wd 395 (Y n14w 411 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 7:=by
  have f6:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 5) rfl rfl
  have q6 : L n14T 6 n14d6:=(f6 n14d6 (U 8 170 [0xb6db5255249200100800000101b75b91b492481000]) (by decide +kernel))
  exact hh4 n14B q6 (by decide +kernel)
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
def n15w : Code:=(J (J (V 262) (J (J (J (V 294) (V 397)) (J (V 411) (V 54))) (J (J (V 150) (V 245)) (J (V 396) (J (V 89) (V 95)))))) (J (J (J (J (J (V 99) (V 107)) (J (V 131) (V 156))) (J (J (V 158) (V 188)) (J (V 237) (V 273)))) (V 176)) (J (V 395) (V 210))))
def n15d2:=F Wd 395 (Y n15w 411 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n15x2:=(B n15d2)
def n15d3:=F Wd 395 (Y n15w 411 512 [0x11122deb3dc59e999e82cf5e67ba])
def n15x3:=(B n15d3)
def n15d4:=F Wd 395 ((U 512 56 [0x419a4b0]).take 3)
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
def n16T:=0x18a018a018a018a
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n15B n15L (by decide +kernel)) (zNil)))))
def n16C:=(BC (C 65536 5 2097152 24 [0x190043c00004000010000000000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 5 4 12 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=(J (J (V 262) (J (V 395) (J (V 34) (V 133)))) (J (J (J (J (V 112) (V 160)) (J (V 335) (V 411))) (V 176)) (J (V 210) (V 322))))
def n16h : Code:=(J (V 0) (J (V 1) (J (J (V 4) (J (V 2) (V 3))) (V 5))))
def n16d3:=F Wd 395 (Y n16w 411 512 [0x3ca143e6])
def n16x3:=(B n16d3)
def n16d4:=F Wd 395 (Y n16w 411 512 [0xa78eae3b15c77971d6])
def n16x4:=(B n16d4)
def n16d5:=F Wd 395 (Y n16w 411 512 [0xf1d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (Y n16h 5 16 [0x554006ebe3bf550]) (by decide +kernel))
  exact hh4 n16B q5 (by decide +kernel)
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
def n17w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n17d3:=F Wd 395 (Y n17w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n17B q3 (by decide +kernel)
def n18T:=0x2ea02ea02ea02ea
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  zNil
def n18C:=(BC [])
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 0 6 10 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n18d4:=F Wd 395 (Y n18w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 2 512 []) (by decide +kernel))
  exact hh4 n18B q4 (by decide +kernel)
def n19T:=0x1ac01ac01ac01ac
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x427) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zNil))))))
def n19C:=(IC 16 (BC (C 65536 16 4194304 23 [0x915049002244008490043299d04900410401160000044011e10021240084800004000018000000000010041])) (BC (C 65536 5 1048576 25 [0x10046a6345900459004724145])))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 21 5 11 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=(J (J (J (J (J (J (J (V 65) (V 68)) (J (V 136) (V 185))) (J (J (V 305) (V 311)) (J (V 350) (V 411)))) (V 347)) (V 395)) (J (V 262) (J (V 396) (V 210)))) (J (J (V 302) (J (J (V 294) (J (V 42) (V 296))) (J (J (V 399) (V 135)) (J (V 335) (V 398))))) (J (J (J (J (J (V 41) (V 49)) (J (V 132) (V 133))) (J (J (V 167) (V 281)) (J (V 349) (V 397)))) (V 176)) (V 322))))
def n19h : Code:=(J (J (J (J (J (J (J (V 11) (V 13)) (J (V 14) (V 16))) (J (J (V 19) (V 20)) (V 5))) (J (V 9) (V 15))) (J (V 0) (V 7))) (J (V 1) (V 2))) (J (V 21) (J (J (J (J (V 10) (V 18)) (J (J (V 6) (V 8)) (J (V 12) (V 17)))) (V 4)) (V 3))))
def n19d2:=F Wd 395 (Y n19w 411 512 [0x275b61b55])
def n19x2:=(B n19d2)
def n19d3:=F Wd 395 (Y n19w 411 512 [0xbbc967205467cb41d5b9a77239273948247bcb7376ce4a8e41b6570d59cd83])
def n19x3:=(B n19d3)
def n19d4:=F Wd 395 (Y n19w 411 512 [0xbbcaba472dc95981aeff7d03cf9d53472f367fdf4d7375d82e475c4e41bd7375d76ce55e39cab473aeb8139570e72ad59d7583])
def n19x4:=(B n19d4)
def n19d5:=F Wd 395 (Y n19w 411 512 [0x3ca6835dfef2aeb9d75e39d7580])
def n19x5:=(B n19d5)
def n19d6:=F Wd 395 ((U 512 56 [0xa1419a4b0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 7:=by
  have f2:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 1) rfl rfl
  have q2 : L n19T 2 n19d2:=(f2 n19d2 (U 16 128 [0xf]) (by decide +kernel))
  have e2 : 2 = n19d2.length:=by decide +kernel
  have f3:=S n19cfg (nx:=n19x2) q2 e2 rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 32 102 [0x3d9e73d6cf3c1f5]) (by decide +kernel))
  have e3 : 14 = n19d3.length:=by decide +kernel
  have f4:=S n19cfg (nx:=n19x3) q3 e3 rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 64 85 [0x28830c41177da6d981d3cf5601800226000c045c00382238d7c31008422601de1c27476c11c76874c91d92491c37981802d64965c40d5]) (by decide +kernel))
  have e4 : 21 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (Y n19h 21 64 [0x14ff6df78ee3bfe87c6e2eadaa153ca423c4a4c3e17874c3b0e576cb254a83cab0bbc4a5853c2ff9df82a5eba499b4e5b62dbe81d799e5b7dbfa1b6faf73cb3ee,0x575666637ff43fdfed292a8ca9229fa4ef]) (by decide +kernel))
  have e5 : 6 = n19d5.length:=by decide +kernel
  have f6:=S n19cfg (nx:=n19x5) q5 e5 rfl
  have q6 : L n19T 6 n19d6:=(f6 n19d6 (U 32 102 [0x2a3c8c842106426883b0701186e120481]) (by decide +kernel))
  exact hh4 n19B q6 (by decide +kernel)
def n20T:=0x25a025a025a025a
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n0B n0L (by decide +kernel)) (zNil))))))
def n20C:=(BC (C 65536 11 4194304 23 [0x1004724011a0000024011410044040084900414000018000000000080000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 11 5 11 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 322) (J (J (J (J (V 57) (V 65)) (J (V 143) (V 156))) (J (J (V 160) (V 248)) (J (V 294) (V 335)))) (V 395))) (J (J (V 176) (J (J (J (V 347) (V 397)) (J (V 398) (V 399))) (J (J (V 411) (V 54)) (J (V 131) (J (V 40) (V 41)))))) (J (V 210) (V 262))))
def n20h : Code:=(J (V 0) (J (J (J (V 3) (J (V 8) (J (V 4) (V 5)))) (V 1)) (J (J (J (J (V 6) (V 7)) (J (V 9) (V 10))) (V 2)) (V 11))))
def n20d3:=F Wd 395 (Y n20w 411 512 [0xf652c76161bb6eecfd])
def n20x3:=(B n20d3)
def n20d4:=F Wd 395 (Y n20w 411 512 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n20x4:=(B n20d4)
def n20d5:=F Wd 395 (Y n20w 411 512 [0x9d9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4 : 10 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (Y n20h 11 32 [0x16f5fa78f0a50bb9f877767977f0a]) (by decide +kernel))
  exact hh4 n20B q5 (by decide +kernel)
def n21T:=0x3ee03ee03ee03ee
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zNil)))
def n21C:=(BC (C 65536 4 1048576 25 [0x10047100440000080000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 4 8 8 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n21d4:=F Wd 395 (Y n21w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 5:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh4 n21B q4 (by decide +kernel)
def n22T:=0x2e002e002e002e
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  zNil
def n22C:=(BC [])
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 0 4 12 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n22d3:=F Wd 395 (Y n22w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 4:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n22B q3 (by decide +kernel)
def n23T:=0x3ea03ea03ea03ea
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x6420) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n23C:=(BC (C 65536 10 4194304 23 [0x4011c1004504010c10041040086000004000018000020000000000]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 10 7 9 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n23d5:=F Wd 395 (Y n23w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6:=by
  have f5:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 4) rfl rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact hh4 n23B q5 (by decide +kernel)
def n24T:=0xbc8fa000bc8fa
def n24R : List Nat:=[0,1,2,3,4]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,5,[0,2,4,3],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xff00ff,5,[1,2,0,4],true),(0x11111111,4,[2,4,3],false),(0xaa55aa55,7,[1,2,0,4],false)]
def n24z1 : List SliceD:=[(0xaaaa5555,6,[2,1,0,3],false),(0x330033,4,[4,0,2],true),(0xcc00cc,3,[0,2,4],false),(0xcccc3333,4,[0,2,1,3],false),(0xf00ff00f,6,[0,1,4,2],false)]
def n24Z : List SliceD:=(n24z0 ++ n24z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (zAppend (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x86240) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x83641) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x68402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x68052) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x90426) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n19B n19L (by decide +kernel)) (zNil))))))))) (show hh0 n24R n24T n24z1 from zCons (mkMap (m:=0x68256) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60412) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x68462) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x68852) n23B n23L (by decide +kernel)) (zNil)))))))
def n24C:=(IC 16 (BC (C 65536 16 8388608 22 [0x52008b240115000001100210200c604018808030810060c00000a000028000000000060000060000080000080000])) (IC 16 (BC (C 65536 16 8388608 22 [0x200d60a1da488034810069c200d2ea311488032810041b00001000002400003a6945748a8cea391708030b90045])) (BC (C 65536 1 2097152 24 [0x11006a]))))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[]],[1,3,4,5,6,7,11,14,15,16,17,19],[0,2,8,9,10,12,13,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 33 12 20 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=(J (J (J (V 262) (V 210)) (J (V 395) (J (J (J (V 71) (V 118)) (J (V 400) (J (V 73) (V 74)))) (J (J (J (V 115) (V 219)) (J (V 291) (V 325))) (J (J (V 358) (V 397)) (J (J (V 25) (V 29)) (J (V 31) (V 41)))))))) (J (J (J (V 176) (J (J (J (J (V 45) (V 107)) (J (V 202) (V 271))) (J (J (V 277) (V 301)) (J (V 302) (V 310)))) (J (V 362) (V 398)))) (V 322)) (J (J (V 294) (J (J (J (J (V 344) (V 364)) (V 43)) (V 347)) (J (J (V 360) (V 396)) (J (V 399) (J (V 411) (V 24)))))) (V 351))))
def n24h : Code:=(J (J (J (V 3) (J (J (J (J (V 29) (V 32)) (J (J (V 10) (V 14)) (J (V 19) (V 22)))) (J (J (J (V 23) (V 26)) (J (V 28) (V 30))) (V 15))) (J (V 12) (V 7)))) (V 33)) (J (J (J (J (J (V 4) (V 17)) (V 6)) (V 0)) (J (V 13) (V 5))) (J (V 2) (J (J (J (J (V 18) (V 24)) (J (J (V 31) (V 9)) (V 8))) (J (J (V 11) (V 21)) (J (J (V 16) (V 20)) (J (V 25) (V 27))))) (V 1)))))
def n24d3:=F Wd 395 (Y n24w 411 512 [0x7d67397ace6])
def n24x3:=(B n24d3)
def n24d4:=F Wd 395 (Y n24w 411 512 [0x1f7a4c2f4c4e5f7538bd11257a62dfac0ccbd39d97a71b2a6ba0cb819a5aa706fb])
def n24x4:=(B n24d4)
def n24d5:=F Wd 395 (Y n24w 411 512 [0x5df0b77f75e7da9e7d29e7dc910532b7a0665e988397a6244af441ecbd105b2f4e5b37ec1197a2084af4c4b6cf1065af4c4fe5e882fcbd106f97a209f2f4c4fb,0x16563de9def4d7088dfaede67d7cc5f])
def n24x5:=(B n24d5)
def n24d6:=F Wd 395 (Y n24w 411 512 [0x1f4c44cac6d63dddfaef3eb4882bd10472f441197a20cb])
def n24x6:=(B n24d6)
def n24d7:=F Wd 395 (Y n24w 411 512 [0x1f441])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 8:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 64 85 [0x22861]) (by decide +kernel))
  have e4 : 11 = n24d4.length:=by decide +kernel
  have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
  have q5 : L n24T 5 n24d5:=(f5 n24d5 (U 64 85 [0x254549cc90d8c320cac51e650204714108301a081a420c08818851667a7082082a0096486320d4a90c30124620130d132a4a1203]) (by decide +kernel))
  have e5 : 27 = n24d5.length:=by decide +kernel
  have f6:=S n24cfg (nx:=n24x5) q5 e5 rfl
  have q6 : L n24T 6 n24d6:=(f6 n24d6 (Y n24h 33 64 [0xc78e6eb1dc53ce7af5ffb7adb7ee5c80a28db7a2ebdebd6af29b6039e496d56994b97aa52f9d764b4b69e9bdbf13223b35b12246b93cf6ec66b9258dcf6fc4c8,0xed9736b9efbd7d84fdfd7f081244854ee524a2ddada62f4caabefc4fdfc8914eaff5bdae6d5b6fdebf72e40eaf7251db5ad1dee7178b7779bc7efe35dddde448,0x67b4eed261a79a65a74aa5555586184dd74005d33a99a329196d32c562b3766a335b1]) (by decide +kernel))
  have e6 : 9 = n24d6.length:=by decide +kernel
  have f7:=S n24cfg (nx:=n24x6) q6 e6 rfl
  have q7 : L n24T 7 n24d7:=(f7 n24d7 (U 64 85 [0x846a0688d9cd1c79468c19811815413419011031031831061040e91030430c1]) (by decide +kernel))
  exact hh4 n24B q7 (by decide +kernel)
def n25T:=0x2ce02ce02ce02ce
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil))
def n25C:=(BC (C 65536 1 2 512 [0x0]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 1 6 10 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n25d3:=F Wd 395 (Y n25w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 4:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3 : L n25T 3 n25d3:=(f3 n25d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n25B q3 (by decide +kernel)
def n26T:=0xefe00000efe
def n26R : List Nat:=[0,1,2,3,4]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x86420) n22B n22L (by decide +kernel)) (zNil))
def n26C:=(BC (C 65536 1 2 512 [0x0]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 1 10 22 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (V 351) (V 411)) (J (J (V 176) (V 210)) (J (V 262) (V 322))))
def n26d4:=F Wd 395 (Y n26w 411 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n26B q4 (by decide +kernel)
def n27T:=0x2eeeee002eeeee
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,18,22),(3,17,25),(4,6,22)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  zNil
def n27C:=(BC [])
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21],[0,4,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 0 16 16 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=(J (J (V 351) (V 411)) (J (J (V 176) (V 210)) (J (V 262) (V 322))))
def n27d4:=F Wd 395 (Y n27w 411 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 2 512 []) (by decide +kernel))
  exact hh4 n27B q4 (by decide +kernel)
def n28T:=0x6000600060006
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zNil))
def n28C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 5 2 14 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n28d4:=F Wd 395 (Y n28w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh4 n28B q4 (by decide +kernel)
def n29T:=0x666066606660666
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x6142) n0B n0L (by decide +kernel)) (zNil))
def n29C:=(BC (C 65536 1 2 512 [0x0]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 1 6 10 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n29d4:=F Wd 395 (Y n29w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 5:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4 : L n29T 4 n29d4:=(f4 n29d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n29B q4 (by decide +kernel)
def n30T:=0x1ae01ae01ae01ae
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n4B n4L (by decide +kernel)) (zNil))))
def n30C:=(BC (C 65536 3 2097152 24 [0x4000010000000000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 3 6 10 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n30d5:=F Wd 395 (Y n30w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6:=by
  have f5:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 4) rfl rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (U 4 256 [0xaa5556500000000]) (by decide +kernel))
  exact hh4 n30B q5 (by decide +kernel)
def n31T:=0x7f007f007f007f0
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x6241) n1B n1L (by decide +kernel)) (zNil))
def n31C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 5 7 9 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n31d4:=F Wd 395 (Y n31w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh4 n31B q4 (by decide +kernel)
def n32T:=0x1fbfaa001fbfaa
def n32R : List Nat:=[0,1,2,3,4]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,10,14),(3,0,8),(4,0,16)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0x55555555,5,[3,4,1,2],false),(0x33333333,6,[2,3,0,4],true),(0xcccccccc,6,[0,3,2,4],false),(0x3030303,4,[4,0,3],true),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,5,[1,4,2,0],true),(0x44444444,4,[3,4,2],false),(0x50505050,4,[3,4,1],false)]
def n32z1 : List SliceD:=[(0xaaaa5555,6,[3,1,0,2],false),(0xc0c0c0c,4,[4,0,3],true),(0x330033,4,[0,2,4],true),(0xcc00cc,3,[0,4,2],false),(0xcccc3333,5,[0,3,2,1],false),(0xf00ff00f,5,[1,4,0,2],true),(0xf0f00f0f,5,[0,3,1,2],false)]
def n32Z : List SliceD:=(n32z0 ++ n32z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (zAppend (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x42860) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x94306) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x27004) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x50728) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x42610) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42160) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n32R n32T n32z1 from zCons (mkMap (m:=0x62846) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x27014) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60503) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40612) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84682) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x49926) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x84862) n10B n10L (by decide +kernel)) (zNil)))))))))
def n32C:=(IC 16 (BC (C 65536 16 8388608 22 [0x2200ca60000100000110061800001a0000280000080000200001c0000140000600000700000c0000000000580000])) (BC (C 65536 5 8388608 22 [0x1100674200cea4011a40000210065])))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,15,16,17,18,19,20],[0,2,4,6,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 21 16 16 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=(J (J (J (J (J (V 411) (V 27)) (J (V 357) (V 399))) (V 176)) (J (V 322) (J (J (J (V 44) (V 138)) (J (V 256) (V 363))) (J (J (V 397) (V 400)) (V 43))))) (J (J (V 210) (V 262)) (J (V 351) (J (V 395) (J (V 335) (V 362))))))
def n32h : Code:=(J (J (V 1) (J (V 21) (J (V 14) (J (J (J (V 18) (V 20)) (V 4)) (V 13))))) (J (J (V 3) (V 0)) (J (J (V 5) (J (V 11) (J (V 19) (V 6)))) (J (V 2) (J (J (V 16) (J (V 10) (V 15))) (J (J (J (V 7) (V 8)) (J (V 12) (V 17))) (V 9)))))))
def n32d4:=F Wd 395 (Y n32w 411 512 [0xd33d0])
def n32x4:=(B n32d4)
def n32d5:=F Wd 395 (Y n32w 411 512 [0xa1bd52fb354efb4b18ed532676a9833fde1be99e76a990])
def n32x5:=(B n32d5)
def n32d6:=F Wd 395 (Y n32w 411 512 [0x1fdc8786f54c76a99e])
def n32x6:=(B n32d6)
def n32d7:=F Wd 395 (Y n32w 411 512 [0xb54c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 8:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n32d4.length:=by decide +kernel
  have f5:=S n32cfg (nx:=n32x4) q4 e4 rfl
  have q5 : L n32T 5 n32d5:=(f5 n32d5 (U 32 102 [0xcc024a2e03815486a1]) (by decide +kernel))
  have e5 : 8 = n32d5.length:=by decide +kernel
  have f6:=S n32cfg (nx:=n32x5) q5 e5 rfl
  have q6 : L n32T 6 n32d6:=(f6 n32d6 (Y n32h 21 32 [0x6ea9d279ecb691efbedd5bf63cfca368ff78615daa7b26dd5dcac580711017dc5d56d2ec8c0af24cd7aee4e2b69427ee01dbaadb6765fceb4ee9becaf6b585ac,0x6dba3]) (by decide +kernel))
  have e6 : 4 = n32d6.length:=by decide +kernel
  have f7:=S n32cfg (nx:=n32x6) q6 e6 rfl
  have q7 : L n32T 7 n32d7:=(f7 n32d7 (U 32 102 [0xa97051b46d2b4651384e2b845688626b561b84a1b04611850209c41]) (by decide +kernel))
  exact hh4 n32B q7 (by decide +kernel)
def n33T:=0x198019801980198
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x5555,4,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xf0f,5,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x4260) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x527) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zNil)))))))
def n33C:=(IC 32 (IC 16 (BC (C 65536 16 4194304 23 [0x8401162634524010424541291506000004400849004240000190045040115800002000001004204010400000])) (BC (C 65536 16 4194304 23 [0x4401021002109051510020488086900224884828000004011a9002309190a90021499d049004544010590041]))) (IC 16 (BC (C 65536 16 4194304 23 [0x6919051004544008926a2249a88d2692349a4891004764010824246690915a454229051626b2184008d26345])) (BC (C 65536 13 4194304 23 [0x1100464995012614444010d10023840119a41462401192604549891190046490d0910042]))))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[],[0]],[3,4,7,8],[0,1,2,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 61 4 12 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=(J (J (J (J (V 398) (V 342)) (J (J (J (J (J (V 306) (J (V 32) (V 36))) (J (J (V 37) (V 125)) (J (V 154) (V 189)))) (J (J (J (V 192) (V 220)) (J (V 270) (V 286))) (J (V 81) (V 134)))) (V 302)) (V 397))) (J (J (J (V 294) (J (J (J (V 304) (V 330)) (J (J (V 303) (V 34)) (V 85))) (V 311))) (J (V 335) (J (J (V 150) (V 327)) (J (J (V 112) (V 194)) (J (V 231) (V 329)))))) (J (V 395) (V 176)))) (J (J (J (J (J (J (J (V 347) (J (V 39) (V 113))) (J (J (V 166) (V 179)) (J (V 183) (V 201)))) (J (J (J (V 239) (V 284)) (V 333)) (J (V 99) (V 238)))) (V 245)) (V 411)) (J (V 396) (V 262))) (J (J (J (J (J (J (J (V 41) (V 89)) (J (V 160) (V 203))) (V 343)) (J (J (J (V 233) (V 285)) (V 400)) (V 191))) (J (V 399) (J (V 110) (J (V 107) (J (V 240) (V 241)))))) (V 210)) (V 322))))
def n33h : Code:=(J (J (J (J (V 10) (J (J (V 12) (J (J (V 32) (J (V 59) (J (V 28) (V 42)))) (V 29))) (V 13))) (V 4)) (J (J (V 2) (J (J (J (J (J (J (V 43) (V 51)) (V 34)) (V 36)) (V 9)) (J (V 16) (V 17))) (J (V 23) (J (V 39) (J (V 50) (V 40)))))) (J (J (J (V 15) (J (J (V 48) (J (V 31) (V 35))) (J (J (J (V 22) (V 38)) (J (V 55) (J (V 47) (V 49)))) (J (J (J (V 52) (V 54)) (J (V 58) (J (V 26) (V 27)))) (V 25))))) (J (J (V 33) (V 30)) (J (J (V 45) (J (J (J (J (V 37) (V 44)) (J (V 56) (V 60))) (V 24)) (V 41))) (V 14)))) (V 3)))) (J (V 61) (J (J (J (V 7) (V 1)) (J (J (V 6) (J (J (V 8) (V 11)) (J (V 19) (J (J (V 53) (V 57)) (V 20))))) (J (V 5) (J (J (V 21) (V 46)) (V 18))))) (V 0))))
def n33d1:=F Wd 395 ((U 512 56 [0x29b2f]).take 2)
def n33x1:=(B n33d1)
def n33d2:=F Wd 395 (Y n33w 411 512 [0x5be8115424b6b59e6fc2c46e5234df249cb711f25a484b6b1ae3e21d369382b6b1b365092ab059b944736be2f4b762693444a72ca10ad0f0b2350e4816c67584,0xa84994251])
def n33x2:=(B n33d2)
def n33d3_0:=F Wd 395 (Y n33w 411 512 [0x155e35be40ce11a323e4b1964522b0c232ca9c8b3c8ed62f1ac6b05629c8b95e0b83978d9ac5e08342c19b9ac458562397a4c8bf222549b826492f8432de9c884,0xb6c6caf2df4d15a5bdf1525bc6ca72d43e2bc43cbf84d2f35a4c8d14e1a4b45162963096547e73e92d45774aabce66e6036a1d8ac65914cf2c9cef5cbf234816,0x1f1424aabe7e3a5fae66e6df57c6996f7c6896f1b58be5be666796b5c74b6b99b0b7a722fc6ce06db7c589])
def n33d3_1:=F Wd 395 (Y n33w 411 512 [0x1c56daaaf8db2caf66c96578afcf349ce2cfaf3557d62be77b4e2a496aaecf95562858adc1af167bba5f1c6bc133896779e76dce2b079eeb041a024e5fc92973,0x18b11bec5332d0fe4be6739d4915faf2934df629396f9f2cfb1494b280582dba237de3e4b5adcf8f8e52d6b7b02ca0f9ef1ac96e7c7c74c2d25acaa6f99b2b142,0x1f359c8b5f4ad466f88bdea83cd0fd163bd105bd046be533c9e96fb14dcb7])
def n33d3_2:=F Wd 395 (Y n33w 411 512 [0xc595b110b50ec785a3c71b71258a5ce4308b5458f914954aaa92995e259e47158cb857e59e2f223592c86125f388de961e9cd2bca58a91e7d4873bee6d78263e,0xc2be4d43f2])
def n33d3:=(n33d3_0 ++ (n33d3_1 ++ n33d3_2))
def n33x3:=(I 64 (B n33d3_0) (I 64 (B n33d3_1) (B n33d3_2)))
def n33d4_0:=F Wd 395 (Y n33w 411 512 [0x3b7cbf6d0f2b09fdbe45100b4363794be66bc3883edb9af8de45f65f33615d8de92f8db22c6f0ee578ac06bf639e9c44a937107dbe5f7ce621968f4e5fb7c884,0xafd89a5dbe66bef98576fb497df32205bde3ec237dbe11cb4047d8afcb20238b205b9f20f40869c6c6d78af82bef1afdb60afdba0ac047a645372281e1b21449,0x893dbe42ca893dbe66bef9cc06d1b1cf907107520434d49fd0efa9be])
def n33d4_1:=F Wd 395 (Y n33w 411 512 [0x168f1c87c3f0df2f89a5f7da4c8d6b6f8872d6b6f97ec4d1065bec4d1025bebcec7f2df6f8752df5e76aadbc1afdbba1b4b7a58c25940ae2b584d42084d5b7c03,0x3c6196fb7c6096fb7c5d96ef57c5c9657a5afdbba5f78d7edae6563d397edf22f0f40fb68495fbd81557bcfccd8606df6f8ad2df2be5fb135a4dfe79fe77c529,0xfbe66e6def8d52def9ccd32def8cf2def8cd2caf1b58f1cff3cb410d3b5c3fcc388c1d121db3378aecf9cf775cb17c835f7dc8aa4f87be3a616ed99b])
def n33d4_2:=F Wd 395 (Y n33w 411 512 [0x78df2df20f1190b5a1deaf38b839ef1f336e1c41f6f8db2caf8ae2c57db5e1f20e20fb1c84d49fd27c3c843c43c92f387107dc1e7bc7cbef90b2bc3883ef3373,0xdac7a727a5bedf2665be58029c3e1f2d8afd8f09a6fb7c9496fb7c7e96527b7d44657de394b47de5fbc6b02cafb155715ac34e3ee7d8e7a07105a4fedf1d37db,0x30fedac7a7105a29914dc8a051276f906de81f6f93f2de91])
def n33d4_3:=F Wd 395 (Y n33w 411 512 [0x3f5d736bf6d892bf6d872be81c5774b1f5832a2016d891613a8ca6ae1f20f1bc6bed7d2bef1f1163eb057edada57d03edad257c9e438ae83cd1f6d512d1f6241,0x39c38a47909a8521c8f119c8f0c9c8f0b9cae4a6029c34e2d0434ea129fd7092107904879187894ee7d7bce7c83cce43a9239f5e539e6921c4f3cf9043de1c,0x1fb16fcac7d6ecac7d6ccac34d5f2c920869c275394e493fae1c10591e4539c5209])
def n33d4_4:=F Wd 395 (Y n33w 411 512 [0xfd8b47c961a7010af458f495cafa4a656292895e08258f17958f139d58f9647a6471647d8af9ace7a679ac87a6fcd7ec442b1b1e15f4cf4dcfb111ac7cf17ae,0x30a0a1])
def n33d4:=((n33d4_0 ++ n33d4_1) ++ (n33d4_2 ++ (n33d4_3 ++ n33d4_4)))
def n33x4:=(I 128 (I 64 (B n33d4_0) (B n33d4_1)) (I 64 (B n33d4_2) (I 64 (B n33d4_3) (B n33d4_4))))
def n33d5_0:=F Wd 395 (Y n33w 411 512 [0x4832df637c409657db58fb79f6f07cbf6f998da5b883edf00dbe87d8df205b8b38b73ec6d7d021301a38e9fa6df2edf335f7cc2bf6f8772bf6f8895268fb7c84,0x1e1c41f6f9cda13570f1be5f7c835f7c8595f7ccd85bed96e595f6d7d00068e3a7e9b7cbf6f99afbe6181b7d8df69378df3232bedf1125bec6f97edf1a5fb7d03,0x3ef1afdb5ccafdb60afdba0f347dbe20b7a0427e9b7c836f4be4f4b7d8a80fdbe34df6fb02caa3fb7c74de81c41e89f1687d8df336])
def n33d5_1:=F Wd 395 (Y n33w 411 512 [0x2a4f8b3c86738a439e3739e2339e19396821a75d9a301a38747146a4e853b49d0e78451ab8b73e41c4003470e8d547d3f927c5b1cfaf3cfb1e1b5fb774bb624e,0xc7a2c7a6ac7d8afdf9afcb213])
def n33d5:=(n33d5_0 ++ n33d5_1)
def n33x5:=(I 64 (B n33d5_0) (B n33d5_1))
def n33d6:=F Wd 395 (Y n33w 411 512 [0x3c58029ab8716e7d8df37dbe41b7dbe34df6f99b7be616fb7d036fb7c4196fb7c3696fb7d52])
def n33x6:=(B n33d6)
def n33d7:=F Wd 395 ((U 512 56 [0xa1419a4b0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 8:=by
  have f1:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 0) rfl rfl
  have q1 : L n33T 1 n33d1:=(f1 n33d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n33d1.length:=by decide +kernel
  have f2:=S n33cfg (nx:=n33x1) q1 e1 rfl
  have q2 : L n33T 2 n33d2:=(f2 n33d2 (U 64 85 [0x14f543159158d5f7d]) (by decide +kernel))
  have e2 : 26 = n33d2.length:=by decide +kernel
  have f3:=S n33cfg (nx:=n33x2) q2 e2 rfl
  have q3 : L n33T 3 n33d3:=(A (f3 n33d3_0 (U 128 73 [0x292b3248cce824938259fc01a35f96a144ac2168cabe18fa8147b778253a8b79d19b4e9d4c3110b4c9250b4c2ca9d8d145c41c54e9db504a8c1c2d154d99d068,0x4a8b2a4f654]) (by decide +kernel)) (A (f3 n33d3_1 (U 128 73 [0x75dd083242a208a4f185a785031e246468d1c59c39ecb17311829a9a50d1c2db0b162e24717591c88cbe2af1c2ea482b4ca95]) (by decide +kernel)) (f3 n33d3_2 (U 128 73 [0xb1851f402efcb8e1d5875354933e71830636aa886661874a20418c60c41946501612a29]) (by decide +kernel))))
  have e3 : 155 = n33d3.length:=by decide +kernel
  have f4:=S n33cfg (nx:=n33x3) q3 e3 rfl
  have q4 : L n33T 4 n33d4:=(A (A (f4 n33d4_0 (Y n33h 61 512 [0x91111d74465d721b323b24374139e3aa76494efd9d120adb46e4829099ce0891ad8ad04d5d2a312a880b7ef90123dba97a2cbe3e4b41a3d59edd963d67494505,0x78866ba3468208ac41556725c51114514829bd5b48755963ae59a1310282224748a92d252d8c9d5a5423344654e92d6daf64b484e3ec88f622a487b4dd24122,0xcedaba98cd1218a2b314515b6eceb6db631558a8a8a292544accce6536cacca4b5cd94521a5379b25231412a824949c94f5115515311359c744c48d1a0acc568,0xb65d5f096560b89bdd53638fbdde385b5ecc2ca5e7ccaf6b6fedea91dd37a5a5ea9b12ba58464ebc06c84c51598a2a3cdb6ddc16f8155e4b4809592aa515d12a,0x3d9a2aecd0bec30ad42fa6046c20d2c175]) (by decide +kernel)) (f4 n33d4_1 (Y n33h 61 512 [0x2d650c56c09159a160a674d091a9198a7e659a5dccdc48299deb25b9a787aec61ad30d5ab195ac645d14e739aa31a60557ea86abab1950cabc2f0dcfe17d157,0x1c17ac8ac2d7d2c1350410e291599edd96715b9d2511961539ccae7186738db234c51b3bd9648276704e4b5f636a5da14c86c699d69689169aa08a73222125b4d,0x12db35d816b393eebe94e65588b4e2d888a7545aea4fbe6baf275f685dbc5077ca24ecefd9cd6b6b6b6b50a9e5ae4f7ec940ce7547f6bfde4ddf7baca82c49c1,0x38c115244245a7088f0a192363a2754888ec94c8bb76229c22eef6a8888696d348b114e111cdf6453db11585]) (by decide +kernel))) (A (f4 n33d4_2 (Y n33h 61 512 [0x9b2fdc608a78ed308e491e8f9ed8edd918f64138c255c211693842b116a4d7a88a524bd1443a32eddb090488f63bec778c76ec817b763cb217dec47622584664,0xa6582bf7223da8d7b55a31ed568e522aa546c60516aa1ad8a29541fb7624b382284874f8ce73f9ff624259e9c20924b3aa60f2a453c2f5db049048a708bb2192,0x41a8d6abc36ad7769b0b9d3db57ff6b6bfed733d2d431e31cd6bed7fb12d2e7637b35ec49c9bbec4a4ba8b8ec494e09579c60619368c984a657056309a60a1f,0x3a346820892b42668c753ae66f4e1f7115cc820895ab2796558be629b59562ab67ebf5ccdaab958aad5bf32a9f59a1f32c16a3eb6e0a97fbf6d34a854eb4d7b,0x15c3415709128482264972764ce8d1a286d11226ccd5]) (by decide +kernel)) (A (f4 n33d4_3 (Y n33h 61 512 [0xa0569a6b8fca01c630d0c0534d0c7f780a2cac093969aa470ba6eb4f3822896deb29911165da4535e244588897492f5aea432c9a97e7e66dd1e7056565782db,0x386e3fde5b6596a57df51beda0ce9ecf674aaedb47aea39639bf761ebd91115cca6b04a6456af4a2b92b42256578422566c592f6c4ec8c2a7837a51a28d1758d,0x33fe5b7cbeed4a4ac57633c61bb5bd436de1b2dbc141edda9c2fd8f56c66864b2db2c7376c630587a9cdd27b6958095e30ca70f58b430b]) (by decide +kernel)) (f4 n33d4_4 (Y n33h 61 512 [0x660cb99ce6a896bf8e5af34bdaaf64b095b7e35b8ebeac3ad5b456d124646b215b203643dbe565631bcd6133c67aced62ab7482256965a58a8e73b725739133,0x5fabd16f5dd38598bd2d5332f45d632b588ac40c58fd2c618b59bb88225697d32eac96654662ccb8d62e653662f2fb7cbedbd16a829d69832f6739f70ca739d6,0x1fedbfcd77fadab62f2d44d4b59c60b2cb2cac95521ae905cad2e3ed70f71659659044ad2fd90d74b16fe78b]) (by decide +kernel)))))
  have e4 : 283 = n33d4.length:=by decide +kernel
  have f5:=S n33cfg (nx:=n33x4) q4 e4 rfl
  have q5 : L n33T 5 n33d5:=(A (f5 n33d5_0 (Y n33h 61 1024 [0x890892962222129993110ba9136a2e22b922218c88b949888455d00aacf8b88e77689e212aea21ad930acf16df796cb8bcbb3dc71787c87af48d491bb4a14e9,0x5bee6db6db6f9b6db6db0151ee87e71c0165149e0d8c88cef748df7694bc9d22c24ddd4dd472f9c739312113969a14514169a13d6c1a069a69ae69a68e941a,0x1129185fe637ff2f3fbffc4e44245a459457498ab4e739cc665d4e630b28339259219ce49cfa70d339cc1a12511516916115d14d6db6db6c654635b6db1a117d,0x1ee8445d0c28a32ba8ca8c88c26a262e8665d0bccdcff35bffffba0744ce86fc5046344b5d133a744cabbae375fffc04746040465d0ccba18913d10d1a119d17d,0x930ff111924187947e49a0f68fa934920dff9384061c7b8c7c6e58d46d5905894725884755234734631c1920e88fbfefddc6c47346b47647759246f6523287ee,0x23fd52a581215d4aa677879b955fc3e96dc70f8f5e9abc9da3842bc86421271de1e7b5c84460e75be49061e92011e183e222241240a3fb09a483604161d71c63,0x14fd9692351ad24123d585245221196b12b2b2b22392b288db293d622654b0a0ecad5150d571c22944d88e3393c7cae9148e78793c08b47393ef852be5422546d,0x1bb4a952136269fd13b1da3f38e7264bad72850365fa3690e6ebc97788987888a66c4450246c57a5888b44b248b8888632232136221b1023525558911d25148d,0xfffffffffbbdfb2612898a5e01fffe6855798dfc4f26c5328927126d9ce7dd39ce286b4e7293273398c739c939f4e73265e8b1f3824c8e13c93af6c3a46f0491,0x1229a9888864341925311d6759622c445c58b07b5162d75d6baeeb7cd2c3bacb77716e1212c4bbdddc588b158916faefafa35983fa2c0001ddddddddddddfffff,0x3c56bdefd962c588b113096eea1ea1ead5283ab56a965425d4586d4b34b716c9109496ef7717714a1ca1c46d85d2a54a96141d9458ab488b1162ee222d52c522,0x6718fc3686c5ea6126d3124c0969a09b1426d533101014850ec72fe771b49c63fdc5b8b77715491669092956f16cdd8e16bbbb54debbbb42d222a12a529de2cd,0xf09ef7048dea43e5a4bf4bc7065a6238301135234932926ddc119e98c918a87e992974c90866c3305283c30c74be4c366249813134586cdb266a3082a648d8c4,0x7ab4eb220cc7a461b0360bf4be4bc4db4d7451466866be966c621164193546fc61a5c50f46ecb21f4390072562c7940bd78507ea106401c83796d1b90fa36d,0x64e4b2893da56138d5b92a5391395ef7c3adafb389f6542d653a702d6d34e2a6fadc270bdeffe6f3c390691a71bc03b2ed6eeaddf5c27359db4db7b8725654d,0xd69c9ecde364fa639ce6453e63c1f31288de9de9da91cf98894f14ee7cdff559ffffffadbf399e805e782763e71c8596f4e77ea493ea1329ccf0c7dd24eefa,0xbbcce73ad37c17bd9ce49cfba735198c59ce73068ab5a04fa4f94f85b6db6db6e046055b6dbee6db6db6cf954ceebdee7ce39c9f288af29e6c27c99ce72733d1,0x7b806952243f95249fbfe17195995249ddddddc7152378c6e0b244011f7fc2db2aae4a7fbdddc7dbcfc5b7213f57e16dbbb4c1e0ad58fa6b1f0a98a73ad377d,0x9ace10b70df235285282b832130588424f9a2ea52ca84a58281296141d218c613540fc3fd524fc5228e3c01aa4909f65764e411]) (by decide +kernel)) (f5 n33d5_1 (Y n33h 61 1024 [0x247a8ab291a4715427bcbafe3b50f61ecac5107bb5fb80720f9baa46f0681a72d21197196d43d28596900eeeeee0000eee0e69ca40a690d50c5ae6b9a0681a,0x780e2a4680c72a488da3e521eeffcc6ffdfbffc72a4a33179d3b91f4e1c83331e95c3f018dad6488ba3e0eefdf80001d057339890ccc2cbea2cae6eeeeee0451,0x71318755364618e562446d1af8a9299e99a98ca36c1effe65657c7c7ff92cc88c238782039a8a24829ca70abdafe230277a1c91bc3921a9384e1797a7ba2ccaf,0x7f92490dc7a3d7970612754ffffff820311f47e420e0f8b2cb18dbb83803ea10707f57e4aa3b29ca8aa395297d54b4cf4ce4c66731899997a97a5785c63133c5,0x79525fd7cdaaaeff07066ebc91bdefdea9410e1fffe6e557f31bfc1c1f77777777ffffffeab3dff838322ddb24ced8dd792378d97da48fb2c9939fffffffff,0xfb2d1db7b9498edf7fffffffffffe39a38b070671a6ebefd966ca2bfcbf0b6db9ca6c8c7d66a3a1865809543f3c1c04f55c392d9c6c2ebfacdef748dfedb389,0x461a6a464ad8b30dc6e3187e493bbbbbbbbbbffffffffff924369c254e0c86624c7fe687ffffffffe49065c54a518b864927fffffffffe463b649ddb1bcfb495,0x26fb84d9c2e4c26994a708dc6ffffabb72f995f248361357064331263ff373fcffffe4900000bb64927fc3ffffffffe0d24920c325898ec199e46c29c8c98b8,0x7ff2486dac0b855594dc43218fb233339c14e19c78d989a36cf18820b12f48052c46186c0d832d2d554b94d7ede9b3c654645b9b56eeeedbd5497f83831fd4ad,0x12cb1dd965dd965dd975bb8584f95eb4bbb2cbbbee0fc380ee828492296aaa5a96c00fe7ebc684675b55d6dd25497b80000000093550d1aa3aa2aa8ff87ffffff,0x3ddc58eecb1aa296ceace25a9ed67fd0f95513edac2d22caa927d359ed5ec4b5552cf37b8b2c00b2cb0]) (by decide +kernel)))
  have e5 : 101 = n33d5.length:=by decide +kernel
  have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
  have q6 : L n33T 6 n33d6:=(f6 n33d6 (Y n33h 61 512 [0x8e4927fca2ff3fffffff0ffa2dffa699ff7fdbeffffe04c44408280f922a434080930fd232424983fffffff24a487ffff23bfa39fc63fff4ab3fffbfede7ffff,0x78bc96deff97dffffffeffffdc487ffa51463ffe31fffa599ffe837fff849248000039248000039248b84a69552a212493a48e0674f243db3c924272a44a093d,0x9b1e020a0000c77e89c9b535bf5c5a4d4f7770c20400079a01c000fc87030bc6678c490132a6378b2991e18c637fa318c633e23194d362ea6c5a78b8f16536,0x1537ff87ffffffff87e31fffa659ffec57bffd3cb95fffff9516a0e4b51ddddddddddffffffffff9cdefc3fe8d7fe31fffa5d9fffdfffc00003b803b8c2fd71b9,0x12c24b494a4d42a07f4632bb2a1494eb110a091ca352ac793eba5e3232b9d8b99effb3d23be08a11ec965743a817f77777e737bf00000003b2006354cb44ee9d5,0x1d400001f87ecb75145f0660aa6d44bd8297df04508f9098c902483920e7fcd6a9d452da4cece92741c9241c68a487c1544be0e0e0e7f3f603d02f2ab290cca0,0x1924924090e2ce9274054af64072491accf24f0088a4501c9246125d50c9c9ffc2b23d51248f506a48a06f4e0f28949a9079ba82a95428f5b68195d4b5602bbd,0xc26b1309b555a9c5b89a534313ac6cad3492f8329b78c6361bd0ef83]) (by decide +kernel))
  have e6 : 13 = n33d6.length:=by decide +kernel
  have f7:=S n33cfg (nx:=n33x6) q6 e6 rfl
  have q7 : L n33T 7 n33d7:=(f7 n33d7 (U 128 73 [0x7e1e407852aa51821e5d6a61e7bd8f127077d263079b022c3]) (by decide +kernel))
  exact hh4 n33B q7 (by decide +kernel)
def n34T:=0x188ba000188ba
def n34R : List Nat:=[0,1,2,3,4]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x55555555,5,[2,4,1,3],false),(0x33333333,5,[0,2,4,3],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,6,[0,2,1,4],false),(0x11111111,4,[2,4,3],false),(0xaa55aa55,8,[0,1,2,4],false),(0x550055,4,[2,4,1],false),(0x3030303,4,[0,4,3],false)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x48260) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x68402) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x80462) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x82642) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x40260) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zNil)))))))))
def n34C:=(BC (C 65536 14 4194304 23 [0xa4019e90065a4008580000a4011690063a4018780000a40105000008000030000020000000000]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,3,4,5,7,11,15,16],[0,2,6,8,9,10,12,13,14,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 14 8 24 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w : Code:=(J (J (V 351) (V 411)) (J (J (V 176) (V 210)) (J (V 262) (V 322))))
def n34d7:=F Wd 395 (Y n34w 411 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 8:=by
  have f7:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 6) rfl rfl
  have q7 : L n34T 7 n34d7:=(f7 n34d7 (U 16 128 [0xa2a24646246a42d1c1a21ba1461961807020204605401030]) (by decide +kernel))
  exact hh4 n34B q7 (by decide +kernel)
def n35T:=0x25e025e025e025e
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n0B n0L (by decide +kernel)) (zNil))))))
def n35C:=(BC (C 65536 6 4194304 23 [0x800001100214000018000000000080000]))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 6 6 10 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=(J (J (V 322) (J (V 210) (V 302))) (J (J (J (V 54) (V 395)) (J (J (V 42) (V 294)) (J (V 396) (V 411)))) (J (V 176) (V 262))))
def n35d3:=F Wd 395 (Y n35w 411 512 [0x4cc67765])
def n35x3:=(B n35d3)
def n35d4:=F Wd 395 (Y n35w 411 512 [0x137695e9c9d31])
def n35x4:=(B n35d4)
def n35d5:=F Wd 395 (Y n35w 411 512 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 6:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n35d3.length:=by decide +kernel
  have f4:=S n35cfg (nx:=n35x3) q3 e3 rfl
  have q4 : L n35T 4 n35d4:=(f4 n35d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5 : L n35T 5 n35d5:=(f5 n35d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact hh4 n35B q5 (by decide +kernel)
def n36T:=0x2e3e3e002e3e3e
def n36R : List Nat:=[0,1,2,3,4]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x55555555,6,[1,3,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xff00ff,5,[4,1,0,2],true),(0xff00ff00,5,[0,1,2,4],false),(0xff,4,[2,0,1],true),(0xffff0000,4,[0,1,2,3],false),(0xa5a5a5a5,5,[0,1,3,4],false),(0x55005500,4,[1,2,4],false)]
def n36z1 : List SliceD:=[(0xcccc3333,5,[0,2,3,1],false),(0xff0000,3,[0,1,2],false)]
def n36Z : List SliceD:=(n36z0 ++ n36z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (zAppend (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x84620) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x20946) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x274) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x61420) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z1 from zCons (mkMap (m:=0x86482) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n3B n3L (by decide +kernel)) (zNil))))
def n36C:=(BC (C 65536 12 8388608 22 [0x2000008000020000001004302008260000240000300000000000e0000140000080000]))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,2,3,4,5,9,10,11,12,13,17,18,19,21],[0,6,7,8,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 12 14 18 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (V 351) (V 411)) (J (J (V 176) (V 210)) (J (V 262) (V 322))))
def n36d6:=F Wd 395 (Y n36w 411 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 7:=by
  have f6:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 5) rfl rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (U 16 128 [0x6511b5a11a5665901050608070211256654422022320]) (by decide +kernel))
  exact hh4 n36B q6 (by decide +kernel)
def n37T:=0x2458a0002458a
def n37R : List Nat:=[0,1,2,3,4]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,3,19)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0xaaaaaaaa,4,[2,1,4,3],false),(0x33333333,5,[0,4,3,2],false),(0xc0c0c0c,4,[0,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,3,1,4],false),(0xff00ff,4,[2,1,4,0],false),(0xffff,5,[0,3,1,2],false),(0x99999999,5,[0,2,3,4],false)]
def n37z1 : List SliceD:=[(0xaa00aa,3,[2,1,4],false),(0xaaaa5555,6,[3,1,2,0],false),(0x3030303,4,[0,4,3],false),(0x3333,4,[0,3,2],false)]
def n37Z : List SliceD:=(n37z0 ++ n37z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (zAppend (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x68341) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x46802) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x84172) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x60349) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x4872) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x86422) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n37R n37T n37z1 from zCons (mkMap (m:=0x60341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x82648) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil))))))
def n37C:=(IC 16 (BC (C 65536 16 8388608 22 [0x32008324018508032910045320080c401a648022d000009000004000018000040000050000080000000000080000])) (BC (C 65536 14 8388608 22 [0x10803309004722008c60000048010d800004200c2440104c80219900429200c6690d09c00001a8f41])))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[]],[1,3,7,8,10,14,17],[0,2,4,5,6,9,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 30 7 25 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=(J (J (J (V 176) (V 262)) (J (J (J (V 34) (V 362)) (V 302)) (V 322))) (J (J (V 210) (J (J (V 133) (J (V 27) (V 160))) (J (J (V 335) (V 355)) (J (V 396) (V 397))))) (J (J (J (J (V 398) (V 400)) (J (J (V 26) (V 357)) (J (V 399) (V 411)))) (V 395)) (V 351))))
def n37h : Code:=(J (J (J (V 2) (V 30)) (J (V 6) (V 0))) (J (J (V 3) (J (V 5) (J (V 24) (J (J (J (V 26) (V 27)) (V 12)) (V 7))))) (J (J (V 4) (J (J (V 10) (J (V 13) (J (V 29) (V 8)))) (J (J (J (V 25) (V 28)) (J (J (V 9) (V 11)) (J (V 14) (V 15)))) (J (J (J (V 16) (V 17)) (J (V 18) (V 19))) (J (J (V 20) (V 21)) (J (V 22) (V 23))))))) (V 1))))
def n37d4:=F Wd 395 (Y n37w 411 512 [0x1b7c2efa2515ea215])
def n37x4:=(B n37d4)
def n37d5:=F Wd 395 (Y n37w 411 512 [0x1e6eaf6dfa117f5072f08d6fea20b7f5072f0877c2515f8f4215])
def n37x5:=(B n37d5)
def n37d6:=F Wd 395 (Y n37w 411 512 [0x1fabd9474fb3e6e845fd08d6fe8416fe840afe8413])
def n37x6:=(B n37d6)
def n37d7:=F Wd 395 (Y n37w 411 512 [0xfd08])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 8:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4 : L n37T 4 n37d4:=(f4 n37d4 (U 2 512 []) (by decide +kernel))
  have e4 : 3 = n37d4.length:=by decide +kernel
  have f5:=S n37cfg (nx:=n37x4) q4 e4 rfl
  have q5 : L n37T 5 n37d5:=(f5 n37d5 (U 64 85 [0x1e28220602028920200614d31f7c110149f06004441e041]) (by decide +kernel))
  have e5 : 10 = n37d5.length:=by decide +kernel
  have f6:=S n37cfg (nx:=n37x5) q5 e5 rfl
  have q6 : L n37T 6 n37d6:=(f6 n37d6 (Y n37h 30 64 [0x3fffcf324adcb393d549f7d27f489009d89489337b8e410ffd7cd39eb8fbaff9c30f714dd9c10fe4fd35fcc1a39d9e254925ae6e6cceb5a66654928838a27f9,0x1006d96db6c362dad2e39149e4b00036d895552a42095ab596bb75adfeff4ce1924ea7f9331fa5fe1b1b6b7ffd79ffdf7dfef47e7eabf98e3f5d2ebfdf76e78db,0x25b5a58000]) (by decide +kernel))
  have e6 : 8 = n37d6.length:=by decide +kernel
  have f7:=S n37cfg (nx:=n37x6) q6 e6 rfl
  have q7 : L n37T 7 n37d7:=(f7 n37d7 (Y n37h 30 64 [0x157a491420a104b965961d5a5832fb1c5823f2290c402c96]) (by decide +kernel))
  exact hh4 n37B q7 (by decide +kernel)
def n38T:=0x1616161616161616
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
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 0 3 5 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (J (J (J (V 283) (J (V 53) (V 127))) (J (J (V 158) (V 237)) (J (V 398) (J (V 47) (V 64))))) (J (J (J (J (V 89) (V 131)) (J (V 149) (V 152))) (J (J (V 156) (V 183)) (J (V 198) (V 229)))) (V 397))) (J (V 176) (V 395))) (J (J (J (J (V 294) (J (J (V 311) (V 411)) (V 54))) (V 396)) (V 210)) (J (J (J (J (V 95) (V 150)) (V 302)) (J (J (V 199) (V 236)) (V 245))) (V 262))))
def n38d1:=F Wd 395 (Y n38w 411 512 [0xcebcd16c03])
def n38x1:=(B n38d1)
def n38d2:=F Wd 395 (Y n38w 411 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n38x2:=(B n38d2)
def n38d3:=F Wd 395 (Y n38w 411 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n38x3:=(B n38d3)
def n38d4:=F Wd 395 (Y n38w 411 512 [0x7eeadea8f7ab1])
def n38x4:=(B n38d4)
def n38d5:=F Wd 395 ((U 512 56 [0x419a4b0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6:=by
  have f1:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 0) rfl rfl
  have q1 : L n38T 1 n38d1:=(f1 n38d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n38d1.length:=by decide +kernel
  have f2:=S n38cfg (nx:=n38x1) q1 e1 rfl
  have q2 : L n38T 2 n38d2:=(f2 n38d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n38d2.length:=by decide +kernel
  have f3:=S n38cfg (nx:=n38x2) q2 e2 rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh4 n38B q5 (by decide +kernel)
def n39T:=0x12e012e012e012e
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,3,[0,1,2],false),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false),(0xc3c3,4,[0,3,1],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n0B n0L (by decide +kernel)) (zNil))))))))
def n39C:=(IC 16 (BC (C 65536 16 4194304 23 [0x44008b100420401049004704010aa6345a4008f100414400869002180000100000c000018000020000000000])) (BC (C 65536 5 4194304 23 [0x1004604011690043a4010680000])))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 21 5 11 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39w : Code:=(J (J (J (J (J (V 399) (J (V 133) (V 89))) (V 176)) (V 210)) (J (V 395) (J (V 342) (J (J (V 398) (J (V 39) (V 69))) (J (J (V 85) (V 110)) (J (V 112) (V 113))))))) (J (J (J (J (J (J (V 223) (V 233)) (J (V 238) (V 252))) (J (J (V 307) (V 335)) (J (V 343) (J (V 42) (V 64))))) (J (V 347) (J (J (J (V 70) (V 134)) (J (V 194) (V 276))) (V 397)))) (V 262)) (J (V 322) (J (J (V 396) (J (J (J (V 350) (V 411)) (V 65)) (V 302))) (V 245)))))
def n39h : Code:=(J (J (V 0) (J (J (V 4) (J (V 12) (V 3))) (V 2))) (J (V 21) (J (J (J (J (V 5) (V 13)) (J (V 17) (J (V 15) (J (V 20) (V 9))))) (J (V 7) (J (J (V 6) (J (V 10) (V 11))) (J (J (V 18) (V 19)) (J (J (V 14) (V 16)) (V 8)))))) (V 1))))
def n39d2:=F Wd 395 ((U 512 56 [0x55a66f5]).take 3)
def n39x2:=(B n39d2)
def n39d3:=F Wd 395 (Y n39w 411 512 [0x14b53b3c3e9afa14efc14ef814c8fc496de13bff93bef925ef827f06533fdc9afd74d7cf6207b0f2e])
def n39x3:=(B n39d3)
def n39d4:=F Wd 395 (Y n39w 411 512 [0x16385c0c59cf66f2cf0f2ec1e5d030eec5984ec8994efc413b23f27643e49b22f27bd3a5d98277e1e4c0673b237277e1dac83bb30ae9df9e29d90e29df877642e,0x2cefa4818828bbe777d0c4cf7a7677ce97bf29])
def n39x4:=(B n39d4)
def n39d5:=F Wd 395 (Y n39w 411 512 [0x177e248181459cf7bcbbf213b2104ec8bc9d98276457])
def n39x5:=(B n39d5)
def n39d6:=F Wd 395 ((U 512 56 [0xa1419a4b0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 7:=by
  have f2:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 1) rfl rfl
  have q2 : L n39T 2 n39d2:=(f2 n39d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n39d2.length:=by decide +kernel
  have f3:=S n39cfg (nx:=n39x2) q2 e2 rfl
  have q3 : L n39T 3 n39d3:=(f3 n39d3 (U 32 102 [0x3545507]) (by decide +kernel))
  have e3 : 16 = n39d3.length:=by decide +kernel
  have f4:=S n39cfg (nx:=n39x3) q3 e3 rfl
  have q4 : L n39T 4 n39d4:=(f4 n39d4 (U 64 85 [0x231d890001789d0641da1dc09c1df88100278708200279b05e90c28332328302132058516175c00f6ce2cd34d35b56164330c60c06010c60c1cb040557001585,0x1059207]) (by decide +kernel))
  have e4 : 34 = n39d4.length:=by decide +kernel
  have f5:=S n39cfg (nx:=n39x4) q4 e4 rfl
  have q5 : L n39T 5 n39d5:=(f5 n39d5 (Y n39h 21 64 [0xf986c85f1f8f2ad8ed799b2f82be12a668b0d81818018d895d8b27bea5c6d13bedfec5ab77c69dccace059fffffe17f00000e18b6cd2a539e656dd8b7d438c9e,0x2bffecfebfffe0116d8b148ead7c4dc95e9d899777649c0eafeeaf2e3ab52a9269b9db7dfe2cc9627fb3f040ec9328d0ec7ed8c0999b976d715eeb5f175ad6bf,0x5b57aab7d59d1c95b09b]) (by decide +kernel))
  have e5 : 10 = n39d5.length:=by decide +kernel
  have f6:=S n39cfg (nx:=n39x5) q5 e5 rfl
  have q6 : L n39T 6 n39d6:=(f6 n39d6 (U 32 102 [0x2a4e92e1e0481d0700d80808003607b20]) (by decide +kernel))
  exact hh4 n39B q6 (by decide +kernel)
def n40T:=0x8e8e8e8e8e8e8e8e
def n40R : List Nat:=[0,1,2]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  zNil
def n40C:=(BC [])
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 0 4 4 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40d3:=F Wd 395 ((U 512 56 [0x419a4b0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 4:=by
  have f3:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 2) rfl rfl
  have q3 : L n40T 3 n40d3:=(f3 n40d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n40B q3 (by decide +kernel)
def n41T:=0x22e022e022e022e
def n41R : List Nat:=[0,1,2,3]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x4271) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n0B n0L (by decide +kernel)) (zNil)))))
def n41C:=(BC (C 65536 4 2097152 24 [0xc00004000010000000000]))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 4 5 11 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (J (V 89) (V 176)) (J (V 395) (J (V 42) (V 302)))) (J (J (V 210) (J (J (V 347) (V 398)) (J (V 411) (V 37)))) (J (V 322) (V 262))))
def n41d2:=F Wd 395 ((U 512 56 [0x418b22a]).take 3)
def n41x2:=(B n41d2)
def n41d3:=F Wd 395 (Y n41w 411 512 [0x5f70b98c9f1d])
def n41x3:=(B n41d3)
def n41d4:=F Wd 395 (Y n41w 411 512 [0x12babee627c84f99d])
def n41x4:=(B n41d4)
def n41d5:=F Wd 395 ((U 512 56 [0xa1419a4b0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 6:=by
  have f2:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 1) rfl rfl
  have q2 : L n41T 2 n41d2:=(f2 n41d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n41d2.length:=by decide +kernel
  have f3:=S n41cfg (nx:=n41x2) q2 e2 rfl
  have q3 : L n41T 3 n41d3:=(f3 n41d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5:=(f5 n41d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact hh4 n41B q5 (by decide +kernel)
def n42T:=0x26e026e026e026e
def n42R : List Nat:=[0,1,2,3]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[1,2,0],false)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x4271) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x563) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n1B n1L (by decide +kernel)) (zNil))))))
def n42C:=(BC (C 65536 12 4194304 23 [0x440119900444401159002244010990020440106000006000010000000000080000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 12 6 10 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42w : Code:=(J (J (J (V 395) (J (V 396) (J (J (J (V 40) (V 130)) (J (V 144) (V 165))) (J (J (V 252) (V 334)) (J (J (V 56) (V 69)) (J (V 90) (V 95))))))) (J (J (J (J (J (J (V 99) (V 152)) (J (V 164) (V 166))) (J (J (V 199) (V 205)) (J (V 206) (V 217)))) (V 89)) (J (V 342) (J (J (J (V 218) (V 280)) (J (V 327) (V 328))) (V 37)))) (V 176))) (J (J (V 262) (V 210)) (J (J (J (J (V 54) (J (J (V 333) (V 338)) (V 34))) (V 156)) (J (J (V 399) (J (V 237) (V 398))) (J (V 397) (J (J (V 411) (V 38)) (V 150))))) (V 322))))
def n42h : Code:=(J (J (V 1) (V 0)) (J (V 12) (J (V 2) (J (J (J (J (V 9) (V 8)) (V 4)) (J (J (V 11) (J (V 10) (V 5))) (J (V 6) (V 7)))) (V 3)))))
def n42d2:=F Wd 395 ((U 512 56 [0x5092059c5a70b226]).take 7)
def n42x2:=(B n42d2)
def n42d3:=F Wd 395 (Y n42w 411 512 [0x7cd5c3dd931ee5839af815dbeae69cb7e73243dc780dc974eec1cb93ce5d0326e87d63])
def n42x3:=(B n42d3)
def n42d4:=F Wd 395 (Y n42w 411 512 [0x7087376c1cdc84145dcfafabba639ba082b9dec73727ba7307377e057393ebe6cd39bee415eebc0af706146e4f74d39ded39d24f70686e19d0e6c93d0d0ddd63,0x68cbb859197b45ad72da8be71be55b7c8d37cf154e6b127368b0e6e])
def n42x4:=(B n42d4)
def n42d5:=F Wd 395 (Y n42w 411 512 [0x1573539a4587d7cdd31cddec737010e6e90f70639b860e6ee873763])
def n42x5:=(B n42d5)
def n42d6:=F Wd 395 ((U 512 56 [0xa1419a4b0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 7:=by
  have f2:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 1) rfl rfl
  have q2 : L n42T 2 n42d2:=(f2 n42d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n42d2.length:=by decide +kernel
  have f3:=S n42cfg (nx:=n42x2) q2 e2 rfl
  have q3 : L n42T 3 n42d3:=(f3 n42d3 (U 16 128 [0xddcc]) (by decide +kernel))
  have e3 : 15 = n42d3.length:=by decide +kernel
  have f4:=S n42cfg (nx:=n42x3) q3 e3 rfl
  have q4 : L n42T 4 n42d4:=(f4 n42d4 (U 32 102 [0x2880f13d4004811180020804305c2206401b60002c0c20d4000d002988200d82375a7508442a08400684f03b21085ae62c4d1b107384203b1a1]) (by decide +kernel))
  have e4 : 38 = n42d4.length:=by decide +kernel
  have f5:=S n42cfg (nx:=n42x4) q4 e4 rfl
  have q5 : L n42T 5 n42d5:=(f5 n42d5 (Y n42h 12 64 [0x124569390195840177e7b5f9b805d8e82ab1c3500006db6db18ea3df9b9d53352d1b11efffa8f972e63e829a8a93ea3377fc884e63e079af700e409ba767a19cf,0x5acb9d6d8dffea3fe1c39392aab12d2f2ea9fd8b539d369374d896e00328037a1671a0618e74dd388613ec1a9d6a98925e405d0f9ef7e6e017673a77d73539f6,0x151f]) (by decide +kernel))
  have e5 : 11 = n42d5.length:=by decide +kernel
  have f6:=S n42cfg (nx:=n42x5) q5 e5 rfl
  have q6 : L n42T 6 n42d6:=(f6 n42d6 (U 32 102 [0x4e10c6db0e221542c08c2f106930c032]) (by decide +kernel))
  exact hh4 n42B q6 (by decide +kernel)
def n43T:=0x24e024e024e024e
def n43R : List Nat:=[0,1,2,3]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x624) n3B n3L (by decide +kernel)) (zNil)))
def n43C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 2 5 11 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43w : Code:=(J (J (V 210) (V 262)) (J (J (V 37) (V 322)) (J (V 411) (V 176))))
def n43d3:=F Wd 395 (Y n43w 411 512 [0x639])
def n43x3:=(B n43d3)
def n43d4:=F Wd 395 (Y n43w 411 512 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 5:=by
  have f3:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 2) rfl rfl
  have q3 : L n43T 3 n43d3:=(f3 n43d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n43d3.length:=by decide +kernel
  have f4:=S n43cfg (nx:=n43x3) q3 e3 rfl
  have q4 : L n43T 4 n43d4:=(f4 n43d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh4 n43B q4 (by decide +kernel)
def n44T:=0x246ce000246ce
def n44R : List Nat:=[0,1,2,3,4]
def n44E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,3,11),(4,2,18)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0xaaaaaaaa,6,[2,1,3,4],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xff00ff00,5,[1,2,0,4],false),(0xffff,5,[2,0,3,1],true),(0xa0a0a0a,4,[3,4,1],true),(0xf000f00,4,[0,1,4],false),(0xf0f,4,[0,3,1],true),(0xff00,4,[1,2,0],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x86341) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x81426) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x7285) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x42071) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x5063) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1426) n1B n1L (by decide +kernel)) (zNil)))))))))
def n44C:=(BC (C 65536 12 4194304 23 [0xe0000300000a000009006624019490047240110800000000018000040000200000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[1,2,3,6,7,9,10,14,17],[0,4,5,8,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 12 9 23 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44w : Code:=(J (J (V 351) (V 411)) (J (J (V 176) (V 210)) (J (V 262) (V 322))))
def n44h : Code:=(J (J (J (V 4) (J (J (V 5) (V 6)) (J (V 7) (V 8)))) (J (J (J (V 9) (V 10)) (J (V 11) (V 12))) (V 2))) (J (V 0) (J (V 1) (V 3))))
def n44d7:=F Wd 395 (Y n44w 411 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 8:=by
  have f7:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 6) rfl rfl
  have q7 : L n44T 7 n44d7:=(f7 n44d7 (Y n44h 12 16 [0x16a7b32c26ddc66a3640801ddcf6ff7af5ef]) (by decide +kernel))
  exact hh4 n44B q7 (by decide +kernel)
def n45T:=0x205ce000205ce
def n45R : List Nat:=[0,1,2,3,4]
def n45E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,4,[2,1,4,3],false),(0x33333333,5,[0,4,3,2],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,6,[1,0,2,3],false),(0xaa00aa,3,[2,1,4],false),(0xaaaa5555,7,[1,3,2,0],false)]
def n45z1 : List SliceD:=[(0x5555,3,[1,3,2],false),(0xc3c3c3c3,7,[0,1,4,3],false),(0x3030303,4,[0,4,3],false),(0x3333,4,[0,3,2],false),(0xf000f,3,[0,1,4],false),(0xf0f,4,[3,1,0],true)]
def n45Z : List SliceD:=(n45z0 ++ n45z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (zAppend (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x84620) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x68341) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x46802) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x8624) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x60341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84628) n39B n39L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z1 from zCons (mkMap (m:=0x4620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x68442) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2047) n1B n1L (by decide +kernel)) (zNil))))))))
def n45C:=(IC 16 (BC (C 65536 16 8388608 22 [0x5200ca640104c00003900217000012a1d858000058000080000064011480000600000a0000080000000000080000])) (BC (C 65536 12 8388608 22 [0xd00001a40084d47a2d100475200c244011d400002900675502ceea3c85545b2a10042])))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[1,2,3,6,7,8,10,17],[0,4,5,9,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 28 8 24 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (J (J (J (J (V 411) (V 32)) (J (V 133) (V 166))) (J (J (V 241) (V 290)) (J (V 327) (J (V 22) (V 34))))) (J (J (J (J (V 37) (V 68)) (J (V 110) (V 112))) (J (J (V 160) (V 245)) (J (V 289) (V 335)))) (V 342))) (J (V 176) (J (J (V 397) (J (J (V 399) (V 400)) (V 28))) (V 210)))) (J (J (V 351) (V 262)) (J (J (J (J (V 89) (V 233)) (V 396)) (V 395)) (V 322))))
def n45h : Code:=(J (J (J (V 9) (V 5)) (J (V 2) (V 0))) (J (J (J (J (J (J (J (V 26) (V 27)) (V 14)) (V 13)) (J (V 6) (J (V 24) (V 21)))) (V 4)) (J (J (J (V 22) (J (J (V 11) (V 12)) (J (V 15) (J (V 10) (V 16))))) (J (V 23) (J (J (J (V 17) (V 18)) (J (V 19) (V 20))) (V 25)))) (V 8))) (J (V 1) (J (V 28) (J (V 7) (V 3))))))
def n45d3:=F Wd 395 ((U 512 56 [0xa1489601c]).take 4)
def n45x3:=(B n45d3)
def n45d4:=F Wd 395 (Y n45w 411 512 [0x9cf44ce3155fab09fa839faa0dafd8d38])
def n45x4:=(B n45d4)
def n45d5:=F Wd 395 (Y n45w 411 512 [0x4fa44cfb1ccf6862c7a63e9063ec7cace7ab0b3ef2c9673d533ef201d9fca259cf54179e9b2b7bcb6])
def n45x5:=(B n45d5)
def n45d6:=F Wd 395 (Y n45w 411 512 [0x139ecce163d3d31f6a72b3ef22967de4859f7924b3ef20ecfa8259f7978])
def n45x6:=(B n45d6)
def n45d7:=F Wd 395 (Y n45w 411 512 [0x13ef2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 8:=by
  have f3:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 2) rfl rfl
  have q3 : L n45T 3 n45d3:=(f3 n45d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4 : L n45T 4 n45d4:=(f4 n45d4 (U 32 102 [0x39c]) (by decide +kernel))
  have e4 : 6 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5:=(f5 n45d5 (U 64 85 [0x870820497130821000870820420490492840a00521df12178830080524944001000e74832059665975f659208597587599598618796597]) (by decide +kernel))
  have e5 : 15 = n45d5.length:=by decide +kernel
  have f6:=S n45cfg (nx:=n45x5) q5 e5 rfl
  have q6 : L n45T 6 n45d6:=(f6 n45d6 (Y n45h 28 64 [0x195f6d96a89487ad494a948c4f66f7c89dbe176ff1b7af6c95eda73bb97f79b7ab56cecfd4fe50d1a8043fff8992446493249904103c06136d80c3cc30c30db,0x1cfff113899973db81f41dbfa637da00cbb6cd383b6e7e196fe901bdd87f6d9c69e9369b0c6bdb257b79fe5ba1e5b91ba9e676db493ce742f9fb6b9b9d3a4da97,0xebceaaaaeeaa955549364065194654ca0a8d0fb891d008228a225ee3ebafbafddd93f3f9d9b125245267e73]) (by decide +kernel))
  have e6 : 10 = n45d6.length:=by decide +kernel
  have f7:=S n45cfg (nx:=n45x6) q6 e6 rfl
  have q7 : L n45T 7 n45d7:=(f7 n45d7 (U 64 85 [0x2155482036c83433432052057dd1659050c50c521554881c8e10cd34d34315e885]) (by decide +kernel))
  exact hh4 n45B q7 (by decide +kernel)
def n46T:=0x8ee08ee08ee08ee
def n46R : List Nat:=[0,1,2,3]
def n46E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n46Z : List SliceD:=n46z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x6042) n40B n40L (by decide +kernel)) (zNil))
def n46C:=(BC (C 65536 1 2 512 [0x0]))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 1 7 9 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n46d4:=F Wd 395 (Y n46w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 5:=by
  have f4:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 3) rfl rfl
  have q4 : L n46T 4 n46d4:=(f4 n46d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n46B q4 (by decide +kernel)
def n47T:=0x8e008e008e008e
def n47R : List Nat:=[0,1,2,3]
def n47E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n47B : Bp n47T n47R n47E:=by decide +kernel
def n47z0 : List SliceD:=[(0xff,4,[0,1,2],false)]
def n47Z : List SliceD:=n47z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : hh0 n47R n47T n47Z :=
  (show hh0 n47R n47T n47z0 from zCons (mkMap (m:=0x642) n40B n40L (by decide +kernel)) (zNil))
def n47C:=(BC (C 65536 1 2 512 [0x0]))
def n47X:=cutIndex n47Z n47C
def n47t : Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 1 4 12 n47X:=hh2 n47B n47tp (hh1 _ _) (by decide +kernel)
def n47w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n47d4:=F Wd 395 (Y n47w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 5:=by
  have f4:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 3) rfl rfl
  have q4 : L n47T 4 n47d4:=(f4 n47d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n47B q4 (by decide +kernel)
def n48T:=0x7ae07ae07ae07ae
def n48R : List Nat:=[0,1,2,3]
def n48E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n48B : Bp n48T n48R n48E:=by decide +kernel
def n48z0 : List SliceD:=[(0x3333,3,[0,3,2],false),(0xcccc,3,[2,0,3],false),(0xf0f,5,[1,3,0],true),(0xa5a5,4,[3,1,0],true),(0xaa55,4,[0,1,2],false)]
def n48Z : List SliceD:=n48z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok : hh0 n48R n48T n48Z :=
  (show hh0 n48R n48T n48z0 from zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x2747) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n0B n0L (by decide +kernel)) (zNil))))))
def n48C:=(BC (C 65536 7 4194304 23 [0x200000440115100446000010000000000080000]))
def n48X:=cutIndex n48Z n48C
def n48t : Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 7 8 8 n48X:=hh2 n48B n48tp (hh1 _ _) (by decide +kernel)
def n48w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n48d5:=F Wd 395 (Y n48w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 6:=by
  have f5:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 4) rfl rfl
  have q5 : L n48T 5 n48d5:=(f5 n48d5 (U 8 170 [0x12481042281dac6d2201]) (by decide +kernel))
  exact hh4 n48B q5 (by decide +kernel)
def n49T:=0x2ef8fe002ef8fe
def n49R : List Nat:=[0,1,2,3,4]
def n49E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n49B : Bp n49T n49R n49E:=by decide +kernel
def n49z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,5,[4,1,2,3],true),(0xcccccccc,4,[3,2,0,4],true),(0xf0f0f0f,5,[0,1,4,3],false),(0xff00ff,5,[1,2,0,4],true),(0xffff,5,[0,3,1,2],true),(0xffff0000,4,[0,1,2,3],false),(0x44444444,3,[3,2,4],false)]
def n49z1 : List SliceD:=[(0xa5a5a5a5,6,[4,1,3,0],false),(0xaa55aa55,4,[1,2,0,4],false),(0x550055,3,[1,2,4],false),(0xaaaa5555,6,[2,1,3,0],false),(0xc3c3c3c3,4,[0,1,3,4],false),(0xcc33cc33,4,[0,2,1,4],false),(0xf0f,4,[0,1,3],false),(0xff0000,3,[0,1,2],false)]
def n49Z : List SliceD:=(n49z0 ++ n49z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok : hh0 n49R n49T n49Z :=
  (zAppend (show hh0 n49R n49T n49z0 from zCons (mkMap (m:=0x86420) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x29751) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x92416) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x90436) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x4863) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z1 from zCons (mkMap (m:=0x36959) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86248) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x86462) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n3B n3L (by decide +kernel)) (zNil))))))))))
def n49C:=(IC 16 (BC (C 65536 16 8388608 22 [0x5200d580000148034d8000090000020000200000780000400000a0000180000500000300000e0000080000000000])) (BC (C 65536 6 8388608 22 [0xc803429006532008da0000108020f00000])))
def n49X:=cutIndex n49Z n49C
def n49t : Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[[]],[1,2,3,4,5,6,7,11,12,13,14,15,17,18,19,21],[0,8,9,10,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp : TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg : Cf n49R n49T n49E n49t 22 16 16 n49X:=hh2 n49B n49tp (hh1 _ _) (by decide +kernel)
def n49w : Code:=(J (J (J (J (J (J (V 89) (V 150)) (J (V 302) (V 399))) (J (J (V 400) (J (V 21) (V 25))) (J (J (V 29) (V 30)) (J (V 42) (V 69))))) (V 176)) (J (V 210) (J (J (J (J (V 179) (V 208)) (J (V 209) (V 269))) (J (J (V 324) (V 358)) (J (V 362) (V 411)))) (J (J (V 165) (V 342)) (V 396))))) (J (J (V 262) (V 322)) (J (V 351) (J (V 395) (J (J (V 398) (V 59)) (J (V 347) (J (V 34) (V 37))))))))
def n49h : Code:=(J (J (V 1) (J (V 5) (J (V 10) (V 6)))) (J (J (V 22) (J (V 4) (J (V 8) (J (V 16) (J (V 9) (J (V 15) (V 20))))))) (J (V 0) (J (V 3) (J (V 2) (J (J (J (J (V 11) (V 12)) (J (V 13) (V 14))) (J (J (V 17) (V 18)) (J (V 19) (V 21)))) (V 7)))))))
def n49d4:=F Wd 395 (Y n49w 411 512 [0x2e93af])
def n49x4:=(B n49d4)
def n49d5:=F Wd 395 (Y n49w 411 512 [0x5bf71ecb53ddcc579d29379d2a34774a39dd2a78777533ce99079d300bddd2a38774a0de75033ce94779d32ffeedf2a3f774a961df22950c3d2a68])
def n49x5:=(B n49d5)
def n49d6:=F Wd 395 (Y n49w 411 512 [0x16c4567837f07753dd40a8ee9520774a803ba54bddd2a7f774a8fddd2a28])
def n49x6:=(B n49d6)
def n49d7:=F Wd 395 (Y n49w 411 512 [0xba54])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L : Lo n49R n49T 8:=by
  have f4:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 3) rfl rfl
  have q4 : L n49T 4 n49d4:=(f4 n49d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n49d4.length:=by decide +kernel
  have f5:=S n49cfg (nx:=n49x4) q4 e4 rfl
  have q5 : L n49T 5 n49d5:=(f5 n49d5 (U 32 102 [0x63b094302051b10662815529501084a1]) (by decide +kernel))
  have e5 : 20 = n49d5.length:=by decide +kernel
  have f6:=S n49cfg (nx:=n49x5) q5 e5 rfl
  have q6 : L n49T 6 n49d6:=(f6 n49d6 (Y n49h 22 64 [0x1775f5f5b311cf83c0613c972b2682a0eed99b5b5f056cba5ef55e4b81d933975590b70b333c5ab45ef6d0fb6db3df34d5bb7adec6da6fa04d682a6a74eae4d33,0x16aaabab8c9253fd259b368fe238fe320ffd25a0029111ec63c58a0ee07c8a389f74800e3d8c7abe12f6ad8f9a6ad5bb7adedb52023656d86df34d5ab76f58db,0x1493524aea4e2262cd313415d07004347b1f2e5305773bfbfaeed]) (by decide +kernel))
  have e6 : 11 = n49d6.length:=by decide +kernel
  have f7:=S n49cfg (nx:=n49x6) q6 e6 rfl
  have q7 : L n49T 7 n49d7:=(f7 n49d7 (U 64 85 [0x1878061834031c37831967c61d87470d970318c2861d72870c928329a29b]) (by decide +kernel))
  exact hh4 n49B q7 (by decide +kernel)
def n50T:=0x3c203c203c203c2
def n50R : List Nat:=[0,1,2,3]
def n50E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n50B : Bp n50T n50R n50E:=by decide +kernel
def n50z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0xff,4,[2,0,1],false),(0xc3c3,4,[3,0,1],true)]
def n50Z : List SliceD:=n50z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50Z_ok : hh0 n50R n50T n50Z :=
  (show hh0 n50R n50T n50z0 from zCons (mkMap (m:=0x6420) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x4631) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x275) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n1B n1L (by decide +kernel)) (zNil)))))
def n50C:=(BC (C 65536 6 2097152 24 [0x30000010021080104000000000080000]))
def n50X:=cutIndex n50Z n50C
def n50t : Tabs:=((Index.flatten n50C).map (mkCut true n50Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50tp : TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50cfg : Cf n50R n50T n50E n50t 6 5 11 n50X:=hh2 n50B n50tp (hh1 _ _) (by decide +kernel)
def n50w : Code:=(J (J (V 262) (V 322)) (J (V 411) (J (V 176) (V 210))))
def n50h : Code:=(J (V 0) (J (J (J (V 6) (V 1)) (J (V 5) (J (V 3) (V 4)))) (V 2)))
def n50d5:=F Wd 395 (Y n50w 411 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50L : Lo n50R n50T 6:=by
  have f5:=S n50cfg (nx:=B []) (nl:=0) (Z n50T 4) rfl rfl
  have q5 : L n50T 5 n50d5:=(f5 n50d5 (Y n50h 6 8 [0xffffaaf5ac12090]) (by decide +kernel))
  exact hh4 n50B q5 (by decide +kernel)
def n51T:=0x7a0f00007a0f0
def n51R : List Nat:=[0,1,2,3,4]
def n51E : List (Nat × Nat × Nat):=[(0,12,13),(1,17,19),(2,0,4),(3,4,12),(4,0,16)]
theorem n51B : Bp n51T n51R n51E:=by decide +kernel
def n51z0 : List SliceD:=[(0x11111111,4,[2,4,3],false),(0xaaaaaaaa,5,[2,1,3,4],false),(0x33333333,6,[2,0,4,3],false),(0xcccccccc,6,[2,0,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0x22222222,4,[2,3,4],false),(0x44444444,4,[2,4,3],false),(0xaa00aa,4,[2,1,4],false)]
def n51z1 : List SliceD:=[(0xaaaa5555,5,[2,1,0,3],false),(0xf00ff00f,6,[1,2,4,0],false)]
def n51Z : List SliceD:=(n51z0 ++ n51z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51Z_ok : hh0 n51R n51T n51Z :=
  (zAppend (show hh0 n51R n51T n51z0 from zCons (mkMap (m:=0x46200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86241) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x68205) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86214) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60241) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n51R n51T n51z1 from zCons (mkMap (m:=0x68246) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x74439) n50B n50L (by decide +kernel)) (zNil))))
def n51C:=(IC 16 (BC (C 65536 16 8388608 22 [0x2200c224010408020990041700000600000800001900633200c4640184c803020000060000000000200000080000])) (IC 16 (BC (C 65536 16 8388608 22 [0x22008204011808022c9004534c4c64a3900d4530128d4034c6c5240119400001a85602200806a2d84d44b0480000])) (BC (C 65536 15 8388608 22 [0x124011cc803591006a1200d64401a4c8034910043248487291d18921a1110042251e826a2184946209a8761]))))
def n51X:=cutIndex n51Z n51C
def n51t : Tabs:=((Index.flatten n51C).map (mkCut true n51Z),[],[[]],[4,5,6,7,13,15,16,17,18],[0,1,2,3,8,9,10,11,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51tp : TabsP true n51R n51T n51t :=
  mkTabsP (cutsGood n51Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51cfg : Cf n51R n51T n51E n51t 47 9 23 n51X:=hh2 n51B n51tp (hh1 _ _) (by decide +kernel)
def n51w : Code:=(J (J (J (J (J (J (V 345) (V 397)) (V 362)) (J (J (V 71) (J (V 31) (V 55))) (J (J (V 66) (V 74)) (J (V 137) (V 292))))) (V 262)) (J (V 210) (V 322))) (J (J (J (J (J (J (V 314) (V 325)) (J (J (V 29) (V 170)) (J (V 271) (V 344)))) (V 253)) (J (V 396) (V 360))) (V 351)) (J (J (J (V 398) (J (V 347) (V 400))) (V 395)) (J (J (J (J (J (V 364) (V 411)) (V 23)) (V 399)) (J (J (V 43) (V 45)) (J (V 79) (V 169)))) (V 176)))))
def n51h : Code:=(J (J (J (J (J (V 16) (J (J (V 13) (V 14)) (J (V 15) (V 22)))) (J (J (J (V 27) (V 29)) (J (V 30) (V 42))) (J (J (V 43) (V 44)) (V 5)))) (V 4)) (V 47)) (J (J (J (V 0) (J (J (V 6) (V 7)) (J (V 8) (V 23)))) (V 2)) (J (J (J (V 1) (J (J (J (V 46) (V 21)) (V 9)) (V 11))) (J (J (J (V 10) (V 12)) (J (V 17) (V 41))) (J (J (V 45) (J (V 28) (V 38))) (J (J (J (V 20) (V 24)) (J (V 25) (V 26))) (J (J (V 32) (V 33)) (J (V 34) (V 39))))))) (J (V 3) (J (J (V 18) (J (V 19) (V 31))) (J (J (V 36) (V 37)) (J (V 40) (V 35))))))))
def n51d4:=F Wd 395 (Y n51w 411 512 [0x681e22ba062ef770f45edef2f6e45d0224d88c68b915e9b1774d89c57b82638397a72f6e9cbec262fae9cbd447])
def n51x4:=(B n51d4)
def n51d5:=F Wd 395 (Y n51w 411 512 [0x18afb85d150de6e8bbde6e89c5dd17d8bcdc3d22bc8bb22bcc5dd22b45e73b3dd17d7b8583d22bcbddd17a8bba2f21ba9e1c33ce83ba2bd373d3e8bc84e8bcbc7,0x6ef122af353d042a6307b3de19ec1c3cd023b986419b87409e19e74])
def n51x5:=(B n51d5)
def n51d6:=F Wd 395 (Y n51w 411 512 [0xc33cd9ea7a41748afbba2f22ee8bcbddd17c7])
def n51x6:=(B n51d6)
def n51d7:=F Wd 395 (Y n51w 411 512 [0x1ba2f])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51L : Lo n51R n51T 8:=by
  have f4:=S n51cfg (nx:=B []) (nl:=0) (Z n51T 3) rfl rfl
  have q4 : L n51T 4 n51d4:=(f4 n51d4 (U 64 85 [0x26]) (by decide +kernel))
  have e4 : 16 = n51d4.length:=by decide +kernel
  have f5:=S n51cfg (nx:=n51x4) q4 e4 rfl
  have q5 : L n51T 5 n51d5:=(f5 n51d5 (U 64 85 [0x20352e0541c440c26c16c1699e0b478e420c1c128f5d84c374a38d24a34a38d20c2ac1784bc30820efd31d04c170575815e5f255d796fcd79676faca55fb9af,0xbf8255410d4743920c2001444083081cc30800928a12fd1120c2002f1c116611e7e11ddfb0c2036f43]) (by decide +kernel))
  have e5 : 35 = n51d5.length:=by decide +kernel
  have f6:=S n51cfg (nx:=n51x5) q5 e5 rfl
  have q6 : L n51T 6 n51d6:=(f6 n51d6 (Y n51h 47 128 [0x184c1abbb2f6bfa31b23aa2f9cc270dd892c1b50a0c18379c91d40714a815dcdbdb628c6af9acc665309a4cee0daa4f9fa4fd349f25a50009c33ad3eeef4da223,0x192d83d615e5bd9184b1a3685020425e6e68f4099d268d330291fc000245296770bd7f0bf87abebf0f475f5468c3785ec66530a0d0265fbf65fb2cbfe2051c532,0x63d27cfadebdd175e89346b1cc46362d6448d79b4a9793d9dd27525d20ccc19a5268d2dd09c97af77d277ef2779230e118d895277b89bd3a9b49f0236a852404,0x323aa3aa490a04e80d6]) (by decide +kernel))
  have e6 : 7 = n51d6.length:=by decide +kernel
  have f7:=S n51cfg (nx:=n51x6) q6 e6 rfl
  have q7 : L n51T 7 n51d7:=(f7 n51d7 (Y n51h 47 64 [0x70a6b4c6bed2ca80ce82debd3b29d16f1e9d16f468d1a3068d117469d]) (by decide +kernel))
  exact hh4 n51B q7 (by decide +kernel)
def n52T:=0x2aeeee002aeeee
def n52R : List Nat:=[0,1,2,3,4]
def n52E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,19,23),(3,17,25),(4,2,18)]
theorem n52B : Bp n52T n52R n52E:=by decide +kernel
def n52z0 : List SliceD:=[(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[4,1,2,0],true)]
def n52Z : List SliceD:=n52z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52Z_ok : hh0 n52R n52T n52Z :=
  (show hh0 n52R n52T n52z0 from zCons (mkMap (m:=0x86042) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n7B n7L (by decide +kernel)) (zNil))))
def n52C:=(BC (C 65536 3 2097152 24 [0x4000010000000000]))
def n52X:=cutIndex n52Z n52C
def n52t : Tabs:=((Index.flatten n52C).map (mkCut true n52Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,19,21],[0,4,8,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52tp : TabsP true n52R n52T n52t :=
  mkTabsP (cutsGood n52Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52cfg : Cf n52R n52T n52E n52t 3 15 17 n52X:=hh2 n52B n52tp (hh1 _ _) (by decide +kernel)
def n52w : Code:=(J (J (V 351) (J (V 411) (J (V 34) (V 43)))) (J (J (J (V 322) (V 395)) (V 176)) (J (V 210) (V 262))))
def n52d4:=F Wd 395 (Y n52w 411 512 [0x4eef49dd6])
def n52x4:=(B n52d4)
def n52d5:=F Wd 395 (Y n52w 411 512 [0x83dd])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52L : Lo n52R n52T 6:=by
  have f4:=S n52cfg (nx:=B []) (nl:=0) (Z n52T 3) rfl rfl
  have q4 : L n52T 4 n52d4:=(f4 n52d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n52d4.length:=by decide +kernel
  have f5:=S n52cfg (nx:=n52x4) q4 e4 rfl
  have q5 : L n52T 5 n52d5:=(f5 n52d5 (U 8 170 [0x888048688]) (by decide +kernel))
  exact hh4 n52B q5 (by decide +kernel)
def n53T:=0xf351f050c3408200
def n53R : List Nat:=[0,1,2,3,4,5]
def n53E : List (Nat × Nat × Nat):=[(0,8,9),(1,9,11),(2,9,13),(3,1,9),(4,6,22),(5,4,36)]
theorem n53B : Bp n53T n53R n53E:=by decide +kernel
def n53z0 : List SliceD:=[(0xaaaaaaaaaaaaaaaa,7,[5,4,1,2,3],false),(0x3333333333333333,8,[4,0,2,3,5],false),(0xcccccccccccccccc,5,[4,5,0,3,2],false),(0xf0f0f0f0f0f0f0f0,5,[3,0,4,1,5],false),(0xff00ff00ff00ff00,8,[5,0,4,1,2],false),(0xffff0000ffff,8,[5,0,1,3,2],false),(0xffff0000ffff0000,7,[5,1,2,0,3],false),(0xffffffff,8,[2,0,4,1,3],false)]
def n53z1 : List SliceD:=[(0x1111111111111111,4,[4,2,3,5],false),(0x2222222222222222,5,[4,2,5,3],false),(0xa5a5a5a5a5a5a5a5,8,[1,0,4,5,3],false),(0x55005500550055,5,[5,1,4,2],false),(0x5500550055005500,6,[5,1,4,2],false),(0xaa00aa00aa00aa00,6,[4,1,5,2],true),(0xaaaa0000aaaa,5,[1,5,2,3],false),(0x5555000055550000,5,[3,1,5,2],true)]
def n53z2 : List SliceD:=[(0xaaaa0000aaaa0000,5,[5,1,2,3],false),(0xaaaaaaaa55555555,8,[1,0,4,2,3],false),(0x55555555,5,[2,3,1,4],false),(0xaaaa,4,[1,2,3],false),(0xc3c3c3c3c3c3c3c3,8,[1,5,0,4,3],true),(0x303030303030303,5,[3,0,5,4],false),(0xc0c0c0c0c0c0c0c0,4,[4,0,5,3],true),(0x3300330033003300,5,[0,2,4,5],true)]
def n53z3 : List SliceD:=[(0x333300003333,6,[5,0,3,2],false),(0xcccc0000cccc,4,[5,0,3,2],false),(0x3333000033330000,4,[3,2,0,5],true),(0xcccccccc33333333,8,[0,4,2,3,1],false),(0xcccccccc,4,[4,0,3,2],false),(0xf0f00000f0f0,4,[3,0,1,5],false),(0xf0f0f0f00f0f0f0f,6,[3,0,4,1,2],false),(0xf0f0f0f0,4,[4,0,3,1],false)]
def n53z4 : List SliceD:=[(0xff000000ff00,6,[5,1,0,2],false),(0xff000000ff0000,4,[5,1,2,0],false),(0x5500000055000000,4,[1,5,2],true),(0xff00ff00,5,[1,2,0,4],false),(0xffff,5,[1,2,0,3],false),(0xffff0000,6,[2,0,1,3],false),(0x1100110011001100,3,[4,2,5],true),(0x2200220022002200,4,[2,4,5],true)]
def n53z5 : List SliceD:=[(0x222200002222,4,[2,5,3],false),(0x55000000550000,3,[5,1,2],false),(0x55005500,4,[1,2,4],false),(0x55550000,4,[2,3,1],false),(0xaaaa0000,4,[1,2,3],false),(0xc0c00000c0c0,3,[5,0,3],false),(0xc0c0c0c0,3,[4,0,3],false),(0x330000003300,4,[5,0,2],false)]
def n53z6 : List SliceD:=[(0xff00,4,[1,2,0],false)]
def n53Z : List SliceD:=((n53z0 ++ (n53z1 ++ n53z2)) ++ ((n53z3 ++ n53z4) ++ (n53z5 ++ n53z6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53Z_ok : hh0 n53R n53T n53Z :=
  (zAppend (zAppend (show hh0 n53R n53T n53z0 from zCons (mkMap (m:=0x25b961) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0xb29605) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x429b16) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0xb72195) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x271b85) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x209b65) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x21b748) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x7b294) n37B n37L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n53R n53T n53z1 from zCons (mkMap (m:=0x927400) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x729401) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x97b434) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x270940) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x271940) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x621841) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x409721) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x613840) n8B n8L (by decide +kernel)) (zNil))))))))) (show hh0 n53R n53T n53z2 from zCons (mkMap (m:=0x219741) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x47b924) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x95270) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x7431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x58a336) n49B n49L (by decide +kernel)) (zCons (mkMap (m:=0x692005) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x638114) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x861403) n8B n8L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n53R n53T n53z3 from zCons (mkMap (m:=0x207905) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x207914) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x813407) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0xb596b3) n51B n51L (by decide +kernel)) (zCons (mkMap (m:=0x27914) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x902175) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0xb72b85) n52B n52L (by decide +kernel)) (zCons (mkMap (m:=0x27194) n22B n22L (by decide +kernel)) (zNil))))))))) (show hh0 n53R n53T n53z4 from zCons (mkMap (m:=0x201947) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x210748) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x411620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x91437) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x9437) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x19274) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x631400) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x641201) n1B n1L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n53R n53T n53z5 from zCons (mkMap (m:=0x407301) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x210740) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x71430) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x15270) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x17431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x207114) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x27114) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x201705) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n53R n53T n53z6 from zCons (mkMap (m:=0x1437) n0B n0L (by decide +kernel)) (zNil)))))
def n53C:=(IC 96 (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x4000002e00002300000c000003800002400001f00000e0000064000034000021000013000002400000600000200000400000])) (IC 16 (BC (C 65536 16 33554432 20 [0xb800005a00002500000d800001c000008000014000000800001800001a00000a000006000000000000a40206000000a80000])) (BC (C 65536 16 33554432 20 [0x188021c8000000200c669006900803082402194200860900464080219a401add000009800009c00005400000b00000b00000])))) (IC 16 (BC (C 65536 16 33554432 20 [0x30803398401954200835800008800000c401058200c27900451880108a40211e00000280000a40000500000052008c780000])) (IC 16 (BC (C 65536 16 16777216 21 [0x290064c1006391002191004501008f01008b910046310047a10088310045210081210061810021910023710021290086])) (BC (C 65536 16 33554432 20 [0x808034404011c42011f01006794802140a299c42011a910064515834ca40106a20086a10069808032984018cc506caa1008b]))))) (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x5156a3924010c15430c0100600080313040189448a46a223455080238e4018864428ac100601c8030a8401154200d501006a])) (IC 16 (BC (C 65536 16 33554432 20 [0x5080438240238020106a1008f1151c68e4018c4562c209008b6080346000000451b1e1100215880208898634a20044628a67])) (BC (C 65536 16 33554432 20 [0x1880450c4021442010622af811c8047de0000142010ad9008904804488a863ec000000900411d593102401ad8200d4a10065])))) (IC 16 (BC (C 65536 16 33554432 20 [0x508011b6402285483064900671d4031924019072010001008c14802088acd844564c222b0611130c18240211120045290060])) (IC 16 (BC (C 65536 16 33554432 20 [0x55644944019c6201122281831156c18e4020e5200c6a100811d31c00e402301201180aae8b9480218e98a307200c1290040])) (BC (C 65536 3 16777216 21 [0xc10040290083510064]))))))
def n53X:=cutIndex n53Z n53C
def n53t : Tabs:=((Index.flatten n53C).map (mkCut true n53Z),[],[[]],[9,15,22,24,25,30,31,36,38,44,45,46,47,48,52,54,56,57,60,61,62,63],[0,1,2,3,4,5,6,7,8,10,11,12,13,14,16,17,18,19,20,21,23,26,27,28,29,32,33,34,35,37,39,40,41,42,43,49,50,51,53,55,58,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53tp : TabsP true n53R n53T n53t :=
  mkTabsP (cutsGood n53Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53cfg : Cf n53R n53T n53E n53t 179 22 42 n53X:=hh2 n53B n53tp (hh1 _ _) (by decide +kernel)
def n53w : Code:=(J (J (J (V 262) (J (J (J (J (J (V 139) (J (V 358) (V 14))) (J (V 317) (J (V 140) (V 162)))) (V 399)) (V 379)) (J (V 396) (J (J (V 260) (J (J (V 174) (V 245)) (V 133))) (V 402))))) (J (V 322) (J (V 411) (J (J (V 389) (J (J (J (V 388) (V 116)) (J (V 122) (V 294))) (J (J (V 320) (V 369)) (J (J (V 224) (V 4)) (V 163))))) (J (V 302) (V 401)))))) (J (J (V 365) (V 351)) (J (J (V 210) (V 176)) (J (J (J (J (V 393) (J (V 99) (J (V 172) (V 223)))) (J (J (J (V 248) (V 319)) (J (V 360) (V 371))) (J (J (J (V 19) (V 54)) (J (V 89) (V 117))) (J (J (V 131) (V 213)) (J (V 299) (V 313)))))) (J (V 398) (V 397))) (J (J (J (J (J (J (V 314) (V 316)) (J (V 318) (V 321))) (V 394)) (J (J (J (V 352) (V 357)) (V 65)) (V 376))) (J (V 160) (J (V 400) (J (V 77) (V 110))))) (V 395))))))
def n53h : Code:=(J (J (J (J (J (J (J (J (V 43) (V 72)) (J (J (V 52) (V 78)) (J (J (V 28) (V 71)) (J (V 89) (V 103))))) (J (J (J (J (V 153) (J (J (V 165) (V 174)) (V 56))) (V 44)) (J (V 66) (J (V 53) (J (V 83) (V 84))))) (J (J (J (J (V 94) (V 138)) (J (V 148) (V 149))) (J (V 75) (V 93))) (V 20)))) (J (V 23) (V 36))) (J (J (V 35) (V 14)) (V 13))) (J (V 5) (J (J (J (J (J (J (V 141) (J (J (J (V 176) (V 49)) (V 60)) (V 38))) (V 69)) (J (V 25) (J (V 119) (J (V 92) (V 98))))) (J (J (J (J (V 122) (V 159)) (J (J (V 85) (V 88)) (J (V 110) (V 123)))) (J (J (J (V 125) (V 139)) (J (V 143) (V 160))) (J (J (V 161) (J (V 54) (V 74))) (J (J (V 77) (V 79)) (J (V 82) (V 104)))))) (J (J (J (J (J (V 112) (V 115)) (J (V 116) (V 131))) (J (J (V 154) (V 156)) (J (V 158) (V 167)))) (J (J (J (V 178) (J (V 39) (V 41))) (J (J (V 61) (V 76)) (J (V 81) (V 90)))) (J (J (J (V 95) (V 101)) (J (V 105) (V 113))) (J (J (V 117) (V 132)) (J (V 136) (V 137)))))) (V 24)))) (V 6)) (V 11)))) (J (J (V 10) (J (V 7) (J (V 34) (J (J (J (J (V 65) (J (J (J (J (V 142) (V 146)) (J (V 155) (V 157))) (J (J (V 162) (V 164)) (J (V 168) (V 173)))) (V 111))) (V 86)) (V 22)) (J (J (J (V 63) (J (V 140) (V 150))) (V 21)) (V 50)))))) (J (J (J (V 12) (V 19)) (V 8)) (J (J (V 33) (J (V 29) (J (J (J (J (V 170) (V 177)) (V 55)) (V 57)) (J (J (V 18) (V 91)) (J (V 102) (J (V 58) (V 73))))))) (V 15))))) (J (J (J (V 2) (J (V 0) (J (J (V 17) (J (J (J (J (V 144) (J (V 42) (V 64))) (J (J (V 87) (V 97)) (J (V 124) (V 163)))) (V 133)) (J (V 99) (J (J (J (V 166) (V 171)) (V 47)) (V 26))))) (V 31)))) (J (J (J (J (V 48) (V 30)) (V 4)) (V 9)) (J (J (J (V 118) (J (J (V 70) (J (J (V 80) (V 100)) (J (V 108) (V 121)))) (J (J (J (V 127) (J (V 175) (V 40))) (V 59)) (V 27)))) (V 37)) (J (J (V 46) (J (J (J (V 67) (V 68)) (J (V 62) (J (V 135) (J (V 106) (V 107))))) (J (J (J (J (V 114) (V 128)) (J (V 129) (V 130))) (J (J (V 134) (V 147)) (J (V 152) (V 169)))) (J (J (J (V 172) (J (V 96) (V 109))) (J (J (V 120) (V 126)) (J (V 145) (V 151)))) (V 45))))) (V 51))))) (J (J (J (V 179) (V 16)) (V 32)) (J (V 1) (V 3)))))
def n53d5:=F Wd 395 (Y n53w 411 512 [0x4da633c72fe6bc72fddf281dd6326])
def n53x5:=(B n53d5)
def n53d6:=F Wd 395 (Y n53w 411 512 [0xabbdffa67d4f6e6d1992e6a371db0d077ee77fcd3876bd869daf77d3fe6a0e16b19b7cd4f1cb1737e941dfb9875077c46547608efc27cd076bc16df341dfbaee,0x2685cd070efddf0e683be27c39a0ed42df35e1c7dcefa96e6fbf31a0ed7fcd40ed1cdf353c737350f07609f351b86f766a81db0d077c4577cd076bceedf345af,0x1a67d4b9a911e38ca67d43c6e6a371cdca0771dfe99f53c186a78e5b1ff435e1b87])
def n53x6:=(B n53d6)
def n53d7_0:=F Wd 395 (Y n53w 411 512 [0x1076be9f84f9a81d82dbfa73503b0537cd40ec12dfd39a81d81dbf4341daf0337cd40ec0adfa67d521a9101db0d40ed8ec3503b04bbbe71a0ed7809be6a076016,0x1a81d845be6a076106f9a81d83dbe7552792952203b61d503b2e329503b63b0ef295379b0783b5ec3aa076c4652a07608c3bca540ef718683b5fef652a3b77b0d,0x83b5ec341daf4761a8eddf4ff9a81d8f9be6a0763d6f9a81d8f1be6a076c350b970cdbe6bc0ed78c5be6bc0ed7b0d076bd1c67f9a81daf61a81dee049be77d4,0x5edc39a97a67d521a9102e6a0f965e9e1a84e7b9a81aedad86a076c761a81daf61a81da75986a07608c3503bdc77fcd40ec96df3626417351c3b61de50d6f35e,0x4d42e5c626fd3c3503b2837e86a])
def n53d7_1:=F Wd 395 (Y n53w 411 512 [0xd9ddbe6a785ecff353c2e5df3506c35b0e341daf61a85ab986a17b3fbfe6a7859adbe6a076656f9a81d991be44f521ab0f90d52790d407c86fce0ed86a172e47,0x87f34e6a0b9a81c5cd42e73bdcf87352e6a786e6a9383dcd40d98db9a81b15ad86a0765c61a81daf61a81da5d986a076c461a81dee2bbe2ef0d40ecf2df3503,0x1a1a0efddf38d077c4fd0d4f0dedc6c81fcd39a82e6a07173471d7350b9ced7fe9e1a81da45be1cd40ed1adf0e6a076c4fd0d4f0dc39a82e6a070ec13f4353c37,0x135069b1b0e3503663329e1a81ae99877d4341ae1afe1cd40ed5edfc331a81b039a81d973f4350356b7e99edf8363503650d4f0dc39a82e6a070ed8ff])
def n53d7_2:=F Wd 395 (Y n53w 411 512 [0x57354599735441973541d86e1cd4bd33ea90d4880e6f43507cb6f1f4a809f73507a36e6a0f36dcd41c8db9a838db73507136e6a0e16de3cd438fb9c6a0de63b,0x1ad3486d55a436a8c970fe1de50d46e5c39aa4ebd0d9286a43d78fa7c1cd488b913d486ac3e4351ba43549e4354eda43501f21bf3bcbc79a9e75cd52565cd51a6,0x2c353c38ec353c1bacc0f4cf6fa5dd9be3fe3bea5b9bcefa96f66fc437d876fb10c2efb04df605bec037d7f6fafcdf5f5bebe37d7a6faf2da7fae0df5b98d90d,0x34353ce194353c719435076b3286a0e76])
def n53d7_3:=F Wd 395 (Y n53w 411 512 [0x1a1a81ac5bf1f46fa67d4bd0d488f0b])
def n53d7:=((n53d7_0 ++ n53d7_1) ++ (n53d7_2 ++ n53d7_3))
def n53x7:=(I 128 (I 64 (B n53d7_0) (B n53d7_1)) (I 64 (B n53d7_2) (B n53d7_3)))
def n53d8_0:=F Wd 395 (Y n53w 411 512 [0x1077ef61a81dacec3503ba7b0d40ee67c27cd40ec1adf3503b0637cd4f03b61a81da3821bf4f0d40ec0cdfa1a81ddddfa1a81d80dbe7786a076026f9c6a076006,0x14f03b61a81da3851be6a781db0d076bd86a0768e33fcd40ec24df3503b08b7cefa95486a83e4356b82e6a15c3dcd40d64d6c3503b55b30d40ed7b0d40ef7186a,0x50e39db0d076bd86a0768f4ff9a81d901be779435486a781db0d40ed1e67f9aa4353c0ec62df353c0ec5edf353c0ed86a0768e1a6f9a81dfbd86a0774f0bb7cd,0x26a076bd86a077b88ff38d40ed86a0673acff3503b2737e9e1a81dbbfe6a0764c6f9a81d921bf1fe1de53cb71f8a9fe284f8d85aa90d4f05cd0275cd])
def n53d8_1:=F Wd 395 (Y n53w 411 512 [0x4e7f9a81d9edbe7786a076aef9a81d9e1be6a077b3fcd4373503b977e3fc38fc54f505cd0273b61a0ed7fbfe6a0766b6fc7f87799e7e2a7f8c9f5486ad703b47,0x50364330d06b86bf9c6a0765cfd0d40ed8ff3bca1aa4353c0ed7fcd5ae1b9a8570d877943503b4e37ce3503b627e86a07609f3bca1aa4353c0ef73e77943503b,0x1177943f153fc6cedf1425404fb9c6a15cdcd41dadb9a83a9b735073b6e6a0e56dcd438fb9a8379b73506eb6e6a0d86dcd41aedb9a8359b7350b9f73506a31b0d,0x34f0d40e6e6a1036dcd4204db9a8405b73507fb6e6a0fe6de3fc3bc])
def n53d8_2:=F Wd 395 (Y n53w 411 512 [0x103d737e75cd53865e3fc0fe1de679f8da5be2a7f8c9f5486a9bb3cb9a9e75cd52865cef286a90d4f6b9735451973544597354299735425973542186e6a10563b,0xd0d4f061b23486c4d2113e48fa37d33dbc3fc1fcc331df0bbe0fe60da9f5ddbebab7d746fb4ff5c9beb77d6f6352e6ac3d73bc3549d7a786a445cd507ae6a])
def n53d8:=(n53d8_0 ++ (n53d8_1 ++ n53d8_2))
def n53x8:=(I 64 (B n53d8_0) (I 64 (B n53d8_1) (B n53d8_2)))
def n53d9:=F Wd 395 (Y n53w 411 512 [0x36bfe6a0769c6f9a81dee7cd40ece7f9a81dfbfe6a0768ff3503b59fe6a0774ff9a81dccff3503b0d37cd40ec2edf3503b0a37cd40ec67f9a81de13e6a076086,0x63fe3bea7d9e5bca9dbca11bcc9f52e6a797356b86e6a027dcd42b877f3503])
def n53x9:=(B n53d9)
def n53d10:=F Wd 395 (Y n53w 411 512 [0x13503b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53L : Lo n53R n53T 11:=by
  have f5:=S n53cfg (nx:=B []) (nl:=0) (Z n53T 4) rfl rfl
  have q5 : L n53T 5 n53d5:=(f5 n53d5 (U 2 512 []) (by decide +kernel))
  have e5 : 3 = n53d5.length:=by decide +kernel
  have f6:=S n53cfg (nx:=n53x5) q5 e5 rfl
  have q6 : L n53T 6 n53d6:=(f6 n53d6 (U 256 64 [0x6433686f6fb34870706449b4b44933330b0403050401b4b505950403040003050b0533030522]) (by decide +kernel))
  have e6 : 37 = n53d6.length:=by decide +kernel
  have f7:=S n53cfg (nx:=n53x6) q6 e6 rfl
  have q7 : L n53T 7 n53d7:=(A (A (f7 n53d7_0 (Y n53h 179 256 [0x14795edc5ddd2effeef40fa6178742eea8da6c978d44c74df48a061efb2a7ef5663cc1cf628da2fc71c83d9024b9433a6005478a11f5822832888a5dc5223e911,0x11adddbdd3a63bd6c5bb6837755962ac9b2584529774a7ec9b5a5fb31dd3677526c4d9364d84529774a5294d93fe32dd7711e9092cb5667baadedf67e29dfca77,0x1aa59c6a9774a7ea9b6dab423775f1155962ab2d52ce354bba53f54a5094f340e5299f3eecad020db0c777ed4776e3addfe794b428d5cbeea4b77716d47777775,0x17f7779a4b2e58fd316c12c9849533b26cd665a5b20dad088d8f8f88f8d4446a2376b562377716efefeefeea29b2cbb4d6d3fcdb6d6511bba9141022ab2c5565,0x35b77c35f611a88a86c1411f9445dd2ee291f14dbbfd846a23c508fac1141945dd2ee2911f488d9dc6cf6753a9d1e5717774bfbbdadddecf6753a9d1c931edfd,0x6eeddd60f48449728601743bb1ac1e9089903c91fcd125cb1f994f973d5d0c4446511a6608d4662ee2f8114dbba5361a8fa846c1141945dd2ee2911f4888dad1,0x294952240dbcb2911fb51de0f3d4c7cbfc486541946c23741167b0a86c141944452ee291f14bbbbbf53dbb5f36abb2d2eeeddefdbf6e5bbbbb4c1763a665df33,0x174a7fd2f6529ddded7e39bdddbbbd9ef46efee222ebab665f8cbcbee63426107022f3a8e84657779cd23a11bb779ce59677c32661333d222ebb314a7d23e3743,0x2ef6f67b3f14efe53ba39263dbfafeeee8ff39ddddd93f65596292571c0bca97]) (by decide +kernel)) (f7 n53d7_1 (Y n53h 179 256 [0x164c48f5e751308f66b8d44c23e1c6a20d47fa7fb0966c719f4984b377526739f567ac80e259b66a596792cfbffebb8bd9ecfc53ba9dd1c931edfd7f7777f777,0x22eeef6750be1ab3d9d4ea74795d2e2eee97f7750bd9ecfc53bf94ee8f2ba5c5ddd2fef01018e938e923d0f458eaee2d31c063ab3d6404024b2a2524dc74964c,0x5dfd4f5deceab1edfceeefebe00d3e921292805ddda7ac01a9dde577f7b5b9dc5df0eeab5ddda93d453bbbba3bfaf67753d8ee3ebbbf9ddd4e2feee22f6f7777,0xba3caf6e2eee97f752acef73b38234bd9d4ea74795edc5ddd2feeab59d4eeee822e2a26bfaf677f777717777b3d9d4ea724c747bf77f5edeeeeeef6eef76ea47,0x51ecf8837111f77b3bbbcc45c5edeeeee2eef76e74c25f0eef6e77952ef6e748025c01f00692a5c87b618d5773bfe10d3d5b9cbd2e4e8f2bcdd377674bd9d4ea,0x5367f995ddda53f655962925953c5fd2ee94fb8bba7307d344539a3e9a58c3ffb680c375def59e3e9b8c32bbce1a609da46fc8a6fcb2bba5925b14d296ed2577,0xffbfe908d21581621139c44504aa0ca1e08f206a0c91fffbea814088a05024be921dd292d92426ec692d80534da6d07903e71a948cb1a27fce7ff45092cddd29,0x4b447a43b0cef8e3b7688c93753677e369ff4e2705d176f07663cf1e70edc787eeffddffe1d7fe80ffdff7fc84693022d87eea7138a050282d86a0c3087f9a3f,0xfa83ffc3aff9908426047fbfeffbbf8d6d11f446c68804847dd2a7752952bbfb6ef776eeef67755b93ba6c49f2f2fff0ebff487ff6b161d2a77f6ddddbbae56f,0x1177738ef774a7a4b708a7edeff3c089875f6f4fffd95658a496542174a5dd3ff77762fe99fba9c4e28140a09a8309fcfc84693fdff7fd389c1745d9ce739e0a0,0xbd9d2ea753a5d1c5d36774]) (by decide +kernel))) (A (f7 n53d7_2 (Y n53h 179 256 [0xa9e57471748bbbfbba5ecf674bbf14ef2ba38ba45ddfddd301f501f5f5016bbaeeb3a602ce2be925953c453fffe82e46e97ff4fff599ea7f4bd8e754aa128114,0x38cf493774f7a06aac1b629d369b4da6d3697114da5c5d2914a5c6a9526c4a2654d45d294ba5d354a5294a52f67b3a9df8a7795d1c5d2ea1777f774ba5ecea7,0x119451decb7174bbf88a62c514ddaecb55cae82e36e2e9bbf4da46a361b054328a54451ddc5d2ee71de2297b3ea0e263dbbbd9d56f53525ae3f2b9ddd8cb69ac3,0xf12cdb352cb3e744b3e4b367d8e83ffdff5ec73b6b1429bb5d96ab96d2c8171bb8ae2e9bbe7fded31628a6ed765aae5b4171b7174ddfa5d23511fb08d823ea1,0xba4aee9132740d77cc051d14ea7444db2c26a4b2a2533a9d1349b8ea031d273ba95755d64c4b2625e6e8aefbbbcae822f2ba3bbcae822f2ba5264ea75499cb2c,0x2a753a5de6e82ef776eeee8f6feee938e7796f47883119445310699aef2bba5e8f506232f331eca775295981dd2263dbbcdeeeddddeceeab7c51bbfb6d51e607,0x1aa4b5c1951abd845d2e9bbaa7d294bbd8ab1564b24b64b0d46c22e974bbd93e9f6c71c351b0d82a95c504451c5d3e2297b3d9d4ea4bba0bbdbbba7bba5ecf67,0x2e9cc190344b1562912d6796672592c82d00d4d74ba7d3e938e74a9dd4a54aee82ef6ef6efeee4e9b96cbb54b6282e3776e2e9f4da79213e05ac2362ac5552cc,0x2feee94a6cbb54b7682e3776e2e9f1b4bd94eea95dd05deeedddd5eee9b7df365daa5bb4171bbb7174fa453cfbdbcea77e3a94a795de6e9871777b77b7f7f772,0x8d8888a523f75f6ecb2fd11bbbbb4d53716eed369b7bd94eea95dd1c5df0f776efeee944b1562acf2a220ca389cdd2e9f4fa533e6661e6e953baa5774177bbb7,0x334a6dea1e256b5aaaaa444114ad6ed4ae513df5047c6b68888a0888d46c47d1ddca1a47eea9765977696237777769aa6e2dddfbcfd6ee48c47c6b688fa22235,0x5ddeceeab774dbdecea529eeeddfddddeceeab7f7b7bba388b8d9ddfddddc5cecccb1bfae36777f777717777488f95b9eef24a7fcacb3df5a09ff91124938613,0x2f6529d1dc9dddeceea779bddddbd887b29dd4a55c0ddf586eeeeeef776f78c377d11db5c6e9529fd7bbb7727]) (by decide +kernel)) (f7 n53d7_3 (Y n53h 179 256 [0x17b29dd4a510ee45bbdddbbbbd9dd56feeff6f52aca5294a3a754a51d52331198a8b154a8664331567ff8d3667917ffcc3a0eafc7ae3f9fffe90ed623f1ac3]) (by decide +kernel))))
  have e7 : 196 = n53d7.length:=by decide +kernel
  have f8:=S n53cfg (nx:=n53x7) q7 e7 rfl
  have q8 : L n53T 8 n53d8:=(A (f8 n53d8_0 (Y n53h 179 512 [0x143bdf4e43847d3aefd030eaf2df0fade09c726303f670cc877e25ef8ffa4235b446d9447d1111a8d88a6880484853e23671d44eeb44575a22d0e07011b1b121,0x2e4e35b446d860e04e141111a8d88dc8047d862d07811b48ea368da30c1c08d8d890800d6d4b6a98ada8968d46a368da3814be6eb6976de2d2c46ebeb55b512d,0x6cb81b65ddaed9c653bae53bd4074f1bbcbb877b76cbbca464ef761fbbba54eea52a577f6ddeeeddddeceeab76eebfb93a6dfeeff67194eeb94eed3e1ededf07,0x1c3a3dbd916f486aca44521defa721177ed0efed145b8af3f95c738e49d9cf401dcdf1872f7dffd277b29dd4a5660775b8e263dbcdeeeddddeceeab75a8ddd6c3,0xa70f030274bd94eea52a5d7c39ce96ef776eeef67755b90efed88975743c3bd16753a9e5d7b7b7c3b93fbd948ab262ca4455f376b4b55e2d1ecf61aea71aa7,0xe13c09d383e0534cc467eeff6b7809f0136ffb0f43d1780f7161cf03d0bef81cf6597d4a55df013fe9ff1943d403e07003d287aa281ea7773f77fb5b07c0bc0,0x14fadc4e16c27163938596634e169a7d249c13e924fa7d24926cb64b9efbcf6597d4a5b2d9f03c0f0128b29b7fd95d577d3e9ff194ae93698326abaa5768a15d,0x67c4f27938874d318c7ce6939fa17be9fe925b9eb5b096d2fa5e5b9e6dcfb9e732cb7585928b364d9364d9364d9364fd93fe9f4fa654ca9f4f294a529ffb72de,0xd5aae2b5af35e6a5511b7dadb596bed6a9bb4a7ea9c2b541a98c261111130d04f035106a630989cf035106a630939ce78f5af7d44f53df527ecfd9fb3f6193,0x1f6d64bba53fca49ebfcf3fcd49f9a88d715ad6ec0c5f8e75ad6b53b5bb359d6b5e6bcd4abeed446d4adb5c552b5addf35582bee2b5a88d6eea55ad6b5a9dadd9,0x1a9de6ecf340e79ad79e792e7dde6ed488a49654b5a577965fe6539eb44bcd12d66fcdaeed77ce1cf3c973cd79e6a779bb3cb5ce39e6b5e79e4b9bb57beabd965,0x5e995f77dd7a661eed4efbb764e91355afbad73cfbbeefba00c31f113892ca845294d878e597fe5f4ab52b40d4b5f4f76d776e79bbe46e39e790318239f35e79,0x916181132064bf1b44c71b046d1160aa4553a5764bdd29d6a540e792222640f889c3918c395a95a4224d811b1a53fe924d664d01055249160c31960c21e0bdd2,0x6bcd6b5af3cd7ddad6beaf2ad5675ad79af255ad7feb32ad6b5ad79ad6b5e79ad6b53b5bb356ab8ad6b5af35e6a55ad6bed70acb5f6b54f3548830ab524d7eb5,0x12b5ddabcf35e6ecf2779c738339ad79bbe67cf3cf3cfbbcf3c95dabdcab99659dad391a6befcfbd669e52ee94ff29ad6b5af35ad6b5bb353b5c570656b5ad79,0x6bcf3cd79e6a06318752f76b5ad52a3678ad6695c56b5ad79af359d7dad6b5add9a9dae2b832a235aceb5bbe6b5e6beed6b5211b7d5b6ad56655ad6b5bbe6bf5,0x6e773bb620eed9238ab9745610eb76b758e39ddce8177401869f373bfe62cdd39bb98bccf99ce7cfcf9b9dff3cfcff99d6b5ad6a76b766ad056b5ad6b5ad6b5,0xaeb58631dd1dd640e62339ddce63ba75b5a0adb5682ad04e75addf35682ad045bb8b5bb76cb1c55d5bb158039ddcee77716e2dcee6ccc9de475716e716e81740,0xf3fff5e57def579cc2b8c3153b02a9570acebf55c8f9c2bfc957ffea45688da3ba22cc1dab8776d681a011b46d198ce76331bb8b76dcee76236c5188b2876ae,0x1b6278b4e656fa8d69d7ed3b4edf62b7cfec53af39ee570ae04615e7bdcc2b5680eb5afabcab55bac2bcb3c7cd79fe7f9fe7f9ad79fa97fd7f9fcf2f2fad4bf9,0x1b502756b367932d409d72650276aceb6aceb40aceb39dad3b5ad40b502d40b502d5b7366cb66d409d4ea80d11f2672634873ad6740b5a80d99db96f4fd6e500e,0xfa7e3d424f498b0896a28b0cda066d0411b034c64335ee21a7466a2e419a753184a2870066fa298299ed142a020156b4eee7eefe3d7f8f587c1c335303371374,0x70f89cd26233f77f577fd5d42422222c11302222c1130698c86a0c822f48bdf513d2f4bd2f4bd2224222444442424242422f49a2e2227130723584c1c8d610bd,0x53680fab7ffd405101f57701eefea571f9e804f3eb9e74da8a2c4d96c91d443a98c2514365b2334668cda2bbb4104380d418a67a299ed14289a4d55ad89e0e74,0x6754b3014b29fa4abfd4e83ebd3e9b137eadfff44da09bcfae79d3c7e789a9fa1126fbbfa95f49a594abfd4e33e8a966ee2e73eacf5901c496544a49b4b29ff,0x2e892a7a873dbe4b284b7cf65a236a5b6db776c5f53db4edbdbb6db6596a5b6db65b16cf6df6db52da88da96a5b6db7696a5a836db4a753a2e596712595129fa,0x1e7b6807196808052a77701eefee33fe006bc07a02c1ae3203cf62aed5150ca5da258967a9efa7523025b6596d9645b6d48a9ea7a9648b6bb444452a8951dfe3,0x674cb300cb360d60c4de7bcf6c4d7416269354a1b326f9ec1ae4df136c988937ddfdd07f9355440286b1966c1a00eb2cddc746f06b3d640713184b2c26b2cfbc,0x3377f6cf6753a9e6f877a05edc377575fddecf6753a9e57f5c6ceeeee2fb663fb93a446cf6753a9d5d7a1fddfc5eda3779baa826a8ecea74779659c4c612cb06,0xd03347b3d9d4ea7a1d1c5eede916522290ef7d392623ed0efe958e7ac0ec4fc579fcae3ce694503b01ce5efbffa4ef67b3a9d53a1de68e22e367777717701aa3,0x1b455d1a06611271f71f11111ac5eda3711988a4537f775be6f166dbb0beddfb72da52229bf4daf9b55c5b1eae8bbbb77b9dfddd948ab2516522286a361b45433,0xddfa3637777769aa6e2ddcd7e9b2b4f3f7f77431dd938d706f6562bad77661f376ab8b6d5e2eeeddecac6a351b46d1947d11ad8d888a661f112148f88d86a2a1,0x113a5c0e25387fc7d2437a4f894d3e337cc9211ada236ca23e8888d46c45330f8890a44846611211f112115d511b38ea2368da2d0e0446c6c48529f6eed8b165,0x62dceeeeddec7abfba2eeb6fadadd4b5b7d2da351a8da368ca33b4da6d369b4da72ccb1ccd14d53e9b53e99532a66ff1f19a5294a4aab318d647521e5be1f5bc,0x66410841134210843267d501c92019c9c444e234d3441c91c19c877be9e77a934f49a639128bbb1b1bd81b839dd6f9b336ddb846976978bbb11f6d60bb5f36ab,0xddfb6be6d5716e73bbbfbbb39c4eb13ac8b4328a0502fc6df1a80ca2195010de1a80ca2196e0c86e8c8507aa0f7d44f560583d58160f560f560f5408a044444,0x1aa4eb6a25b39cef9bada5db623773b4afa756d44b6731387d43bdf6693bbf6a351b46d199919a6652e633b1f47d1a2eeef9bada5db78b4b11bb4111138e22d60,0x266d14b6db6cb62d9edbeda351a8da368cf023341a044446b6362236e03746b008fb31b0d454368cc461139c70e3e2222358bdb86e22ae8f8d6d4b46a351b46d,0x2977777776dfb77efa9ea7b76be6feaefce3e7bfab1fa55dfacbb4bbbb77bf6fdbada9688da896a5a368da2296db6da5db776a25bea7b6d66deddb796db6fac1,0x6a756b5e6bcd5aa9d51a8d6da8da645044e141111b450446c46eec6fd11f6d4f53d1a8d44611f08f84782235a23eb0450446c6c7d1f46f9bac54b44bb41b1bbb,0xf244bade1917411dd9ce35e1bd9d62bad77681f376ab8b73bbbb77b2bfb11ada96d52a98aa546a3511c56b5be6eb775f560afb538e3aa55ad4ea89d511b5edd,0x22351c088d88dac023ec31be390099113847022422baa23691d446d1b4662236362420037ca5ddb16299bc5d9d68db1d8d8b80777778bbbbbbbaddc5bb582efd,0x3fe436db5ad6dada88883505046a0dad506a25a5d1162f29ea27bea7be9d44f583eb10ea09d244b50c6a2259622274749624d0767a9ea0d6d11b4c8e044e1411,0x1adbef5b80d470a8fadf0da29dd1babe6eb716edbfbfb11bacdf5b79f6fcdf37f8f8cdf77e555c2baa43cb7c3eb78275d60709dd387fc7edae319b0efc4a6f1,0x1b7deb44aa435e0da3cb45a16af9badc5bb6fefec46ea5f5b79f6f9797f8f897ddf95484aa43cb7c3eb782d110e0887fc7ec866e3bf122f1ff21adbeb6b749dd,0x3625dd1ba84c0995b7967966d718f3d67a730e623375dbb75d29d7c4618bbb521e5be1f5bc139d63c0e33d1c2d9770c7ec84c0bf12728fc7dd0321adbeb6a455,0xbb90776e71f2ed1ceee76bb1b9bb55c5b9e0ef16ef64f6e35d95fdd6de59b6a1333d56de59cf56884c9d4260cea368dadb18cc5d239df375b8b76dbaedbaec4c,0x7c1444285f5d852af04ed48796f87d6f0469d3a383a747de1fb3a3381df891df1ff10df316eed8b173d5dbb07131eddc371b600f9bbbb750eeeeeb7715edde3b,0xf317fe2ffffff97fffddfff37cdc5b8b7f7f777abfbbffbfffadbeb6a74ed6df7ad13b53a351f5be1b4688d11a36f9badc5bb6c6d8db11ba9df56df7adf05f05,0xddfb77776b74ba6e2fdfa6cad3776577f7642fe3656f5be6edb8b6d5e2ec46eecaf98be8bcb4d7317de8b7cdf3716e2916d5ce77cdf3cb8b7f16fefeeeef9ff,0x194844a48b013fe924d81321c820824bfca5365a3ffede3d595f00a23e777feefffe45362232e73e93c8537892ca92cbe5365ff97d3da95da94a6fa3df3eddaa5,0x1698c8fafa6e0c82082136027e8a3ec3d116540402bfe7773f77fa282b023c3233cb0102a581c392c095a]) (by decide +kernel)) (A (f8 n53d8_1 (Y n53h 179 512 [0x2af57b8cf2f417714d47fe83ec7fb3e7efce7d59eb20388d349659fe83dfff6f9bb5c5b55d1645ceededec6c6efeeefeb7cdf2dbbf45bb22dabccdbbbb11fbfb,0xdc5a2edea3bbbb55bdbddd8d8dfdd8f51602b7cdfd5d8d6ddfacbb4b1b77623edf2ed777da03ebe0360fa3fde83f2203eafee7f500f31fbfb8dfffff67a0b14a,0x36775b76ba2ddccc778bbb112b00bff02015eaa3fc8208bfb9bfbffffff8cfb5adf6f23cbfc67fbfff97b978c7b8b9cfaf7bde338463047fff8cffffbe6ed179,0x1b9f3cbfbfa956b0d646ed9f01e3d1d3b1bbeb1fd6401d3ae51bb7711de0d67ac80e263096584d8ddf79cf6f98b76aa2edec3bbbbb5bdbd8d8dfdd8f4605dd6f9,0xc5b55cee6f67b71d4fea7f7f7fb7d8deedff657fabfffffeee7ffefefff65c8dfec4feaf3fab8fff87ff21fec9fec67ff7fff7fff752ad6b2acaa20201ee3b80,0x3e9f5289f4fa769894ed3129fdc9fdc944a26642489a7c84a484fa68a1329c844a9c444e24a72112a34d4b427d3e8953e9f49a6a113657956208b2bde55f376b,0x7e89dfa73e91efa89ece7645fa877becd27459d7ef37cda5a5d173b9d177e93b1a7425cccdfb7eda7d27eefdcc11bf87fbbe913ebf7248499fa4a194909213e9,0x6d5776fc1dbdbd17776652d2eefdbb97d4f53dbadf3745df85fc3675b8d6ddfacbbb2ec46eefdbf6d22a45be6f9b4b8bca4d111128a28be6f93369738b777773,0x2811d27a9ea5f2976aa2e5bb3ad2eeeed776fd1dbdbd1777171777f772c31fc3905d17670bd03675bd6f9bb6e2ddbaec46eecac02ef9bb454b4a2d2eceb4bbb,0x1e3fd987fb087fb6b8dfee6ffeff67bfd9eea55ad65594888969637941a8351d1e84954a1a96b2258967a892fa9efa7513d63fac43a8e483512cb12cb2302460,0x1790ffffec558ab10182cab2c55f376bb2d56182c8c1fec5cff671fd5e7f510ff60607fb1e637fb800dfeedff655962bffffeeffecf7f7fb3ec5cff613fabcfea,0x93f8caf3a1e415c73acc3e2c39fef8e358cfef3959eff613fb9ee61741830e7bdcc172ec39ef72e830060baf9be6fe7f3e6f9be6f9bd77e1fefe7860f23dac3f,0x3efffefffef60ca42c559738cb2acb157cddad0b2c655cee6e358b9ec7f20af38ca7e0dec71ac71ae0237bb05f586558858af05f05f5d85b02bb85b0ac5cebac,0xb661c372838fdfe14327b2bcab11595ef2af9bb5c5b55b56d3fd89edc753fa9fdfdedeedff657fabffffeefffdfdffec4ff627f579fd5c7ff27ff27fb27fb27f,0x18b6ab9dcdd99967b9ecea753f46f6e76bb6e789970d1bdd9ee7bacabbaee541469e93d42073bb9db9deddf69ba32c4fc579fcae39d0b1e1f09e8e7fb27302c67,0x9d7f79cacf7fb09e77cc5bb527abb860eeeeed71306e1c317be6edae88c18777091fddd6f9bb6e2dcc4778bb11b112b00bb2aee559ee4f5655dc9e9573e6e76b,0x1b1563a76cab2c55f376bb2d5636c6b9db0ebd8fe579d435ec71b63dbdd8efacab2c5782f82faec2d815dc2d9f671ced84feaf3f95c71b61d7c5875e7675e843b,0x48add760023ffee7b82e8bad10d1139ce73c0899797ff875ff3ffffffbfbfbb978e603ff7fb00dffffedfff87dbd5f372a5a323fe5dc7f978dfef6f1bffddd8a,0xcbf2d1ffff2fcb6f576caf26a88f6a72fba34f2ffa4c47fddfffe7eefb9ee3473471114cb0904e7f3ff2f21212bb222a80615b401f75b2e1c8000021980000,0x45d95254718ca6c487101b08781794bf2875ff131fffcbed352ffe3ffda6a5f7469e5ff4b7e1657cdca2f6aeffddfffc9a23890cb889c49654965f898ca6f94d,0x48ff9771ff3bbff77f77618fdd4e272549508898632c20a39624397c03e5f69a9704004d352f8a3432f80254030ada00fbad22684401abb0000009654e2705d,0xc8872000008660000084402dd760023ffee7b82e8bad10d10e41ad47151c506c41e05e5ffe1d7fc586ddd7ff7fffc3fff0ff22eddc8bedfff87dbd5f372a463,0x5c8892bac456b1915865112e9b894d160bfc6f27b80dcbeed8a3f77dcf71a903520222628cb0830fe2e3fa2012f1f2c003000009008dd91154030ada00fbad,0x1f65f488a64534cd3e9f490895de181548aa775a44b9f715ad160800add7642294fbcf7858825f65f6739ce64444924e184e7e9f4fffddfddc6471a1913a6c43,0x1ffffbbfe62fa2cad4bccbe962df37cdc5b8b72dced369b4da6d369b9a66b4da6d369b49d69b9a6d369224f2924ce2a67e4ca9953fff34d3e94a7d332f79ef25,0x55ff39904e921c829a66233f77fa28adbeb6ad355b7deb46a351b46d198661a8d46d1b45a19910df375b8b76dfdfcec661bb11ba915676fa7eb5a268af535ea6,0x38f208227490e444922c444115945372bfe7765eefe44d4191f5f44d21c7c65c44e1c8d51cad4a4237464252448464116011602484fd147fa7d365748b289a4d,0x122c1112022149024449a9156d27dd68014c44add7644494a71385882539743469a9508b0c1cc3b023e38e8d8e326f0da22249270c08688908e623d3e449fff2,0x1f274c9c6ffe528197950634576efffff6ff188aca29b94d160a7765eefeeec8192713929cb41a34d4a845860444c819137c6d420698f8d2fe1b53483d3e449,0x3e911328645091a65434910a656312222a0c68846efc00aa455b49f75ad16080044add7642294fb87b8162097d97d738d6c3928e483648c8889249c3088ea4c3,0x912c5948965965967772cb772fca57f652fb9ee613970f0e7bdcc3e5a3fe7fbe7f3fc0e230e7bdc99c44fc823fe6f9bf9fcf9be6fffff9be6650cbdc3dc25f65,0x7d369f493fb92524ee49e62c608b2d12f32d12c5be6f9b8b7168b96e8a2e5b96e5b96e5b968bba2ecae896b63b29797e97d7c968bc4b8bf96745fde2e8bfbe65,0x17f729d01de81650555b096ca0b2aaf9bb5c5b55cb6713cc9f7f4f1fc9f3f1383e138739383b6069c1e697c1383a5d2e939d2e725d2e9227fb27fd2a4fa654ca9,0xcecd953a9d955d6ed716d573b993cecd97fb71fcaf3f1473e27879cc9fec679dbcecd97b3a9d4f407a04dede7739bd9b2d9b2a753a543c73b33b31b1ceee7f32,0x3cddae2daaf17827c5b0ff6e3f95e7e289ff187c630ed91de1e76f8b61ecea7561f0f8c3dbde0e7c5b0d62ca69a56318c3586aedafc13fb962877a2ca9d2acd9,0x1b3b8f8278e49e3f13efe9e3e13c7393c76d0d3c79a5f04e0e97e278e939d2ff4974ba79e7b27d3ea4fd899532a7d369f4f1fdf894f1df89b2b0ab63165630ab,0x7cfea39f1661e7671fec671adc6b173d8fe579d4ff1bd8e35937b71afde7b05f595658af05f05f5d85fb09fdcacb02bb85b2c558ab612d95658abe6ed765aae5,0x5233cc9f7f4ba5d2e9749ce97392e56626da374913d93e9527d32a654debd377a4fa49fdc92927724d8ab1565ce82cab2c55f376bb2d573b993cec5ce5671fca,0xa51b05093a2741c9f46c077a11e91efa89ea1defa724fd23df42f7fd24a3d23db282aacd4b65059557cddae2daae5b993af069ae0dc93c7f27cfc49cf84e1ce,0xec14511c1913bb9f904fee4750ef4226ea26eec1425072222263327331cd375113752745134238e4ae8ce24e2793c9c49cd069994c51e98cca337684dd44a0e,0x7eefeca9a0d563a8b29c650abe6ed716d573a2e73275f0ed5e1b95b8fe579f8a9bfd18738e19ccde1fedecf6753a8e7a1cea1da3abb70dece39ec711651c4288,0x1e62858bcb4d73142858b7cdf3716e2916d5ce657fcd7c77fcf2fe2fafe2917ff8bff2fbbe6f9b8b716feffeefeefefefefef9ffe62ffc5ffffffbbfffffbfbff,0x1b2bcab104595ef2af9bb5c5b55cee64ff6b00dfedc7f579fd443ffe1ffc9fec67fb7fb5bc6f6e3a9fd4feff37b7fbff7b7fd95feafffffbbffff7f7ffff7f7f,0x32dd4bccbe962df37cdc5b8b72dccae69b08ec93cbf27d7c49d784e2e69ffbb4da6d369b4da67699da493e99a7d3ca7d3153e99532a7fd3f69f4927d2494a529,0x557cddae2daae5b993cd3621b9278fe4f9f8939f09c3cd3efe919e64bcd3701ba5d2e939d2f34cdd2f34913d93e9527d32a654fa6d3e927f724a49dc93cc5f45,0x51128bb7b1ecf513df53df53df52f98b76a96ecebbbbb5fdbacc629f179d0ed37cdd6e2ddb78b90588dba5d3720bbfbf4df05a6eec02eecaca0aab352d94165,0xa4d268893aca0594e2227ac49a2222a624d12849a4d2c9d9ea27bea7bea7bea23189863111111118c4463118cb44bb2059b7d2279d3ce9f488ab2c55daa6220d,0x3721cdfdb77d6ddf482264797920594c19444444441a88931441aa059a8d44b6cb2d1154c49a25093bb6318cbb2ecf513df53df53df5102ca60ca222222220d4,0x19d139ce739b6efadbbecce9b4735450835068413b1e1308e91ba8739ce739ce778c5bc06f11ce6e9651bce734b4c20b2a6e9b95778c6318a3140d1b7739b8d3f,0x2370984c6313c4c7181c63159c32b6bee7dd688e313a2745dddbaedcdbbeb6efb3900010012220d41b84c22263139ce73c62658c627349e106cc2c8d3a78c4e8,0x1e73f9ce7f39ce739c41a88898444441a835106a0d1a888834ea27ac4f5887510906a1d44b3d622222a620d44a06cec635106a59451d9ea27befa9efa939a0d4,0xfff39ce16181739ce16181739ce73874da6a732e7398739ce73f9ce7387739cc739cf73858605ce739f5f5f5f5f5f5f5f5ce7f3eb9fce739ce739ce739ce739c,0x1f7b986139e184f9ef790f72739ccb09cd74cb0e4f9ef21e43dce1d3c4f139cffff0f9fcf9e87be7f3f9fcfe73ff9cfffe6f9bf9fcf9be6ff9bfe6ff29bfca6ff,0x2346e318c63058c63182c731ec7b1cc6318c630589e318c6303468d1b8c63139ce78c7e278fc6318c34d34d6318c34d34d7e0b1f82c34d34d7b9ee617436661c,0x7c17981d8630c61860444586058050b84da6a739ce7861f84f0fc08889a6934d269a4d349a69134d22f69a45ed3489a6934d2c6318c6318c6318c6318c6068d,0x1e344458222fff22f997f3fded7b5f3f9f917fccbffcbcbf9fcf2f2ff2ff2ff22ff22ffff2c0291618160142e0586186058050b81d369a9cc8bda6cd811730f05,0x6d1939dd95cfed1939dfdf2698699cc5d4cd4c8b101a604c11d1ceee7f32bfb29d4dbba9bee7b84445cf7b8444445ce7bdce34d34d111111110dc2e7bc878bdc,0xdbdc50777241f33e1fdd973175322f269898398ba989822dcf934cbe6e2dc5700ee773995ff235973cbf45f5f229d789e2e739ceef9be6e2dc5ba9b7536773,0x6f98b77162c54c1773d1dcdee7e37b9f377773099777fcddced7716d578b9bbddddf37715eee23b771aecc0]) (by decide +kernel)) (f8 n53d8_2 (Y n53h 179 512 [0x4e91de1d3bef21e3bee1d1a74e9dc1d3a77def1d3a76674e9d3be43c7468d1a3675367534e9df3b33be77c77c77def7bc17c17c142f8285ff11dff11df05f05,0x1b8b76db5673e477e380fdd88dd48ab697aedbeba5eba5feba43e245eba42245ebb765e3be3a74e9d3a77de3a74e9d3a74e9d3bef790f1d1a3468d1a348ef0e9d,0xbe877e381fbb11bae315b5a6adc63186b1f821f12c3422d3576d56d0b6d70c2b6850b690cd5f12af07d6f8796e038c302760385701a8da369c2d09c7110df375,0x11fbb11baf395e5bce72de739cfe707c79ce70479ce5df2b6e2dae315b718b48715c095783eb7c3cb48718c0e3038ae06a368db81c0e318386f9badc5bb6f178,0x1fadbff6ffffffff8f8debfffffc46f5fff77f5b796d70c2b6f396f070af04abc1e5be3cb7838e704ee0d46a3cb78369c2d09c773c37cdd6e2ddb7f57f5f57e3c,0x1b65a2594897e521f12966232cb772d6d0b6d5a6ab6850b6f8b3475f12af8fadf1e5be38ff123c6a351b46d205a1227e437cdd6e2ddb7f7ff7e3e3f7f63e375f,0x23e3e223f5b6305b5a25adb44b690b3875a04abc1f5be1e5be38a25c08d45128d46a368db40d128d13a28386e5badcb76dcb72d17e381fba2c681baca456d948,0x3716d578b206c6eeec8bbbbbbaddc57b7bbbfbfbbe0bfe7efeeefc6a351b46d16866351b0da2a1a048f11271f71bd088cc4446b636fb18b8b8c362237e3e237a,0xd6d11b5a113bc44847c46f4222d01d44575446d1b4703201111a88c8046c46ec46fc7c46f42420022257cc5bbb62c56aec8fb15c8defdc6883bbb678f9bb5d6b,0x2888539a5907324e2793c9c43a6939ce6c62231934a27427a6281a7349d13a18c44a26944e849a7d139fa4e89d047a47bea27a9efa9e85effa493f67ed1ecfd1,0x5cadc7f2bcfc51cff461e73be6ed716d5745cfef0e33cede76b90decea751cf43ce89cde6f6f3bb1c4594710a228a08f993fb94e7773a1de8463118ca12844,0xfbfb8dffffe83fd059f6294af57ba0fff7fd7b3d9d4ea7a1c87b3d9d4ea79bcc9df335c5c6cefb1bbbbbb8bbffbfbcdfc46caa28d563a8b29d050a279daca3,0x15088d6e0231717186eec6c446fc455db49bc11f6d3afb137ebc9ae07d1ff461f904dfa29d4e89ae3f7fb3fec79fcf9cfab3d613788d3483e33fa26d967cea003,0xfbd9ecab3aa877a40decf6e3bbf94e329de6e9f4e222e367808ddddddddc5fddd5d5137cefe8d46d6d46da0468e31a8d782fe23e1718447d6088d6888d141111,0x8cc4446c2230d18b8b8c375b1b111bf115740044bd5d26abd547f904105efffffee5f326cb64b9ef708c6081f19ffbfbfffdd06d9ff19fe33ffed6b7dbc8ffff,0x6c1acf26fabbcf79ebd94eeaa1de94327779d9e767753a9e6f32eeb888b8c346ef67777717f775766ef31ada22aa046923217f116c8b8c2233a88cea2368da38,0x52d40befa153ed2f7fd2b7d6dbefbd8bea956b59565504d26d2c674ebfac26fac73a76653a9d11de5acf596e2630824d19d6b658fefea1aea39d2ad68dd808dd,0x7fd2d4b6b28352df2792d2ac9d6d9b6695bcb7d6fade5bef25b3b6b36db6db6cc6db343368d6e2de5b153762d66d44b506c543adf8b66c5fb62db6c5f7bef6d4,0x1f7de99f5104f502fbe854f42f7fd24f7bef7defbdf73dcc0eb370e7bdcc172ec39ef70eb36cd3b0f5dfcff791f66fbd07f461ffcdf37f3f9e6669be6f9be6ff,0x28822159390c8d44f27910ab27259b6692713c9e4e27bc9595cbab282220720d323538981a3199a5658c5d59411103906991a8727b1966d9be8f51b19471b19e,0xa154ea81952af13d5f272b39a56b5ad52a36b3c566866b3ae2a55af3cd79441a93c73343abfcd547cfd79ad79afad57d44f50ef7d393ea5effa559d6becfde7d,0x70351069c9897708724ceab8ce9a6289770346a20da0e4c4bb8424fc18077a110504414118f486bdf513d4f7d4f42f7fd2423d23da3d23da8d4ad4e403315444,0x1c62de3595374dca77760d6e3a68e7a3658c766eee773c63146281a35ddfdfc882e6323d23d208f2f241a98c1c92ee111110b1e831c49c4f27938871c981d91d9,0x1c2126310c3a69808020c0d441a72621984393ceab0cef47b0d3369234cdc7ad7bea27a9efa9e85effa4877a77a77a77b450835068ecd387839d25d7c0eccbb8,0x19c32b6bee7dd688e318660f010088e0670c1a66d44699b7776ebb7483d907a004004835318392198444442c4d218712713c9e4e21c72602086606a20d39310c,0x4ed9a74ea1d3a74e9d443a98c21d4f3b669df47b8c5994b18b33defbdf513d40befa153d380e97b31dff493defbdf7bef598308106a0dc1c290c1c0410cc6315,0x7ea55e6cc3e6bc85e70e5ae5ae6b5e7ea45e455a91115488888888ab522e79243a874e9d43a7513c9e4423bc43a749389e4f2713de43a74e9d3a887531843a93,0x255a9cd347546b5831a680cc624036b0656ad60ce79688abeaf0bc5ca95482954aad1608ab56888ab8050b815675fa954ab5b38eb5a85ae156aad157f9ae0f9,0xf2a1baa36d431b52accec60ead4ec60eae06e0699aceb8a9543756b691d6b5edda8dae2a740875fe6bc3e7ea1babcda07cd79edde46f38e4ee6b5e7ea4d7e0c,0xdbfffcad66888ad8050b815bf9fe4ad6e79b72179c396b96bedf6fb7dbed6fb5b0b7dbfedf6fb736e7edfffff6b7fffdbfffffffff9e7fed6f38eafabc1beedd,0x3ccf99bdd6fb366df67b32d66bb6b5add6b75add6b75919ca32dcfd89763fad0cad67b9eeb5baeebbadd11196e96ec7873e799dbad6b7795bd6ffffe5ac4562,0xcb697ec52fca56b4ad586ca44b2d12ca44a44bccb2dad2ce76f5b96ef5ddcb5add775b16397a3c16e9d6b3dc5bb6b75dc5bb6e2b7f2777235ad3e799db99f36e,0x3fcfe797979797fffd075bd6e4be9796b0d1b62b7cb8968b5a8c4b45a5a25a1c43b512d12ced6e79b7318391bccb2d145bed8b7da8b5a8b586da5b512da5b4b6,0x122222222222222ffff7b9cf7b9cf73dcc607618c30c0b0c0b9ef708888eec30c0a78618173dee5d34d4f0c3fec03c3fcbf0fe7fbc8f6be7f3fff22ff22ff2ff2,0x2f271bfdbc88bc5c2f1708888889a2c11113444458050b811791dc444532222c0285c1a69a688bcac432f2222b58c8b00a17069a69a9ce73f222f22222222222,0xa94ac3bd487d35de9a37b770dc5e7e37bbb7b9dddddeceeab7f7728a8dde4a3b5b064ee8b2f67b29dd4a77529587721a7722ddeeddeeec9dddddeceeab77ff7f,0xc3273c4e70c9e06cc2c8d3b189c0c7041fceca3b18fe78984181b30b234ec62739ce7f2026be404d61a6b035a9034d630d4da903536a40d4dde6f67b29dd4a77,0x945c6232a1908b406351ada236da236e04640d08c808444446a362376236201e3e32b1894e73f059e0df059e0dc0d1b82c1c763071d83b183b181b81a58c60ee,0x54ea7b73db9c5efe30327f72960ecd96cd953a9d2a243e9bd363e3988cedcef6ef1198d6635b446db4455811a98fa688d446130444446c2370e18b8b5d1b0011,0x7fffffee83fffffff940ffffffffffc8ffffffffffff9cede571fcfc55953a563a69cf873aa83b367a6d953ae9aa770c2608cea33b0da2a198ce1c37b9decf67,0x8bb8805d8b171058a559ffffe30dfe2e8742e875377ffffb4410d1047fff8742e8ba1d3b46b81db073e1ffffcfc3a1745d0e8869a20bfffffffffc3affffff,0x1b0e8d52a9c355962a2cdd65933b154a8a32ac9bac5451b167633aafb1477ec3a755ddd3a32953728ea9562ac50d65d46ab3c5db3ec1745d52b102acb142ee20,0x1f21e2269a243de40972e243de40e69a38972e2410f79040e69a39f03ceed3079ddf178bdef7bdc05c1e2f178bc5e2e2bec50c7463b374dd64dcae294371476c,0x339ce73f178bdef7bc5e2f178bc5e2f21e42b2bacdaca1ef21599aeaca1ef20e11cecd9d6465d5943de42ecc1acd1a634c6f05f05f7bdef05f05f05f05f05f05,0x177465c473bb9d6e76b8b6ab9dcc61ae2c377930db366cdd06d9b2a753a544c61ba1bb211cdde73bb9f90f1134d121ef20535c487bc81cd35329ae243de40e69a,0x1186b29dd4d9b2aea39d28375dee63b364376ca9d06ea89e6ee8c3026e4f3b394ec75d4e754f379bbc773]) (by decide +kernel))))
  have e8 : 175 = n53d8.length:=by decide +kernel
  have f9:=S n53cfg (nx:=n53x8) q8 e8 rfl
  have q9 : L n53T 9 n53d9:=(f9 n53d9 (Y n53h 179 512 [0xe0734d1cba1a2caec68b2ba6298b80a6298a6e02e098a6298a6298a6988803700540abc3438028c5c181923387014bc785e8a683c38086c380a303c062e0e02,0x1630e7cd650f9a346e42682e1a7491b206666640c5e8e6b974c69a327191cc69f0310734e6628f82658052269a2c0285c0b9bcd2c0285c0e69a38b9bcd2c0285,0x637019cd031746e5c0646e5dcd5cca1f3574e374d74d7e398193e6ae9b247cd9c6e9ae9b0473032739ce6bb9bcd5d1b972e8dcc218180630c735f0d8e39cd803,0xd7759e3aeedd61aba6b035aba69af6718670daba6ae9aba6ae9a3267036101a86061becaec4b8785a0ce9a8f0bd19c3617033a343c0c7706266a6c7034ba372e,0x1e12ee21e5dc43d34dce0e21e33c43d2c1f10f4d87c43c3710f46c7c43c321cc0d1b8f64ce0ce17630370371cde6e06ae5c34ec60ec7379b81ab970d3b18399a3,0x50f19410f0c82032087a383410f707a6f4de43dee7b84d345cf7b84b97173dee1cd34717d2e2e7bdc3be9afa680fe9a23fae170909b93710e70c919e170b85c2,0x7de43c8565719aca1ef21599aeaca040410f20834873333ac8cbab24043c8790698c63234c698de0be0bef7bde0be0be0be0be0be0ab9043cb9043c821ea30d0,0xfbc8191a34cd6465d5943de40c8d1a33506335463782f8299f790f7bc17c17c17c17c17c14ca0878ca0879043c320819410f19410f0c821e32821e33e9bd3790,0x122298a6298a62bd4d34d35e8a62989715e8a9e32bd10c1502402de8b81abd1196af4534d30d7abd147477abd1705e8bc8790ac8d1b5940ca0879042b2b975650,0x3ecb84671932646cdd6c0ce8f8dc0318ee03a63a63af471506052269a268285b3497c36e0cb164285c5939a68e2ccd6d8cb164285c5939a68e6c8f335b43ccd2,0x132e119c1bb375ce30dc67375c833271932737879bae21e6edd1d747193ae8c9dec9932df19d757475d5d1d7475d1cb8372d0675406e61ae3863281c838c6319,0x3e5fc0434df378debbf80aa23fe021bd0243c62e0f32467f80a403fbd14dc7e8c29a6f186f0dc65d233264e327193264c86e5f8dd030dc65a43728cc99f64c99,0x468f0d1866665188c98c30dcc464f811934e64623265f41489a68be8285fa2600de032fa0a17e8e69a38bf99f20cfaf0b20cf23dafe67f33fcbcbcbcbcbc9de3,0x33d826f70dcc1861861b9836c032306191931867b97437b0dee19a037a0c6788f60d81e439b646f31cc6e673065c8c464ea434623264019183213af8d0462306,0x122e88a1750b819d531d0601c3508460428186186a22e3a1b033a703a1187193347051311351c043dc33e0636c0cd1ec0f70cd41ec033dd37b8e634dea319bc3,0x7e53067f0c6a0ea0ea0cd034a63046fd1ca60cd31bf0631decd143ec674a651cca0c8d40c668323506681a8e651cca08388386388188f668a1f432083883aea8,0xdd4c8ba9e1f061ff3fde4791f3f9ffcdf37f3f9f37cd7a9a69be69bdde3f9bfd74d37d50734de3726f43937c5877534d37fb26669a6fe09a61be6f908fe6f9a6,0x123daf788fe103ff9be6fe7f0ccd34df34df37cdffffc134dfc134de3726f43937dd4d3704d37f04d378df37f07cdf34dfee7b985d11873dee613838f0e7bdcba,0xf0143c7312e2e02aa8cb808803700540ac03438028c5c0d19232d7014d34c34d185231cc62bd5e8bdcf73069ac39ef730610e143c39ef70e69a3b0f848ff9fef,0xcd34d7445e8ae88e02188e02ba206232648a83029134d134142d9a53870c9698142cce69a994e1a325a6050b339a6a739ce64445314c5314c534d7a2880e69a6,0x168285ba6192618e263232142996f8ce6ae9a3888890c8c850a65f4321aba688790c8888c8222298a629a63246669a6298a6298ae8b80ae8b80860a81201462,0x574d37a1c9bc6e4de6669beea69bdba39a6f910e6c3f99fcff7dd11e45d7f33f99f3707fcdf37f3f9f37cd37cdf0f1cd34df37cde34de4642913386d5d34574c,0x17d8ce9fb266739ce68c98d39e8e634ee8eba38c9d7464e3264eba99d757539a7c074c7704e675d4fdcf730ba230e7bdcc18c3920f0e7bdcba208ba9bd7839a6f,0x19a6880e69bfffc20332b1993271938c993264209ca873333938e6e119c66667d932b8205e8e7581ca46ba63194268498634fd9708ce32666104e5039999c9473,0xfb937b2c734deba69bd0e4de3726f3334df75360c71cec7873dee5d5d1045d5d4d7a9b0f9d0ff9fef23c8f7c8fe6f9bc6f798fe723ff9be6fe7f3e6f9a69be6f,0x233679835847cc1861861b9833803231193464c61b9830cd95d8e8436c8cd11cfc634206e0381111cd3bd358734f87c139b687391cc6e67306f73dcc2e88c39e,0xf3cccd37cdf37cdfffed91a8a319c0678dc06c8cd51b803180d9660e75b1d106ba630c84d0a08c619b036b8cccccb813c1cdb33a18e634e80319c439b813186,0x334df37d1c735d4dc43de207305cbb0750e69be6f968e62073c87b97464cdd61ebbe00399fe3f9be6fe64c379039e87bc8f33ef41fcfc7ff37cd34df37cdc426,0x1720cc99928eb3f437d2032082087901901be86fa1be86faf05f059bc87a6f0de1bde43def05f05f05f05f05f059bd74d37ae990f73c40e4c8730ba3387b3319,0x11a8031bc17c166f21e9bdc1e207bc87bde0be0be0be0be0be0a8786410f0c8786410f20821eacae335919043c8786410f790acae5d5919043c878641043de190,0x7cb9043cb90f101043c82087ab2b8cd64ca08790f5206821ef21595cbab280c820821e40808394664cc9c759197566023410f21e190410f788083f0631919ea3,0xfdd115d34d5d173dee3ac6537cdf301917379a5cf7b974d3575021fcdf378dfcd2fae0f9bfcff791ed7bd87f421fcd37cdf312e98bf9fcfba29bcbcbcbfffd0,0x3ddd1b9834ba37339835847cc1a6858f816c39aac3e08a0f9abb9b5c1f3570cb970d091cbb2ec487061b6c73a1c34637339834dc048726f9bc6e7b9ee1929be6,0x23199757035c8cccbb4a1d2c72ef365d5c32e9746760dda3462dc75b1d5c7311cc86b9923e6f379ab865cb86738e5d976503300c0300c030061970c377746186,0xbf470c8635d7b8daed0c6d766860ef4b31cd591f04546bb9bcd5c772e5c7742870c8644c7071b7073b1c386d75e03920dae8c30c82e1864170c373570d5d1ae,0x2b8ee5c7719862d06b51998653074d1c339b0c5c772e861dcb972e5cb9943e6aee6ae3b972e3b9d0386432543818e08319aed6c75a18cd7577379ab8ee5cb8ee,0xba46346cac70519d43c87863ab8e8d5d1ae3a403be43c75fc31a3467c0c6a28c69bc87a6f707bc17c77def7bc17c17c17c17c17c15943e6f3505c31dc82e18ee,0x5018ea08790f20748081d32750f21ea70ce9d1a34e9df78ebb86750f21e998ce9d5cb8e900ef90f1d]) (by decide +kernel))
  have e9 : 26 = n53d9.length:=by decide +kernel
  have f10:=S n53cfg (nx:=n53x9) q9 e9 rfl
  have q10 : L n53T 10 n53d10:=(f10 n53d10 (U 256 64 [0x1b34cc341ab51a1b34b81a341bb4cb1b34b7c834ba1a1ac31b18ca1b3418c734bd1a1a18bc18c5181bb3c91b34b6c634bf1a1ac1beb9c4c018bbc218]) (by decide +kernel))
  exact hh4 n53B q10 (by decide +kernel)
def U0:=0xf0a3f2a14003c08
theorem B0 : baseOK U0 n53R [(0,2,3),(1,1,3),(2,3,7),(3,2,10),(4,3,19),(5,1,33)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n53R U0 11 :=
  hh60 (show hh23 true n53R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xcb8743) n53B n53L (by decide +kernel))

def raw : Nat:=1083748110292761608
def wit : Circuit:=⟨[⟨.and,[3,2]⟩,⟨.and,[4,0]⟩,⟨.not,[7]⟩,⟨.and,[5,4]⟩,⟨.or,[9,1]⟩,⟨.or,[6,1]⟩,⟨.and,[10,2]⟩,⟨.not,[12]⟩,⟨.or,[3,0]⟩,⟨.and,[11,8]⟩,⟨.and,[14,13]⟩,⟨.or,[15,5]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh73 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=U0) (V:=13) (p0:=3) (p1:=19) (p2:=51) (p3:=55)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128471__k13

theorem PEqualNP.Outside.V_meta_128471__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083748110292761608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083748110292761608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128471__k13.upper, PEqualNP.Outside.V_meta_128471__k13.lower⟩
