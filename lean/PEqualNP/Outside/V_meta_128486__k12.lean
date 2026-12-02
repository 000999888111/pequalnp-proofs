import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128486__k12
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
theorem hh5 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh4 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh59 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh4 rows) = kept k (hh4 rows a) (ws.map (hh4 rows)):=by cases k <;> rfl
theorem hh30 {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh4 rows (comb d a b) = comb d (hh4 rows a) (hh4 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh60 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh4 rows goal) s (ws.map (hh4 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh59,hh30] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh40 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh4 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh4 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh2 u bs (hh4 rows goal) → L ≤ q) :
    L + mass (ws.map (hh4 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh41 nc (hh60 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh31 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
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
    ((kidW rest a b z ka kb).map observe).map (hh4 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh4 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → c.2.1 ≤ p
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
        exact hh17 rfl av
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
def Wd : Index Nat:=(IB 55 (IB 27 (IB 13 (IB 6 (IL [0xf0ffc0cc,0xf0f00000f0f0,0xf0ff00000000,0xffff00000000,0xcc00cc00cc00cc,0xf000f000f000f0]) (IL [0xfc00fc00fc00fc,0x808080808080808,0xa0a0a0a0a0a0a0a,0xa0a0a0aaaaaaaaa,0xaaa0aaa0aaa0aaa,0xc0c0c0c0c0c0c0c,0xccc0ccc0ccc0ccc])) (IB 7 (IL [0xf000f000f000f00,0xf000f00ff00ff00,0xf00ffff00000000,0xf00ffff0f000f00,0xf0f0f0f00000000,0x2222222222222222,0x22aa22aa22aa22aa]) (IL [0x2a0a2a0a2a0a2a0a,0x2a2a2a2a2a2a2a2a,0x2aaa2aaa2aaa2aaa,0x3000300030003000,0x3030303030303030,0x303f303f00000000,0x30f030f030f030f0]))) (IB 14 (IB 7 (IL [0x3232323232323232,0x3300330033003300,0x3333000033330000,0x33ff33ff00000000,0x3f003f003f003f00,0x3f330f003f330f00,0x3f3f3f3f00000000]) (IL [0x4444444444444444,0x44cc44cc44cc44cc,0x4540454045404540,0x4c4c4c4c4c4c4c4c,0x5050505050505050,0x50f050f050f050f0,0x5f005f005f005f00])) (IB 7 (IL [0x7070707070707070,0x7700770077007700,0x7f007f007f007f00,0x8080808080808080,0x8800880088008800,0x8888888888888888,0x88aa88aa88aa88aa]) (IL [0x8a808a808a808a80,0x8a8a8a8a8a8a8a8a,0x8f008f008f008f00,0xa000a000a000a000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0aaaaaaaa,0xa0aaa0aaa0aaa0aa])))) (IB 27 (IB 13 (IB 6 (IL [0xa2a2a2a2a2a2a2a2,0xa888a888a888a888,0xa8a0a8a0a8a0a8a0,0xaa00aa00aa00aa00,0xaa22aa22aa22aa22,0xaaaaaaaa00000000]) (IL [0xaaaaaaaaaaaaaaaa,0xc000c000c000c000,0xc0c0c0c0c0c0c0c0,0xc0ccc0ccc0ccc0cc,0xc0f0c0f0c0f0c0f0,0xc4c4c4c4c4c4c4c4,0xcc00cc00cc00cc00])) (IB 7 (IL [0xcccc0000cccc0000,0xcccccccc00000000,0xcccccccccccccccc,0xccccffff00000000,0xcf00cf00cf00cf00,0xcfc0cfc0cfc0cfc0,0xd0d0d0d0d0d0d0d0]) (IL [0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00,0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f0f0f000000000]))) (IB 14 (IB 7 (IL [0xf0f0f0f0f0f0f0f0,0xf0ff000000000000,0xf0ff0000f0ff0000,0xf0ffc0cc00000000,0xf0ffc0ccf0ffc0cc,0xf0fff0ff00000000,0xf7f0f7f0f7f0f7f0]) (IL [0xf8f0f8f0f8f0f8f0,0xf8f8f8f8f8f8f8f8,0xfafafafafafafafa,0xfc00fc00fc00fc00,0xfcccfcccfcccfccc,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc])) (IB 7 (IL [0xff00ff00ff00ff00,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ffff0000,0xffff0f0000000000,0xffff0f000f000f00]) (IL [0xffff0f00ffff0f00,0xffffcccc00000000,0xffffcccc0f000c00,0xffffccccffffcccc,0xffffcfcc0f000f00,0xffffffff00000000,0xffffffff0f000f00])))))
def n0T:=0xa8eca8eca8eca8ec
def n0R : List Nat:=[0,1,2,3]
def n0E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 8 8 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f3:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 2) rfl rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n0B q3 (by decide +kernel)
def n1T:=0xeac8eac8eac8eac8
def n1R : List Nat:=[0,1,2,3]
def n1E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 8 8 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f3:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 2) rfl rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n1B q3 (by decide +kernel)
def n2T:=0x9898989898989898
def n2R : List Nat:=[0,1,2]
def n2E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 3 5 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=(J (J (J (V 110) (V 126)) (V 70)) (J (V 61) (J (J (V 24) (V 27)) (J (V 82) (V 91)))))
def n2d1:=F Wd 110 ((U 64 85 [0xf5b]).take 2)
def n2x1:=(B n2d1)
def n2d2:=F Wd 110 (Y n2w 126 128 [0xfc893])
def n2x2:=(B n2d2)
def n2d3:=F Wd 110 ((U 128 73 [0x14a33d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f1:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 0) rfl rfl
  have q1 : L n2T 1 n2d1:=(f1 n2d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n2d1.length:=by decide +kernel
  have f2:=S n2cfg (nx:=n2x1) q1 e1 rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 2 = n2d2.length:=by decide +kernel
  have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh5 n2B q3 (by decide +kernel)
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
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 4 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3d2:=F Wd 110 ((U 128 73 [0x14a33d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n3B q2 (by decide +kernel)
def n4T:=0x2c2c2c2c2c2c2c2c
def n4R : List Nat:=[0,1,2]
def n4E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 3 5 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (J (J (V 75) (V 77)) (J (V 79) (V 126))) (V 70)) (J (V 82) (J (V 110) (J (J (V 18) (V 38)) (J (V 52) (V 61))))))
def n4d1:=F Wd 110 (Y n4w 126 128 [0xa0e2])
def n4x1:=(B n4d1)
def n4d2:=F Wd 110 (Y n4w 126 128 [0x1526cf6d76c7])
def n4x2:=(B n4d2)
def n4d3:=F Wd 110 ((U 128 73 [0x14a33d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1 : L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2 : L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 4 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh5 n4B q3 (by decide +kernel)
def n5T:=0xaf20af20af20af2
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x4261) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil)))
def n5C:=(BC (C 65536 4 1048576 25 [0x10045100410000080000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,4,5,6,7,9,11],[0,2,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 4 7 9 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5d4:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 4 256 [0x3254]) (by decide +kernel))
  exact hh5 n5B q4 (by decide +kernel)
def n6T:=0xacacacacacacacac
def n6R : List Nat:=[0,1,2]
def n6E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 4 4 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6d2:=F Wd 110 ((U 128 73 [0x14a33d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 3:=by
  have f2:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 1) rfl rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n6B q2 (by decide +kernel)
def n7T:=0xae20ae20ae20ae2
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,3,11)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xcccc,4,[0,2,3],false),(0xff,3,[2,0,1],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x4261) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x264) n6B n6L (by decide +kernel)) (zNil))))
def n7C:=(BC (C 65536 4 2097152 24 [0x8023a000000000100000]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[1,5,6,7,9,11],[0,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 4 6 10 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (J (J (V 111) (V 126)) (V 70)) (V 82)) (J (J (J (V 4) (V 5)) (J (V 110) (J (V 59) (V 98)))) (J (V 61) (V 96))))
def n7d3:=F Wd 110 (Y n7w 126 128 [0xf9a1391])
def n7x3:=(B n7d3)
def n7d4:=F Wd 110 (Y n7w 126 128 [0xf7d1afa395f31])
def n7x4:=(B n7d4)
def n7d5:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 6:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0x48180ab]) (by decide +kernel))
  have e4 : 3 = n7d4.length:=by decide +kernel
  have f5:=S n7cfg (nx:=n7x4) q4 e4 rfl
  have q5 : L n7T 5 n7d5:=(f5 n7d5 (U 8 170 [0x5c04490492048249249]) (by decide +kernel))
  exact hh5 n7B q5 (by decide +kernel)
def n8T:=0x8a808a808a808a8
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 4 12 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n8B q3 (by decide +kernel)
def n9T:=0x8f008f008f008f0
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zNil))
def n9C:=(BC (C 65536 5 131072 30 [0x1004380204008a00420000]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 5 5 11 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d4:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh5 n9B q4 (by decide +kernel)
def n10T:=0xaac8aac8aac8aac8
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 0 7 9 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n10B q3 (by decide +kernel)
def n11T:=0xef20ef20ef20ef2
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4261) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n6B n6L (by decide +kernel)) (zNil)))))
def n11C:=(BC (C 65536 10 2097152 24 [0x2008690045533a089a0842004290041000002000030000100000]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 10 8 8 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (V 82) (J (V 70) (J (J (V 114) (V 126)) (V 95)))) (J (J (V 61) (V 96)) (J (J (V 110) (J (V 92) (V 111))) (J (J (J (V 6) (V 11)) (J (V 13) (V 28))) (J (J (V 97) (V 98)) (J (V 112) (V 113)))))))
def n11h : Code:=(J (J (V 10) (V 0)) (J (J (J (J (V 8) (V 9)) (V 3)) (J (J (V 4) (V 5)) (J (V 6) (V 7)))) (J (V 1) (V 2))))
def n11d3:=F Wd 110 (Y n11w 126 128 [0xf2cdac44f87c447])
def n11x3:=(B n11d3)
def n11d4:=F Wd 110 (Y n11w 126 128 [0xde37798fbfde113a23b9d115ce867])
def n11x4:=(B n11d4)
def n11d5:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 6:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 8 170 [0xdbf]) (by decide +kernel))
  have e3 : 4 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0xbd0054118ac032549111000]) (by decide +kernel))
  have e4 : 7 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5 : L n11T 5 n11d5:=(f5 n11d5 (Y n11h 10 32 [0x56378d84e26a280d2fff73ff74ffe]) (by decide +kernel))
  exact hh5 n11B q5 (by decide +kernel)
def n12T:=0x88fa88fa88fa88fa
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 8 8 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n12B q3 (by decide +kernel)
def n13T:=0x88a088a088a088a0
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 0 4 12 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 4:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n13B q3 (by decide +kernel)
def n14T:=0x88f088f088f088f0
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6421) n6B n6L (by decide +kernel)) (zNil))
def n14C:=(BC (C 65536 1 2 512 [0x0]))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 1 6 10 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n14B q3 (by decide +kernel)
def n15T:=0x8888f0a08888f0a0
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0xaa00aa,3,[1,2,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x60421) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n14B n14L (by decide +kernel)) (zNil))))))
def n15C:=(BC (C 65536 5 4194304 23 [0x1000002000018000080000000000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[5,7,12,13,14,15,19,23,27,31],[0,1,2,3,4,6,8,9,10,11,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 5 10 22 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=(J (J (J (V 1) (V 68)) (J (V 70) (V 82))) (J (J (J (V 110) (V 126)) (V 100)) (J (V 61) (V 96))))
def n15d3:=F Wd 110 ((U 128 73 [0xc111e81]).take 4)
def n15x3:=(B n15d3)
def n15d4:=F Wd 110 (Y n15w 126 128 [0x6fd18de98])
def n15x4:=(B n15d4)
def n15d5:=F Wd 110 ((U 128 73 [0x64c14a33d]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 8 170 [0x2d]) (by decide +kernel))
  have e4 : 2 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 8 170 [0x46c91e440]) (by decide +kernel))
  exact hh5 n15B q5 (by decide +kernel)
def n16T:=0x8f808f808f808f8
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zNil))
def n16C:=(BC (C 65536 1 2 512 [0x0]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 1 6 10 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 4:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n16B q3 (by decide +kernel)
def n17T:=0x2eee2eee2eee2eee
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zNil))
def n17C:=(BC (C 65536 1 2 512 [0x0]))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 1 10 6 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n17B q3 (by decide +kernel)
def n18T:=0x2aea2aea2aea2aea
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6412) n3B n3L (by decide +kernel)) (zNil))
def n18C:=(BC (C 65536 1 2 512 [0x0]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 1 8 8 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18d3:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n18B q3 (by decide +kernel)
def n19T:=0x8a8f8a808a8f8a8
def n19R : List Nat:=[0,1,2,3,4]
def n19E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[2,0,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0x30303030,3,[0,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[0,2,3,1],false),(0xffff0000,4,[0,1,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x86421) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86204) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x6482) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n8B n8L (by decide +kernel)) (zNil))))))))
def n19C:=(BC (C 65536 7 4194304 23 [0x300000a00002000006000008000040000000000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[3,5,7,11,12,13,14,15,19,21,23,27],[0,1,2,4,6,8,9,10,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 7 12 20 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d5:=F Wd 110 ((U 128 73 [0x64c14a33d]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 6:=by
  have f5:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 4) rfl rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (U 8 170 [0x24d63440]) (by decide +kernel))
  exact hh5 n19B q5 (by decide +kernel)
def n20T:=0x2828282828282828
def n20R : List Nat:=[0,1,2]
def n20E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 0 2 6 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (J (V 126) (V 8)) (J (V 46) (V 70))) (J (J (V 82) (V 110)) (J (J (V 18) (V 52)) (V 61))))
def n20d1:=F Wd 110 ((U 128 73 [0x345db8908]).take 5)
def n20x1:=(B n20d1)
def n20d2:=F Wd 110 (Y n20w 126 128 [0x27abbc])
def n20x2:=(B n20d2)
def n20d3:=F Wd 110 ((U 128 73 [0x14a33d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 4:=by
  have f1:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 0) rfl rfl
  have q1 : L n20T 1 n20d1:=(f1 n20d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n20d1.length:=by decide +kernel
  have f2:=S n20cfg (nx:=n20x1) q1 e1 rfl
  have q2 : L n20T 2 n20d2:=(f2 n20d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n20d2.length:=by decide +kernel
  have f3:=S n20cfg (nx:=n20x2) q2 e2 rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh5 n20B q3 (by decide +kernel)
def n21T:=0x6a6a6a6a6a6a6a6a
def n21R : List Nat:=[0,1,2]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  zNil
def n21C:=(BC [])
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 0 4 4 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=(J (J (V 70) (J (V 126) (V 63))) (J (V 61) (J (J (V 11) (V 82)) (J (V 110) (V 112)))))
def n21d1:=F Wd 110 ((U 64 85 [0xffd]).take 2)
def n21x1:=(B n21d1)
def n21d2:=F Wd 110 (Y n21w 126 128 [0x9f9713])
def n21x2:=(B n21d2)
def n21d3:=F Wd 110 ((U 128 73 [0x14a33d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 4:=by
  have f1:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 0) rfl rfl
  have q1 : L n21T 1 n21d1:=(f1 n21d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n21d1.length:=by decide +kernel
  have f2:=S n21cfg (nx:=n21x1) q1 e1 rfl
  have q2 : L n21T 2 n21d2:=(f2 n21d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n21d2.length:=by decide +kernel
  have f3:=S n21cfg (nx:=n21x2) q2 e2 rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 8 170 [0x306a]) (by decide +kernel))
  exact hh5 n21B q3 (by decide +kernel)
def n22T:=0x2ce02ce02ce02ce0
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6241) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n4B n4L (by decide +kernel)) (zNil)))))
def n22C:=(BC (C 65536 8 2097152 24 [0x80200900812008810020000002000030000100000]))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 8 6 10 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=(J (J (V 82) (J (V 96) (J (V 24) (V 63)))) (J (J (J (V 110) (V 111)) (V 61)) (J (V 70) (J (J (V 72) (V 126)) (V 67)))))
def n22d3:=F Wd 110 (Y n22w 126 128 [0x10ee4fea27d6])
def n22x3:=(B n22d3)
def n22d4:=F Wd 110 (Y n22w 126 128 [0x8fe50fa8a1d6])
def n22x4:=(B n22d4)
def n22d5:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 6:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 8 170 [0x1ad]) (by decide +kernel))
  have e3 : 3 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 16 128 [0x891157575557594328a123]) (by decide +kernel))
  have e4 : 3 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 16 128 [0x1011111a180091111220032232222]) (by decide +kernel))
  exact hh5 n22B q5 (by decide +kernel)
def n23T:=0x8a008a008a008a0
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zNil))
def n23C:=(BC (C 65536 5 131072 30 [0x1004380204008a00420000]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 5 3 13 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d4:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 5:=by
  have f4:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 3) rfl rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh5 n23B q4 (by decide +kernel)
def n24T:=0xaa20aa20aa20aa2
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x4261) n2B n2L (by decide +kernel)) (zNil))
def n24C:=(BC (C 65536 5 131072 30 [0x100478022c010e00820000]))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 5 5 11 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d4:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh5 n24B q4 (by decide +kernel)
def n25T:=0xa8aa0800a8aa08
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,1,9),(4,5,21)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0x30303030,4,[0,3,4],false),(0xff00ff,4,[0,4,1,2],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x86421) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x40862) n13B n13L (by decide +kernel)) (zNil)))))))
def n25C:=(BC (C 65536 9 4194304 23 [0x1006b0401a410046800000000004000028000060000080000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[3,9,11,13,15,19,21,23],[0,1,2,4,5,6,7,8,10,12,14,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 9 8 24 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25h : Code:=(J (J (V 4) (J (V 2) (V 5))) (J (V 0) (J (J (V 3) (J (J (V 6) (V 7)) (J (V 8) (V 9)))) (V 1))))
def n25d6:=F Wd 110 ((U 128 73 [0x64c14a33d]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 7:=by
  have f6:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 5) rfl rfl
  have q6 : L n25T 6 n25d6:=(f6 n25d6 (Y n25h 9 16 [0x16d56b7dd17f6eaa94d5d4de0008017db1d355]) (by decide +kernel))
  exact hh5 n25B q6 (by decide +kernel)
def n26T:=0x8780878087808780
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zNil))
def n26C:=(BC (C 65536 3 131072 30 [0x4011e008a0000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 3 5 11 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d4:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 4 256 [0x2400]) (by decide +kernel))
  exact hh5 n26B q4 (by decide +kernel)
def n27T:=0xaf2fa320af2fa32
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,6,22)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[2,4,3,1],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0x50505050,4,[3,4,1],true),(0xff00ff,4,[2,4,0,1],false),(0x33003300,3,[0,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x86240) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x46281) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x42160) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x40286) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n5B n5L (by decide +kernel)) (zNil)))))))))
def n27C:=(BC (C 65536 8 4194304 23 [0xe00001800008000030000020000100000a0000000000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,4,5,9,11,12,13,14,15,17,20,21,22,23,25,27],[0,2,3,6,7,8,10,16,18,19,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 8 16 16 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d6:=F Wd 110 ((U 128 73 [0x64c14a33d]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 7:=by
  have f6:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 5) rfl rfl
  have q6 : L n27T 6 n27d6:=(f6 n27d6 (U 8 170 [0x2187ffef321eba3968aaa8000c8400c0402]) (by decide +kernel))
  exact hh5 n27B q6 (by decide +kernel)
def n28T:=0x28c828c828c828c8
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6421) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n20B n20L (by decide +kernel)) (zNil)))))
def n28C:=(BC (C 65536 13 2097152 24 [0x19004288010c401002008d90040c80110401132004110022c00002000000000100000]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 13 5 11 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=(J (J (J (J (J (J (J (V 114) (J (V 10) (V 19))) (J (J (V 20) (V 22)) (J (V 31) (V 35)))) (J (J (J (V 37) (V 40)) (J (V 42) (V 44))) (J (J (V 45) (V 47)) (J (V 49) (V 51))))) (V 111)) (V 96)) (J (V 110) (V 61))) (J (J (J (J (J (J (J (V 62) (V 72)) (J (V 76) (V 126))) (V 46)) (J (V 52) (J (V 5) (V 28)))) (V 80)) (V 70)) (J (J (J (J (J (V 58) (V 67)) (V 112)) (V 63)) (J (J (J (V 18) (V 113)) (J (J (V 12) (V 21)) (J (V 23) (V 24)))) (J (J (J (V 26) (V 39)) (J (V 41) (V 56))) (J (J (V 65) (V 74)) (J (V 78) (V 93)))))) (V 82))))
def n28h : Code:=(J (J (J (V 1) (V 3)) (V 0)) (J (J (J (J (V 4) (J (V 10) (J (V 12) (V 5)))) (J (J (V 9) (J (J (V 7) (V 11)) (V 8))) (V 6))) (V 2)) (V 13)))
def n28d2:=F Wd 110 ((U 128 73 [0x141fb8]).take 3)
def n28x2:=(B n28d2)
def n28d3:=F Wd 110 (Y n28w 126 128 [0x32f766a6eec4d3b8fb99e5e6eda99e8934615372da9ba6d4dc36a78fcda0536756a7a40a6785a99e8fb8c7cd656aa30b1])
def n28x3:=(B n28d3)
def n28d4:=F Wd 110 (Y n28w 126 128 [0x2a7b9414f72da9ee9053dd36a7b8414f77029ee605e6ee2a7b86d4fa1eb5e6e6b53d89ece27baad4f7602f3639e785a9e5f9b8ad4f2fcdc80ae463dd0c7b85b1,0x33bdd9afbf31ce831cf771cf0363cd8713d3b88026ce2797e680e5e6c7ec3c0d4b3c8a9e5f9bbc14f73829eeb05e6c73cf44f41c4f51854f71829eed0])
def n28x4:=(B n28d4)
def n28d5:=F Wd 110 (Y n28w 126 128 [0xc01e6c4f61c4f6794f70353dc8a9ee854f77153ddd6a7b85af731])
def n28x5:=(B n28d5)
def n28d6:=F Wd 110 ((U 128 73 [0xc14a33d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 7:=by
  have f2:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 1) rfl rfl
  have q2 : L n28T 2 n28d2:=(f2 n28d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n28d2.length:=by decide +kernel
  have f3:=S n28cfg (nx:=n28x2) q2 e2 rfl
  have q3 : L n28T 3 n28d3:=(f3 n28d3 (U 16 128 [0x6dd0b6]) (by decide +kernel))
  have e3 : 19 = n28d3.length:=by decide +kernel
  have f4:=S n28cfg (nx:=n28x3) q3 e3 rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 32 102 [0x3c4b0ba09044311a1c18c008e8d337cd50da8655c001644842afa3601ac80a26e4440e037029fd002c0774849ae24f02240bc107006c019863012d00109425a4,0xf9003e1b62]) (by decide +kernel))
  have e4 : 48 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (Y n28h 13 64 [0x61076cbd1dd5f1e2df4e28c4f8b449c9371f52e05b1de5b65dbb5b6be8b55b6b7f1d96b6d9d14dd5ca6d530868b7aecbcf6b68b55547f126e49dd292490984c,0x19ad2fbf2f355650f36f957cd5cdfb25b5ceb3e498616c4dd69ebd6abdc99f6d57ea74e19d8d7c7989798f30c40114451810f576ff6cd887fa6aafc5427e2e4bb,0x692aaa3bc9bf6bd4fb9f999c7cc11c5dd2aad3]) (by decide +kernel))
  have e5 : 11 = n28d5.length:=by decide +kernel
  have f6:=S n28cfg (nx:=n28x5) q5 e5 rfl
  have q6 : L n28T 6 n28d6:=(f6 n28d6 (U 32 102 [0xd182d780c757801408c33080120b831]) (by decide +kernel))
  exact hh5 n28B q6 (by decide +kernel)
def n29T:=0x8a0f80008a0f800
def n29R : List Nat:=[0,1,2,3,4]
def n29E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,5,21)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[2,0,3,4],false),(0xcccccccc,7,[0,3,2,4],false),(0x30303030,4,[0,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x86421) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x86204) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n23B n23L (by decide +kernel)) (zNil))))))
def n29C:=(BC (C 65536 11 4194304 23 [0x1100674401911006a4401a110047440111000008000018000000000080000]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[11,12,13,14,15,21,23,27],[0,1,2,3,4,5,6,7,8,9,10,16,17,18,19,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 11 8 24 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29h : Code:=(J (J (J (J (V 7) (J (V 5) (V 6))) (J (J (V 8) (V 9)) (J (V 10) (V 11)))) (V 1)) (J (J (V 2) (V 3)) (J (V 4) (V 0))))
def n29d7:=F Wd 110 ((U 128 73 [0x64c14a33d]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 8:=by
  have f7:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 6) rfl rfl
  have q7 : L n29T 7 n29d7:=(f7 n29d7 (Y n29h 11 16 [0x165b424b400e0a1fbdbedf2fb3eb6aa89bd57]) (by decide +kernel))
  exact hh5 n29B q7 (by decide +kernel)
def n30T:=0x787f484c48404840
def n30R : List Nat:=[0,1,2,3,4,5]
def n30E : List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,2,6),(3,3,11),(4,32,48),(5,2,34)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0xcccc0000cccc,6,[5,3,2,0],false),(0xf0f0f0f0f0f0f0f,6,[1,0,5,4,3],false),(0xf000f000f000f0,4,[4,5,1,0],false),(0xff00ff00ff00ff,6,[5,4,1,2,0],false),(0xffff0000ffff,7,[1,5,3,2,0],false),(0xffff,5,[1,3,2,0],false),(0xffffffff00000000,7,[4,3,1,2,0],false),(0xa0a0a0a0a0a0a0a,4,[1,5,4,3],false)]
def n30z1 : List SliceD:=[(0x55005500550055,4,[1,5,4,2],false),(0xaa00aa00aa00aa,4,[5,4,1,2],false),(0xaa00aa00aa00aa00,5,[4,5,1,2],false),(0x5555000055550000,4,[2,5,1,3],false),(0xaaaa0000aaaa0000,6,[5,3,1,2],false),(0xaaaaaaaa00000000,5,[4,3,1,2],false),(0xc0c00000c0c,3,[0,5,3],false),(0xcc000000cc,3,[5,2,0],false)]
def n30z2 : List SliceD:=[(0xcccc0000cccc0000,6,[5,3,2,0],false),(0xcccc,4,[3,2,0],false),(0xcccc00000000,4,[0,2,3],true),(0xf000f000f000f000,4,[4,5,1,0],false),(0xf0f00000f0f,4,[1,0,5,3],false),(0xf0f00000f0f0000,4,[0,1,5,3],false),(0xf0000000f00000,3,[5,1,0],false),(0xf0f0f0f00000000,4,[1,0,4,3],false)]
def n30z3 : List SliceD:=[(0xf000f000000000,3,[4,1,0],false),(0xff000000ff,4,[1,5,2,0],false),(0xff00,4,[1,0,2],false),(0xff000000ff0000,4,[5,1,2,0],false),(0xff000000ff000000,6,[5,1,2,0],false),(0xff00ff0000ff00ff,8,[3,4,1,2,0],false),(0xff00ff00000000,4,[4,1,0,2],false),(0xff00ff0000000000,6,[4,1,2,0],false)]
def n30z4 : List SliceD:=[(0xffff0000,5,[1,3,2,0],false),(0xffff00000000,5,[1,3,0,2],false),(0xffff000000000000,5,[0,1,2,3],true)]
def n30Z : List SliceD:=((n30z0 ++ n30z1) ++ (n30z2 ++ (n30z3 ++ n30z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (zAppend (zAppend (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x204618) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x68a024) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x420168) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x24086a) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x40682a) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x4628) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x12486a) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x468021) n10B n10L (by decide +kernel)) (zNil))))))))) (show hh0 n30R n30T n30z1 from zCons (mkMap (m:=0x460820) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x240861) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x421861) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x418260) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x214861) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x124861) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x406012) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x200416) n3B n3L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n30R n30T n30z2 from zCons (mkMap (m:=0x214618) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2416) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x106412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x421168) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x608024) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x618042) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x210146) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x168024) n12B n12L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n30R n30T n30z3 from zCons (mkMap (m:=0x120146) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x400628) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x1624) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x210648) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x211648) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x24286a) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x120846) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x121648) n22B n22L (by decide +kernel)) (zNil))))))))) (show hh0 n30R n30T n30z4 from zCons (mkMap (m:=0x14628) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x104826) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x118642) n26B n26L (by decide +kernel)) (zNil)))))))
def n30C:=(IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x4000000000006200cc3100653800002e000005000010000004c00001a000012000001000005000001600000900000400000])) (IC 16 (BC (C 65536 16 33554432 20 [0x30803480401a56000003000001480230040119e0000021006a5400001e00001c000002000000c00004200000a00000600000])) (BC (C 65536 16 33554432 20 [0x4080232440115120042290045108034804011502008a0900841480304240101c200c888000040000000401ac700000c00000])))) (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x3480331a401945200c50900427122323440081020088810066488021a2401010200d482866a408034a24008922008e610066])) (BC (C 65536 16 33554432 20 [0x148032084022d3200411000004080359440080d20084510042108047b4000004560d211002064000020401a0c200d4510064]))) (IC 16 (BC (C 65536 16 33554432 20 [0x34802098a099a2200d6d80000014622804019cc4ccd409008a7c8023a091519c4c88efa8e47148020384011202008cf80000])) (BC (C 65536 8 33554432 20 [0x7480103a00000d504cce900627c80343e401ae1200cb090066])))))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[6,11,14,22,27,30,34,35,38,43,46,48,49,50,51,52,53,54,59,60,61,62],[0,1,2,3,4,5,7,8,9,10,12,13,15,16,17,18,19,20,21,23,24,25,26,28,29,31,32,33,36,37,39,40,41,42,44,45,47,55,56,57,58,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 104 22 42 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (J (V 100) (J (J (J (J (J (V 32) (V 41)) (J (J (V 107) (V 7)) (V 11))) (V 113)) (V 114)) (J (J (J (V 58) (V 64)) (J (V 109) (J (V 17) (V 34)))) (J (J (J (V 40) (V 73)) (J (V 106) (J (V 10) (V 16)))) (J (J (J (V 25) (V 36)) (J (V 42) (V 45))) (J (J (V 60) (V 66)) (J (V 83) (V 85)))))))) (J (V 70) (V 82))) (J (J (J (V 110) (J (J (J (J (J (V 88) (V 102)) (J (V 104) (V 116))) (J (J (J (V 0) (V 2)) (J (V 15) (V 43))) (J (J (V 48) (V 50)) (J (V 101) (V 105))))) (V 112)) (J (V 46) (V 126)))) (V 108)) (J (J (V 61) (J (J (J (V 29) (V 54)) (J (V 99) (J (V 37) (V 80)))) (J (J (J (V 86) (V 90)) (V 98)) (V 87)))) (J (V 96) (J (J (J (V 13) (J (V 52) (V 63))) (J (J (V 69) (V 71)) (J (V 115) (J (V 3) (V 8))))) (V 111))))))
def n30h : Code:=(J (J (J (J (J (J (V 7) (V 32)) (V 92)) (J (J (J (J (V 43) (V 81)) (V 47)) (V 70)) (V 10))) (J (J (J (J (J (V 93) (V 28)) (V 49)) (J (J (J (V 71) (V 38)) (V 48)) (V 8))) (V 5)) (J (J (V 15) (J (V 21) (J (J (V 39) (J (V 88) (V 95))) (V 34)))) (V 67)))) (J (V 0) (J (V 9) (V 3)))) (J (J (V 4) (J (J (J (V 6) (J (J (J (V 72) (V 96)) (J (J (J (V 57) (V 74)) (V 45)) (V 46))) (V 68))) (J (J (V 27) (J (J (V 73) (V 30)) (V 20))) (V 14))) (V 11))) (J (J (J (J (J (J (J (V 44) (J (V 97) (V 62))) (V 13)) (V 19)) (J (J (V 42) (J (J (V 77) (V 94)) (J (J (V 82) (J (V 31) (V 51))) (J (J (V 53) (V 59)) (J (V 60) (V 61)))))) (V 18))) (V 1)) (J (J (V 26) (V 17)) (J (J (J (J (J (J (J (V 65) (V 84)) (J (V 86) (V 90))) (J (J (V 102) (J (V 40) (V 52))) (J (J (V 54) (V 55)) (J (V 56) (V 58))))) (J (J (J (J (V 64) (V 66)) (J (V 69) (V 75))) (J (J (V 78) (V 79)) (J (V 83) (V 85)))) (J (J (J (V 87) (V 89)) (J (V 91) (V 98))) (J (J (V 99) (V 100)) (J (V 101) (V 103)))))) (V 35)) (V 29)) (J (V 33) (V 36))))) (J (J (J (V 23) (J (J (V 76) (J (V 12) (V 63))) (V 25))) (J (J (J (V 16) (V 50)) (J (V 24) (J (J (V 80) (V 41)) (V 37)))) (V 2))) (J (V 104) (V 22))))))
def n30d4:=F Wd 110 ((U 128 73 [0x648c90c8d]).take 5)
def n30x4:=(B n30d4)
def n30d5:=F Wd 110 (Y n30w 126 128 [0x139623bd3191a1c12a106eaf463835f579b58f791820f791cbfd7c31ac58f791f704894f269fcc8ff44e2327f44e29e7c4e231e0f11dcc3f8ed1cbc411bc8c49,0x309ee4594ec6e41bfe6462afba76fcca91dacf])
def n30x5:=(B n30d5)
def n30d6_0:=F Wd 110 (Y n30w 126 128 [0x723a6e472c5fd5e46d9fb91f73f72352478ac141da9289874d08e58fc41af918b6e0d7d5e8ff45bc99fdb7918bfdc8c58ff78d16f266883de463dde3de463e49,0x7f5f1b58b158b94ade89a584d2b9345c6f57dd28dd3b7e69289c92eaf54ac141dacf3fd5794942cf397f582944dd0779534698cfd60a0ef2ecfdc8c13eb1bfb,0x3250e09cbf43ebe7e87d33f46564b23464ce92343e5bcfd0f92f2106abca9a322f3fd193238343e2f3fd0f90cfd0f996b1af91820d7c8e5febe4313ff7231c,0x687c9cf237123bc8e58d7d5e8d3c68b737250f679])
def n30d6_1:=F Wd 110 (Y n30w 126 128 [0x1a3797c7794c3])
def n30d6:=(n30d6_0 ++ n30d6_1)
def n30x6:=(I 64 (B n30d6_0) (B n30d6_1))
def n30d7_0:=F Wd 110 (Y n30w 126 128 [0x4646d83c687c8c672345bd250fd68ff45287a51918fc41a1f236e0d0f9189e468b74aadf2a687c8bcff43e4cfebe462ff46463fde343e47fa1f2668837231eef,0x1327c8ab7c8db068c8c7723572973f3458df452aba5c48ee96a739534645f4d194ca68a50eb3cff46467cfd191cbfd14a1f2a68c8d9fd14a1f2ecfd6faf918bfd,0x7265672343e4caf0687ca9a1f23661068c8c70687c8dac68b7a9a1f75aec10f91a1e468c8cff221f233dc8db7a4afbad1febe4633f5f234f16343e465791a1f2,0xd0fbad7e8b74a1e6f23fd0f90cfd0f927b2343e4cef0687])
def n30d7_1:=F Wd 110 (Y n30w 126 128 [0xd6f44bc943dee64a1e6e40fdea6beaf5fa1f2be7e87ca618d0f96798c1a1f236fc8d0f91cb1a1f236bc8d56f95343e45e7fa1f2189e345b92879bc99])
def n30d7:=(n30d7_0 ++ n30d7_1)
def n30x7:=(I 64 (B n30d7_0) (B n30d7_1))
def n30d8:=F Wd 110 (Y n30w 126 128 [0xd1e69a1f75afd0f917fe87ca1f3fa1f2cf31a1f233e0d0f918c1a1f234f1a1f2fd0f91b2343e5d835f2316343e46d8345287c8c78d0f91e20d0f91fbc6be46ef,0xd16e4ab94aadf5343e])
def n30x8:=(B n30d8)
def n30d9:=F Wd 110 ((U 128 73 [0x3664c14a33d]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 10:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 128 73 [0x54]) (by decide +kernel))
  have e4 : 1 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (Y n30h 104 128 [0x610843ffffe1110b70843fffc2a3ffe5ffffffe97fffff396e24489ffffe5616e1fffff110842dc3ffffcac2dc3f0a8e1037a1fd1bd0fc5bfffe4c21fffff088,0x72e5fffff840ac210fffff]) (by decide +kernel))
  have e5 : 24 = n30d5.length:=by decide +kernel
  have f6:=S n30cfg (nx:=n30x5) q5 e5 rfl
  have q6 : L n30T 6 n30d6:=(A (f6 n30d6_0 (Y n30h 104 128 [0x3fffc980ea7fc93a5e49f9249b7ffff53e02497a49d24924e97f3beddb5dddb979797c62dc25e151c39d0843f08717c216e5e5e5f3c2dc25e151c39c87f8be10,0x3ce73a3f9ce6fecbdb97bb2eee5ecb971972e5cb972e5b712244ee4210de2fcf0842dc22420f1b1c7b712244ee86c216e11203c2dffffffe024924e0936fff,0x1fffff9cd2d3ce73c0e72fffffff9cd29cf4f308dcff39cfffffcaf39ce0fd1e579ce51ce6f77ffffc979ce439ce15e207ce73ffffcaf39c8739c2bc01f3fce6f,0x1c7e5fffffd6c5b16c27fffff18ffd6cff97ffdbfcbe27fffffd29a8892d2a49297ffffffa534944552af0ffa49291ffffff492f0f974917a92ba35a92d3fffa7,0x3b0a4852421ccb973ff9ffffffcfcfefe720e7f9e9fc41bfeb78c6fe837ff9fec7ed7ffffffffddfff76ec4883ec488564a03a0ac9718c63ffc631827ffc7fff,0x1839086e7c0ac21ce7ff087fff5f08421110b70fc2a380f0e732e5e7f3fffffff9cfefe7318839fe7b7f210dcf2b0843a1ffffff5f11087e78242038eb2dc3f0,0x101d16c7b63e826951cbdd2c72a0808547b76c72cbdd2cbdcf2b0e0f0485145bfc361490a480fce732e5cffe6fffffff7e7e739dd07071f2e5cffe6ffffff39dc,0x1fb73b9cdfb93d237bbddd9fdbefdddc037c9fddbbd5fdddbef086f7824210e73ff843ff8887e7c21085b80e3db1ed8fa09a57b62442a0808562442b00481504,0xefd89dbbdd249291f975a95d1ffeb52492d0deeeeea492d4929adf7774a696d7ddf5efbe5cb8deddde63bb7b7df7774a696ef2e4faf7d5a925bba4579ca39bf,0x7780024ac6f72ab551fb7a9d47e9fcdf51e97f97a99334a64cd13d9f4757d37525aabeef]) (by decide +kernel)) (f6 n30d6_1 (Y n30h 104 128 [0xc343c121f1f116c7b63acb63c0b1f413623610f8e5ee963c402024452421483dbb63965ee965cbffffcf9f53cfcffffc673f3f27ebc3fe92]) (by decide +kernel)))
  have e6 : 66 = n30d6.length:=by decide +kernel
  have f7:=S n30cfg (nx:=n30x6) q6 e6 rfl
  have q7 : L n30T 7 n30d7:=(A (f7 n30d7_0 (Y n30h 104 256 [0x52555540fec49607c0e57182a3c8b76e40e57182a3dbb63c8d3c4d3c890d2fcf883c414f45b910890a4869e106ae5471c71e4a58e5c947928f251e1207757c07,0x12af66ef677709049d6e080b5bed976512ed124924c070788e497674a2493bc04f66e4f6280e0b6e4e4dc924925d9477ec4d4fecdd2d49762362922a6e94dee92,0x1c41d013f720839041d9bb07776093762ecefd89b5fd9ba5c92768d8a48b75ba49215503fb12d492544935bdb1fc552af7676373c49bee2412363c6dc12897855,0x66a6a6a68a4664a9a9a2778140dbc0b93b50299dd6e8a47894ed6a4adc04b63ed925d92edb5f01c1e23924925d9d3c77dca328f2e582083b049d9c2c1c2f6418,0x24b26dfc020100807ff200048001fffdc049a69249274926b2493f24d09b7a74e9d3bba74987749ddd249249d382afc4c81c9278a332493bec6d00defdc99a9a,0x9249e3a74dbd00804b277481ba4924f1916f6d97bb06c42f74bdd9782097db76f4b2f74b2dc9f01737c04bd323e5c5ff25e9707998d9d3a4bd32349866e9d26b,0x71cecfc76093b82b6ce3065e5f8f11c9383828cc924924922974003749000ddd03003701be4dc0008001009009539ab7a74e964ee9274927774e0847136b8e49,0x157e78795e3cbe4bc08a28ff378eefe52715fb8f4fe715e4979cea394773fbcfff9451cffe8e73b9dce439ce337398f1f39dc11cff37926fe1578ddce4a3f9ce,0x3fd9fff39ce739a5efe8e7315e8e73a6ce737f9ce73ae7f9ece739ccaf497b64ba578bdd2f8ac964a579adf49c597ba5970af2bc555f95fb95fb8b57d5757e57,0x51911374e5ecbee9f7777774fb10bdd2f774bdd2f74f3d3ccbd9c82e7b37732e90b7b7cbcdf1fa7997b391f9d75d7f9ece739ce47eb9e9e7b3fce7b5ceb9fff3,0x2a22d5f4b7aebaebff5fd5ffa492535ecd895248953529bdd24ab53effa54d4924a4165965972ea22d45ad548a90b4b515584afc9481d2e254d249255a492491,0x92a6a689a57d33d249569145291136217b2fb1377777626c42f74bddd2f74bd9751117aa416b53fbd17485bf3e5d403e222f548fa23ebf5df5ff45ea49291f97,0x3dffeff7e619f33e0756019c4fcd1bbffffeda37fffe9dfff776e99f2a54ac44bcba585a7535c875c4ad3ad4924900d228d2413dddf48e0f8179335353535353,0x1d347fd3a77640fc397db8c442f872c7e331c6638cee33b8b335de312fc38fc5bbdd2cbe76efa0df2f8847e3e5f0f207efeefcc8679902ffbbfc8fcbe31fe1c7,0x95d2caeee31a5622244dd57e2a3c81caf713d8c44893534562158801d054c4323fffb8bcfcfff8c1557ef8f207ff7567e4cef93f4faffa9a9aa87cbffff2f7ff,0x66a6fcf50f861f0c1c1e7a219a87fcfe19a57a2a19747c3a0afc78f1e3db9f39557e8170ee2c92fa6a6a6a6a64a2e6a65a879cc3ce55e1f022192fe7619451,0x603c7bf9f3952b11b9f395825e6a6a6a6a5e5f060f19ce7cf8c419e5f3d33f3f1a1f0843bf8607873981e1fc8453e1cfe7ce57ee4f260deb64d4d4d4d4c94f6f,0xc1e3bbbbb60f182caabf697bdc5ee97c57182bc0809dd041c5e9f74b2e25f9f1078e2bf7231fce53d107f9bc827f34fc697e7872112fcfc27a40f9c757ece739,0x3353807a83879e1f0c3e153c33f3f28a3063f0f07c78f1e3db8c1557e1cb1fb8b24ce9a9a9a9a9928b9a996a1e730782afc618e54f59f9d28a306ae55d9f8e,0x3fcf9e20be0e58fc1e4132079a9a9a9a992a44d4e42879cc3ce55d5f96bc33f3f28a3070c620f870707071fc6223cbf908f7c3987379308fc4d4d4d4d4c94f8f,0x8e58e38e58fa09b10aeafa397ba58f1008091059638e5963dbb63965ee965c53e2211ef04854bcb887c072c72e046b2dfe1b0a48524240fc1e2dfc2391c8e47,0x1cb971b65f78cb86cb8cb8cac3f0edc78f1e3db8c3370f907eef6499d353535353257b9a9fb4d9cc1e0b71c83930654e4fce94512c72e2078d7c73cb88b63db,0x35a55e0dee4cd4d4d4d4d148cc953534494794a3cb95b9b2f3b3f2e5a32e56edf7bd94a328f2f7bcb97df73376528ca3cbd972f7b1777dfbe6cad8cb95b2ca5,0x1e7704bdfe6f0a37ca39befce73b9ddc2f24feee2aeeb763e917f3ba812f777483f7ba9bdc24ea47f6fbf777776fd89df66fc9da6585badd148f129da994b7c1b,0x225e6c789788c4bba4647400f80611c11c11ddddc4611a1011c1011dddce6ec7cafceeedeeddee6f7957b768eeeeeee1fbbaa37ce0979ce1544b24fffdb98f9c,0x1303c864d04b721921c3ff9f93ee6a68a4664af7353f6b8d08370e7ce7393067fe76539a01a068180c07c81f50af46a07a03d12ed1dbbc0340d0301d025128968,0x1e1c7e7743ba39dbbef6ef77dfbe61c76ec361bb18ec6e1b0d86903f0e5f1e3c78f6e3110be1cb1fb89e9a9a9a9a9928b9a996b39c1e23930654e4fce9451e1e1,0x3bbb5ed7bbbb81bbc0ddd7aeebaf6baddd75bbd76ef48ebac52ece73dfa39bd1cf67b32e73d9eeeecf76739ce739a5c38fddddc619c619cdc3e41fb7defbedde,0x127e74a28c46f77765df20feddeee01b967eeea957eadc619bb77c9bef10003c4cd242cf6676d7d2ee0647b5e0781d7b5d7b52ee07bbbbb5975ee07ba523dd23,0x756ad766cd926eefbecf3d6ef5ebd496eeed575277c3a4ab5a2a349bf6f34fe3c78ee7b718997c8bfb7a4dfb89e9a9a9a9a992a926a730f59ce0f1dc9832a7,0x155fd25beadddd2492d5abd9b12a4912a6e94dee94ebd25d7496a957ea49c37f561b5d7fffe924929b7a9a362922d5ba4b550bd7d6a48e8f77777774e8e6df38f,0xad55aafe96a49249286d4d24a892df56eee6c5245badd4c3d25d7496a957ea5a9244a256a455125bfcc36975ffba492538f535ecd89524895374a6f7492d544f,0x1dd5ba924929ab5c8d22323af4ba5a9748ebdaebaebd6d7d7b5d6ef75d80f1801847118f6b8f6bf564d7c4f3b77bba85492d1d56df15bfeb4abfee6c5245badd2,0x8a5d4969b14916add1696add]) (by decide +kernel)) (f7 n30d7_1 (Y n30h 104 256 [0x3a523dd23dddaf48f7776a5d2e96a523d23b5c8f7afd7aebebf5f5a9f46fdaebaf68eaa6c92490d9bbefaabad3fbe8de9556aba2ed56ab55aaed1eeead5555a3,0x3dd8f1dddddd34fe7751297bbbb7b7a0edede65f44bbe8ca8b782024c93f724926b249454b3d135956be9774a47b5e974b52ef86ebda9774bbbbbbd72fafba5d,0x7532c2dd6e8a4664ad5344ee71bad2ae4dfb9489335353535346149233254d4d13be161b7c224915614d6eb745233257b5a89df794b8eeeec6f6c107770bbad8,0x71866e77be4dddf10003c4f13baed503fb10aee6a7aa47e5ffbbf347ff9dd24ff1866efef937ff187e001a789e27ea7dff53535fa33f3735cd71acefab777249,0xcd1a128666a6a64af7353f699999999a15f4514514333333333333336366a5294a5294666c6cccccc55a0ab4155b9e55a47b33350ab42ad2991bec76efb3b096,0x1e26b246299934ef288c8edc070603b9e249249aadbe245355332685125556aa0100f1a106e310180260790c9a0939cc0dc864870fb000f67f9f3b7fd93ed6c9a,0x76ca36c17db05e9b6536ca5189c9d989c9da35eb285942c627276a514d69ad3562727659450b05c5c5c5f5d694d75b700040270603b9e24a9c930c924923b640,0xb333313b13b3333333313b13b333333473e8a28a2866276276666662766a5294a529466276276666666db28]) (by decide +kernel)))
  have e7 : 81 = n30d7.length:=by decide +kernel
  have f8:=S n30cfg (nx:=n30x7) q7 e7 rfl
  have q8 : L n30T 8 n30d8:=(f8 n30d8 (Y n30h 104 256 [0x1acd6619145364f7743476d4f26189b1e366c78d9a1eb285942c6c78da94526e93749b6c78d85a055828b8a2f362d059b9b84d56c6d8db1b636c7ab6b8db1b636,0x245f78376f7890020100ee4c0603b9b6d6f25c1e4f6410373db1e24dc5f71210002ec976ed40b75ba2913057629310bbb4edb5e9a0c671c0c5b7c8726ec619,0x3aeaf747b9bc977797679d8369aeeebba4000994da1337dc107bdb76f48001d2775d7775d5b719c7ac755b5dc866f24deb1866b359866942619b5efd148bad4f,0x153535350cac4b14333253e3e6a6fef568f6879f1984c70f3b1d5687cc866f243e3130c35d66c5ffa1a7e19ae7a148aa199bb7b6f5d008040201f674fbda1d34,0xabc38d7c85758b1642be1970e05f0e921ac87206bf2e3604198302195702199002b939cc060795985656b0987f9f3d0f4fe4164390cac00b0219fba3c9837993,0xe18b43e441c1c53d5de5f070662b9920c2e0e0e19ef6f572e39e5ab98eaf7379708f32920e0e09eaf2242b98d6fa431f5f4859700f7e7c43e25f0718f83870ef,0x5998020100805a130c5b07070f2f268259b1098666b792db100038f64fbc3630cd6edb100038271ec5a0befdb361b0c5b0c6196359638d8fbc31a618d6bf0c45,0xea2fab63c6cd8f1b3dbde9f44b3e8957b63c6d4a29ad35a6ad8f1b0bd144a3c5db1e2f26fd75a535d6cdeccdaadaadaadaadaadaead35755b57559adb63120f,0x5193cf6a7ab57d2bcc428a2d28a6e828bad2b145f74d6ba7b145f74d75a3ebdf1f5cdbeb9a7d05169ad29ad294ae9ad35a6a28a28bad059bd45ac5ac517145c5,0xd33eb54145a6b4df5de8aba2a6b4d7d8b45417daa6faad77a2175d75d7548f42e2b6bd0b8b46f42fa8a2d150515bde358c565aadaef914de49bdd94355aad43,0x69aeb4807bfbfaf52febd3be94a535a535a529ad35a6b4d7dd29ef5a6b37ad281fd7ebd13e7ded2fa87d0bf517d66f7177d695a15516ebd8a2fba6fbd1f9eab,0x1e55eaedde76b0b75ba1749553d0bc62305762eed6d1bd3631ac7864dbe45937653af8662312cacc462145e9c7ed1534c42e629ba529ad3dd29ee9aeb4f74a7b,0x15353429ad562aae64d53d57353a47a6cf8ce3cec5b7c8726ec451498619ac986bfd0d3f0cd75a17dfb7ac7f56b0b96eb1d8eedf7e3171862dc62adf26fedc5f7,0x3badd2490a85428a85f69999b764dbb21532153215990acc856642b32c6c966fcdcd7e579ce7867877273980ee790c9ac9fe7cf44a3f9bacdf87ff3f26c1f353,0xf2cacc30cea53b5335de31ef871f9d9a37760fe76efb577bbaea2f493dd8aecce6ddb76664c996e99999b7dda09eaba2b4cccccdbe4dd957454f74f6ccc9856,0xa15433363f0faf7bc63df0e3f7bc760cea77753a11f06f30ce30c33b718a6bc3ea3f6ebbad38cd329b32f63318fa1319986ed5633b274de4339ba61f0cc30c,0x13ca139cc060790c9584ff3e7a6bc86b0e50d7fae9ff93acbbda1e7c66131c3cec755a1f3219bc90f8c694261866d9e4c35d7f9a9a9a9a291992b59a9ea85322f,0x68a28a19999a8cccd919a94a5294a5199b559999a6d9999a8ccd4666a3335199b1b3333333330b40b40adcf16adf41682d28cd461599a6e1c86bcf79ce7f669c,0x2580c87200c62df0cc26187718a255fc3ac1f88001e767926750bc3c0a00619a9a9a9a291992852e4f42a30cd3e6a74ef4ccccdab333333333333333333433e8,0xd6d037636edc619b87c83f6fbd83bdee99cddef69adcd8c370e3f4143b83a0839b9c5f00b0377b77bbefdac1f8735f8020100804f1e3c78c261acc2c06338c06,0x1c78f56d5627d49da94535a6b4d5b1e3662727616814d715bde2d63f51682ebab0fc3b7341884c41c38fcd86e684c7777190719073361b9b9b9ba3df0da06e21b,0x562c58b321393e4d5d5a535a6b4d69ae42727c9aeb9326baac58b160b8b8b8bebad29aeb09aadf1b6c7098d989c9da41ed8e131b31393b453cd7a0d7a0d7684,0x246b08c208ebad618eef2332b53a9e808b5eb08595d75acacc707d664dbeb23aea5f4cfd726b9325bbee1fae4c84e4f935d7264d75c84e4f935d7264d758e7ac,0x2b2853a9cd708ad4ea7a0228ac22853a9cc0832d731645bd650a753d12cf08]) (by decide +kernel))
  have e8 : 21 = n30d8.length:=by decide +kernel
  have f9:=S n30cfg (nx:=n30x8) q8 e8 rfl
  have q9 : L n30T 9 n30d9:=(f9 n30d9 (U 128 73 [0xd08ce1cf45331c3940a23465369c39e4a23465366b2bf0af81c70e77dc5077b1c507151dd876a1dd481c39d0a2346508152bcc86921cb7901c3b8f0]) (by decide +kernel))
  exact hh5 n30B q9 (by decide +kernel)

def raw : Nat:=9764005974649059263
def wit : Circuit:=⟨[⟨.and,[5,4]⟩,⟨.not,[3]⟩,⟨.and,[1,0]⟩,⟨.or,[6,1]⟩,⟨.and,[7,5]⟩,⟨.or,[10,2]⟩,⟨.and,[11,9]⟩,⟨.and,[8,3]⟩,⟨.and,[8,2]⟩,⟨.or,[13,12]⟩,⟨.not,[15]⟩,⟨.or,[16,14]⟩],17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh72 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=n30T) (V:=12) (p0:=0) (p1:=34) (p2:=42) (p3:=43)
    (by decide +kernel) (by decide +kernel) n30B n30L h hlt
end PEqualNP.Outside.V_meta_128486__k12

theorem PEqualNP.Outside.V_meta_128486__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9764005974649059263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9764005974649059263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128486__k12.upper, PEqualNP.Outside.V_meta_128486__k12.lower⟩
