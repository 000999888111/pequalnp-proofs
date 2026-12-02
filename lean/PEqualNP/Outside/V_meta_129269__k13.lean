import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129269__k13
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
theorem hh79 {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
private lemma hh3c {u target k S} (h : Live u target k S) : ∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hh7d {u target k S} (h : Live u target k S) : S.card ≤ k + 1:=by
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
theorem hh7f (a : Sig) : nrm false a = a:=rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh71 {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem hh72 {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact hh71 h
  · exact h
def prime (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem hh22 (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh80 (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,hh22,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
private lemma hh2b {w : List Sig} {a : Sig} (h : hha w a) :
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
  rcases hh2b ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases hh2b hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem hh3e (a : Sig) : nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem hh60 {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh7f] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh80 d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh3e a,hh3e b⟩)
theorem hh1e {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=hh72 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none=>exact hh1e (Or.inl rfl)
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,hh22,bit_one,Bool.and_true]; simp only [ite_true,hh22,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (hh1e (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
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
          exact hh60 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact hh1e (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma hh61 {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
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
    · have hp:=hh3c h z hm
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
    obtain ⟨l,T,hl,hu,hT⟩:=hh61 ht rep' hs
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
      rw [hh22]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [hh22]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma hh58 (gs : List Gate) (i) (w : List Sig)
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
theorem hh27 {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh5e {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem hh19 {R} {a : Wire R} (h : Constant a) : Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a:=by
  have : Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh19 h,hh19⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh13 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh2 u bank a) : hh2 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh19 h))
  · exact Or.inl h
theorem hh4a {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh4c {R u} (op) {a b : Wire R} {bank}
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
theorem hh6c {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (combine op a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,hh4c op c ha hb,fun _ h=>h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost,ca,cb,hh4a op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a:=fun h=>c (Or.inl h)
    have cb : ¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhc _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh4b {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh2 u bank x ∧ hh2 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh13 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh13 hu ha,hb,cost_inv a,rfl⟩
theorem hh65 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (comb d a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4b hd ha hb
  rw [e,← cx,← cy]
  exact hh6c roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh3b {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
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
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh65 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh5e a (kept kb b rest) ka
    have hlen' := hh5e b rest kb
    rw [hh27] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh27,hh27]
    omega
def observe (a : Sig) : Wire Row:=fun r=>bit r a
def table (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh14 (f : Wire Row) (r : Row) : bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh1f (v : Sig) : table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact hh14 (observe v) ⟨j,hj⟩
theorem hh51 (f : Wire Row) : observe (table f) = f:=by funext r; exact hh14 f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma hh1b (a b : Sig) (U : Finset Sig) :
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
      exact hh1b a b U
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
theorem hh82 (f : Wire Row) : table (inv f) = neg (table f):=by
  rw [← hh1f (neg (table f)),obs_neg,hh51]
theorem hh69 (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [hh14,hh22,hh14,hh14]; cases d <;> rfl
theorem hh1c {u} {bank : List (Wire Row)} {a} (h : hh2 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh1e
    cases b
    · exact Or.inl (bit_ext fun i=>(hh14 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh14 _ i).trans (bit_one i).symm)
  · have:=hh82 a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem hh47 {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hh69] at sub
    have rep:=hh60 d (hh1c ha) (hh1c hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh61 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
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
theorem hh73 {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : hh2 u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1c hit
  rw [hh1f] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh47 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,hh1f,List.map_id']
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
theorem hh34 {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v) : a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=hh15 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh28 {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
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
def hh42 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh31 {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots,hh42 T roots a)
    (noRun : hh6 u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh73 hp nT nR h ha
  have he : roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact hh34 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem hh1a {v : Sig} (hv : proper v) : ¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr : Repr false [] v:=by
    apply hh1e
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
theorem hh24 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  (∀ a ∈ rootsW R,hh42 (W T) (rootsW R) a) ∧ proper (W T)
theorem hh21 {T R E} (h : baseOK T R E = true) : BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ rootsW R,hh42 (W T) (rootsW R) a:=by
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
  have b:=hh21 hB
  exact hh31 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh5c {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh78 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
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
    have hz:=hh3c tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,hh5c (hn.erase _) b,hh5c hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact hh1b a b U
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
    have sc:=hh7d tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool:=u || Nat.blt o 2
def bl (b : Bool) : Nat:=bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem hh4d (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem hh6e (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem hh6f {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh7c {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [hh4d,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,hh6e]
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
theorem hh76 {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd : l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
theorem hh6b (u T k) : LevelN u T k []:=fun _ h=>by cases h
theorem hh49 {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2):=by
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
def hh3 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh52 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh3 rows) = kept k (hh3 rows a) (ws.map (hh3 rows)):=by cases k <;> rfl
theorem hh2c {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh3 rows (comb d a b) = comb d (hh3 rows a) (hh3 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh5a {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh3 rows goal) s (ws.map (hh3 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh52,hh2c] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3a {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh3 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh3 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh2 u bs (hh3 rows goal) → L ≤ q) :
    L + mass (ws.map (hh3 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3b nc (hh5a rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh20 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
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
    have e' := hh13 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh2 u bank (RF f a)) (hb : hh2 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh2 u next (RF f (nb o a b)) ∧ ∀ v,hh2 u bank v → hh2 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2c]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4b (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhc _ (hP v hv),?_,fun v hv=>hhc _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh2 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh7e {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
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
theorem hh2f {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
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
        obtain ⟨ih1,ih2⟩:=hh2f dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=hh2f dom hP vs (Nat.add acc 1) s0 h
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
  | cons v l ih=>rw [List.map_cons,hh27]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh5d {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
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
theorem hh77 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=hh2f dom hP rest 0 s0 hr0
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
    have bound:=hh3a f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,hh27] at bound
    have m1:=hh5d dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=hh5d dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem hh57 {u d} {f : Row → Row} {bank P} (dom : ∀ r,bit (f r) (W d) = true)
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
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,hh20 u R T s)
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
  obtain ⟨bank,b1,b2⟩:=hh7e q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh57 dom b2,lo⟩
def rename (f : Row → Row) (a : Sig):=table fun r=>bit (f r) a
theorem hhf (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a:=hh14 _ _
theorem hh74 (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [hhf,bit_bin]
theorem hh75 (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [hhf,hhf,hr] at he
  exact he
theorem hh35 (f : Row → Row) : rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhf f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhf f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh66 {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh75 f onto
  obtain ⟨fz,fo⟩:=hh35 f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh74] at fresh ih ⊢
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
def hh64 (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem hh36 : ∀ (i : Fin 5) (r : Row),hh64 i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold hh64; decide +kernel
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
  rcases (hh36 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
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
theorem hh5f : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi : i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b):=hh5f l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [hhf,hhf,(hh36 ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh70 {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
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
      have onto : Function.Surjective (sig i):=fun r=>⟨sig i r,(hh36 ⟨i,hi⟩ r).2⟩
      have r2:=hh66 run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)):=by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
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
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
theorem hh25 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y:=by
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
theorem hh43 (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=hh25 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem hh23 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh17 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=hh43 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem hh40 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem hh54 {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem hh41 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← hh54 hv]
  rw [hh17,Nat.testBit_two_pow_sub_one]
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
theorem hh32 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=hh32 N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem hh33 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact hh33 N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,hh24]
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
    simp only [List.map_cons,packU,tb_lor,hh24]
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
theorem hh29 (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh29 w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh24]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem hh3f (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,hh24]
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
      exact hh3f w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem hh45 {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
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
  · obtain ⟨v,hv,hvp,hvq⟩:=hh28 run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
def hh46 : Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (hh46 fuel mid (xs.take mid)) (hh46 fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l : List α) : Index α:=hh46 16 l.length l
def get16 : Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten : Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem hh2a {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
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
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV:=t.1
def Tabs.kws (t : Tabs) : List KwD:=t.2.1
def Tabs.perms (t : Tabs) : List (List Nat):=t.2.2.1
def Tabs.mts (t : Tabs) : List Nat:=t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat:=t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : Index CutV) (_kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c=>cutEval u k rest a b z ka kb c
    | none=>false)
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
def hh26 (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => hh26 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def hh53 (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : hh53 T t = true) : TabsP u R T t:=by
  simp only [hh53,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hh6d {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ s ∈ next,hh6 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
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
        rw [← hh4d]
        apply hh70 l hsym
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
              exact hd.1 ⟨y,hy,hh5f l hlt5 he⟩
          exact hgen _ (hh7c nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ hh2a hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact hh77 (ht.1 q (hct ▸ hh2a hg)) ho4 nk hi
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
theorem hh4e (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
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
  have hvw : vw < 2 ^ (M * N):=hh32 N M (packVraw w (Q.map (Nat.pow 2))) (hh29 w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact hh40
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [hh33 N M (packVraw w (Q.map (Nat.pow 2))) (hh29 w Q) i j hi hj,hh3f w Q j hj]
  have hlt_idx : i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,hh41 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem hh63 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh4e u P Q
  | x :: xs,hxs=>by
    have ih:=hh63 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem hh4f {u : Bool} {P Q : List Nat} {z kz : Nat}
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
    · exact Nat.and_lt_two_pow _ hh40
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,hh41 hv_lt hlt_idx,eu,ev] at hm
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
      · exact hh6d ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact hh45 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem hh55 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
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
    rcases hh6f hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
theorem hh67 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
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
    hh55 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (hh12 ha) (hh12 hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          have hkz:=hh4f (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=hh4f (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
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
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh23 ua ub _ ha.1) (@hh23 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh17,hh17,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh23 ub ua _ hb.1) (@hh23 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh17,hh17,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
      have hsuf:=hh63 u P Q tl htl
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
  have b:=hh21 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh76 ha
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
    apply hh78 ndW hTm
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
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (hh4e u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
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
      exact hh67 ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=hh79 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh30 {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    hh26 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh26 at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact hh30 hB ht hct hnx hn ss hs' hl st hst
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
theorem hh39 {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : (Index.flatten nx) = next)
    (h : hh26 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact hh30 hB ht ecuts hnx hI Wpart hs h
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
theorem hh62 (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh81 (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he : sample r = fun i : Fin 6=>r.val.testBit i.val:=funext (hh62 r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh81]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates hh7).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,hh58 _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh5b (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh62]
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
theorem hh68 (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [hh5b]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh6a {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates hh7).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates hh7).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← hh68 x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh21 hB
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
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact hh34 run hh7 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E = true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k hh7.toFinset:=by
  intro k small run
  have nd : hh7.Nodup:=(hh21 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh3b (hh1a (hh21 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh7a (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem hh18 (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact hh7a g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma hh38 (gs : List Gate) (h : gs.countP isNot = 1) :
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
private lemma hh2e (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma hh2d (p q : Nat) (hle : p &&& q = p) :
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
private lemma hh50 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma hh1d (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma hh56 (gs : List Gate) :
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
theorem hh37 {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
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
        hh18 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh2d p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=hh38 C.gates h1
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
        hh18 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh2d p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        hh18 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh2d p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        hh18 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh2d p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [hh2e,hh2e]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [hh2e,hh2e]; simp only [x,List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false:=by
          by_contra hv2t
          have h2t : gval p2 = true:=by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=hh1d g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false:=by
          by_contra hv3t
          have h3t : gval p3 = true:=by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=hh1d g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=hh50 l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply hh18 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true:=hh1d g hgop hpre01 hv1
        have hstep01:=hh50 l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply hh18 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=hh56 C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def hh7b (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i : Nat) : Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r : Nat) : Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r : Nat) : Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def hh3d (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat)
    (vs : List Nat) (m : Nat) (fl : Bool) : Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b : baseOK G R' E' = true) (lo : LowN true R' G k)
    (h : hh3d R T R' G d vs m fl = true) : hh20 true R T (d,k,vs,fl):=by
  have bp:=hh21 b
  simp only [hh3d,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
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
        exact hh13 rfl av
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
    · exact hh1a bp.2.2.2.2.2
    · intro hc
      apply hh1a bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact hh19 hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change hh2 true bank (inv (observe (W G))) at ha
      have hh:=hh13 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem hh59 {R T d k vs fl} (h : hh20 true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,hh2 true dst (hh3 f a)) {a}
      (ha : hh2 true src a) : hh2 true dst (hh3 f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=hh13 rfl (h (inv a) h1)
      change hh2 true dst (inv (inv (hh3 f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,hh2 true dst (hh3 f a):=by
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
      · have eq : hh3 f (combine op a b) = combine op (hh3 f a) (hh3 f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact hhc _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n : Nat) (ws : List Nat) : List Nat:=hh7b b n ws
def WX (len b n : Nat) (ws : List Nat) : Index Nat :=
  toC16 ((U b n ws).take len)
def PX (radix len b n : Nat) (ws : List Nat) : Index (Nat × Nat) :=
  toC16 (((U b n ws).take len).map fun w=>(Nat.div w radix,Nat.mod w radix))
def hh16 (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=hh16 w
    let d:=hh16 (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,hh16 (Nat.div w 65536)]
      | _=>[a,d,hh16 (Nat.div w 65536),hh16 (Nat.div w 16777216)])
def JC (base : Nat) : Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map hh16
    (Nat.div head 8,gates) :: JC base fuel (Nat.div rest (Nat.pow 256 count))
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
abbrev Z:=hh6b true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e):=hh49 hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : hh26 true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
    L T (k + 1) d :=
  hh39 hs hc hp hn hx h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value : Nat) : Code := .node (some value) .nil .nil
abbrev J (left right : Code) : Code := .node none left right
def hh44 : Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>hh44 fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>hh44 fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n : Nat) (ws : List Nat) : Code :=
  hh44 len shape (U b n ws) []
def readCode : Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then readCode l (Nat.div w 2) else readCode r (Nat.div w 2)
def hh48 (tree : Code) (escape b : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      if Nat.beq v escape then Nat.mod rest b :: hh48 tree escape b fuel (Nat.div rest b)
      else v :: hh48 tree escape b fuel rest
def Y (tree : Code) (escape b : Nat) (ws : List Nat) : List Nat :=
  ws.flatMap (hh48 tree escape b 512)
def G (base : Nat) (pairs : Index (Nat × Nat)) (tokens : List Nat) : List Nat :=
  tokens.flatMap fun h =>
    if Nat.blt h base then [h]
    else match get16 pairs (Nat.sub h base) with
      | some (a,b)=>[a,b]
      | none=>[]
abbrev hh0 R T (ss : List SliceD) := ∀ s ∈ ss,hh20 true R T s
theorem zNil {R T} : hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h : hh20 true R T s) (hs : hh0 R T ss) :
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
def Wd : Index Nat:=WX 260 18446744073709551616 32 [0xfc00fc00fc00fc00fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00cc00cc00cc0000cccccccc00aa00aa00aa00aa00aa00aa0000000000aa0022aaaaaaaa00aa002200aa0022005500550000000000440000cccccccc003300330000000000220022aaaaaaaa0000ffff0000cccc0000ffff0000aaaa0000ffff000000000000ffcc0000ffcc0000eeee0000eeee0000eeee0000cccc0000dddd0000cccc0000cccc0000cccc0000aaaa0000aaaa000000cc000000cc00000000ffccffcc00000000ffaaffee00000000ffaaffaa00000000ff00ffcc00000000eeeeeeee00000000cccccccc00000000aaaaaaaa,0x333033303330333033223322ffaaffaa33223322332233223322332233003300323232323232323230303030303030302a2a2a2a2a2a2a2a22ff222222ff22222222eeee2222eeee22222222aaaaaaaa2222222222222222111111112222222211111111000000000fff0f3f0aaa0a2a0f3f0f3f0a2a0a2a0f0c0f0c0f0c0f0c0f000f0c0f000f0c0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0808080808080808050405040f0c0f0c050005040f000f0c020202020202020200ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000000000ff003300ff000000ff00330000000000ff002200ff002200ff000000ff0000,0x55aa556655aa556655775577000000005555dddd0000000055555555aaaaaaaa55555555555500005555555555005544555555555500550055555555444444445555555500004444555555550000000055445544ffccffcc554455445544554455005544ffaaffee55005544ff00ffcc5500554455005544550055440000000050ff5050f0fff0f050505050f0f0f0f050505050a0a0a0a0505050505050505050405040f0c0f0c050005040f000f0c044444444cccccccc444444444444444440444040c0ccc0c03c3c3c3c3c3c3c3c33ff333300ff00003333ffff2222aaaa3333ffff0000cccc333333333300330033333333222222223333333300000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaa00aa88aaaaaaaaaa00aa00aaaaaaaa88888888aaaaaaaa22222222aaaaaaaa00aa0022aaaaaaaa00220022aaaaaaaa00008888aaaaaaaa00000000aaaa2222aaaa2222aaaa0000aaaaaaaaaa88aa88ffccffccaa88aa88aa88aa88aa88aa88aa00aa00aa88aa8800000000aa22aa22aa22aa22aa00aa88ff00ffccaa00aa88aaaaaaaaaa00aa88aa00aa88aa00aa8800000000aa00aa00aaaaaaaaa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a88cc888888cc888888888888cccccccc88888888aaaaaaaa88888888888888888080808080808080777777770000000055ff557700000000,0xdddddddd00000000ddccddccddccddccd0d0d0d0d0d0d0d0ccffccffcccccccccceecceecceecceecccccccceeeeeeeecccccccccccccccccccccccc00000000cccc0000ffff0000cccc0000cccc0000cc00cccccc00ccccc0c0c0c0c0c0c0c0bcbcbcbcbcbcbcbcbbbbbbbbaaaaaaaabbbbbbbb00000000b0b0b0b0b0b0b0b0afaeafae0f0c0f0cafaaafae0f000f0caf8caf8c0f0c0f0caf00af8c0f000f0caeaeaeaeaeaeaeaeaaffaaffaaaaaaaaaaffaabbaaaaaaaaaaffaabb00000000aaeeaaeeaaeeaaeeaaeeaaee00cc00ccaabbaabb00000000aaaaffffaaaaaaaaaaaaeeeeaaaaeeeeaaaaeeee00000000aaaaaaaaffaaffeeaaaaaaaaeeeeeeee,0xff003300ff003300fefefefefefefefefcfcfcfcfcfcfcfcfcccfcccfcccfcccfc54fc54fc54fc54fafafafafafafafafafafafaf0f0f0f0faeafaeaf0c0f0c0faaafaeaf000f0c0f8f8f8f8f8f8f8f8f2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0a080a080f000f0c0f000f0c0f000f0c0a000a080f000f000f000f000efeeefeecfcccfcceeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee44444444eeeeeeee00000000eeee2222eeee2222eeee0000eeee0000eeee0000cccc0000ee00eeeeee00eeeeee00eeeecc00ccccececececececececeaeaeaeaeaeaeaeaddddddddccccccccdddddddd88888888,0xffaaffeeaaaaaaaaffaaffee55005544ffaaffee00000000ffaaffaaffaaffaaffaaffaaff22ff22ffaaffaaff00ff00ffaaffaa33223322ffaaffaa00000000ff88ff88ff88ff88ff55ffdd00000000ff55ff55ff00ff00ff55ff5500000000ff44ff44ffccffccff44ff44ff44ff44ff33ff33ff00ff00ff33ff3300000000ff22ff22ffaaffaaff22ff22ff22ff22ff00ffffff00ffccff00ffffff00ffaaff00ffffcc00ccccff00ffffaa00aaaaff00ffeeff00ffeeff00ffeeff00ffccff00ffccff00ffccff00ffccaaaaaaaaff00ffccaa00aa88ff00ffcc55005544ff00ffcc00000000ff00ff00ffccffccff00ff00ffaaffaaff00ff00ff00ff00,0xffffffffaaaaaaaaffffffff55005544ffffffff0000ccccffffffff00000000ffffff00ffffff00ffffccccffffccccffffaaaaffffaaaaffffaaaaffff0000ffffaaaa00000000ffff555500000000ffff3333ffff0000ffff3333cccc0000ffff3333aaaa2222ffff333300000000ffff2222ffff2222ffff0000ffff0000fffcfffcfffcfffcfffafffafffafffafff0fff0fff0fff0ffeeffeeffeeffeeffeeffeeffccffccffeeffee55445544ffeeffee00000000ffccffccffccffccffccffccff00ff00ffccffccddccddccffccffccccccccccffccffccaa88aa88ffccffcc55445544ffccffcc00000000ffaaffeeffaaffeeffaaffeeff00ffcc,0xffffffffffff0000ffffffffff00ffccffffffffff00ff00ffffffffcccccccc]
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
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=hh4 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0d2:=F Wd 260 ((U 256 64 [0xb4997f]).take 3)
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
theorem n1cfg : Cf n1R n1T n1E n1t 0 3 5 n1X:=hh4 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=K 23 0x7c9868 512 455 [0x512652890240ea28b4824155a7f]
def n1d1:=F Wd 260 (Y n1w 276 512 [0x2ff1c])
def n1x1:=(B n1d1)
def n1d2:=F Wd 260 (Y n1w 276 512 [0xa54dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 260 ((U 256 64 [0xb4997f]).take 3)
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
def n2C:=(BC (JC 16 1 0x0))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 1 6 10 n2X:=hh4 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=K 9 0x1c4 512 455 [0x993fc5180b4]
def n2d3:=F Wd 260 (Y n2w 276 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n2B q3 (by decide +kernel)
def n3T:=0x2ee02ee02ee02ee
def n3R : List Nat:=[0,1,2,3]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 7 9 n3X:=hh4 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=K 9 0x1c4 512 455 [0x993fc5180b4]
def n3d3:=F Wd 260 (Y n3w 276 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f3:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n3B q3 (by decide +kernel)
def n4T:=0x3ce03ce03ce03ce
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n4C:=(BC (JC 16 4 0x23121108))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 4 7 9 n4X:=hh4 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=K 9 0x1c4 512 455 [0x993fc5180b4]
def n4d4:=F Wd 260 (Y n4w 276 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh5 n4B q4 (by decide +kernel)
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
theorem n5cfg : Cf n5R n5T n5E n5t 0 2 6 n5X:=hh4 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=K 17 0x1d264 512 455 [0xb45d0b208bd4c9fc5714]
def n5d1:=F Wd 260 (Y n5w 276 512 [0x26e9c])
def n5x1:=(B n5d1)
def n5d2:=F Wd 260 (Y n5w 276 512 [0x27abf4])
def n5x2:=(B n5d2)
def n5d3:=F Wd 260 ((U 256 64 [0xb4997f]).take 3)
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
def n6T:=0x246024602460246
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 5 0x4714412312110))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 5 4 12 n6X:=hh4 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=K 9 0x1c4 512 455 [0x993fc5180b4]
def n6d4:=F Wd 260 (Y n6w 276 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4 : L n6T 4 n6d4:=(f4 n6d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n6B q4 (by decide +kernel)
def n7T:=0x2e002e002e002e
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 4 12 n7X:=hh4 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=K 9 0x1c4 512 455 [0x993fc5180b4]
def n7d3:=F Wd 260 (Y n7w 276 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n7B q3 (by decide +kernel)
def n8T:=0x1e1e1e1e1e1e1e1e
def n8R : List Nat:=[0,1,2]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 4 4 n8X:=hh4 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w : Code:=K 13 0x1b18 512 455 [0x2d2283582264fead]
def n8d1:=F Wd 260 ((U 256 64 [0xb4ad]).take 2)
def n8x1:=(B n8d1)
def n8d2:=F Wd 260 (Y n8w 276 512 [0x70e23e5])
def n8x2:=(B n8d2)
def n8d3:=F Wd 260 ((U 256 64 [0xb4997f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f1:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 0) rfl rfl
  have q1 : L n8T 1 n8d1:=(f1 n8d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n8d1.length:=by decide +kernel
  have f2:=S n8cfg (nx:=n8x1) q1 e1 rfl
  have q2 : L n8T 2 n8d2:=(f2 n8d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n8d2.length:=by decide +kernel
  have f3:=S n8cfg (nx:=n8x2) q2 e2 rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh5 n8B q3 (by decide +kernel)
def n9T:=0x3ee03ee03ee03ee
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil)))
def n9C:=(BC (JC 16 4 0x47144108))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 4 8 8 n9X:=hh4 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=K 9 0x1c4 512 455 [0x993fc5180b4]
def n9d4:=F Wd 260 (Y n9w 276 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh5 n9B q4 (by decide +kernel)
def n10T:=0x25e025e025e025e
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n5B n5L (by decide +kernel)) (zNil))))))
def n10C:=(BC (JC 64 6 0x80851418008))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 6 6 10 n10X:=hh4 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w : Code:=K 21 0x1ce498 512 455 [0x2d0ff1482ae83f0415af532c0]
def n10d3:=F Wd 260 (Y n10w 276 512 [0x4cc67765])
def n10x3:=(B n10d3)
def n10d4:=F Wd 260 (Y n10w 276 512 [0x137695e9c9d31])
def n10x4:=(B n10d4)
def n10d5:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 6:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5 : L n10T 5 n10d5:=(f5 n10d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact hh5 n10B q5 (by decide +kernel)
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
theorem n11cfg : Cf n11R n11T n11E n11t 0 2 6 n11X:=hh4 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=K 41 0x1cb9327c4c8 512 455 [0x99821fd6aa3481a4d04c1d8e8723582ab4c62b8a41974b4]
def n11d2:=F Wd 260 (Y n11w 276 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n11x2:=(B n11d2)
def n11d3:=F Wd 260 (Y n11w 276 512 [0x11122deb3dc59e999e82cf5e67ba])
def n11x3:=(B n11d3)
def n11d4:=F Wd 260 ((U 256 64 [0xb4997f]).take 3)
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
def n12T:=0x8e8e8e8e8e8e8e8e
def n12R : List Nat:=[0,1,2]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 4 4 n12X:=hh4 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12d3:=F Wd 260 ((U 256 64 [0xb4997f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n12B q3 (by decide +kernel)
def n13T:=0x8e008e008e008e
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0xff,4,[0,1,2],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 1 0x0))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 1 4 12 n13X:=hh4 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d4:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n13B q4 (by decide +kernel)
def n14T:=0x22e022e022e022e
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x4271) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n5B n5L (by decide +kernel)) (zNil)))))
def n14C:=(BC (JC 32 4 0xc4100))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 4 5 11 n14X:=hh4 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=K 23 0x7391c4 512 455 [0x5a300351483bb532bd0fc10fe35]
def n14d2:=F Wd 260 ((U 256 64 [0xb4351f]).take 3)
def n14x2:=(B n14d2)
def n14d3:=F Wd 260 (Y n14w 276 512 [0x5f70b98c9f1d])
def n14x3:=(B n14d3)
def n14d4:=F Wd 260 (Y n14w 276 512 [0x12babee627c84f99d])
def n14x4:=(B n14d4)
def n14d5:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 6:=by
  have f2:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 1) rfl rfl
  have q2 : L n14T 2 n14d2:=(f2 n14d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n14d2.length:=by decide +kernel
  have f3:=S n14cfg (nx:=n14x2) q2 e2 rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5 : L n14T 5 n14d5:=(f5 n14d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact hh5 n14B q5 (by decide +kernel)
def n15T:=0xe0eee000e0eee
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,5,21)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x55555555,5,[2,3,4,1],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x65390) n13B n13L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 1 0x0))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,3,5,6,7,9,10,11,17,18,19],[0,4,8,12,13,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 1 12 20 n15X:=hh4 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=K 11 0x724 512 455 [0x180b44c9fe28f0]
def n15d5:=F Wd 260 (Y n15w 276 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f5:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 4) rfl rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n15B q5 (by decide +kernel)
def n16T:=0x3ea03ea03ea03ea
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n16C:=(BC (JC 64 10 0x4705141430504121060418200))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 10 7 9 n16X:=hh4 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d5:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact hh5 n16B q5 (by decide +kernel)
def n17T:=0x3dc03dc03dc03dc
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6420) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n1B n1L (by decide +kernel)) (zNil)))))
def n17C:=(BC (JC 32 7 0x23a70c288a4448208))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 7 7 9 n17X:=hh4 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=K 23 0x7c8e44 512 455 [0x824520ced3faf15e2e0ea6580b4]
def n17h : Code:=K 15 0x7990 8 1365 [0xeae8c8]
def n17d3:=F Wd 260 ((U 256 64 [0xc0bcb47f]).take 4)
def n17x3:=(B n17d3)
def n17d4:=F Wd 260 (Y n17w 276 512 [0x278bc34bfc175fc165])
def n17x4:=(B n17d4)
def n17d5:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 6:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4 : L n17T 4 n17d4:=(f4 n17d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5 : L n17T 5 n17d5:=(f5 n17d5 (Y n17h 7 16 [0x31eff5f3eaaaaa700710]) (by decide +kernel))
  exact hh5 n17B q5 (by decide +kernel)
def n18T:=0xf722a000f722a
def n18R : List Nat:=[0,1,2,3,4]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,3,11),(4,0,16)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0x11111111,5,[2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xf0f0f0f0,4,[3,0,1,4],false),(0xff00ff,4,[0,4,1,2],false),(0xff00ff00,4,[2,0,1,4],false),(0xffff,6,[1,2,3,0],false),(0x44444444,5,[2,3,4],false)]
def n18z1 : List SliceD:=[(0x3030303,3,[0,4,3],false),(0xf00ff00f,6,[1,4,0,2],true),(0xf0f0,3,[3,0,1],false)]
def n18Z : List SliceD:=(n18z0 ++ n18z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (zAppend (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x64200) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x82164) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x40862) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x7539) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n11B n11L (by decide +kernel)) (zNil))))))))) (show hh0 n18R n18T n18z1 from zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x49936) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x2164) n0B n0L (by decide +kernel)) (zNil)))))
def n18C:=(BC (JC 128 15 0xe0840a2899088c4800b000a10182140440))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[]],[1,3,5,9,12,13,14,16,17,18,19],[0,2,4,6,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 15 11 21 n18X:=hh4 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=K 17 0x1cc98 512 455 [0xc05a4520ced57a64fef0]
def n18h : Code:=K 31 0x77249b44 16 1024 [0x1fc96db384a5e072]
def n18d6:=F Wd 260 (Y n18w 276 512 [0x49ed4ec72])
def n18x6:=(B n18d6)
def n18d7:=F Wd 260 (Y n18w 276 256 [0x4ef2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 8:=by
  have f6:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 5) rfl rfl
  have q6 : L n18T 6 n18d6:=(f6 n18d6 (U 16 128 [0x42422633244443b5322e4c4414022d447d6d4dc33b5323a343330a3003aa379390]) (by decide +kernel))
  have e6 : 2 = n18d6.length:=by decide +kernel
  have f7:=S n18cfg (nx:=n18x6) q6 e6 rfl
  have q7 : L n18T 7 n18d7:=(f7 n18d7 (Y n18h 15 32 [0x492492463876feffe7fffffff24926492493cfff]) (by decide +kernel))
  exact hh5 n18B q7 (by decide +kernel)
def n19T:=0x1ee01ee01ee01ee
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 5 0x4714412312110))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 5 7 9 n19X:=hh4 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d4:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh5 n19B q4 (by decide +kernel)
def n20T:=0x1616161616161616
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
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 0 3 5 n20X:=hh4 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=K 63 0x7694ad19b9327898 512 455 [0x5a2b544945e98c7299828ae28be5d410ff064ea4d16683398898351689e0ea33491854b6]
def n20d1:=F Wd 260 (Y n20w 276 512 [0xcebcd16c03])
def n20x1:=(B n20d1)
def n20d2:=F Wd 260 (Y n20w 276 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n20x2:=(B n20d2)
def n20d3:=F Wd 260 (Y n20w 276 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n20x3:=(B n20d3)
def n20d4:=F Wd 260 (Y n20w 276 512 [0x7eeadea8f7ab1])
def n20x4:=(B n20d4)
def n20d5:=F Wd 260 ((U 256 64 [0xb4997f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f1:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 0) rfl rfl
  have q1 : L n20T 1 n20d1:=(f1 n20d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n20d1.length:=by decide +kernel
  have f2:=S n20cfg (nx:=n20x1) q1 e1 rfl
  have q2 : L n20T 2 n20d2:=(f2 n20d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n20d2.length:=by decide +kernel
  have f3:=S n20cfg (nx:=n20x2) q2 e2 rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh5 n20B q5 (by decide +kernel)
def n21T:=0x35e035e035e035e
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xcc33,4,[0,2,1],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n5B n5L (by decide +kernel)) (zNil))))))))
def n21C:=(IC 16 (BC (JC 64 16 0x22251506a2105851a2238486141c488306280102344851)) (BC (JC 64 9 0x189122220517141a5051724541c884945a4859)))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 25 7 9 n21X:=hh4 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=K 45 0x1e2f261f21a8 512 455 [0x411b8c05a3b9d0ba1f8f459083f87c3c188a4157aed83c19de99]
def n21h : Code:=K 51 0x7c70fc9932624 32 819 [0x1012bcc01e2b49c5893da4e5dd4483722]
def n21d3:=F Wd 260 (Y n21w 276 512 [0xe3afc743eeab3d0d887ef7a1e])
def n21x3:=(B n21d3)
def n21d4:=F Wd 260 (Y n21w 276 512 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n21x4:=(B n21d4)
def n21d5:=F Wd 260 (Y n21w 276 512 [0xb55b1d1aa3b340fba2e])
def n21x5:=(B n21d5)
def n21d6:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 32 102 [0x7027013a89]) (by decide +kernel))
  have e3 : 6 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 64 85 [0xd05c42200001e40048008259069054d4107907507c619f84274d34009d45214369c5826c26463010503c100d34d3413c13c05d75d83d7]) (by decide +kernel))
  have e4 : 15 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (Y n21h 25 64 [0x4100071c0826f0be134635f1618ddf59e29b76c2731be4fe4a40f9f06aca1a554c4f8aa2ee50ce528dfabf03ce294a5077bbdddddecddb7353dcdde66f333333,0x32f52d204d07c25b867a3a6e8551]) (by decide +kernel))
  have e5 : 5 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6 : L n21T 6 n21d6:=(f6 n21d6 (U 64 85 [0x1427021487c509e21d6c21590e28050836822031c3]) (by decide +kernel))
  exact hh5 n21B q6 (by decide +kernel)
def n22T:=0xb55fa000b55fa
def n22R : List Nat:=[0,1,2,3,4]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x55555555,5,[2,3,1,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,6,[1,0,4,3],false),(0xff00ff,5,[1,2,0,4],true),(0x3333,4,[3,2,0],true),(0x5050505,4,[3,1,4],false),(0x550055,4,[2,1,4],false)]
def n22z1 : List SliceD:=[(0xc0c0c0c,4,[0,4,3],false)]
def n22Z : List SliceD:=(n22z0 ++ n22z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (zAppend (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x84260) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x68024) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x90426) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x2407) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60240) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n22R n22T n22z1 from zCons (mkMap (m:=0x46012) n1B n1L (by decide +kernel)) (zNil)))
def n22C:=(BC (JC 128 12 0x69128a24c3089702084040c1400))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,3,4,5,6,7,8,10,12,14,16,17,19],[0,2,9,11,13,15,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 12 13 19 n22X:=hh4 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=K 11 0x724 512 455 [0x180b44c9fe28f0]
def n22d7:=F Wd 260 (Y n22w 276 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 8:=by
  have f7:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 6) rfl rfl
  have q7 : L n22T 7 n22d7:=(f7 n22d7 (U 16 128 [0x13b31291392a93511161361543291541108030702020610540]) (by decide +kernel))
  exact hh5 n22B q7 (by decide +kernel)
def n23T:=0x3d403d403d403d4
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,4,[1,2,0],false),(0x9999,4,[2,0,3],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x6420) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x426) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6244) n1B n1L (by decide +kernel)) (zNil)))))))
def n23C:=(BC (JC 64 13 0x849a111147448416a23488d923440218420))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[1]],[2,4,6,7,8,9],[0,1,3,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 13 6 10 n23X:=hh4 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=K 33 0x1cf264e14 512 455 [0xb44cc520f0677bb5d0bb348c03e185eb02087f]
def n23h : Code:=K 27 0x75c4970 16 1024 [0x1297c8ad40b653]
def n23d3:=F Wd 260 ((U 256 64 [0xc0bbb499]).take 4)
def n23x3:=(B n23d3)
def n23d4:=F Wd 260 (Y n23w 276 512 [0x1d61b4dbb121ec5976399761990f69])
def n23x4:=(B n23d4)
def n23d5:=F Wd 260 (Y n23w 276 512 [0x2acec3d89769])
def n23x5:=(B n23d5)
def n23d6:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 7:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 8 170 [0x7]) (by decide +kernel))
  have e3 : 1 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 16 128 [0x13ba9345d4]) (by decide +kernel))
  have e4 : 6 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (Y n23h 13 32 [0x1f3edc6dd5ebe28e0353ac6d72bffc5bf7ffeda984c7018531dc7eaaa988da91984b1094]) (by decide +kernel))
  have e5 : 3 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6 : L n23T 6 n23d6:=(f6 n23d6 (U 32 102 [0x290001780417040d20c601106209061]) (by decide +kernel))
  exact hh5 n23B q6 (by decide +kernel)
def n24T:=0xffbba000ffbba
def n24R : List Nat:=[0,1,2,3,4]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0x33333333,5,[2,3,0,4],true),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[1,4,0,3],true),(0xff00ff,5,[1,4,0,2],true),(0xffff,5,[1,2,3,0],true),(0x44444444,5,[2,3,4],false),(0x5050505,4,[4,1,3],false)]
def n24z1 : List SliceD:=[(0x550055,4,[4,1,2],false),(0x5555,4,[2,3,1],false)]
def n24Z : List SliceD:=(n24z0 ++ n24z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (zAppend (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x86420) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x94206) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x49026) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x40926) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6528) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n24R n24T n24z1 from zCons (mkMap (m:=0x20640) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4260) n12B n12L (by decide +kernel)) (zNil))))
def n24C:=(BC (JC 128 14 0x1a40b2814502c4040284100c3890c0808))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,3,4,5,7,8,9,11,12,13,14,15,16,17,18,19],[0,2,6,10,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 14 16 16 n24X:=hh4 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=K 11 0x724 512 455 [0x180b44c9fe28f0]
def n24d7:=F Wd 260 (Y n24w 276 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 8:=by
  have f7:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 6) rfl rfl
  have q7 : L n24T 7 n24d7:=(f7 n24d7 (U 16 128 [0x87d885c875b51a01101010101082393873635343201110]) (by decide +kernel))
  exact hh5 n24B q7 (by decide +kernel)
def n25T:=0x8ee08ee08ee08ee
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x6042) n12B n12L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 1 0x0))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 1 7 9 n25X:=hh4 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d4:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n25B q4 (by decide +kernel)
def n26T:=0x256025602560256
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 3 0x231211))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 3 5 11 n26X:=hh4 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d4:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh5 n26B q4 (by decide +kernel)
def n27T:=0xaee0aee0aee0aee
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  zNil
def n27C:=(BC [])
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 0 8 8 n27X:=hh4 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d3:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 4:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3 : L n27T 3 n27d3:=(f3 n27d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n27B q3 (by decide +kernel)
def n28T:=0xbf20bf20bf20bf2
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[3,1,2],true),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,4,[0,3,1],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2751) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6215) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n12B n12L (by decide +kernel)) (zNil))))))
def n28C:=(BC (JC 64 13 0x118923051492105823651912165151210020))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[1,4,5,6,7,8,9,11],[0,2,3,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 13 8 8 n28X:=hh4 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=K 25 0x1d49e48 512 455 [0xb4824520a993faf5742c15bb45cc0]
def n28h : Code:=K 27 0x7b24ac8 16 1024 [0x3cba9281d76540]
def n28d4:=F Wd 260 ((U 256 64 [0xedc0997f2e]).take 5)
def n28x4:=(B n28d4)
def n28d5:=F Wd 260 (Y n28w 276 512 [0x11ded9ee3a3d367a4ace6d67a6])
def n28x5:=(B n28d5)
def n28d6:=F Wd 260 ((U 256 64 [0xc0b4997f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 7:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (Y n28h 13 16 [0x7fffc29083083fffe0199985938f38f38f38e01b2d9076767dfa1b201b366777fe86ebeeb817776b2fbeeb8628e28816daab6d]) (by decide +kernel))
  have e5 : 6 = n28d5.length:=by decide +kernel
  have f6:=S n28cfg (nx:=n28x5) q5 e5 rfl
  have q6 : L n28T 6 n28d6:=(f6 n28d6 (U 32 102 [0x782004090203851400611840d0c86018461]) (by decide +kernel))
  exact hh5 n28B q6 (by decide +kernel)
def n29T:=0x2aeeee002aeeee
def n29R : List Nat:=[0,1,2,3,4]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,19,23),(3,17,25),(4,2,18)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[4,1,2,0],true)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x86042) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n3B n3L (by decide +kernel)) (zNil))))
def n29C:=(BC (JC 32 3 0x4100))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,19,21],[0,4,8,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 3 15 17 n29X:=hh4 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=K 17 0x1ca70 512 455 [0xb44c9fe08c01006228f0]
def n29d4:=F Wd 260 (Y n29w 276 512 [0x4eef49dd6])
def n29x4:=(B n29d4)
def n29d5:=F Wd 260 (Y n29w 276 256 [0x83dd])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 6:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4 : L n29T 4 n29d4:=(f4 n29d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (U 8 170 [0x888048688]) (by decide +kernel))
  exact hh5 n29B q5 (by decide +kernel)
def n30T:=0xf727a000f727a
def n30R : List Nat:=[0,1,2,3,4]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,3,11),(4,0,16)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,0,4,3],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xff00ff,6,[1,4,0,2],true),(0xff00ff00,4,[2,0,1,4],false),(0xffff,5,[3,0,1,2],true),(0xa5a5a5a5,5,[0,4,1,3],false)]
def n30z1 : List SliceD:=[(0x3030303,3,[0,4,3],false),(0x330033,4,[4,0,2],true),(0xff00,3,[2,0,1],false)]
def n30Z : List SliceD:=(n30z0 ++ n30z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (zAppend (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x68214) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x40936) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x2875) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x48262) n6B n6L (by decide +kernel)) (zNil))))))))) (show hh0 n30R n30T n30z1 from zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n0B n0L (by decide +kernel)) (zNil)))))
def n30C:=(BC (JC 128 11 0x12103050e00103140440))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,3,4,5,6,9,12,13,14,16,17,18,19],[0,2,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 11 13 19 n30X:=hh4 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=K 11 0x724 512 455 [0x180b44c9fe28f0]
def n30d6:=F Wd 260 (Y n30w 276 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 7:=by
  have f6:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 5) rfl rfl
  have q6 : L n30T 6 n30d6:=(f6 n30d6 (U 16 128 [0x72722383aa39732104101770300328888257753653041110]) (by decide +kernel))
  exact hh5 n30B q6 (by decide +kernel)
def n31T:=0x2fbb22002fbb22
def n31R : List Nat:=[0,1,2,3,4]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,16,20),(3,0,8),(4,0,16)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x55555555,5,[3,4,1,2],false),(0xaaaaaaaa,5,[2,3,1,4],true),(0x33333333,5,[2,3,0,4],true),(0xcccccccc,5,[3,4,0,2],false),(0xf0f0f0f,7,[0,1,4,3],false),(0xf0f0f0f0,6,[4,3,0,1],false),(0xf0f,4,[0,3,1],false),(0xf0f0,4,[0,3,1],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x42860) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x94206) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x42817) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x35187) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x4162) n12B n12L (by decide +kernel)) (zNil)))))))))
def n31C:=(BC (JC 64 10 0x6b85a61828408e30600))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,5,8,9,11,12,13,15,16,17,18,19,21],[0,2,3,4,6,7,10,14,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 10 13 19 n31X:=hh4 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=K 11 0x724 512 455 [0x180b44c9fe28f0]
def n31h : Code:=K 21 0x1c78c4 16 1024 [0x126a598743]
def n31d7:=F Wd 260 (Y n31w 276 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 8:=by
  have f7:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 6) rfl rfl
  have q7 : L n31T 7 n31d7:=(f7 n31d7 (Y n31h 10 16 [0x2e94f952413e0b66b66cc35f3cf3bc79df]) (by decide +kernel))
  exact hh5 n31B q7 (by decide +kernel)
def n32T:=0x50ee5062d5ccd5c4
def n32R : List Nat:=[0,1,2,3,4,5]
def n32E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,3,19),(5,1,33)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xcccccccccccccccc,6,[3,4,0,2,5],true),(0xf0f0f0f0f0f0f0f,8,[1,4,0,5,3],false),(0xf0f0f0f0f0f0f0f0,8,[3,4,5,0,1],true),(0xff00ff00ff00ff,8,[4,2,0,5,1],false),(0xff000000ff00,5,[2,5,1,0],false),(0xffffffff,6,[0,3,4,2,1],true),(0xffffffff00000000,7,[1,4,0,2,3],false),(0x9999999999999999,8,[2,5,4,0,3],false)]
def n32z1 : List SliceD:=[(0x505050505050505,4,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a,4,[5,1,4,3],false),(0xa0a0a0a0a0a0a0a0,5,[4,5,3,1],false),(0xaa00aa00aa00aa,5,[2,1,4,5],true),(0xaaaa0000aaaa,5,[1,5,2,3],false),(0x5555000055550000,4,[5,3,2,1],true),(0xaaaa0000aaaa0000,4,[1,5,2,3],false),(0x5555555500000000,4,[1,3,4,2],false)]
def n32z2 : List SliceD:=[(0x30300000303,5,[0,5,3],false),(0x303000003030,4,[3,5,0],false),(0xcc00cc00cc00cc,5,[0,5,2,4],true),(0xcc000000cc00,4,[0,5,2],true),(0xcc000000cc,4,[0,5,2],true),(0xcccc0000cccc0000,5,[0,5,2,3],true),(0x333300000000,4,[0,2,3],false),(0xf000f000f000f,6,[4,0,5,1],false)]
def n32z3 : List SliceD:=[(0xf000f000f000f0,5,[0,5,4,1],true),(0xf0f00000f0f0,7,[3,5,0,1],true),(0xf0f00000f0f0000,6,[1,0,5,3],false),(0xf0f00000f0f00000,6,[3,5,0,1],true),(0xf0f0f0f,4,[1,3,4,0],false),(0xf0f0f0f00000000,4,[4,1,0,3],false),(0xf0f0f0f000000000,6,[4,3,1,0],true),(0xff000000ff,7,[2,0,5,1],false)]
def n32z4 : List SliceD:=[(0xff000000ff000000,5,[2,5,1,0],false),(0xff00ff00000000,5,[2,1,4,0],true),(0xffff,4,[1,3,2,0],false),(0xffff0000,4,[0,3,2,1],true),(0xffff00000000,5,[0,1,3,2],false),(0xffff000000000000,5,[1,0,2,3],false),(0xa000a000a000a,3,[5,1,4],false),(0xa000a000a000a0,4,[1,4,5],true)]
def n32z5 : List SliceD:=[(0xa0a00000a0a0,4,[1,3,5],false),(0x505000005050000,3,[1,3,5],false),(0xa0a00000a0a00000,3,[1,5,3],false),(0xaa000000aa,4,[5,2,1],false),(0x5555000000000000,3,[1,3,2],true),(0x303000003030000,5,[0,5,3],false),(0x3030000030300000,4,[3,5,0],false),(0xcc000000cc000000,4,[0,5,2],true)]
def n32z6 : List SliceD:=[(0x3333000000000000,4,[0,2,3],false),(0xf0000000f,5,[0,5,1],false),(0xf000f00000000,3,[0,1,4],true),(0xf000f000000000,4,[0,4,1],true),(0xf0f0000,3,[1,3,0],false),(0xf0f000000000,4,[1,3,0],false),(0xf0f0000000000000,4,[3,1,0],true),(0xff00000000,4,[0,2,1],false)]
def n32Z : List SliceD:=((n32z0 ++ (n32z1 ++ n32z2)) ++ ((n32z3 ++ n32z4) ++ (n32z5 ++ n32z6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (zAppend (zAppend (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0xb52817) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x85a026) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x7421a9) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x9205b7) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x501278) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x658a2) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x15a926) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x47b299) n31B n31L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n32R n32T n32z1 from zCons (mkMap (m:=0x874020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x278041) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x526191) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x860351) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x408721) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x215680) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x418721) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x174920) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n32R n32T n32z2 from zCons (mkMap (m:=0x406002) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x502106) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x480612) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x401612) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x400612) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x419612) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x106502) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x720095) n16B n16L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n32R n32T n32z3 from zCons (mkMap (m:=0x560183) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x502187) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x618024) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x512187) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x74028) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x128057) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x124169) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x700395) n23B n23L (by decide +kernel)) (zNil))))))))) (show hh0 n32R n32T n32z4 from zCons (mkMap (m:=0x511278) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x160358) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4728) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x15682) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x106942) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x118724) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x270041) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x640131) n1B n1L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n32R n32T n32z5 from zCons (mkMap (m:=0x604121) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x614020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x416121) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x200561) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x114630) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x416002) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x512106) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x411612) n12B n12L (by decide +kernel)) (zNil))))))))) (show hh0 n32R n32T n32z6 from zCons (mkMap (m:=0x116502) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x400062) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x160043) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x140163) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x14026) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x104126) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x112147) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x100562) n1B n1L (by decide +kernel)) (zNil))))))))))))
def n32C:=(IC 112 (IC 48 (IC 16 (BC (JC 512 16 0x900c180b83020024407870002615024100d110)) (IC 16 (BC (JC 512 16 0x680c9411172d84406010384118a40507040342004009)) (BC (JC 512 16 0x830cb23408c592c35b06c1b08c54918098d73482300c1b40691192b0)))) (IC 32 (IC 16 (BC (JC 512 16 0x8918a0a07015c800aae880d6422032c8b96a5cb1826c88c048b2194262a88c04c261)) (BC (JC 512 16 0x6860b02e580a242d1410491ac505ac6508b457c08c88cb2d1018118b44406ae0d021))) (IC 16 (BC (JC 512 16 0x6804bc23822d6f1229cc0b32ea70ccb9430484310e84228908055082400a)) (BC (JC 512 16 0x2040a10c48c2308116b80b5825a813986904902182881a015408218b5885a23824d2d00a))))) (IC 48 (IC 16 (BC (JC 512 16 0x45d8c6a2329a5e246b9bc2120511f28e21685cc60650d02f868830d23426b08409)) (IC 16 (BC (JC 512 16 0x680890625ac630288fa61446540a2329a4628889ad230147223ea89a01564d01a20b4d8b404a85a0144359)) (BC (JC 512 16 0x6a48b33124989a524c4916148b1aa5857288c2ca44647d4084511b28f3923c0b1c85a080148e61)))) (IC 32 (IC 16 (BC (JC 512 16 0x442cb49002915a288b15010006c48c04d729856b9557118099da2cad16548b324599a524d291)) (BC (JC 512 16 0x4040d834069990104c661206b05225648d02d446828c459123e67708909206a053318685a814d129))) (IC 16 (BC (JC 512 16 0x406cb5b451f72c0a920630520b4584801555181a687cc3343e985928f014580a28850ed2c8f9)) (BC (JC 512 12 0xa6630540b52e98812c2096004d53002a1da5a443a96968c133b490db316cad2))))))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[[]],[2,6,7,8,10,12,14,15,18,19,22,23,24,26,28,30,31,33,37,38,44,46,49,50,51,53,54,55,60,62],[0,1,3,4,5,9,11,13,16,17,20,21,25,27,29,32,34,35,36,39,40,41,42,43,45,47,48,52,56,57,58,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 220 30 34 n32X:=hh4 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=K 129 0x1ead8c3c8fcc8d897151cfb2631e4c544 512 455 [0x9982c21722f0c2586a6c2b3f1d106849d8fe5527381bede6c2b1c44000401fedc83948925428881c2c4784518eb12f01806015498d5afb59b0d8a9f471ecb8096d428e48c4441168c0]
def n32h : Code:=K 441 0x1ffb39325e4c63c5320789bf4591b9216e2c6c6593396d1c7f264e4c9e4c993c9939327c93272627e7e4c9c93172561ba6c8f888c7dd018 256 512 [0x626b22c8bbaea7a2a19d8e41827f7d7a4931a05d36a6a584782f4d795a4e550a0e3a0b0920253323040f53d9cf6e5bc4b4a49f1c2e9b8367358739340d07517710381a26d7b058743d6f372140cac38165010624121b1e175fad301f712adbd2cdbcbab7aaa99e999893928c8a85807c61605c453c3bd6d5d4d1d0cccbc9c7c6c5c1c0bebdb9b8b1a39794915042d3b3b29c9a908f8d8b898666ce29272b15b5afac887e736d6c574f4a44a87552475943da645e4cc2194bd896030c28ab54189576706a2c694672563e63483f051108142db6bf7b681d1332dc160002]
def n32j : Code:=K 633 0x1feca345e23788ebf264e4c9e4c993c9939322fe4993931c993c92774a274f924ad85b16c8fe5c4e272531b4b91ac53a9727e4c9c98e261fb348aa978a6d454ee3591712d79247564f71321b6466d90 1024 409 [0x1d9899fb05c5f2b41107830864120041f85e0d81df90cc141c62e805e20a83a7820a36cd2334bc2e8b72a8a927899260932488c228852007c18460170450f03b358d5350d1340cc32cc931cc6314c1300be2f4b92e0b128c970ac15250911404234cb32c89c2689023c8d22c8921866338b52bcac2207e1cc6d1b05713c4a110a81d61283c0281852888598584774c320582910de6368641784c89cc27c20b78c280644b360967f424790ab151f177018254761c06a822047a82c1a4461c8560fa152da1a842027f0631203f77dfe7dc2d0380006de18746879cbf1ec6b088627501d871f2851d57bddb09c037b9ec74a0e82441814c82ecae29ca22849d238821fc7d1e8490c4a017436298a52122b1e22f371d688dfa0bc4d1e6281682001dd77ae111385501a25891f47a22080df302853364cf8b5e98a9f81b8138b2217b60c16cc42d0a427c1c096130b9f5775e5741d80d09b20c670d4870e477040057440d146008603806858098d72c0740f61e1bc370840f0240b76a2987e1b7fc0c08c0877840328c3204657d804]
def n32g : Index (Nat × Nat):=PX 64 96 4096 170 [0x10c819608610320b441267ce72d4a49309072203a671832429c9253143c8130c6db4912462692c8ce90512023ce2c20c214b0074490c60c40890831c61c706938e2c5e899e927aa410c59c15041142540880422c3251509067a73901245189452081149cb2104241492049000cf30c3596529a540640cb451208501145a693cf9e7054eba8e35142cb082041186249]
def n32d3:=F Wd 260 ((U 512 56 [0xfc6f26519047e2b11851]).take 9)
def n32x3:=(B n32d3)
def n32d4:=F Wd 260 (Y n32w 276 512 [0xb9758d7daaeda961cbaf79a5957c2949b7da90e4fe14bc926d8ee6ed96fdf76df6abbf851b124e796fbb67312f926d6a564936b5291f88d79b13a3932dfbd67a,0x2d95dceb6])
def n32x4:=(B n32d4)
def n32d5_0:=F Wd 260 (Y n32w 276 512 [0x126bcb450cf1372f345bb69f1376d3b1eba3ddb450cf05b89bbcd1427c4e7a4c2423c42171deabd134f052ddbebd4dbb4f36267a272f31a8eb779a52c6bebd559,0x2b76ce6963539a1ea6ddb7a9bbaeda763cd43ddb4ec7a9afaeda763d4c1d76de8707bb6f5e4dd9af575b79b1376ca6b274726debc914713f71dcadf6679a9309,0xd2dbebcdbb68699baedbebc1e2498bab87ddb52d83975ef33b2a6f5bb6f5e4ddb79b12f926debc925713de67654d16eda2f26eda1b12c926d4b61ea32e26de0a,0x16d3cd4926d3d4a7c4da3975b63d2da52dbebd7924e7969f76d3cf3d76d1cbada27b9d6d8f4b69d8d4])
def n32d5_1:=F Wd 260 (Y n32w 276 512 [0x2a4e7969f76f54f75b7da9d6d3b1f0a534988f47f45136faf5377135e5a7dd8d4e684f350e4da0294cdc4e7a97f89a7aea89b7d7a1c1c9b4f5fc9310b8ef49,0x17bcceca9b1dd6d4b60b7e75cf2d4b31b8d475af2d4b6f552d809a5fa87d3adbd54bf505873adb1dcfdc7647a3faeda96c3ed57621ca37aeda27b81576df5e81e,0x2dcdcc04cbb6a5b0c7737])
def n32d5:=(n32d5_0 ++ n32d5_1)
def n32x5:=(I 64 (B n32d5_0) (B n32d5_1))
def n32d6_0:=F Wd 260 (Y n32w 276 512 [0x1113d0bcb710b5ea6dc44f35257a269ea05e26df5eb76b584f536eda7ac4cf443e88bbd0f44e09b58cb4ec6a76342523b216a96d3b61f5eb769ea0f76d3d62559,0x211e2627afe6ec4f35241bc4c63b9f505f1318ee5d65431e9631dcfadc4f5d55d89ebf9bb13cd49bb6b589ebc9bb6b589e6c4dd8734b2a1eaf9bb2a11592aa2,0x6efd9ebf9bbd99eaebf679a9377ec5370f0926231fd6ec47abe437c4c463b950d7136351433c4da76c6a76c27a85b89cf5890af13113d26ec47a8c3aefd9eb09,0x2da763d50f76dea0f76deb13a39311ebf914f1313d4d10f13f67a1796efd8a6abbf639a7dd99ea6ddfb3d4e7d77ecf362aefd9ea70ebbf67aef577ecf8a07])
def n32d6_1:=F Wd 260 (Y n32w 276 512 [0x11115923ce2627a9a38e262e3e116ec445fce1c844f5d50d3898fa3d463c43b23d4dbb11e6c55d88f53875d88f5deaec47afe461c4d8d52cd0f5bb69db0f53747,0x2da7a943898f5349fc4c7d0e5d62ebe14cc8873eb76d3b61ea6dc47aeaaec47afe6ec479a92f9211ebaa26f1311ebf925f1369db08a6b24988c7f5bb11eaf9bb,0x1113cf1d71d91296216bcd49276b169db09eb76d3d4de493689ee75fdd29b4ed8d4a5b7d7bada78296eed62d3b613dd6d3d4dbbb5b4f543ddb453375db4f07892,0xbf5a52da76c3ebd6ed3d4dbb10b5f1576d3b613d0e0e4c463d2c42d7add888abafc9369eb763e887aebb])
def n32d6_2:=F Wd 260 (Y n32w 276 512 [0xb1a9d9a1296df5eb76d3b613cd439369db09ea6be26d3d4d5c4da76c27a98389b4f52ef1088e7d7544da7ddb4f52d71369ea59e26d3d4b1c4da7a95f89b4f507,0xb1a1296d3b61f54b68754b68e69622a3a962293bdd62394af3ac47a3794d26216bd4e7c4da7add8fa21ebae3b2279b144da76c27a9bb89b4f536f1382676d3b,0x6eda7a07949b4fbb69ea7de26d3d4f9c4da7a9a89b4ed84f53cf1369ea77e262eae13eeda76c23975b4ed863d3336bb5fb6b826d7bcdac66d654d3b1a9db23ad,0xb69e8aebb69e89ebb69db09e0abb118fe86ebb69e82e])
def n32d6_3:=F Wd 260 (Y n32w 276 512 [0x8f33b6b74eda9cd4b6f552d809a5dad796354bb5b7aa76c0488eb17274ec5c7c169d62e4e0b2e7665b52d8d5332d87d3af6863b975b4dd3ada3abeec7d1e8fe5,0x5b9798d4bb1f463bada39bb175f0c7758fa171cebd99daf33bb5bbd3b])
def n32d6:=((n32d6_0 ++ n32d6_1) ++ (n32d6_2 ++ n32d6_3))
def n32x6:=(I 128 (I 64 (B n32d6_0) (B n32d6_1)) (I 64 (B n32d6_2) (B n32d6_3)))
def n32d7_0:=F Wd 260 (Y n32w 276 512 [0x16227aa4af44da76c27acf4423c89eb763e88b15763e88a923d1369c650fbb36b16775ad84a58fa16a9111d5eb76227a8f7aec7d1170f763227aba27a83aa959,0x589ea59ebb13d4b1d7627a95faedad729fb29b0b5affa7aba27a9a0f7627aa4ddb5ac4f589bb1ea6be6ec453592aa2627a9b7627a8381f89885af5b8fa27a9b7,0xb13d05cb7627a9f3aec4f5355d89ea77ebb11cd2c63cedad9994e53f6531994caa53616b5ff49d88753b11cfa9b7627ac55db5ac4f543dd89ea6aebb13d4bbd7,0x16c6a77b36b1e6d6d4eb59a129626ea9623abdd627a2b9d])
def n32d7_1:=F Wd 260 (Y n32w 276 512 [0x7d54726d3d42bc4c6d63e89ea11e27b227addca7e89ea6dd89eb157729fa27a83dd89ea920de2626ebd6ec4f53419c4c49d88e7d4d05f1313d41c15c4c472aaa,0x1623abd6ec4f5355dfb276239f536efd9eb1577ecf507bbf67aa4dd8f535f377ec57589ea6e1e124c44f53437c4c445355d888e696231fd4dbb1114dc386b89b4,0x89eeb1f44a589e475370e4c7647add8fa3d4dbb11eb15763e855d0c389b52d87ae8e4da7a8938989ea23e26d3d445c4c4f510f1165fb1d7eecced83d29626ea9,0xb12a13d6ec7d114d649313d48bc4c4f52271313d487c4da7aeb24c44f51f713113d4d1ef13113d4d1e71313d471c4c4f51bf13119b58b3f84f51b71369eb7991,0x58f23a9af92])
def n32d7_2:=F Wd 260 (Y n32w 276 512 [0xfa5796ec6d63e89f140e4c6d63e89eb76227a9bf9263b2252c42d7add8dac7d13cd49276b169db09eb124c4a852c439f5bbdab6646d63edac4644ec41d7a9af9,0x5889ea71e263e89ea70e276b169db09ea87263eec88eb11e44f5bb1f44535744c4644f530f131f44f5de8844f5b889ea6ea89dac5a76f1eb5b094b1f42d7bac4,0x58b3bad6c252c7d0b54bda95322239a5888aaea588e54ddeeb11cf91dd627a579d6227a1b94d26d3d4ebc4c6d63e89ea73e263b2252c42d7add8dac7d13cd8a2,0x2c7d11cbaf6ad63e8c7a5dac5a76f1eb58bafad1f766d62d7eb58b4fad])
def n32d7_3:=F Wd 260 (Y n32w 276 512 [0x5d626e94fceb114bceb11141cebda11d5f7626ea9623abc8f763e89e85ebb69e83e5263e88ebda13dd62791d4d44c7d11d62336b16df09ea7ae263e89ea78e,0x58dac7d7274ec6d63eb8fa762d9e9db37a76cce9db2fa76cae9db27a7996d3b63423b32c7d9d8ec85a75b52d87d3ada1d3ac463b975888aae75ed09ba7588a8e,0x1625431dd8175b01eb4b36ccdafdeb5cede5d3bf67704cec65a976b16354b7a74ede7d38ba7a7])
def n32d7:=((n32d7_0 ++ n32d7_1) ++ (n32d7_2 ++ n32d7_3))
def n32x7:=(I 128 (I 64 (B n32d7_0) (B n32d7_1)) (I 64 (B n32d7_2) (B n32d7_3)))
def n32d8_0:=F Wd 260 (Y n32w 276 512 [0x1f55e8988c89ea04e26221d7a80b898fa23ac4644f5bb113d5471e89ed5ac7db588c894b110ebdd62791d6e227a83dd889eb87bb13d61376227aa8f7627aaa959,0x5e5d6bf6d6336b613b5ff4a58875eeb13d07cb7729889ea6dd89ea75ebb94c44f507bb13d759bb13d70f7627a893aec4f551d544c44f53411c4c4f503f131f44,0x19eeb113d31cb76227a9b76227aae94726227a85f89889ea14e26227a84b8989ea10e2627a83f89dafd13d41bc4c4a58875ea0ce26d3c07a516654cca7ef4a76b,0xccb129621d7add89ea6dd89ea0f7627aeb37627ae1e124c44f50e71165888b76227a9b76227a83dd888b870d713119])
def n32d8_1:=F Wd 260 (Y n32w 276 512 [0x93113d46dc4c7d11d7b56ccb113dd62791d6ec44f536ec44f507c393113d467c4c7d1ea30e26227a89b89889ea25e26227aaeaec44f524709389fb396589eb09,0x26dd889ea65ebb113d5740e4c6d63e89ea924c47a9af926227a9ac926227a9a48e26227a90b89889ea41e27b56b7af5ac44f7589e97e7589e475d649889ea3de,0x44f535713113d4c9c4c7d11d6221d3ac4644f5bb113d4d5d13113d4c3c4c44f52df13113d4b3c4c44f52c713dab5ca6fae1b58fa252c4450f7bac4f23adc44f5,0xbdab6665394df5d29be7a537c70dac7db588cdac4a84a5888754b111cfbac4f23a9a4c44f53af13113d4e9c4c6d63e89eb144c44f537f131])
def n32d8_2:=F Wd 260 (Y n32w 276 512 [0x2c4a58875e47bb13d2bd76227a4baec44f48f5d889e8aebb113d0fd76227a13aec44f41f5d889e80e526227a9fb89889ea7ce26227a9a89889ea7ae26231fd4d,0xb16174ec583c23ac7d0b4ebdab588874eb111cbac4455f3ac44a588875ba758874a7e75888a1e75888ea758889ce758889be758889aefbb11913d31d72cca99,0x5ed4edebd3b78f4edefd6b7b75ade5c33b17674f32c7d9d8b9fa7636b1f766762553b1b588c8f33b16bf4ec5abd3b16a74ec5a5d3b168f4ec5a1d3b16774eda7,0x9658fa25dcec5a92cca99])
def n32d8:=(n32d8_0 ++ (n32d8_1 ++ n32d8_2))
def n32x8:=(I 64 (B n32d8_0) (I 64 (B n32d8_1) (B n32d8_2)))
def n32d9:=F Wd 260 (Y n32w 276 512 [0x4d26227aae89889ea0e4c44f524713113d75926227ae1c9889ea24e2627ac249889ea1ae26227aa8e4c44f507713b5889eaaa26227a82389889ea3d13113d559,0x17b53c0fa5407a516654cbb5bebad6f9e19d8fb3b11911d6221d7dd889e98ebb13c8ea4c44f5])
def n32x9:=(B n32d9)
def n32d10:=F Wd 260 (Y n32w 276 256 [0x2c44f5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 11:=by
  have f3:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 2) rfl rfl
  have q3 : L n32T 3 n32d3:=(f3 n32d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n32d3.length:=by decide +kernel
  have f4:=S n32cfg (nx:=n32x3) q3 e3 rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 256 64 [0xdcdcdddddc8832]) (by decide +kernel))
  have e4 : 19 = n32d4.length:=by decide +kernel
  have f5:=S n32cfg (nx:=n32x4) q4 e4 rfl
  have q5 : L n32T 5 n32d5:=(A (f5 n32d5_0 (U 256 64 [0xe1e2e604271b24011b24262424b00404d31b7feddd0432eca1093209e7099d1b87042504252404dda832dd32e3871bdf242401271b2da8782d78782732dc3232,0x231404242701297f2426240424042404241426e0e52614e526dd1432e4323209292701012701e0012724eb24ea27012824e9e8e60424e0]) (by decide +kernel)) (f5 n32d5_1 (U 256 64 [0xd1240424a8b7a62404042428ec04952425deee04a7a704e3e725250409e1041404dfed04a7e2e6e913eb042825e813ea0909093209099ed20404240424042401,0x34b629277f24e501270424240101dc2d0424e424143423342d]) (by decide +kernel)))
  have e5 : 102 = n32d5.length:=by decide +kernel
  have f6:=S n32cfg (nx:=n32x5) q5 e5 rfl
  have q6 : L n32T 6 n32d6:=(A (A (f6 n32d6_0 (Y n32h 220 512 [0x15de8c7acdc42cb29b79089de728d954caa610f78ee10db89cf337b9f9cf3c843e66c9cbf3cf3cf34f21ffcf3cbbe5f92f989173a5bb1f42d22f6e5a2091a4,0x170096043086e0477f9f39086013cb03fc3fc21f210e589cf59c08df48c5e318c583c263188425965128c63178425be8e148fb645108b62e85484c5ba9de733a4,0xf289d77ba5f317444c8258cea9c413743a1e776149094d46ef30748123891cb72ddddddfd092cbf424a25122c8b28945e2f16cb2e2dc5b8c48a3f1dfe004843,0xeb7a5bcef3b4ed7bbae5474a043ad849cc889d2d2d22d2dddd90216b8d1c69a53adf2f9d8ea2c6d11bbb4049fa6a367a9324417ceec7d0adafd2f9d8ea2c6d0b,0xd35ed212497c35c49ec6a63a8675a38d0a75bad2bae36849c1d2533c7ca7a8d4684216fe1094c3184fc0fcf8129842e5475204253ac25373a721d7426f3a1d2,0xd2c2cb64a9965965b9659659659659619fdf3fdd3bfebd89d2f86baebadf7ebadf7cd598cfbe5329d7594ca6532994ca641bb129d75a57587109312635d7bb13,0x1ba6f742ddcb87fe1ff79a3d50b2dddd8c77e5ee9b2e9dd376ee6f165965bc93ac5be50b72e92e54cb2cb2cbf85965965965bbc10b77a396596c2dfa85cde2dcb,0x2c77923e10b772d8c7a24de9bcf642cb64a9ca9b1df9e4fa6c3e99f4dd96c96c7]) (by decide +kernel)) (f6 n32d6_1 (Y n32h 220 512 [0x5fbcef1dbbf8fde33acfb42e6f4de2dde8f842cb78a3bbd929a5dc92a6c9537e25337a6f165f3cf5badd6a7ac5cc12529d62df48f7477aa225dd13493fd132f4,0x5564c8a5ec05bcde777779bcc631e54e98c258c64a9b3acfb4782396e742dec9d6eb7cf8ecb64beb31dde6f3b97379ddd1ff47fef84b18c63f78fa47323d52d6,0x5126dd1048028000b085a18dc882401405c421e5dc9cee876009a1d80a6c0d35ce7769e77776bdf7809d8126b94d68d46ebf3fd34d7edfa526f7af79c596b314,0x1223c20d0841908320f115bc820d0fa11f04a1cf8251a4184b91da80c90d0f3fe21dd0ec15343b064d8426b95bdbb0a420f77743cca139a77977b074d72129274,0x48bdaffce90b74b748b4abd22f9d27b78c72c6f1435203222614850bd95bc22c8b222ad845c312208444e45886451289111139117f0882512e48b2a6922aeb22,0x79e7dffdff97183783fdd87fb18efefe59144108a4292d48b7d21e8596ef4872113bc152229004c436621c4d22512dd86a4492569154904bbf54c8b7dfcb1bcc,0x24e58984591654b0888a2084122f6e58b728823e96e21904a25bbc91654b08abac8889e0837990f4742105bd26cbdb0b2e1890e47e5f9f7ff7f633e043087f39,0xd64444379d68e8e2042f148b26e86312dde692dda85bbe60894d75d3a45afbae5f3bae8944bb0eeec1923090148ca44badcc4135cb616c28927fe44588652d4,0x3cf3254f8ff39f9f39a7e07ffc087f1dfc7f85f25bbbbbbb122e74abd279247923122dd78a9ff18c6e9bc4b02c0b71bd5946d1cab2220944b49cb922cb48ab,0x12fe1462512a6b2cbf9cfce61891e4]) (by decide +kernel))) (A (f6 n32d6_2 (Y n32h 220 512 [0x122ca2512222de24512c8a3a512d2897245944a24445b22451896944a2512e48b2d2891117f02451dd0944a25c916512891117f03a5a51dd8944b922ca251222,0x122d79a443122fe6e947762512e48b28944b48b75faf18b9712db72dcb776e316ddddd3092cb4c26251289448b22ca25122dca251289448b22ca251d2896944b9,0xeeebeec891ee9aea0977b2721d8ba6bbe7769e7769a776baf7775ea889d7d7689a6b8bbf21d0e9696bef3bceb36bddd88790bd13e443bbbb10c4b9096188621d,0x43b1d2de779d24ed7bbb6f19234d92205b2d6f76448d85f98f273cf2fcf3cf2cf9c843e5f9e79e796721ffcf3cc6469cf2f84e63bbafbbbbac53ff7763b104,0x31d2d7de779d2daf776de3eaaa10be524a918910631d22e4b2f924c6b8e916dd32d78c5df90eebeb03a5a5afbcef3a49daf7748888b64085bbafcc7775f754ff,0x1e61c9cfce62c9cbf2ef9e799e273cf2e53cf2c0ffe79e7977cbf2ee768e074c88f17ee9ac8399253ef7488f174a907bbda41eef52e4b90bc9c425f98eebed61d,0x1dd8ba6ec2127c90346396765996c2260e93d481232217da7c09610c3d24684109042e120b84210842c2a985b0eeb37fbe92448e17c7fdc09f39e7adcf3cfc,0x1222f92d2d2dd28fa16eeeeeec421e7adcee876209a5b174d7d77ceed3ceed34eed75eeeec43d6e6369b1d4daf5dd34d710f5b988246923a6599664421eb73104,0x797e273ba1d89a6876329acd85273bb404e7769f7bbb8d66c2527e94c421e7adcee876229a1d8c26cf935df3b4d3bb4049926eeea2767a9aee99fa14a93558b9,0xb3929d7b166eed7a5b1d66bef3bce96ed75eeeef5b9d8c5134b63b174d2d77ceed3ceed3b5eeea274b5da2621673a166968759afbcef3a49ddaebdddd85a4421,0xbbb7cc7977e5df96e316ddddf963398ec75f5f79de759acd8bbf31d8ebebef3bceb359a5b1d2d7de779d24ed7bbb177e762fbbcb34b63a5afbcef3acdaf7762c,0x96fd4f8451740c75df210d25843486b0911696a2431d7689d44421e59c96b35f79de74a653ddaebdddd66eeee972c42789169169448b2e4a251891114489de31,0x4b72d2093969165c9564c209116e5a41272d22cb92ac9841726111385021]) (by decide +kernel)) (f6 n32d6_3 (Y n32h 220 512 [0x1f9cce13979aa3843776fe477bec27581096cf844c0b879096108435e863586b0913185a5a18b3e6ec4310f212c21894621dd644b4b579314eb31ea0486d93264,0xeeba27bc29d7cb9617bc6e6f78be797086f3747fa043293c8437610f92cb0ff0861ff4fcf9f39f9cfcf9f1fe7c7f9f3e3fcf9cfce7e33e39f18efe07ffc6e27c,0x1aca65329d7414ae96dbdd2d2d0842e10c42ff03c9610954c253094eb0d616c25a5ad877adf1d4856090631d276dee9ccd1ef2b7b6db6cac45a4e89ba735444bb,0x43188774b4b5e3ba518843c9617f818c43ba5a5af18c43b109175a6e94f58be4b77344e4adeeb24d74b6db72a4222d2d8c42510eef5badde7793642f92f929fb,0x9696bb85dc21f8585cbf85bfc0b9118c605dddfe165fc26ea105c9c9dc8b22c984c2270ec5c212c3c9617f8c08690b2b0d61222d2d77dd0c4a3108792c2ff031,0x18b843c9617f81086b0863586b0fb096969691384b489ba48b22765c97384ac8a9220911149108b220bb8762e10fc2c21e4b0bfc0b181094c253ac35849ba841,0x2530b3e33e07e7c0b7902174a15831ebb100002c8c5810f310b19cb19c86310d75d75f35d7c8763ac66b19bcef3b5ed7b1ea0b0071247c906419611c400842e1,0x10954c210c3c1094ca61]) (by decide +kernel))))
  have e6 : 221 = n32d6.length:=by decide +kernel
  have f7:=S n32cfg (nx:=n32x6) q6 e6 rfl
  have q7 : L n32T 7 n32d7:=(A (A (f7 n32d7_0 (Y n32h 220 512 [0x177d776db44ebb44a25ba6badb5de6cd6702737bd7bcf2da440507dff7a01bec0018a005007e99655032c1edf7df9422befb8d1778b9d2dd6ea15b5fbbaf742d,0xec5a2c597efdbf3ce73e9e77558e3507ed5ed78e045557ee01c306edb851b8c5bddba6df78de472dcf79cbf372defdb966cacdb6e5b5c69adb7a64776dda25b,0x16db8c5c48df59be5b8f3d6ef39ef1be9cb718b6e58a7efdf3efdf2db7522dc5bd6e26b91379de77defbd6db8ead1b7d76dbd77cb7b4f2ded2dd7b5b6dee1d1b,0xbb804c212dbe6c77636e74b5a2f17776ddbb6ef17776de2ed12896d95d6de3d1b2b36c6318aadfdbf91302cee5971c6e75bc72a3f7446425f14246f5411f77f,0xbbba500258dc5b8b6c776004fb6004c5b8c5d09173245e20131ef23ee2c8bbc7548db6edb6e34b6dc696eb8d6db71c8245b8e5522dc5dddb7778bc5db8c5ded6,0x245a5af9acfbe6b1aca6b2a9acec4358d6735b935a3359f3580d6358233594d60738239fb5e3b11d68a52ac6eb476a29fa7a39c0efee6ddde2db6dc62df5bbc,0x21d0ee0275dc9ae73bb4f3bbbabbef765c92d4ddddddd0f3ba1d2d44ebebbe7769e7769a7771af6eeee1d17ff7deeeee874b7762512e48b2894488ab885627de,0x1d61168b49e28fa5bd5320944b7774e45c91654b0895488888a8c8e4e4444445aec8b7743a1d77aef4d72b7b75e0841eeee879a779dd9aa4d1351bbbbbbc879dd,0xd610ada8d1bca4f547252220944b49cb922cb4895488888aa28e4a4445a5a5e89e48fa5b20920944b77922ca961161d64444c261688b22c9c98444c2227645a2,0x3b12897245944a2444455c42b1208b4b4bf8518944a957deada17f0a3128944a2456226699a0e96eec4a25c91651289115710ac47c248b4b7777774b9d25d2dd,0x25122222af26094888b4b42451dd0944a25c916512891111575184f2222d2d2fe074b4a3bb12897245944a244412091588b22c89244444c22d16b08b45a1d2dd,0xeb35777776cc8fafbbbbbbbbb12897245944a25a45a444563461116822d2d89448b228e944b4a25c91651289111157d1c9c888b4b62451896944a2512e48b2d,0x63a5bcef3acdaf7763b1dd6f3bcebeb37759bbaef775bacddd6ec7775f754121d8e96ee9f779de75fabbbb1dddb723eef2fbbbbbbbaef7743bae1d2d2d7de779,0x75df3bb4f3bb4d3bb89e13bbbb8745ffdf7bbbba4478bf74adf12f4841be129f7bb7b444775f543b1d2d7de779d2d5dddddbaa3eaeeeeeeeeb98eeebeeba121d,0x77770e8bffa8ddddd887adcbd535ec9abaee9a5589c32396765996c60d113baef47ca3b919824887adcbc535e69afaef5f5dd34e17ff759a6683cee874b513ba,0xed3ceed34eee1d7bbba1d0eaffef3bcefbddddd66eeb759bbaddd562e488b4b4b749ee85bbbbbba5bbb8842b6bf7743cee874b513afaef9dda79dda69dd55ddd,0x743a1dc6b35e09ceebe939dda7deeeeee313169a8ddddd0f3ba1d0ea275f29aef9da69dd7d23e13777777149894d46eeeec421e7adcee875e49a5af44d7d679d,0xf3bceb35777777248fafbbbbbbb85d8e377574b63a89d7de779d2dd55ddddddc8a6357777777742cd2d0ea275f79de75efdd55dddd0eeee3919b9eeeeeee879d,0xe84210e753010e875082d2093969165c9293082e444459b472726116968b6210f25a89d7de779dcf3dd55ddddddddddddcb23351bbbbbbbb1d7de59a5b1d2d7d,0x730e6a150b612d2d084210875d843a10ea91c21f8843038084b224485c3c84b084215d0c542a1222d2d08421cf26021d0ea1018eec4310f212c21894621dd2d2,0x21d9a38508220bec5c212c3c96160434858a150911696910743a10ebd1c2846e862518843c9610c621dd2d2d0e87421d6a38508084210be863a0b843c9610b61,0x10842e10c43af81e4b085b0d2166186b0b612d2d6042160421d05d843a0eb021d077e07e05c2c0b021085c31708792c210854218a8543ec25a5a108743a1]) (by decide +kernel)) (f7 n32d7_1 (G 464 n32g (Y n32j 220 1024 [0x34d2e447d8bd7826f42fc54a1ba1ba1ba1ba1ba1162df4d8b140982ffc6d72e32e36d35f9c8f91b3124bbcbbf5756d7daf66662f0ef6d84b985dfabab6996a69,0xe2c417fd9f25e5ff3679b3f36145b9b2157d904fff1c82609ff8ec8261592dfca3f669dfd5b3adf6a69c1b4d209c74b3622efe51f8e9a4c74bd7da9a580136f,0x3abab8ad7d34aea34d6be9a6966c54c9c9c7bf764e4e2c55706fbb9bbe2c406dabc9c9d26c6ab62233db73f052adbc5e77938a4a8d7fc5179162c554452adbc5,0x1b72dab736e474e7162ff6666ff6cc7686ffc74b3622bdf4d5474d263a693ad3ca69a587122a09be9a5af138cfc1bcfd1bed7d549a4d8d61879d34d66624e2a6,0x1e74c3e5b7ec8fd448e986b5246494130bf02532dc34df89a5467279b2780e66642ed926cda9d846e06519cfe13fc7b4007bb3ec0762fcffed25bff8c0ffff,0xca51d65c64924c9fb4dababbe2ef6b479d363534a9a54d5474dac6494130bf0253554de696c2678f9c728e51d60b5ca518cc7cc50fd404492a6d5d5df6f9ae1,0xfa17f0354a5ad9a5d4954a44b220e2840825505f7873a74e83839d87cc3c35a20c3ade6c8d506104f7ab2e3da7f4d5bb4a5dba152fcd2dd351f38e51ca32c16b,0x26cacacacaa7234a6fefdafa6be9fbf7eafbd5f4247f7efd5fd6bfe987ea2fdfbf7e5ee1fbf7ed7f5615ac2bfbf7eafd02a3215aebe15aebe15c3f7eaff21238,0x1260858fe20f841c1d7d0a1fdfabffbf57d151afd157f0af915fb2bfae15fc3f7efca88e09584b027e94a95686ca852a11b4a6d839ab434bcad2d86d2cad2b4,0x1c38afe5d470a6c25813f4a55b219e8a8a0e0e8abf5fafd7d0d1afd7deafa223fabe457ecaf97ebf87eafd7ebf5f57055b1afef5fafd7deafd7ebf5fafd7c95f,0x482fbd87e44c75a2a279e61c58617af79e79e79e79e79e23c444c56990facaaf226af03fb8afefd0c4345101afe1fbf7ee2a870d15121e3857c8b2c230fdfb5,0xcae05a2825e13a77e3671a14a0ecb20cdc313b453a0bd1a0d50d79121287287ac3ad28a8a96969696bf45455f42851014245eafd7d0c1fc878af56966b65667,0xd72c66307b21e8f643dae529496a56a34a84690d08db2570fc697c254234b846caf26cacaca972b2a5ca84690d08db2570fc697c0d7a57508de4d9595952cd,0x3fa8bf5845846145fbf7ea2a2fdfbf444f2242858e15f3f86be878e0f366386d3094a5813f4e9d3a74e9ca4e530c66049c325f70f3942f29d5bdc397dc3d7b87,0x6a27e94a585117fd3bf7e9d87e2f84e23020bce9df8bfe2ffa722838514ea2fdf8b97cbe145817c0bfea2a22f445cd3fdfbf511734e8a88bd11a74469e14587e,0x196d89c4f68c8cb54248fa47ea26dda0d6a4dbb4ac987381368b809368cd09369291f330fa52c07e05fe27e2607f00fafa668b09649483e860f8bfc5925294a52,0xb3624da1a3c9295333652347e06fe27e2607f0fa66999a59252fa70df4cbfc5caca92523646d4437021a434868f24a5ffb76f32db2dbc99f3296d19dbc99f32,0x24a887c929686403ab2bd631257a68af4d15f994bff6ede65b65b7933e652db597b7933e652dadeb7bb6bc3aeada4b692da55b769aedda564c39c09b459849b4,0x648d8ea33ac4f589ea7e186b5ac6abd46b51ad652478492d0c92d0e52189ac626b94ab256494ab2534ded348e0ca48d0934324a5a192b189189adbd2bb7a57,0xcb95b48c65c48459f59f52212471002480b7390cb56eb6400401cd741a0d0682da08e67d67db2a67d0682dc862f4913223e35eb5eb5cab464627134745181,0xd9e294bd9e130e5fb1aa0a07a6bd09b650db39f1d294a55367db738cfb6e70aa920807f880910954aa4004011158aa920c4de9d61f7d23148078910ebdab19c1,0x249248cca37dabab875fbf5ece8f3c2fc6c251f9fbfaf3f5611e178d6b84785f87ed70a7bdbed33a06e06c274e4f366c9e6c2ecd339b360336848a749c6de95b,0x43ea8bfc4c5796b2c14ba7d1f38cb8cb8ec0b6e723e464924e2fc5fababcbf9792493823f717eaeaf2fe5f4d241c237582d7ac7ce3198c663c017f57fbf47fa3,0x87db1b325ebbda562960a543636642a5ecb0f8b0fb50fb50f83e0f83e0fb02f02ff1787f83ec0bc03ec3d84a4705e03ec6b80fb1f8b19190f88590bc2b0fab19,0x1afff6ede46768ced1f87efdcfefdb7f6de4cf91919da5fdbfbf6b8735fe8fbf7356dc39d76e1ce1f9efdcbdfb91919b9d767de09bbb5aee3bb52c6d80e03f4df,0x33264c99331972e5cb972e5cb9729304cb972e5caff1972f3a3ff6ede4bda5ede79ce79cdbcdbce8e70f0f697f6f39fffea123e539dbcede79cf3953953feb33,0x9ba25741bf4fe9fd3fa66a981bf8bfdf4f02f0fa66e837e9e1fd3fa65ffa65fe2e5657e990d2166fd336b36a2cdc086d66d66e8d1a3431562ac558ae8d13264c,0x4d1c4de09951c3cac1c68e24db0735686cacae6679514068a0d4d7e1cee14a875a5a9854a4baf7bb37d6b6])) (by decide +kernel))) (A (f7 n32d7_2 (Y n32h 220 512 [0x7743a1ddddd369e69709d6a9eee879e749ef2e71b74412e07003a668e00304d9003812e000000000547a820e628132409ba039384bba0137df2f50eaded3fcb,0x13381c00078787878780780787841b54dca5468675aa7ae2083341d26e868e37826907a41907384007da7fe9ff3647038001f401c01c01c018648401c01ea3483,0xfbfbbd8eec2b5011ddcac4eeeee56b754faa79846db2b3959dbdacee4eeeedc9da2512edc615ab775b18eee52a346ea238cf0f001de80ffcad2b7a6e95bc67df,0xcf51d9749525bb27299e20deacabfd74846524ee44e4ee44e591165bb913950508889f4b6412412893916b4b5a4e45bbc91654b08b0eb22227b59ed622772dcb,0x69a8aaa0ee647a2a17efe5fbfc610b72e889efec1bcc1bcc7767bf965fbfced09b8854249fa3c051dca7c93d422c8b26318437b3294346c9ba3a4e90adc93e4,0x10782c2d0d4e48023a39e074f394c65575350ce7395ce746e359ceee5c0e3381ce0073955ce739ff8b2dea8f739de62992aaa729cf7e351eeb4a723f11f0a4c9,0xfe8c58952801d4aa52a2c4c350bd57472a95dfddfdec980993a54923529c8dd403b9809971742f6097a0195e9839c0fd4c04c312409534027b1a999255114ec9,0xc5778ad714772b3b44c5dc9de2ed124ed1289774d75959b6fe6f092424b755d2ec8e5738a562b15bd958ab8856f68466f7bfdbd12eef76f44be9aeb7d2f63def,0x1f8492224874b48888a3bae45ad2d6939144a25c9165128911158890a020002dd2512880940a2511106310915d3aca17f0bf88795bdd6d0acd959b2b15aaa8512,0x1f85d693e06310958935b4f7f0b2fe36dd48b655840ced0a25564891645944a3874ac206e4917278ce909d9749525bb2a6359571a49b6c882412491124b222cb,0x3fbf180b2c1c0e0703800001c0e056ec55f9460c92d53040549915ec1ce07eebde0000fd0d0307e099a000648007b0b12000648280014000e0c6210c4b0c650b,0x4aceded677d77776faed128976caeb63bfb9e7e7a958c2d180583dbea48aa1d33cfaaa3539d1aa30a21c92148dca8a8d4efcfbdfbfb4dc868180c0f7ba6ebde6,0x3cbf2fbaf1ddddddd7dd74243b1d7ddd6eeb75f74b79de7493b5eeebdb11e31b5b76348f74dded6e5f97631dd9554b4a159dded677d777d504a826c88db76747,0xf2f6b4e5918dbc63bb39b78ce6ac91d8da9367c93d47d7b7a3f3bcedbc66b19b6548b7adc6d09b4649f24f51df34ed3cbbda6de57b5b29d77dd8ec5f75f9dd,0x10500038274034109500380002800280014015734d042620923400557abeeb83a8141a1a0e07000007a60a001a887a48901dff6274abc636d43e9f31e63687d3,0x126759277ac2af6b27dd6b7f462c4a94a52811baa729d40a2c1ca55039c116262285ebb238df96e681fa39e704f03f3cad5d001c001630358390e41c0e00000e,0x176ec8344d28940ddd34fbaf15de129a58ca73cf5041e5d1f518b0be4be585f25b3ce1c62cc3d699c965f25a5ac2d2669696b0b499b63426f5b266b09f5c9debb,0x241e4d3502a680a1b6d11c5d6275aa79f4a777cffd7e8382c493640710792edd20f77a94237483ddea5083de3def7ed7ffdfbdc3a2fffb421f9e6f7bd12ee89,0xc712fa9d6e7adca3dafffbc327b2b36d95a8096945ffdc1a6958ad4a477b3a3b44aef3bebbe091da275dbb9a2225a689c4a3b72996a578af1694b6dbb123e483,0x37fd200aa0000a8f51920f077f9ba6d5028544924891d392e691aaafb07c1c143a69c2a3f7920f077f05077f772946be0e001832f196573a5fd03188776e9dd3,0x69d6dbdd0e8621f7bbec3cf3bbcf5b9f7bbef743bbbbb414d2d7ddd6eeb75f76969afacf3bb4f3bb4d3bb875eeeec5934035000a020d0d0cfe1a064002ff000,0x6215fff7864f7cfbeb735840b7ade21234249fa6e152d49bcef3bef6f89b5c4ac2069894947d7c225a135977354e69d69d38a4e5deb94cb93dd7bb64af1897b4,0x18f62680001384dba53a80f3a9c27743a1ddddd27a5eddb9da773e9bbaa8f51409c90c90aa206d5036a76e817424638140eab079d568863a9d6e7ad7e4e431]) (by decide +kernel)) (f7 n32d7_3 (G 464 n32g (Y n32j 220 1024 [0x1d06e835c1e4e0f07383b83c1d63786e83782df43f5455daed16add2af5395015d04bf3844b0cf06405d15422f3b0908d87d2adea3c55ed4f1ec44f60322cd42,0x13fbd57a5617e1bd7151528de2ab8a8a946f155ea395ce228345874566ef277274e0ad07073af52f2f0c51497a6dbc449a690afa60afd5c56ddf491942e9d187c,0x4d70795b1bc95952e5657935e95d7069da37726a2a3bf7089b89e459a977e0b5811811d604601f8e602d732befeb8e3a3af71f78fdd961beade992b7d56e7ef,0x42eec0301103f3c274e15de9b0180c29b52b4b3026172d70b903fdae5d5daf4e2c45cad3e957073486c1c6b83cad8de4aca972b2bccae0dcb2a5cab839a4360e,0x134bdcdde56c6f0de4db215ce69611615460aa305070797290f04e489b938178178045fe832f00b02630ab93c9e4c1c1c1c1f2793805979f703e0e520fd370110,0x10b903fedbe4b145b7cc5c58b0f0c03a601d300e98074f799bcc5f16945afebfdb9ce723adc8bcddedd7a1dcbdcb5fd7f8b16dbdb7e052b67c94d21b64db3c5,0x59f49bcfb1bf53721ec4205b51b3b8eefb67d0de7c0df90e830b6e26cd81d806e7a9c0b39b6cfbc12435aee3bb7b06eca0500c066ffc2e6579022b3026173b4,0x1ac26826ab191900e98074eb00e98159d3c371ffb76787f2fbf6f5fedf5030dea030eb0fdfbf7e8efdfb77b75f06bdebdc657f5ff0d77c37c3f758643b3e3760,0x35d50d52b426f8b442bf0a88325ac6a86aba19ea5295449552955555512a254494aa204d561355ca5512a24a5512aaaaa95913785a015f4652a8929544aaaaaa,0x14086fab38e872d0dfd4c29a510ff50ee6a874944802dd76f6dd1f6e5b6e50c9dbedf7777776edb6ddb50e9f4f3806eb203aa0e91234227ea3f50d4357d57d552,0x380fc35cb7d79ebe8fbe8f33beef272d8f24a43c91f0f24bfe3e8f8ce52aa3e47848dec8af515ead0f6936ee277126d78743f43d755780ccab38457f122d837d,0x56a0e0f01f81784b0a89810ff419fc20f93c95a5a5a1341c1c1e0263320f20f235023da7120f20fdcae45f543caf8c258a343cae3caf50faa9a680400fe007f,0x74682f8738be5cbfc5e2760b845c87821f24b845c2ca26e4c1c1a9394cb975c27093bc9e0ea354613098b84a651309a0e0e0e0c4c2694a4432c8723e10f0a443,0xa81487a1170a4435a838352729295649843941c341971310c87070707062613293942f3b18a63142f3a7682fa0bce9d84e530229854a605cbc3fd38bc0ba9394,0x9729e067de091981d680ec0ec66d5d9b9094240603c03dc60f67298c94e9d2c60f674ec272984b0a898633f4e3f81752728490f653a18b97f8b1ee307a117,0x1ee73cf0526c59d9d9a70180c747882cbc4b2b6d28d84056771b6cfbc12f51576bb44c95a03b03b9cf3c117eed67651eaed9d980c06940bc3a3ddbcf155a41,0x57f5feaf57362dc43774a36e21b3ecef66eb37598ec74db45b1b75a9e1723b1c15bd9decf3dd663b1d0a0a29d3e0767f28747e9af274e4b2b5656c0ec021a31,0x97a80bd406d816d2b605b1bce738682ca829a5f32f9ea0e7af3b73b73abd5f184a41fba50f039803c08b1c1fc00ff8c2533dd7d819190ff1c1feaf578b16af57,0x5b216a45681e76c4e27b5e197b9ffffff97fed23eff7e09f2a3eff6bedffda4dbcc60736993ff6945cd14ce70b4e3eff4a8a04caca829a4379f9a54165414d,0x3dd2f7ac96999ca56999f3b76f28f8c4f691a11dbaf356dd76d5cd769d63f9ae55e1cf4828eaf67cdc0e15ebced7abdbc9c4266c08f2a28c96d14e8794105031,0x3b9c83bb0a2451857cbe92de295ddeed7bd6943c894d78925292525480a80ab501292aa00801009175975e044ac37ac929551d56e718eec1892a5f2f97c95dd,0x127efdfaac15b179e6185511c3f7e5d47094aa2fd5fbf758251d423e494d80b622494a5202268089a1a26a025251f254010020121919c089586f5925289a8e89a,0x3b519b6d305af9c39c6c39ed264ed7b61b6b69af5f38d8d5f35f37fcf6f33fcebe7339fe1f87e6cc7094b0261ad5ad43586b87efc7f0ab094a587587efdfbf7e,0x2d7af9bfe7b799fe75f3992d8f235427ccea1a3f23f5603f0d702615e07f0a95c13361c546192dc354355afed6779b4c16be7698de6ab96d35cff38d8d57359f,0x21fc7ab83b8fdc7895881e757abafebfd5eaf3bced31bcd5f36982d7c9fe71b1aae5b4d7acfed466dc39f361cebe6d305af9993b5ed86daae8f38d8cc70f2da,0xf3c39e1cd911e60a0b5f3af9ea0e7af37b0e7fb999cb667ba535823f184a343f5007ee3f73e3ea8ee600f89801fc068843fe067be1bea3f184b7dafbcf07f8e,0x1c612ca55565d4af8f3f3799921e60a0be6f355cdbde75f32f9e03e5bfdcf0e75e0660b58f1ac35fdcf0e67f0ab0c6128cea019d41fbf7e12e1fa8bf7efdf95e1,0x498c2594a5813cd873ac98c2594af0e3378758448b00f3f379994123263cc1417cde6bc3f36f79d7ceb96f1a5e6f34a40b2d49e6f3544c612ca52c09e6c39d64,0x6ec0cfbc13dbadd6cd81d81d9b3e46333a583ab6a3a81d806d518d29484b21a26a4f3798f92a])) (by decide +kernel))))
  have e7 : 244 = n32d7.length:=by decide +kernel
  have f8:=S n32cfg (nx:=n32x7) q7 e7 rfl
  have q8 : L n32T 8 n32d8:=(A (f8 n32d8_0 (Y n32h 220 512 [0x1f7edcb73efdf2db7122dc5bd72dadd4de779df7bef63b1d6db6f5cc8e246dbde779dcf3cf7775b6e2edbd6e9b6f5df2ded3cb7b4b6baadb7b0b46f75adeb7bad,0x737f3cddffda01ac4a8001f00000fca00cd401a1a0f00000fc1f800141a1a1b1801dc000000cff0c0003801300d801c01b8c5beb37cb71e5cb73de72dc62db96,0x2fbfefdbf9bdef7f3cdffcf7df2f3df7fb7fbcf37f37dede79e6fbf3cdff79bf3cdef7bdef7bfb13cdf77e7a8f9be4dfd9f26f937f37e9cf37f19e6ff139e6ef,0x8007b0007022803350067a00de803e0e340f960005e0003c00141a1a1830600000394802a80002806600e002803efbef979f7f37df7df7dfcdf7f38b3f16f716,0x39bdfbfb4dc868180c0f6e26ebde6fdf8c05960e070381c00000e07013b5ca729c0f764b814e539ef76868181f800003f07e0f7e17647bf57bd00df7edbc8a00,0x4c13efd982737e6fcf37fef66fcdf9bdbcf3cdef7bf3cdec4bd3a6f63cf304bfdbfdbdef7bdef4ff9be6f9e79a7fcf3ce9cf3ce9cd735cf3cddf9e79e6ef40f3,0x2ad25edebf737bdffcf7c325e1ede00f73b497e4bdef0f60e73c89e6d25867165bb5a8fd26955d25fa4e79e79b1ecf3cf3cd3a660963c9d3cf3cf34e9fbf69d3,0x33c04ddc9ec4c9cf52aafacf4f3fc4cf3d4a0b3f75effc00597920f06ea3dbe8f7fb7b9c167df7c1f07df739c89f897858cee67165b8cb05b0167859ff8b2dea,0x767b354f29ca93ce447b7aa0f737fbf6538b458a7ed2c5e9e5e2f324327e59c280fbfefdbefbfedf8b3efcf7e9e9e783c1bc9ee7a79f5a7dea6f1279541567b3,0x17f96e3cf3bbcbfcbfcb718b6db7bbedb7e2d167f9f65ee5bfd16e2deeeeebfbfb79de77f6fed6db8b7afafade937df5df27bb724f49f2dedfedb7b86dbde25b,0x5cce2cb7302d9e47382cc8ab0a5458dfdbfbea5294a52a2a8a82ca35954a98a55294a547755b194a77528144c18a05281c159a95f94a7056c762fc62fe79e65e,0x33c4df7df26fecfbefcf3f9f49e7e7a79f0b66a0b29d281666718e6c629549acc3582d80b0598c562b1bfb7f7df7d4fa82c167227dda302cee53b82d9859467,0x15fde6fefbefbee14e2cdfdf8b37f29bf4a59bfbefbefb7f7f3a6faf297d5c7df7df7e79f7e79bfe74f3a6dfdce8aae847dbfb7f7dfa697d55f6fefe74df5569e,0x5cc0b602cf739e633f0596aae553b4956e2b1cdeafe15f35b254d65555529ce57aa954e73c89e6d27067165b9f2e92aaaaf739f9d37df6ff3cafbf3d3caaf37f,0x176a3b114aa5f6aaeeeef9679dddf6264e79555f59e57f3893dfa7889ddcea7059e3177777528b2f24d673582ccd3b1dd8e73efbea7d4e73913be70b19dcce2cb,0xbb76cb2edde8db6f0476eeeddb2cbba718a5b76df9295fd9776ecbb8cb2cbb2eaaaaa59e56e2b1cdd5dfdbbbbabaf15786b2bb914d657d5f5557df7d5f57df9e,0x1dd6eb754fd0000d7802834001e040fd00d6803b09070640018f00052186000f5003d401a0f07800003c1e000e01a007806801db776cb6dbb76eeef0db74bb77,0x10bc63aba7cc79d72fce231669df5cb31cc763baaffad3eb79de759b8d8c2475adc75bad3bbe75b4f3ad6697575ad77ad8ec775a7d9623e9f79de75ddf77775ba,0x3f1fe05b6c3a77d7c663e05b6c3a77d7cef3bcf8cc618ef41d69ddfcd069f9a0b34a15d683004d683144d68210843ad386868fa70fc0fc0bbbe83a0e83a0e83a,0x55557955e63b1dc6e379de755c5555d8aa4575b8aebb55dd2aeb2ed795d69d2bcaeaaad2bb1d8ee318da6a630f1bcef3ab86bbbbb5045c3d6f5ad3e821f9f03a,0x2bf02db61c6318f94d3f15556950bb550e9542efe2869f8a1555f6aa1f6aa108421c6301aaa630f01f81f815c35c30e186ac8b861c4638a798f38e71cac62ab8,0x9644593c9e4f0e9691116eb08b5a5ad261144a25c9165128911464a222fc622b9a31244e22dc8227389ee2d16b089eed0b6d843f3e071f31f1b555550aaaafc5,0xb7122d93d902512891645944a30b47b205dc745a8bb2765d25496eca98a92c6926db209049ee85677a15d12e28fb47c21164593def22226168985a220905e44f,0x126f5b266bb2d6e89debb26759277ac25d5266eb5ac8ec59d674cee1d18ceb796759e758cb2ceb59bad633a18c42189612fe17f031884adedf2856f8597f1b,0x75f59e7769e7769a7770d777763d56eef1279bb97417fdd0de411a1ba0c0dd6eb37741ba8c585f25f25f25f38718b30f5a672597c969696969696b0b499aff4,0x7daec71161e9044a75b6f43a1d8322ffbc13730990486a41d379de750340fdeeeeb375acdd6e8743ef77d879e7779df7a81efbdd0eeeee96b3775bbadd66ebb,0x6310eab079d56887adcf5b90c6215def70a4f7cfbeb72f640b7adc3122bbdb094de779df7b054d7d23d902ed77b5ba8423bd65dbc939a75a74c393977ae52f14,0x792f92f9c38c5987ad3392cbe584deb65134d765add13bd764ceb24ef584baa4cd2d2d2d2d2d2d61693375ad8ec759d33ba34633ade779d7bdec6759bad675a1,0x247949b5528b22a969549daa9525a93b2d5c5555555552cb55552f650542c1608b22d692525557170cb0cb18c16bd3187822c8b2d5a2e192bd4888b518b0be4b,0x3a77766b5a66b5ad37a76cb6dbb77ad3bc36dd2ef5a76ed965dbdd1b6e0c8ef5a76ed965dd38c52de9bd7252bfb3a77a674e32cb3a6758c630591e2c8f16478b,0x59d69f4eceb0db6c5d69d5d9ac3d69f4ecd3b65976f846db83a3cd35a7d3c05356b6b4fa7b5b4ed965db3186335ad335ad6b5aaffad6997d3b3ad69deb5a675a,0x177d3b2cb764dd4284a69d968b4faaffa22c8b2c13345a2d168b45a2d69cb8a8fa722c8b27772222d3b7ad3c5d35a76f5a7b5b5ad3b2db6eda7a675a7d3b3a77a,0x18523d5155556068ba77d3ba6976aaaae2eb5ad47f5d2eb4efc747d3eb5ad695d75ad6b44deb45194d3e9f5ad396ecb77497a2d13b2cb72f586618bad129335a,0xc70e2de82d87416db0b7a6c3c84637a0fc6c2cfc0b1b6d910c5b0aab6aab1a457d3e974b4bba5db4d6955555655dae9df4ae2aaaaaaaaaae9555555dabe53dfb,0x75c94afeceb4ef4ce9a1b2cb3a675ad0431887416e3a8bb086310b216e2dc5d859f9af816e3160542dc562c0e1eb4cf8cb3f031885816e2dc58164751f91662c,0x1d47e4598b238716db0b61d05bd05bd361e5231bd07e07e073cf388621d37a76cb6dbb77ad3b56d695d2bb5655dbe91b6e168ef5a76ed965dd2ab4b7a6f4ce99,0x1289449b6db2e5a6d51b6c8b22c9ef791116b41d05b8ea2ec218c42c85b8b717610c62167e6be285b8ac5810b718b0387ad33e32cfc7e205b8b71882043188591,0xe9b6cb44edb6e316da6dd25b64d932dbb2cb896d96524b292adb64a54b6dc62d95bdfb2b1492cb292dbe909b26e2dc3122512891645944a3c146db2d1364cb7a,0x2b158b2aed5b8c5bc601e300d5555562daaae155555555fa9158ac622918c631c4711c038d31f6b1558f0915b8c6318b6db71e6261b6e2dc5b8ae6b18c62db71,0x3a5d6a2b1669b8c5bd3be9db30edfc91d475189246318c75178bb8f79164711d4751d47518c631d69e3cd47d3c751d45dde318c55b8e9562b176adc62db4d695,0x3a632cb2cbed1b6e1a8f44d6a048cb2cb34e1e1d3c846d9d7291b6755fd9d32cb3a659674e32ce1d19675a34659d69b8eb4fa7d45bd6a9d6a3a8bbd3718b7a77,0x155768caec195d92e5732e555532a99c596e55573dcf719c6739ce57b95caaaf5793c8d827bc9c45b9c5792a92a9139c5a6f51b465b6d969b3ad32ce1b6dd387a,0x17775555557777d37ac32db6cb3ad32adadfeba5c2b2acbdb7c811fa7e1ecbd97aadfefd3f4f675b647e9fa7e9a1bd559d3def7e0d8316e2dc6719cae6d55d214,0x157777575bfdddfeeda6b7faaaaab2aed5dddd55e55555555555755555576b234506a0e4c92245555592a2bbbbbbbfeff76aaaaaf2bbbbb8aeaeeefc7477777,0x1d3f4fd38fd3d9d3def7bb6eed96db76eddddab6b7fababb5655dc911b6e4e8eddddbb659777faadfefa7d32ecbf252bfb2eefa7d343755674fa7d2ab6aab284,0x5fe35ac32cb2cfb55f79eb3d699d6e935acf59e9a1e6aaceb3d67ad67a7eff3cdfb3ad32ff3cdfe1eb46f1965965f9bdfbf4ffcf65ecbf0dfedfa7e9eceb728f,0x50aaab1aac71cf4f4680850eeef1af1791aaaabe58dc7542c6cbaa163755db658d63699358d63555d595637aac7acf4fdfe79bf675a657357eba5c2b2acbfcf3,0xa3444e833b99c596e73dd1b89c4e338ce739ce7b9ef9e37277393b9dcdb39dc4dcee63ab95ddcf774684471bbc6e80b8511c71c688c31bc6f1c73caab1a14215,0x5c1c2352a346b75d0eeee0c6028141a1a0e0e00000c0603e753eb83eb83bbedb383834c9b83831d415dc22ce04828e333c6e8272446e8dc87138ce33a30b05a3,0x813007007e00e00cdd6407018a9a86000018050283434363003b8000001800140a0d0d07800007e6007e500002600a01b003806ab638d4a8dd1afa88c14080d0,0x1030479e71a02143191b298d8aac7d199d81f8cff33c61d0fa1fed00d624014078000a0d0d0d8c00ee01b000178000cff0c0003e5003f50068683c00003f07e00,0x5ceed71160a0e4341c0e06294c7d6ebbbb9ce05960e070381c0ef70000381c0a05068683f7730000180c0f706330a5618cc61f75ccee60264c14ae86aacce866,0x3ffeffefffff83fffffc1e0e9fd83c25952d85c7feb8dff527835ffc9aedb6306b8c6cb4e318fff1fffff8fffffc7feaab83fff1ffe1fffbf1ffe318d56c5ca,0x15fdf92c968d4a8d0ef42f64f47bfdedc596e3194e729eec3a9f0ac3b9f7ffffdfffffffc1fff83c7ffffe3ffffe9c1d383fff7ff7ffffc1fffffe0ff7bfd2d4,0xfb5c2cbd294b25a352a343c137dea068f7c4fb0c9c903c3c07bc30187f6f8c4261c1ff7e4b25bdfb37ef663192df92dfbf7ef7f9f5a726ee4f6264f6a69fcb8,0x1a697d2d84b2592cfbe9687a1ec43d0f621e5557e1ec3f887b10f7b5067bc7bc964b7bf679efd9e1e1e7e4b25bf4b53dfefcfad3937727b6c4193a49cb936a69,0x2fa5900df7d2d0f201befc3cf937df26fbefbefe21e7f10f3e967d2cfbfb25b67df7df7e1e7d00df7df7df4b259f7e608964b3efa5a1e403403879f87a1e7df,0x4d92673398c631970b85d3abba99d54c6c298df8df8ce67798ce6318c631b0a6fd8c19df333bb9997777338eeeaa6d8ce6266731332aa99dc999ccf33992c96,0x2f7d78c4ed319d79e31593c1bd6f8275edb63064eb9de278c6d5bdf5d38c31ec7e30f0cc1bd8c7e315d787b1ef63df8adcc3bea298661eb777773399dccee6c9,0x1c610c421884630f0cc0d0c6231845784310c4610e61d1584c310e8c60f183a7074e0f0783c1e0ebc578aebc626698aebc1d78af06ff6f9923f0fc1be97e0f0f,0x143cc87a1d0f43a119e684679a303c0f03c0f3c679d784575e2baf03af15e068cf346078c60781d34e078aebc538413c0dd0f8268db03268278d919e75fbc3d0f,0xa0d9a0c631919e68fc6fd364fc637e9fe99b37bde67a0c6318c6318cf33f897a0999d0e67a3633d04ccf452f7a30f7a1ef3210847e7bde643de8b7a3d0f7a1ef,0x3edef4133c743f124d1b6d3443c2689de268197b6453ef08c4e1294679e681a1081a11c4a06c4a0678840cbc8c4a7b47b40d081bd081bd081a1d081a1d083668,0xbdef7e1ef799ef79b528f7bdccf338f77e1f5d6f7bde6799e8cf341791997b341e1e1e1e233cd1c49e7b9ca7127879ecbc78f4679e6f7bff3cf1e5e79e3e648f,0x17b6f7bccf7bcdedef7bdef319f8360dfa66fd3318c633cd9bde69e23de673398999e626679b63578af159b15d66362b33f1599e6798c6318c633de6799f5e1ef,0x1733cce62667ccf9a779e4ccf33cdb3f633e67cc6318d87bccf352fcdf7f3fc6fdeff18dfa7fa667bccf33dfcdef318c6318c633ccfdba3def733cce3ddef7df,0x2fcdf]) (by decide +kernel)) (A (f8 n32d8_1 (Y n32h 220 512 [0x1cf15e75e6fe78ceb7f189fa62badf7f15befcf37defce933cdf7f37f187dfa697f15d78dc2679e6efe6fb99be79e6fe6fe6de79e6fe79e6fe33aebcf3cf3cf3,0x19aa575cdd36a69da999a575b94fb7f6fc94e3a38f5b35b8ee6cee52ee38cadcadc771dc7cf37ddf26fbbe4df7df7df9decc9bf9be4dfdb3d9f7df7df7df7df,0x146cffe77763f193271b3f630633c89ef4de9b8b2dcc5567e7398f73eec8e2df9f77475fbae7c94ed4ed284d35d6e6d5b94cfd2ba76dabdaba6bdb69b27bf7394,0xbcce65286a50d8c6320380ff630c8df7e3404287dddf8c9938d9fb1850d437eebd4a06648315580f784581f764716f6fb846f4ccf4ccc63198663f46fbf1a021,0x17ccee67733e67cce67318c633f7df7efa7777619ddcc6630c67ccfcce67798ce6318c63198661333bf999df7332eeee671ddddcdb19cc4cce66195d4cee4cce6,0x17df7d5f7dfae9d5dd5f7557dfc2befdf7dfbbbbe1f7777df5e2f1fc2ae09beefe6fbbeefb2eeeefb8eeeaafecfbbe4df77c9beaaafbbe1f777beeeefbeefe667,0x1555555555555555557552f2f0bd4847777c955555a3a2bbbbaaaad1915784d784ddddf65d95dddf6555552f132f1377df77f37ddf7dddf777df7df7ddf77df,0x4ce2cb739ee8dc4e2719c6739ce72b95f2c6e3a92b997a92b89995ce6576ce571372b9555eae7777555e2aad251555a6eaaaba9baabbbbca12eeeeeeeeaeaabc,0xa8140a7bdce5002b762a7a9e0f502954f5294a529e8515c9094a32bf28559ca56496a739ca57b5289051c66d2637a0b0488dd1b90e2719c6746ab1a148950655,0x86d2925a94b400a6228003d8002834343060c0ede000c7f800394802a80003e5003f500207a01964d003c0c8a0549000a3c000f0007c00a00fc01401f18bff7e,0x2aaab855555555c37e1bf187e30fc37e1bd70d5fedf4a47e1f87d2f404abd55555ef7bf4a8aab9aaaa7f55575556869fd555477a95555555d5a61aad2ab324d0,0x100c356ab58a8b14ac1be38ff56482bb7940aa55317fefca5282988a07a9ee72b508a5294a53e2a26c94a32bf2aaa6e52b24b539ce52b18c629404d2809c63185,0x1d7a31c6bd8ddc635ec631af60f9c6bdcc763bbbbb83dc6f3bcee3f631af6374e916f5b8e363fe1e35f597c6e349e0df5f04f76db1c93d6993c73b6e31af5ff8d,0x1fcde4fd4b4fff7ff7ffff57aaaaaae0ffffff07832f7ec1aaacf2aaaaaaaecaaaaaaaa4d55555576d95555555c55d8ec7118e0f0f182f731e79dde707ce0f9,0x93e7fdc1e9c84c3602604c3607f4a82b9983e7c1bffffeffffeaaaaaaaaabffe0fffc1ccd30f1fffff8fff1ffae14bd832f60fffdffdffffd55555707fffff83,0x21fd555eaabaad8be529f394eabdb4be050721a148520f94a7d4b9bae52e52e5214d20f940a7c1a1a1cff853d03309000cc2429a41ca41f2b307a941f741ad70,0x17c1be0f0ef877c9c1e4e0df5a7c1bbe0d55555555555d55555555edf47d4d1def77bbe0df92fc1bd55555f2aae6aaae3aaaab3a555526aaaeaabb2aa93555555,0xe68c6318cd555550aaaaaaaa842118c2318461a30d0b86a8cf346318c5a134d3684aaaaa30f0d14aa13faaa1d5509fd5514aaa155784986a8f6aa87aaa34fa7,0xe23c479aaaaac6aaab1aac71a1118708c0511a031a850154479e71e318c474d31aaaaa02143e58f0ab1baac7fc26358e98d63555670d51ed5637aac68cf34233,0x63c0e3cd55556342842a855558d5638f3ce340428c0f18c0e347fa3fe355557eb1b8ea858d9d2a16326ab1baac7b46b1938d63555f6ab1bd5638f3ce38e38e3,0xaaaaac68508550aaab1aac71b6dc6808518c6311dff7fc6aaaaf963730d518558f4ab1b31ac7ee358d557daac7ed5638d088e3cf38f080e0288e38e344618f03,0x10e1e078c607f2ffbffe635ed7b17fe031ff0f0170b2f80e024f0370be09876f84c24fe6c16dbd7941e301fd8c06342238db6e3c20380a238e38d11863c4788db,0x155571d55559d2aaa935557555d95549aaaaaa87f5557aaa8421085b6c3878c07e7c0fc087e607f303f8de1b6f5ec075ec0438c6bd8d7b03f98d7be05b6c3861,0x55549aaabaaaecaaa4d555557daaabd55737e6f7f9e6ff0f6f0dbdfe79bf7b6dbf18c617355555555555c2aaaaaaabf37bf7bdef7e1f87e4bf25eaaaaafd5573,0x5e0fc90007bf5a98c47e9f4ef9bbfc3be1ddfe79bf7d69f0377c0d73555555555557555555557f9e6fdf5a7c0ddf03c0d78bcc0d5555faaae6aaae3aaaab3a5,0xbe7c1edf3e07a6f4e352a346ea0f3de490f0327240001ef057dedff8b2fdbdcf4dee7fef60f0739e44f3318695671065e49792ea55697bd38d4a8d1ba83c7fe,0xbe0604b0241f461525415250152740f00f02a485490000069bea921ed41be3de8e378a6fbdf7eeb28f9e9bd3f600f9f52fbdbe77f7d5a47ce07097cfa9a5f3e,0x2aaaaabaad8e352a39a2236c09a88d4a8d0f24ddada20f083af21e3e5302418135f4568681e057500830ae203e7ca73590675f06c78f82c48fb6071f3e0b0a3e,0xbdeaed95eaf72ab95d88b69459121293dd66a8eeeeaf92a5b8bb422b9ce8aaa63194ca637eb322aaaabbf3baaaafed224f4f7e7777d597f3bbbec4c9ece2fe5,0x2f72fc462dc5b8b7138ce33946f28de57aa113dccea67165b9ee7bace8f71389ce67719ce739caf5573def9ef766f7b9c9ee793b8999dce67bb673dc4dcf707f,0x1516e7394e7294a5455153d4f53d4f7bdca7bdca52a94f8c5ffbf28140f5394f7294a520894657e53945b9ce528015bb153d4f07a814aa7a95a845289c9dcce6,0xeebd06fdf8c05960e070381c00000e0706868181f03e007c00f81f03df813b5ca729c0f764b814e539ef73f7ef53e2a545ffbf294a539ca52948225195f94e,0x1421087bd0c4bd0f43d0fa47bf37bdef7a1ef7bdef7bdef7bd0f7a1037a13fbdd0ef7a13fbde8a5ef452f542bde8743d0f43a1ef7bd1bfb5080d0301810f64,0x54afca33b24b528559ca52a2ffdf9ce5294a729ca7394a5455153d4f53d4fa54a52ab9ef72948cf34233cd12fecffcbfbef233cd0fbded897de67fe5fe5fd9ff,0x4b156b823a7a79f28c498c6f66fc634f7e9efcffce53adc96d457efdc4fe7d69f0c985452ab9554ffce26ee4f6264f6729fcaabfbf4f4f3e2a5294a8ea1289e8,0xa95caa7b9ef7128a37d2117b2233c8b713890444f0e96b89c5bb4912eb9749e4e2dd28944b922ca2512228d4a8d1244291a13d0c4cd9093fbf127dfec92f16e,0x936d9128a38d4a8de82fc488dca721c4e338ce8d4a8d0fa4227a0dfbf19c596ecdea7b9ea71389ca729ce739ca729fbd4e4f73c9dc4d4ee753ddb39ee26e7ba9,0x13442f7bc262c259118c6318318858977a11312c49bf7e318b2ccdfe8b65f82444446231188c5128f13f836b139395ac44cce4e6265b18991336c57fc70588fe,0xb8b7138ce33954a7eafd4227bcd85338b2dcecd4f729c4e27b94ec29ce739caa5729fa9eecd4f7393dcf2771353b9d4f76ce7b89b9ee0fea572a9ee557104821,0x244f733b99c596e766a7b94e793dc4e753b94ec973dce7b94ef6a7ea7bb353dce4f73c9dc4d4ee753ddb39ee26e7ba952b954f73bb894517ea519ef2fc462dca,0x17165b9d9ebddae7ebddaed76b9ce73b5daff5dd9ebdcfaf73f5dc4f5dcfaf76ce7b89b9eea755cbaf73dee25145d4a33dcbf118b729c5b89c6719cfd4a7eefe4,0x8b0955e1151aa9552af6a7cf94ead47a53c64d4f1ba89c7b289c64d5b474a963553e3f6a7a9ea556ab5085290f46b3a84394e43b5c6719c8529086775e836b46,0x15003f50068681e064d000001e000a019803f007c011a951c6a547ed0150614472c254a7d1a230c74c74c71d2a53e8d1ec21f68f74fba63a698d5ed4a7ca4282a,0x1063d5ee7bdcac80e037bde0a183b0f75e102c1632ce44f87e0cee67165b9ce7e3de806fbf779400501c12001ec141a1a0a183003f800520014d201ab280003e,0x2aabaad8b14a33dfbfb4c5828390d030181ca73dcfd73c9df8cf7181ce070381c0e0703800001ef728141a1a0606000006acf71eaa0f52af48fdd7bd801920f,0x4b78b7a03a3252aae286a1c0701a87fbdfebca4065bc5bd01bff2bd454d4380e0350d43a7f287ee7a99ef74c065bc5bd01fefdf89a8701c064d43d943a69d943,0x107cacc1ea7c0fba0d6b813c383b0986c04c0986c0ff6a0aa1fc1540b7a032de80d7daded155e80d5c80e0350e0350dca5c80e0357a03a603a6980e950e950e03,0x9307dd06b5c1efb83be4c3602604c360a62ca0ac8b03b86ab62c52b1ed9aa0f70f8141c86860180aa53e5f7bbef0d70b80f6a0f940a7c1a1a1806000007b5055,0x1c1a83b930d8098130d836c282e0983b86ab62fa94fc59f62dafbe0a0e4341f07c18a53e78026efef3beeef817980f940a7c1a1a0fb83b800007e0606cacc1ea,0xec4c9ecaaaaae28a9aaeab62ea560f0fb8d7a4141c86860c1c30a561f1bb87c1bbe0c318050283741ad0c1b83b8000063018c03e56619ab00e3e3740ceb1ae0f,0x8130261b03ff282a87f0550552b088b254d5de425d66e8eeeeaf47452f02e0d141d08aaaaaaaeaaa1db53029f9541555dd555454eee93d3d7f477777afe7777,0x55b17529431537d153d72f028390d050c1c154ab78b034dde425d5d54302f285b9140ac1206868286e0ee00001f941541f2b30cd4f81f741ad707a86e0ee4c36,0xe6fd675e582833e419d02c0b0cd4acdeceee6fc3d68de0165866405986e835a040400000404199660f2707dd06b5c0993839130d8098130cc2925052cc35a0d,0x167906740b02c30d4a63d9dd63f0f5a601658101033741a6740808000018404c07c598664c0766a833a675c0993839130d8098130d8184a0a4e1ad06ab63a52b3,0x2c4bd897b1e7801be948ff687bd0f7a13fb12e8717f4fe86869feb68f04d281dea50363c9fd14fb542e292943a30d186874679e6ceab591d294c63f59d7960a0,0x1d7259fef9f53edf7b5507cf8349d2519e6863c8cd8f66863c006c7800d19e68627d8bffb003f6c7800d084218940d02fec4a000d0c7910b440fdbd19e79bdef,0xbfdd2ab4bf499c26391f79ff1a951a23e9b1e4d40d18b43c98a6550f032724238e1e9b044dc524bd336800fb49d271a8f078003e7ccc3c36618cc585200df3e,0x17707c7816243c7cfb9e85e7c795a4631f0582cffc5971a951a2409afd40d0f7fe79e064bc20a8f007692f7bb25ef7bc3d839cf227998c36079d5c42f24bc977b,0x173def03c0739c89e2cf8b19dcdb3aba85e49792e32d8c196785a352a346ea238f89e2401f17b2432421082ff524f7954f6f82c16fcf078003e7cfad3933c3c3c,0x1c1260502969794fdf9f5a7b625ad2d48aa0ab9547d7f4026ee4f6dabc84c0789e6536729aca2aae6d299e9e8d4a8d1ba87fe002cbc90784251f5347bfdb82cf,0xedffceefbdc3ddd8dfa9da8a7d1e5111274d9326a06817f9ca7be2789f7efd978bd47a909921935271e813d3d0a417f3c3c3cf679ecf0f3f4f4f7eb3a5991e0f,0x2fd0f3c868283ddf7af7685dbba1a0fd73b3dddddd36beb2eddc9e75d4ee1eeeeab63d8c011ba846a39406823751a8dd46e8680016beeeeb41f68313bad679d,0x24c1a64df06c14be5057cf833cc355b1c2d377dee9e7bd0f3c8686a3777dee8774340b69dd5d05dd7da1bbbadc275f59e7769e7769a77557777755b1807edd3c,0x2fcc355b1c6a547c4a3789d43e8c1fa8101a07807811a951a2169ba81a0f3df1278193920f56619bd5a1a0f07800003c1e0f7a9f741ad702678e0ef8986db3e0,0x246738cf7efed37025f92e07b9e1c868180c0f739ef8626ebde6fdf8c05960f7b9c0e07b81df81e001920ea6203dc17647dd515a1a060fc15f400c900f618d40,0x45fd893c507c49e725e2f73f82deb7fa3bbba79bfb79de77f6fedfdf836b6bebedada4cf1f5f8927bb6d604e49eb4c9e6939db6ff5078dc6392ffd6dbd7eb9cf,0x743a10c62140f89624bc1e4bd10f3bbc9e7279c86310b12f04dd]) (by decide +kernel)) (f8 n32d8_2 (G 464 n32g (Y n32j 220 1024 [0x1438691a1b5b4b85991adf7bfbfdc740b0fd961f7d09999dfef7fb366f7fbdfee3c7435be3f749be3f76478fdb9e31ecec88ff1fbd63c7edae18f1fb2c3961fb,0xebdea6cbfdf5af706ed2882d546a3be5326cae9150ce8d9daf7aeecec6acba7d91d97fb56ea3f7a20642fede0b8686decd08263dddef93cdee677fbdfeeec0cf,0x794c9b0b22a2bb3b23bb3bb3b227af76b9a377c8190142dc0b7a52f16ef516f64f8fb99aef7af6b7043baa7a52bbd6acf8f55decbf03a9da84f9999aef6cf09b,0x6bd7b940c80a16e05a9d0a97b4237a8b7b27c7dcc97dd7ddb02db22234b402a593012da21b17dbd681d4ed427cccce1f7597d9b36f76adda8329da882d546a3b,0x31f7334bdb256e05a44486927c4a5952f6f5703a9da84fd476fe66959323655ecaa6de4fdd6f7706b3b5105aa8d476fdfb3da564cacec8eeceecec8ef57bb56,0x26cc9d62bdc777ba9da9bf7a8edfccefdefd9b37bf7bcf7764a9bad546a3be5326cdd9295676477677676477aefdab6faf73b03217cb7816f9f4de7bf56f64f,0x5020777e74ae72204b3621cf659e7203b2640a7abaea21ceebef677b2ebbafbe1d0ae775f5ef79d6de85eb65701a3436f3f7caf64f37b9903b03b3704a9fa45b,0xd97f3d9679c8b24935e53df59becdf672df80edf66fb37850573df677d8e7dd0abadc0165dd3ee159dd7b3ef663b1d5b816e3adf7fe4a74e161367e751029ad,0x37f3df654bece5bf01dbecdf66fb214157d9bf1ce28143f0b98596f3f78567b3c766fb31d8ecc05af07e9c726742c26cfcea5fcf1dfb64fe5bca64c5fce47ed9,0xd98e850743bce5e5959140a1f85cc2cb79fbc2b3d9e3b37d98ec754055307e9c726742c26ce4b2a5fcea3f6cadcb7f39317f391fb66cbf9ecb3ce40764d794f5,0x656774a910c4c945ee159ecf67decc763b878642f7dfc8435ac26cfcea639e3e0964fe5df9eab8df9d68a7605cf659e7203b26ca535ee50e8743bbf3ef64843,0x14fb8567b3d9f7b31d8ed73a391141df7f210d6b09b3f3a85f9c8c6593f977e7aae37e7210ecd8173d9679c80ec9b053d71ce5ecc7e7decef64843c9428283a1d,0x17bfde353eaf27bb7f7eecb710d7f73f3497591c97123d971175975971176b1e9f601a3dd8b806cacfff3709f09eedfc5d87b1ad3d401b2adbb72fb8f422e264a,0x63e081ddf9d2b9c843b3605cf659e722cf3f0a7a3639f9e3f3ef677c97250a0a93703b629dd2bdb01806b9e3791d39363f6f7ee67ddcddbf76ff6f5018068ecf,0x1af5af5eaa3f5b9239f755d556b5d5d755ade2f3cc48d4335545fab5c32f8cebbfeff58403059774fb8567b3d9f7c97259300d68f67b7dff92460b09b3f3a98e7,0x1c3e296e34c36e54f9075b9adb907739ce739ce632e5ca5e5cb95501b6398b65cb972e5cb6c739cc5b2e5aeaaead6ad6aaaaaaa2f52f5eaae8bcfba2eaab52ea,0xe3468a7d789a7cd0f6c65b635c68d0d0ef3cd0f789a7d4faf12ab8e3293197ac132e5cb97d7cb9728fc65cb972a9972e5cb972e5cb970f0e9f5f0f4faf87c3,0x1b738115a0eb68d05e191b9ce296e17ce738ab0d94b29a34682f468d1652d8b738d00db468c3c3319cbe633f39a34614c131949883b1a34043e35c65ca11620e,0x30ead48f7566ff9a3233add5dc5974ba58cdabb578694be5506b0fa4b3712cd71ebb886b584d9cba5d88a2288ab88940eca9e3643ed94b54f9c83ada34043db5,0x9107c093db4685ba1696a0f2c7a8b74438cd4c3c3e296e2db72179caaf3953e596e596e11c52dce739ce739ce2dd10e33530f0d0672a955067c5b9c7adce3d4f,0x703b7384040b4b45ad16b55b0ab612d3f0a0e0ec129c0a3f0285b702eaa7c096ac1581582b02b04405ce739c0aa7c83e056e049c24e13f21c1c1c1c1f26c1582,0x97c64e9c58f4b1ece9c3d7e5e74eb1750bd8b905ec5e16dc2fd54f85c7b62f617b17b0bd8b905f93a3db9ce17a9f2770bdb91e74724e8f6538aa552f8e17b17,0x7881107f73f409758812e22165c42165d62045d4f42c833d151ff6944db118bb9ea7d3d442c82db90380704740d43940b42b42e43533a106e90834741e42c83f,0xf553e76409c42ce203565b882f79cc11edc05b708dce739cc1839a1cd08341a0d0683590b21a377b643885d82eaee42b42e4ec4de5a71e4dbb033eee6e2eeaee,0x1b3bfeffbe52f78ef76c9fb637e702e4763a4dce45b14f9f9e3b1d0a93602b7b3bda4dcc5b9e0e65e0c3c732f9e23e08f805c17864641442c84742c842db9d90,0x12e3a9f667fb14cd48479b72d509bc231776fd3ec8762f270c2c26cea5a7fb739ce14e4d80e876dcc16116159ecf1d8e94d4b14daa1b14d68a658453dfb253df,0xdd5dd6a790d7f73f349758592e25765c45d65d65c45d4f9ff8cf4587fda6136c462eedfa7d3d49ff8b6ec5d3fe567ff9b8af05ddbf8bb17293fe55b7638f0426,0x1b02e7b2cf391663cff3fc7c75beffc94e9e3b1d26c7394d6e39f9e3f3ef677c9725e70adf0ef3f3f3eb8ba57b65cff3f97727826f2d60f26c7edefdccfbb9b8b,0x1996e73846e739ce479fe7f8f3264c998787282b135899418b738b6dce6076dff7f8e14fe165dd3ee159ecf67decc763a53531cf1f04b27f2efcf55c6fce421d9,0x781702c26cfc29f3f3ef677b31d8e8549b126937316993fcff30b9fe7f2f0f0f0e3cff3fc7993264cc3c3e296e47b72179caaf3953e596e596e116e723f11c1,0x1b6f74fba7de2c50b70b70b708b4fb97b976d969cbdff7f2c29fc2cbb97b8567b3d9f7b31d8e94d4b14e3d8a67f16dca7d54f729ad14ec08a76592991679ce45,0xda525eaf79ceadbccde61611626ca0040040450a0e0cbdc7963f76b070f73e42f74a03a617bd9bad2558111bd8159b9015b65db65db65c5c308bb6e0e382c3,0x194aba5f192aeceada72e32332970ee1b71b21b70f939caaf252aaca52a9d4d7abd9486ac439f2a9f5ce739ce738e7f39c22cb809c22d98b1e3292d036e71831,0x7192aece2f97af0eb1ee307aa171ed98c96325394c64e4f4492c64b183d9d387a3db0b8f47a417ae97c64e5b39690825532f273eb2f8c9573864bad9cb652c17,0x2343557587d0f7183d50bd8bd98c96325394c64eaacb192c60f674e1e8f6c2e3d1e905eba5f19396ce5a420954cbc9cfacbe3255ceacb2eb672d94b05e52ae97,0x150c499f54e68933eaa1883550d54a208d49b01a86aa3e41a21fa8be8beaaea5d579f555571c49d555745d4b889c42da8b202b18c97c1cfaa4b048e28933eaaa,0x19494248b2556523e494a522e52954f95bf4adfa4a564a4e694aa646233fa9cb92e595373f953237a2738c53b2232960929164948b27a56d3fa17c2c875091b41,0x1369f63765676fb6cfbb9bacb88bacb88ba69713b6dd2dbadd6e96cf2ffcb369e416416ddb376cba6929a5d87db6eb759ffe6e2e78bc61dd3494d2e2fdd87872,0x33494ac949cd2954dbadd6ed88cfea72e4b9654dcfe54c8d348edd6ec794b04948b24a5342a956685f0b7ecf7e6dd2baaa59afee852cd25c4b9bb2b8b3792f9,0x1b025a5a202df0887065d65d6420954c2939f5844395707597069c24e4321f256ac15826835a838383acb093d7294ac248b2556523e494a522e52954f91dbadd,0x7b7819e8c0fffae6d3f542c847b886b5756ebb904f823a06a1ca106210835880480485c80480480484a525029470a4b525a910d38555910e4435adf0b7c25a5a,0x3642b839418c8583004804841888110b10e4a0b480480480480485d82e920441fdcfd025c4b902217273794fc9a4bac408859dbc0cfbb9bacb8842c408b82b82,0xc313bc9d93194b0473e58192522444866a9e195e1d7cf04b685881108e8110210d05a9608e435af310d6a3e0096b985610d022040507075e0af35ce5ba990d0,0x121765292d2d476fdc4bacf671920ae55975975851301d0e925894a4a1251c9294a5295565294a5ac335864a564a4e624a45d65d79a949cf939f59252ac90cacb,0xdd65c45d4b713b6748974bb1d9e8c8ff93e369fac7b571eea5952ddbf5dd8b8bb959ffe6e2e50bb956dd8952ddbf8bb15e17a1dd7d7592ecac9bfe685252f94,0x3273e4e7d6494a9466963974bb1e52c12525a494bcf252d6d3d28c8cbf67bf36e95c435fdcfcd25c4b8bb2bbcf379f3f93497585d959747edefdccfbb9bacb88,0x4ab759b21a7d845845acf9ce72cecf9ce39fc888e416505691e30829d2914ebf8d97b194a561251c9294a5294794a529472e9769652b252731252acba5daf352,0x9b4fb352cc88fc5b75aa7115cf5bb6728d9d9c767ff9b8b92a18f88f1ee88a5115c552adcf71ea7dacedc35281e6dce8ce6db929296b3927c32939f2929236,0xca5824a4c009252888bf1157875dd2b75a9e435fdcfcd25c4bace572819bca81f2692eb2ce5676fb6cfbb9bacb88bacb88ba22b89753ecececf8cf4687ff467,0x8506f049e0ecd3d9d9d9a736cdb4e9e5273ec24a3925294a528e4aaca5294a3d9d9c4529592939892917676767675e6a5273e4e7ad24a559222acb88a3d9d9c7,0xdacecdfd9901059d4ecedcf6769337e366df0d9e0b3c0fdc74df2bc4b3258e6b3b1eafa74f5f79ba42767659d845991bf5b0309b226cc64d676b3b7567ace79e,0xcce6be5f14e1dc29b8031f8533f53dca7d54d7c4321a5250565ab3d9ecfbd91ab5964a65322c4598ec779ce45b7381723b1c15cfcfbd9ded80a8ec74282b81d,0xdc4bace7e6b2eacdb4f937b7dbb2e1f75971171f36e1fcdc7ee7fdb1e0b5dd4fc6b4b6cf1fff59b3276bba1bb60b762ec6c73ad9e3ffeb36be6ff9ddccfdd5f3,0xa1677b760db87f371fb9ff6f05d4f1e85bbd678fffc1b32758add0d777b820d0683418881a872841a0d721068341a76e7f70f347bf36ea78f21a7c7bf349db05,0xf38ecf1ffe3a1b32758add0d762ee78e7712e539e39ad678fff1a1b8e78e7773c5d8e78e6ff1dedc841aec5c4420c4ede0b89758813bdbb06da7c9b760bb170f,0xd88c7ec7d72133658615185ce970d0d49e5272dcfd9efcdb9fdc435f9a4ed82dc4bace7e6b2e1a1b69f269fed8fedd970fbacb8867ddcdc7ee7fdb05ba9f8d6,0x4b5086761518667e15190a8cb0fb47b42d8223f67f6231fb1f8e671e15185ce970d0cf71e7e3df8f7e3df96a00cec2a30ccfc2a32151961f6a4da16c111fb3f,0xd81170b989b28d0fb021fbd9b903c80800800808a141c19667b8fde923f184a6715e1e1274f071c10f4fb8fdc78953c9c58a16e16e16e155eaefc7bf1efc7bf,0x1052e3c14bce9c3cbb6c7db63c4a58fb6c782963cb97876dce2edb2e9f9e3633423cc14141414bf32f997e749e65f3b6c4b8c7c7a50fdd280e33deaf575ab374a,0x48347e50d30cf5aac2c2d5664ab86865cc4cd971aac2c2d5564192fa30d0dacc99a8fc63e3fcd8de60387e302828f6ce7e6b2702975340d0fb0be359cc81e44e,0x4fa8a2347c69b113eaa8f4e60f59f74e38f47fae8fae82730b962cc0aca2958b8c2bf09f1a1a3fd29a2d78f50b5585ea43c8e18d54f90f92aa7cce1887d188c,0x19d6b0bce9c9f8d11669972cd3a22f66ef0bda711620bce9c69975405f85f85e74ee4e6886d673accd3540a80d3e70b9a669ce2a954ba822758b9c2e208d1f1a,0xdaccbf2771504e34edc9c4739c9d676e739c2f6])) (by decide +kernel))))
  have e8 : 186 = n32d8.length:=by decide +kernel
  have f9:=S n32cfg (nx:=n32x8) q8 e8 rfl
  have q9 : L n32T 9 n32d9:=(f9 n32d9 (G 464 n32g (Y n32j 220 1024 [0x54aebc720d779f5e2af3ead38056c396c38cd4ae9ba2718d779f4aa55e7d78df13885e5b0ee94871f521c42d872f42b61c42d870d2d8774b61cb68ad872b23fd,0x328daf5d6ab61dd290e3ea43885b0e5ec56c3885b0ee96c3bafeaba2b61cb08ad8768d0b742d378541e7288f52e9c3a1d0e3352bbcfa55aeadd10e3704cce11,0xe0fa33043feb10a2de217a3f8d1a16e85bd283c5b1ea2dd10e3352bb28dad756f4b61cb61dd19f4a577ad4e81eabb28c5f9465ba21c66a574e6139c6bb28c5f,0x387e3dffaecac3f85c1f3386c3f85c42a32619d2707e745bc4c9d62b0d0d81f83b44fb2b07f07f2bfc7af83f83f8998a4b1a385afd6e2161b04621674c10fc8,0x5947fa3f3276b86863c84ccf51e8fc2c2f47f439dd0e1a1b59933563047ad7eb479f46428308858564c6748521f907e161887fd4329e27e156213f0b0b87eca,0x27fa3c04f81e8fd13e7f89f3e473e3b04fb282be0a0627d09f86866532ba3d04f9ee27e17a1f0bd0f7e3dfe87d3f8585e918667e1a16161a151930cf53fd1f85,0x17e43f2143e8c5087fd290a2da90aa70a90ab18a90a778e7c810e7c347c68f8d1f1a3e788f4808f59f747e0f47fae8f9e626e0a0027b0e7c7709f639f1f1a1a,0x122dc35f4e65ead3ea2d4628fd47f1d953b0a8cd10ca3f855215193344750fce8b6a4c9d62b0d0d1f44750fceb294e879de8786867a64c7ba3ea7f5f90fe1674,0x17311cd59cc35a1e243b86767473497b5bac84e6e8a7438493ae60610880b997b5b4e4271943458114eb48b53a1824aa9f21f255418880917a3441a4e413aaf03,0x4b5ea242f3c8989275cd25e97c8d5111c3eb55f84b5a45a5d56aa7609faa9f232baaa832aabdaaf4590e65ea9625d556412eaa4040e67303240c956c8ad9049d,0x1062f621e21c8e91614687a6574cae818ca03994474cae885a07aeba6574cae995d1010399cdd485b96a46a41275cc47317d6a8a097a93a9de9cdd11555eaf75,0x9f21f2557fa45e8d106aba413aad0a122de35d554a1aea16245946ba8609018403088872221c85eaf5171e91c1e8184748e88317bd74423026f0a3628c8900c,0x1f07c0ed1f46b03c0c8b2ee381dbaeba20205a47f48bd06481928ffd2093ae6239abfec721de33b3a39a4bd2ad6447fec724eb9a4bd2a95484784651f1217b55,0x4b4a46c46eade0e9209be2938a4a35cc99596325f83f44f44f83f581f581dbae9701c0d6d96e0781d995d60730fd98f13f81cceac41781d97d12c8b6132303,0x199d5882d0a1b2fe2591621a246ac34f116fed949179231b2ce2f6076995cc192eb2d161acb4a06617d13e0fd13e0f5cc995963246eadd58f019964986659111,0x3fd2d171acb4c066171ffb1eb9932b2c64b5bd7f6dd47b1e2332c960ccb1188cf59a263ff63d73265658c96d1374ee9b44bdc7baea3b2ba4b4661fb32027d2f1,0xe3a2ff584faf49e40f7f7e40f0f61331c65ca9f09f1bf8dfeb03ebac75aacc2f2dc2d7bac7583f83f8eb0427eb0c00a723046ff58eb7c8c75d6abb8f5899fd19,0x29d0c7eb07f07f1d6084e858e18214e4608df1ac0d6f918e939148c70b88a783d63fb87b0f611e14ef27eb09c5bf5f1bf207bf2078903dfc6fc81efa77b57b5,0x31ffb1d181c275007d7c47fec7c081efe37c40f7d3c7fec7c1e62790a7c29d8e13a2429e8a7103dfdf1035a700ff709d0c7c65ca9f09f1bf8dfc248384e05591,0x1d18bfa32702f3ca28eb49a4ea4890d151849168c5fd1bad7aeba51c7a5105e5baad7bad7ad4fea7f5eb523aeb560c7a2352346eb5eb52346ebad703eba8f85b8,0x709909a8c7f1a8f1f4695c1ba6447e9341c0e3aec2a88f51d6ff5ed5ed51f179e245d6b4916e925fd1b5d1b5d1b5d1b5d1b5d19ed5e2ff45feb5ebad5481eb5,0x51315547cf8ff74ee9c7f4e863adfeab42b468768aae234f3d0e15507cf8ff74ee9c7f4cc525154854514fc53a18fd0d0fc73eab0f51c8f3d0c18ec30aa62447,0xce93a01c11043843845d24c2b48f5d32995d47fec78ffd8e8c88d3cf56c49f79fd878eb7b0eb63dd38ff74e3fdd38ff74e3fc7fec71a1ec27a8ab02a808d3cf,0x1d7a8e950f4ba8f5d479d00e9d00e08708821c2203822038224b07a5ac7a03ba9d3a08bae8226574cae80e65753a01dd045d74111fc2cae93b138456a154040e,0x3ab74ea3adfef4b75e8bfd6bd6bd6add0bedd12e1ea3f5a9f8e7f5ea391d751d891e888e4374ea3f5a911d6ff63ff63eb49a4eaa06878ad82a06dd0bedd35eba,0x11ab11bf6eadd58f819965a47162311b7eda13c0f03b60e21c2a438cb96bc178dfc6ff5d63ac6076e9471ea3ff63c7fec7eb5a48b749d63ff63eadd356e9ab74,0x918dfc118af0a30ccc4cc565d65a34382d781998dfd09efe84f132660b192d231b2d3a456d97415cc7ab20a27d041c1fb32ba5c8704591512d8b1b1059161adf,0x487c95573398192064910106137c8df23344035be41069ccbd239ab39c6b5b0487d8cece844ac6baab1624eab224bddfac8c1c63855049948bdc1184405cc0c,0xdbab1f82fed3a117b622dd39ba5edbab2f53d139058a1554734409b8a6c381d98b1b29a2a609125e90990991d2523c5207a202042c48b4ea15a46145841aa9f,0x1c52480810a1b2d3ac56d988161c7ab20e27d06121fb32ba9d08e67323a3d03240c2557aaa909904264668823ea442344264586ad84d791217a47358e81e9951,0x23dfa79d1f9183f821fb2b0fe1707cccfc31183f820fe27710a8c98674916e1b07f1d1fc1f9d16f132758ac343607e15713fd60fe0fe0fb2b2bfc27c1fc1fc4c,0xbfea761518667e188b1fb107e15190a8cb0fb6a7fab1fb1f46747ecfec463f63e9f099ab03d4358fdba3f0a8c2e74b8686d79a9fc2d1eb70c708f7f87f886c3f,0x70b71d7f742dc200266b50e13bcc50a7b22dfdfb225a9f8e16e21cb55a15b8cb953e13e37f1bf849c70f1fb2d1eb6dd0f7e3df8f3f861a747bf2fa7e458fd88,0x2a16325a84caa55509bdc796c390815a7f0b70b70ca5bd614c2984807fb85b823fba16a36381ec888fc47d5a35fdc2dc6135a47f742dc19e37ec8b7d3a623fd,0x15b623fba16a382a0f64847a91f568d7f6cb6d84d691fdd10e3350b192d6a5c365b6872de96d90111f65ac54b22825b2a36233d6509a823fdb2db2bc3fdd10e33,0xff742d24eb988e64c87fa45a4ebfba16910219d9d1cd25ebd590a10ff48b48af8ff742d24eb9a4bd2a95487865e5b0e424569f516d96d994b7a534684847fb6,0x1febf5affafee8871f9d16d4993ac561a19431febf5afd601fee8874ea95d9daec3433d3263cb61c7c8b48b495520205a0c22d2439690b419206486bfa45ae6,0xaf45b16c85004e5164455b103a180e20180c5e8d0d102da502bc08b6b61cb6156bf872d3ea4e8fd6bf5afc89d51fad654ec2a33fafd6bf23fba21d3aa42a305b,0x27c0e3e0703080610ca0601c3440d107c83e42f57a9808b6c908b62d9d830d3a0b640b60c])) (by decide +kernel))
  have e9 : 28 = n32d9.length:=by decide +kernel
  have f10:=S n32cfg (nx:=n32x9) q9 e9 rfl
  have q10 : L n32T 10 n32d10:=(f10 n32d10 (U 256 64 [0xe12ef62ee51af51ae42e1af7741a56195619561956191a195619e7ddf4ed2ee0dff2ec2e1ae3f01a19565619e9dcf3eb2edef12e1ae2ef1a19565619e8e6eeea]) (by decide +kernel))
  exact hh5 n32B q10 (by decide +kernel)
def U0:=0x33ba32ba77a064a0
theorem B0 : baseOK U0 n32R [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,8,24),(5,1,33)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n32R U0 11 :=
  hh59 (show hh20 true n32R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xda9653) n32B n32L (by decide +kernel))

def raw : Nat:=3727347418054812832
def wit : Circuit:=⟨[⟨.or,[4,1]⟩,⟨.not,[3]⟩,⟨.and,[6,3]⟩,⟨.and,[7,0]⟩,⟨.or,[5,0]⟩,⟨.and,[10,1]⟩,⟨.and,[5,0]⟩,⟨.not,[11]⟩,⟨.and,[10,2]⟩,⟨.or,[12,8]⟩,⟨.or,[15,14]⟩,⟨.or,[13,9]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh6a legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh37 (T:=raw) (Tp:=U0) (V:=13) (p0:=36) (p1:=38) (p2:=39) (p3:=47)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_129269__k13

theorem PEqualNP.Outside.V_meta_129269__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3727347418054812832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3727347418054812832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129269__k13.upper, PEqualNP.Outside.V_meta_129269__k13.lower⟩
