import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128281__k13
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
def Wd : Index Nat:=WX 512 18446744073709551616 32 [0xff00ff00ff000000ff00aaaaaaaa0000ff000000ff000000ff00000000000000f0f00000f0f00000eeee0000eeee0000dd000000dd000000cccc0000cccc0000cc00ff00ff000000aaff0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa00005555aaaaaaaa000055550000000000005550fff0fff000005500ff00ff0000005500f0f0f5f00000550000005500000000aaaaaaaaaa00000000ffffff0000000000ffffaaaa00000000ffff000000000000fff0fff000000000ffccffcc00000000ffaaffaa00000000ff00ff0000000000f5f0f5f000000000f0f0fff000000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000aaaaaaaa,0xff000000ff000000fc00fc00fc00fc00fa00fa00fa00fa00f500f500f000f000f055f500f000f000f000ff00f000f000f000f000f000f000ee00ee00ee00ee00cccccccccccccc00cc00ff00cc00cc00cc00ccffccffcc00cc00cccccccccc00cc00cc88cc88cc00cc00cc44cc44cc00cc00cc00cc00cc00aaffff00aa00aa00aaaaaaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa0033ffff000000000000ffffffff00000000ffffaaaaaaaa0000ffff0000ff000000ffff0000cccc0000ffff0000aaaa0000ffff000000cc0000ffff000000000000fff00000fff00000ffcc0000ffcc0000ffcc0000cccc0000ffaaaaaaaaaa0000ffaa0000ffaa,0xf0a0f0a0f0a0f0a0f080f080f080f080f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0808080808080808050500000505000003030000030300000300030003000300020202020202020200ffffff00ff000000ffffff00aaaaaa00ffffff0000000000ffff00ffff000000ffff0000ffff0000ffff0000ff000000ff55ff00f050f000ff55ff0000000000ff550000ff550000ff00ffaaaaaaaa00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000000000ff00f000ff00f000ff00aa00ff00aa00ff0000ffffff0000ff0000ffff000000ff000055ff0000,0x3333222233332222333300003333000033303330fff0fff033303330333033303322ffaa2222aaaa33223322332233223300ff003300ff003300ff000000000033003300ff00ff003300330033003300330033000000000032323232323232323030f0f03030f0f030303030303030302a2a2a2a2a2a2a2a22ff22ff2222222222ff22ff0000000022f222f222f222f222aa22aa22aa22aa22332233222222222222ffff222222222222ff22222222222222aaaa2222aaaa222222222222222220f020f020f020f0131313001313130011ff11ff00000000111155550000000011110000111100000f0f0f000f0f0f000f0f00000f0f00000f0c0f0c0f0c0f0c,0x55555050555550505555000055555500555500005555000055505550555055505500ffff550055005500ff005500ff005500ff000000000055005500ffff550055005500ffaaffaa55005500ff00ff0055005500ddccddcc55005500dd00dd0055005500aaaaaaaa550055005500550055005500000000005454545454545454505050f0505050f050505050505050504c4c4c004c4c4c0044cc44cccccccccc444444444444444444004400eeeeeeee44004400cccccccc3c3c3c3c3c3c3c3c33ff33ff30f030f033ff33ff22aa22aa33ff33ff000000003333ffff2222aaaa3333ffff00000000333333330000000033333300333333003333303033333030,0xa0a0a0a0a0a0a0a08c8c8c008c8c8c008a8a8a8a8a8a8a8a88cc88cccccccccc88cc88cc88cc88cc8888f8f88888f8f8888888888888888880808080808080807777777700000000777770707777707077770000777700007770777077707770770077007700770077007700000000005f5f5f005f5f5f005f5f50505f5f50505f505f505f505f5055ff55ff0000000055ff550055ff550055ff550055ff000055ff550000ff000055ff0000ffff000055ff000055ff000055aa55aaaaaaaaaa55aa55aa55aa55aa5555ffff0000000055555555aaaaaaaa55555555555500005555555555005500555555550000000055555500ffffff005555550055555500,0xaaeeaaeeeeeeeeeeaaeeaaeeaaeeaaeeaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaaffaa00000000aaaaeeeeaaaaeeeeaaaaaaff00000000aaaaaaaaffaaffaaaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa22222222aaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaa0aaa0fff0fff0aaa0aaa0aaa0aaa0aa22aa22aa22aa22aa22aa2222222222aa00ffffaa00aa00aa00ff00aaaaaaaaaa00ff00aa00ff00aa00ff00aa00aa00aa00aa00ff00ff00aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000a8a8a8a8a8a8a8a8a0f0a0f0a0f0a0f0a0a0a0f0a0a0a0f0,0xcccc0000fcfcf0f0cccc0000cccccccccccc0000cccccc00cccc0000cccc0000ccc0ccc0ccc0ccc0cc00ff00cc00ff00cc00ff0000000000cc00cc00ff00ff00cc00cc00cc00cc00cc00cc0000000000cc000000ff00ff00c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c0c00000f0f0f0f0bcbcbcbcbcbcbcbcbbffbbffaaaaaaaabbbbffffaaaaaaaabbbbaaaabbbbaaaabbaaffaaaaaaaaaabb00bb00bb00bb00b0b0b0b0b0b0b0b0afafaf00afafaf00aeaeaeaeaeaeaeaeaaffffffaaaaaaaaaaffaaffaaff0000aaffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00aa00aaffaaffa0f0a0f0aaffaaff00000000aaff0000aaff0000aaf0aaf0aaf0aaf0,0xeeaaeeaaeeaaeeaaeeaaaaaaffaaffaaee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeadddddddd00000000dddddd00dddddd00dddddd00dddd0000dddd0000dddd0000ddccddccddccddccddccddccccccccccddcc5500ddccddccddcc5500ddcc5500ddcc5500cccc0000ddcc0000ddccddccdd00dd00dd00dd00dd00dd0000000000d0d0d0d0d0d0d0d0cfcccfcccfcccfccccffccffc0f0c0f0ccffccff00000000ccccffffccccccccccccffff00000000ccccffccccccffccccccffcccccccccccccccccccccccccccccccccc00000000cccccc00ffffff00cccccc00cccccc00cccc8888cccc8888cccc00cccccccccccccc0000ffccff00,0xfafa0000fafa0000faeafaeafaeafaeafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f88888f8f88888f5f5f5f5f0f0f0f0f5f5f0f0f5f5f0f0f5f0f5f0f5f0f5f0f4f4f4f4f4f4f4f4f400f400f400f400f3fff3fff0f0f0f0f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f300f300f300f300f2f2f2f2f2f2f2f2f0fff0f0f0fff0f0f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0fffff0f0f0f0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f00000f0f0f0f0f0f00000f0f00000f000f000f000f000eeffaaffcccc0000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeaaaaeeeeeeaaeecceecccccccccceeccaa00ffccff00,0xff00ff00ff000000ff00ff00ccccccccff00ff00cc00cc00ff00ff00cc000000ff00ff00aaaaaaaaff00ff00aa00aa00ff00ff0055005500ff00ff0033003300ff00ff000000ff00ff00ff0000000000ff00f000ff00f000ff00ccccff00ffccff00aa00ff00ff00ff00aa00ff00aa00ff005500ff000000ff003300ff003300ff000000ff00ff00ff000000ff005500ff000000ff000000ff00000000000000fefefefefefefefefeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfcccfca8fca8fca8fca8fc54fc54fc54fc54fc00fc00fc00fc00fafffafff0f0f0f0fafafafafafafafa,0xffa0a0a0ffa0a0a0ff88ff88ff88ff88ff88ff8888888888ff55ff55ff00ff00ff55ff5500000000ff505050ff505050ff33ff33ff00ff00ff33ff33aa22aa22ff33ff3300000000ff33ff2233332222ff33ff00ff33ff00ff33ff0033330000ff330000ff330000ff22ff22ff22ff22ff22ff2222222222ff22ff2200000000ff222222ff22ff22ff0fff00ff0fff00ff0eff0eff0eff0eff0cff0cff0cff0cff0aff0aff0aff0aff00ffffff00ffaaff00ffffff00ff00ff00ffffaa00aaaaff00ffff00000000ff00fff0ff00fff0ff00ffccff00ffccff00ff00ffffff00ff00ff00ffff0000ff00ff00ffccffccff00ff00ffaaffaaff00ff00ff00ff00,0xfff0aaa0fff0fff0fff00000fff0fff0fff00000fff00000ffeeaaaaeeeeaaaaffccffffccccccccffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff88cccc8888ffccff00ffccff00ffccff00eeccaa00ffccff00cccc0000ffccff00aa88aa00ffccccccffccffccffccccccccccccccffcc0000ffccffccffcc0000ffcc0000ffcc0000cccc0000ffbbffbbaaaaaaaaffaaffffaaaaaaaaffaaffaaffaaffaaffaaffaaffaa0000ffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00aa00aaffaaffaa00000000ffaaff00ffaaff00ffaaff00aaaa0000ffaaaaaaffaaaaaaffaa0000ffaaffaaffaa0000ffaa0000,0xffff3333ffff0000ffff333300000000ffff3300ffff3300ffff22ffffff0000ffff22ff22222222ffff2233ffff2222ffff0f00ffff0f00ffff00ffffff0000ffff00fff0f000f0ffff00ff00000000ffff00f0ffff00f0ffff00aaffff00aaffff0000ffffff00ffff0000ffff0000ffff0000ff00ff00ffff0000f0f0f0f0ffff0000cccc0000ffff0000aaaa0000ffff000000ff0000ffff000000000000fffcfffcfffcfffcfffafffafffafffafffafffaf0f0f0f0fff3fff3f0f0f0f0fff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0fcf0fcf0fff0fff0faf0faf0fff0fff0f0f0f0f0fff0ff00fff0ff00fff0f0f0fff0fff0fff0f0f0fff0f0f0,0xffffff2222222222ffffff00ffffff00ffffff00ffffcc00ffffff00ffffaa00ffffff00ffff5500ffffff00ffff0000ffffff00ff00ff00ffffff00cccccc00ffffff00aaaaaa00ffffff0055555500ffffff0022222200ffffff0000ff0000ffffff0000000000fffff0f0fffff0f0fffff000fffff000ffffdd00ffffdd00ffffdd00ffff0000ffffccccffffccccffffcc00ffffff00ffffaafff0f0a0f0ffffaaffaaaaaaaaffffaaff00000000ffffaaaaffffaaaaffffaaaa00000000ffffaa22ffff2222ffffaa00ffffff00ffff5555ffff0000ffff5500ffffff00ffff5500ffff5500ffff550055005500ffff550000ff0000ffff550000000000,0xffffffffffffff00ffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffff0f0f0f0ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffff88cc88ccffffffff88888888ffffffff55555500ffffffff55005500ffffffff33330000ffffffff33003300ffffffff22222222ffffffff00ff0000ffffffff00cc00ccffffffff00aa00aaffffffff0000ff00ffffffff0000ccccffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0ffffffccccccccccffffffaaffffffaaffffffaaaaaaaaaa]
def n0T:=0x1e1e1e1e1e1e1e1e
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
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=hh4 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=K 13 0x1b18 1024 409 [0x12b840688010635925]
def n0d1:=F Wd 512 ((U 512 56 [0x25725]).take 2)
def n0x1:=(B n0d1)
def n0d2:=F Wd 512 (Y n0w 528 1024 [0x70e23e5])
def n0x2:=(B n0d2)
def n0d3:=F Wd 512 ((U 512 56 [0x4ae0cd6]).take 3)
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
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh5 n0B q3 (by decide +kernel)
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
def n1w : Code:=K 23 0x7c9868 1024 409 [0x46d063cceb22c728412b80201494d6]
def n1d1:=F Wd 512 ((U 1024 51 [0x12b46e003acd6]).take 5)
def n1x1:=(B n1d1)
def n1d2:=F Wd 512 (Y n1w 528 1024 [0xa54dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 512 ((U 512 56 [0x4ae0cd6]).take 3)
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
def n2T:=0x3dc03dc03dc03dc
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n1B n1L (by decide +kernel)) (zNil)))))
def n2C:=(BC (JC 32 7 0x23a70c288a4448208))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 7 7 9 n2X:=hh4 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=K 23 0x7c8e44 1024 409 [0x80210809a73594549c5d0e5065812b]
def n2d3:=F Wd 512 ((U 512 56 [0xb051656d6]).take 4)
def n2x3:=(B n2d3)
def n2d4:=F Wd 512 (Y n2w 528 1024 [0x278bc34bfc175fc165])
def n2x4:=(B n2d4)
def n2d5:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 6:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n2d3.length:=by decide +kernel
  have f4:=S n2cfg (nx:=n2x3) q3 e3 rfl
  have q4 : L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n2d4.length:=by decide +kernel
  have f5:=S n2cfg (nx:=n2x4) q4 e4 rfl
  have q5 : L n2T 5 n2d5:=(f5 n2d5 (U 16 128 [0x87a91111111111020000000020010000]) (by decide +kernel))
  exact hh5 n2B q5 (by decide +kernel)
def n3T:=0x606060606060606
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 2 6 n3X:=hh4 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3d1:=F Wd 512 ((U 1024 51 [0x1495020016c59]).take 5)
def n3x1:=(B n3d1)
def n3d2:=F Wd 512 ((U 1024 51 [0x1494acd68012b41859]).take 7)
def n3x2:=(B n3d2)
def n3d3:=F Wd 512 ((U 512 56 [0x4ae0cd6]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh5 n3B q3 (by decide +kernel)
def n4T:=0x246024602460246
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zNil))
def n4C:=(BC (JC 16 5 0x4714412312110))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 5 4 12 n4X:=hh4 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4d4:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n4B q4 (by decide +kernel)
def n5T:=0x2e2e2e2e2e2e2e2e
def n5R : List Nat:=[0,1,2]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 4 4 n5X:=hh4 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5d2:=F Wd 512 ((U 512 56 [0x4ae0cd6]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 3:=by
  have f2:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 1) rfl rfl
  have q2 : L n5T 2 n5d2:=(f2 n5d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n5B q2 (by decide +kernel)
def n6T:=0x1616161616161616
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
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 3 5 n6X:=hh4 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=K 63 0x7694ad19b9327898 1024 409 [0x4ad2546cf3524b91c506804598414b5020035a02438f13a4bf2f4b8238681705480d1c308881613c]
def n6d1:=F Wd 512 ((U 1024 51 [0x5251b800f135a0022071]).take 8)
def n6x1:=(B n6d1)
def n6d2:=F Wd 512 (Y n6w 528 1024 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n6x2:=(B n6d2)
def n6d3:=F Wd 512 (Y n6w 528 1024 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n6x3:=(B n6d3)
def n6d4:=F Wd 512 (Y n6w 528 1024 [0x7eeadea8f7ab1])
def n6x4:=(B n6d4)
def n6d5:=F Wd 512 ((U 512 56 [0x4ae0cd6]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 6:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1 : L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n6d3.length:=by decide +kernel
  have f4:=S n6cfg (nx:=n6x3) q3 e3 rfl
  have q4 : L n6T 4 n6d4:=(f4 n6d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n6d4.length:=by decide +kernel
  have f5:=S n6cfg (nx:=n6x4) q4 e4 rfl
  have q5 : L n6T 5 n6d5:=(f5 n6d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh5 n6B q5 (by decide +kernel)
def n7T:=0x7f007f007f007f0
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x6241) n1B n1L (by decide +kernel)) (zNil))
def n7C:=(BC (JC 16 5 0x4714412312110))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 5 7 9 n7X:=hh4 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7d4:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh5 n7B q4 (by decide +kernel)
def n8T:=0xf7350000f7350
def n8R : List Nat:=[0,1,2,3,4]
def n8E : List (Nat × Nat × Nat):=[(0,4,5),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0xaaaaaaaa,5,[3,4,1,2],false),(0xcccccccc,5,[2,4,0,3],false),(0x5050505,4,[4,1,3],false),(0x330033,4,[4,0,2],false),(0xf00ff00f,5,[0,1,4,2],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x42861) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x48216) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68842) n7B n7L (by decide +kernel)) (zNil))))))
def n8C:=(BC (JC 64 5 0x20608400))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[4,6,8,9,12,13,14,16,17,18,19],[0,1,2,3,5,7,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 5 11 21 n8X:=hh4 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d6:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 7:=by
  have f6:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 5) rfl rfl
  have q6 : L n8T 6 n8d6:=(f6 n8d6 (U 8 170 [0x6db2499094d249249a492040000000008000]) (by decide +kernel))
  exact hh5 n8B q6 (by decide +kernel)
def n9T:=0x2ce02ce02ce02ce
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6341) n5B n5L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 1 0x0))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 1 6 10 n9X:=hh4 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d3:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n9B q3 (by decide +kernel)
def n10T:=0x2ee02ee02ee02ee
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 0 7 9 n10X:=hh4 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d3:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n10B q3 (by decide +kernel)
def n11T:=0x3ce03ce03ce03ce
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n5B n5L (by decide +kernel)) (zNil)))
def n11C:=(BC (JC 16 4 0x23121108))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 4 7 9 n11X:=hh4 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11d4:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh5 n11B q4 (by decide +kernel)
def n12T:=0xaf0fe000af0fe
def n12R : List Nat:=[0,1,2,3,4]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x22222222,3,[3,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[3,2,0,4],false),(0xff00ff,4,[0,2,1,4],true)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x63401) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x83417) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x90463) n10B n10L (by decide +kernel)) (zNil)))))
def n12C:=(BC (JC 32 4 0xc0110))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,2,3,4,5,6,7,12,13,14,15,17,19],[0,8,9,10,11,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 4 13 19 n12X:=hh4 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=K 17 0x1cc98 1024 409 [0x12b41a10801a716560359b2]
def n12d4:=F Wd 512 (Y n12w 528 1024 [0x49ed29bb1])
def n12x4:=(B n12d4)
def n12d5:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 6:=by
  have f4:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 3) rfl rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (U 8 170 [0x1d20821b888]) (by decide +kernel))
  exact hh5 n12B q5 (by decide +kernel)
def n13T:=0x1ee01ee01ee01ee
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 5 0x4714412312110))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 5 7 9 n13X:=hh4 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d4:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh5 n13B q4 (by decide +kernel)
def n14T:=0x1aa01aa01aa01aa
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 5 0x4714412312110))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 5 5 11 n14X:=hh4 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d4:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh5 n14B q4 (by decide +kernel)
def n15T:=0x3dcdc0003dcdc
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,4,0,3],false),(0x5050505,4,[1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xaa00aa,4,[1,2,4],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x86420) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x48206) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x60421) n1B n1L (by decide +kernel)) (zNil)))))))
def n15C:=(BC (JC 64 6 0x828608400))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[2,3,4,6,7,10,11,12,14,15,16,17],[0,1,5,8,9,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 6 12 20 n15X:=hh4 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15d6:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 7:=by
  have f6:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 5) rfl rfl
  have q6 : L n15T 6 n15d6:=(f6 n15d6 (U 8 170 [0x2c9246db6db6c9249249249240080000400000040]) (by decide +kernel))
  exact hh5 n15B q6 (by decide +kernel)
def n16T:=0x1818181818181818
def n16R : List Nat:=[0,1,2]
def n16E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 0 2 6 n16X:=hh4 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=K 41 0x1cb9327c4c8 1024 409 [0x106800d64c51c3acc22fc8e1d0721c468805252e459842025012b]
def n16d2:=F Wd 512 (Y n16w 528 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n16x2:=(B n16d2)
def n16d3:=F Wd 512 (Y n16w 528 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n16x3:=(B n16d3)
def n16d4:=F Wd 512 ((U 512 56 [0x4ae0cd6]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f2:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 1) rfl rfl
  have q2 : L n16T 2 n16d2:=(f2 n16d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n16d2.length:=by decide +kernel
  have f3:=S n16cfg (nx:=n16x2) q2 e2 rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh5 n16B q4 (by decide +kernel)
def n17T:=0x7e607e607e607e6
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x5555,3,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[1,3,0],true),(0xff,4,[0,2,1],true),(0x9999,5,[0,2,3],false),(0xf00f,4,[0,1,2],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x4620) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n3B n3L (by decide +kernel)) (zNil)))))))))
def n17C:=(BC (JC 64 12 0x22a516142c70a0871e20610200))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 12 8 8 n17X:=hh4 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=K 53 0x1de49926e4a564 1024 409 [0x1601785c0f4388120262940494b94ad063585f1642d8416b69d9a802035f96d4f12e]
def n17d3:=F Wd 512 (Y n17w 528 1024 [0x50a7491dd4e77b])
def n17x3:=(B n17d3)
def n17d4:=F Wd 512 (Y n17w 528 1024 [0x194615cbc7823814e817b839e3d3ba9e9cee67e97ec65a9e9d6e7a71b9d3a6a])
def n17x4:=(B n17d4)
def n17d5:=F Wd 512 (Y n17w 528 1024 [0x18abcfc74e97ec674f4e0e7a7353d3aa])
def n17x5:=(B n17d5)
def n17d6:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 7:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  have e3 : 3 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4 : L n17T 4 n17d4:=(f4 n17d4 (U 16 128 [0xdac51a61ada05e4a709]) (by decide +kernel))
  have e4 : 14 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5 : L n17T 5 n17d5:=(f5 n17d5 (U 64 85 [0x70510447430003c10410402020025008800080801c06001005800400002c401010000000f1c70006570000400800c00001c000000c2400401005400800c0000,0x514514514410308308100100001305204110110a2830410810410070100418813811c000304108c041041004006041341]) (by decide +kernel))
  have e5 : 7 = n17d5.length:=by decide +kernel
  have f6:=S n17cfg (nx:=n17x5) q5 e5 rfl
  have q6 : L n17T 6 n17d6:=(f6 n17d6 (U 32 102 [0x392443cf07252e43b22723604421ee]) (by decide +kernel))
  exact hh5 n17B q6 (by decide +kernel)
def n18T:=0x3d803d803d803d8
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,3,[2,0,1],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2065) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x274) n5B n5L (by decide +kernel)) (zNil))))))
def n18C:=(BC (JC 64 13 0x11c9470484921048d9234485921458408020))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 13 6 10 n18X:=hh4 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=K 53 0x1ee4c8f93129a8 1024 409 [0x200842016ad4450d33434c24ac901f0761805d0f82d809a73599a811065260362960]
def n18d3:=F Wd 512 ((U 1024 51 [0x16051202581434ad06]).take 7)
def n18x3:=(B n18d3)
def n18d4:=F Wd 512 (Y n18w 528 1024 [0x4a1888a88a7be2536e52ab5c909dd471f4f94f07f29efbe3d2f7c7a4ef8f4adf286248a78d])
def n18x4:=(B n18d4)
def n18d5:=F Wd 512 (Y n18w 528 1024 [0x887bca189229e9f1e9bbe3d3b7c78d])
def n18x5:=(B n18d5)
def n18d6:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 7:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n18d3.length:=by decide +kernel
  have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 16 128 [0x2e00212121d1]) (by decide +kernel))
  have e4 : 16 = n18d4.length:=by decide +kernel
  have f5:=S n18cfg (nx:=n18x4) q4 e4 rfl
  have q5 : L n18T 5 n18d5:=(f5 n18d5 (U 32 102 [0x2170130318f24190631b742988220d02a525201800002d600101600c01080021000020000031800100305401080021000043c003b8083b4e2084210842108421,0x2108842100dc00842108402ec062e8a420000200921dc64c08220bf831c4972000018063c88220bb60]) (by decide +kernel))
  have e5 : 7 = n18d5.length:=by decide +kernel
  have f6:=S n18cfg (nx:=n18x5) q5 e5 rfl
  have q6 : L n18T 6 n18d6:=(f6 n18d6 (U 32 102 [0x1c4911e388c8380c4d0cc411044110441]) (by decide +kernel))
  exact hh5 n18B q6 (by decide +kernel)
def n19T:=0x188018801880188
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zNil)))
def n19C:=(BC (JC 16 12 0x47146145144143142141140182112010))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 12 3 13 n19X:=hh4 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d5:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 6:=by
  have f5:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 4) rfl rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact hh5 n19B q5 (by decide +kernel)
def n20T:=0x6f206f206f206f2
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[0,3,1],false),(0xff00,4,[0,1,2],false),(0xc3c3,3,[0,1,3],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x6250) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x5062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n5B n5L (by decide +kernel)) (zNil))))))))
def n20C:=(IC 16 (BC (JC 64 16 0x23048e1236485941a51c16821088416288004116942a48)) (BC (JC 64 4 0x448510146a70)))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 20 7 9 n20X:=hh4 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=K 51 0x7e0f4c9c47c90 1024 409 [0x3dc92500d64ac5b841374d8f43b0e922c5d80949519064f5384c85980e0180160]
def n20d3:=F Wd 512 ((U 1024 51 [0x5814650106801364ad0635a00581383585b]).take 14)
def n20x3:=(B n20d3)
def n20d4:=F Wd 512 (Y n20w 528 1024 [0x8ff9943d9fd0f656a05b1f587ac1db17326199ae895bbe8b9aa31ae61bbfea19fce])
def n20x4:=(B n20d4)
def n20d5:=F Wd 512 (Y n20w 528 1024 [0x47b2895987b2619fdd0cbbe865faa1976a86a8cbfa864e])
def n20x5:=(B n20d5)
def n20d6:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 7:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 16 128 [0x9]) (by decide +kernel))
  have e3 : 3 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 32 102 [0xb6388760128101aa2184081a8b4]) (by decide +kernel))
  have e4 : 14 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 64 85 [0x310000415144555144f1453c514f5c34431c71cf0d60c70d10d00c71c30c51433c70da0c60c70c30c40000c504114d04150d14514d144101101105104104104,0x41930c31830c71831437830c352048300400318e5581800001001001801407000c01c00000c710010300001900600501b0030000061861451451461461831c7,0x2c08452cb14410430b2e030001f3051453051c70821c71420851c51d80822072072051481452001807401070000c51402c0100000104004000100]) (by decide +kernel))
  have e5 : 10 = n20d5.length:=by decide +kernel
  have f6:=S n20cfg (nx:=n20x5) q5 e5 rfl
  have q6 : L n20T 6 n20d6:=(f6 n20d6 (U 32 102 [0xb98c5398da3dabc39726310b427764c10e4]) (by decide +kernel))
  exact hh5 n20B q6 (by decide +kernel)
def n21T:=0x189f0880189f088
def n21R : List Nat:=[0,1,2,3,4]
def n21E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,3,11),(4,0,16)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x55555555,5,[2,4,3,1],false),(0xaaaaaaaa,4,[2,3,4,1],false),(0x33333333,5,[2,4,3,0],false),(0xcccccccc,4,[2,3,4,0],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,4,[1,3,0,4],false),(0xff00ff,5,[1,2,4,0],false),(0xff00ff00,5,[2,0,1,4],false)]
def n21z1 : List SliceD:=[(0xffff,4,[1,3,0,2],false),(0xffff0000,5,[0,1,2,3],false),(0x99999999,7,[2,4,0,3],true),(0x11111111,4,[4,3,2],false),(0xa5a5a5a5,7,[3,4,1,0],false),(0xa0a0a0a0,3,[1,3,4],false),(0xaa55aa55,6,[0,2,1,4],false),(0x55005500,4,[2,1,4],false)]
def n21z2 : List SliceD:=[(0xaaaa,3,[1,3,2],true),(0xc3c3c3c3,7,[3,4,0,1],false),(0xc0c0c0c0,3,[0,3,4],false),(0xcc33cc33,6,[1,2,0,4],false),(0x33003300,4,[2,0,4],false),(0xcccc,3,[0,3,2],true),(0xf00ff00f,7,[1,0,2,4],false),(0xf000f,4,[1,4,0],false)]
def n21z3 : List SliceD:=[(0xf0f0000,4,[0,3,1],false),(0xff0000ff,6,[0,1,2,3],false),(0xff0000,4,[1,2,0],false),(0x21212121,4,[4,3,0],false),(0xa5a50000,4,[0,3,1],false),(0x41414141,4,[4,3,1],false),(0x44114411,5,[1,2,4],false),(0xf00f0000,4,[0,1,2],false)]
def n21z4 : List SliceD:=[(0xf00000f,5,[0,1,3],false)]
def n21Z : List SliceD:=((n21z0 ++ n21z1) ++ (n21z2 ++ (n21z3 ++ n21z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (zAppend (zAppend (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x47280) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x65291) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x47208) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x65219) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x78043) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84127) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x70429) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n14B n14L (by decide +kernel)) (zNil))))))))) (show hh0 n21R n21T n21z1 from zCons (mkMap (m:=0x4927) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x18643) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x49366) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x25600) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x52969) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64121) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x82462) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x61240) n1B n1L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n21R n21T n21z2 from zCons (mkMap (m:=0x4631) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x52996) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64112) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x82426) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x61204) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4613) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86625) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x50027) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n21R n21T n21z3 from zCons (mkMap (m:=0x14063) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x88642) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x10427) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x25606) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x14363) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x25660) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x16643) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n21R n21T n21z4 from zCons (mkMap (m:=0x66042) n16B n16L (by decide +kernel)) (zNil)))))
def n21C:=(IC 48 (IC 16 (BC (JC 256 16 0x303860584820a8109080402868180800)) (IC 16 (BC (JC 256 16 0xe8d8477940416b3946516601217941514029413961015078c088)) (BC (JC 256 16 0x22c141624a42016021614012400165316221b86111213123594459a02251e0)))) (IC 16 (BC (JC 256 16 0x4331d04759b023b987433242194721420945b1414921a146b92139217145d1)) (IC 16 (BC (JC 512 16 0x47089c10022cc8e126024a38050d88448a016224b50c58ce2ce396608c0190d231)) (BC (JC 256 10 0x98f04731639966492159451167c9f84749)))))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[0]],[3,7,12,13,14,15,16,19,23,24],[0,1,2,4,5,6,8,9,10,11,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 90 10 22 n21X:=hh4 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=K 129 0x1f9d10b5c993e4c9c993c4c99f924d8c8 1024 409 [0x20280c1b609801f8610b6006c960804b95cd3d4ed394d1083e8dc344cf320c42fcba2d87f1d8731b46217c5a15c3f0f414669755354b4fcee2d52b4189d2007418e104960450127159b4815d252528074d6]
def n21h : Code:=K 181 0x1f7c4cc9a4aa4fbe4c9c993c4c827fe4c98d26c9c98294 128 585 [0x1099076e54a41b5e8bc5b2919d54a039222f9f8b028acd8ad526cc8b0e13d74b962b4c95015a5424c88d11b271c282866ad189f3c70d969701c2f43559998f4e7ce82c981a305ca3710087891802d03]
def n21j : Code:=K 199 0x7dc2fe4c9c993c4c9e4c9899ba4b234cc77e4c389664ad2654 256 512 [0x23e3f22ccca595856544d4c4543423d3a2e2c2b26252015525049484644363534311f1e1c1b164b4038d2d10e00272f2155331947534f4e410306080b090fcdce0a5a32301a18171437d013103b39290c240d57513c2d04cb4a231d2a2805010712cf11]
def n21g : Index (Nat × Nat):=PX 16 9 256 256 [0x3355cc2211ffaabb00]
def n21d5:=F Wd 512 (Y n21w 528 1024 [0x5da4efddc1d1077720b177721317770a5f1ddd10bc77505f7493bf6668b2ee5111ef728119b903cce5f83c23ba90539b9001cdc295f9a8533f350d4ef])
def n21x5:=(B n21d5)
def n21d6:=F Wd 512 (Y n21w 528 1024 [0x17772078eea051777214cf7772191777248bbb90d477633321e1774ccb2f68865dcbf32ee4278f7771c433720bf2f203c23ba63eee38865dc8539b905f9a84fef,0x565dca072ee4090eee5f17790b8bba937f91dcfbba2214bbb900177720f8eeefddc80c5db0ddfba1b1db290e7ee88bf7942465dc295eeee42f1dd41a2eee551,0x5b0d49b2ee44e723a67ee85f54b1dbec66fb194e4d7ddc17dd417d98c97ddc4efdd334fddda1c])
def n21x6:=(B n21d6)
def n21d7:=F Wd 512 (Y n21w 528 1024 [0xb9371d8da7b96362ae57dd217dd337eee89fbbb4fddc71077720f1777207177721b1777214bbb905eeee43a2eee427bbb9008bbb901eeee4023bb90ef77720e1,0x5deb853214])
def n21x7:=(B n21d7)
def n21d8:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 9:=by
  have f5:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (U 128 73 [0x5ebd42e5aa11a350a152a58a818356a99b35e3d20b4890e8e66cd224952a64a972a4c98f1e4470c181830c10303060c1870845db9720dcb972e5bb774e1cb8,0x1c8d1981c3c0a314bc033]) (by decide +kernel))
  have e5 : 18 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6 : L n21T 6 n21d6:=(f6 n21d6 (G 202 n21g (Y n21j 90 256 [0x2ddce1d69aef143ecf534ebd4eb0b4f2d5a25a5b76173a216baa5aa5a223b789c3c4409e338cc798f31c0d6fb3a43542d75011436cea0075863cf3e20f8e100f,0x97393c6935fe93c58b162cf16302798b1662c489e2c58b33c98205272789213493dd6cec3b1db377633a763b67bbbae1d542c1d0ee8e3eeda732215be5ce5ee,0x1c679e33a58b9939b5e4b46e3cebef5e79f4d3b62e5e14354b029838bb4e36342644b5fad1c79bd136f44f19bc8889bdbf6ded9d595a4c1cc3c1c4e27ad65592f,0xfed8da7cdf61604c7c2c0aedae8e6b3d778e75f4c102930302054408174e14284c7c0a124284c1242a2850a15067a851f79e14284bfd2699e4d33d4ea719fa77,0xe2d76555500e9d00f3f8c1bdc15f8068fe8156eb73c6c55426a6a520d2100dbddef7bb055ba05b88d81910326a6ed2542308a348c6c12908527ed9fecc5ccbc9,0x14a4fa2329618b0582c6e30c328ca3d8f0c381c0b45ac356ea2a28743a5be1c7885d0155bba8a4728b41a5d231050d1ac713cf3cf6cdb1c4f3ef7bdef7bdef756,0xa2bfa0520cacf59f2b99ae7335cd7377366d9b73b5c3f0f3eb9cd43ba14e30c73cf3cd30c71ad6b5ad6b5ad6b5bdef7bdef760ec1e4df9911bdbe9898a3bda23,0x63203eee07aa0f550f01c701ff037e5f3c1bdfb9f8fc7e0daffeff7e45ab9daa9d53c6ee94e53c1bbbb1ef64fa7ca7b98866efed7e674ff47f9fcfd3fdfe3f5f,0x311f29e7e58204c1047c89b3e4642fcfc129e0dcfa57fe3f1f837fbf2e407fc158373f8c1bdc11fafc1a8fcb827c6fce643ee876fc0f5c0ead90fb0276fc8c56,0x1cfd3fdfe3f5f8168ff4b2efd1c86068d0c30135350a685341a0f7f9ff7fc8bf1f1fca68fcb988fe7fbf9bf37c7f84fa14f3f9fa7fbfc7ebe8ad1fe7f037e7f5,0x18ebdd1cf61c7ca7f76fa0a714ebb3b38d768f033f546f3cb81b47552c35b534f95ea7dc2e2dafb218bbd99cdc0f887dec386ab33026a3f2e6233feffd40cfd9f,0x1451d4c45a38a34834fa5535352134a294468348241194a52c7194b1c5b36bdef7bdef7bdf327187ce7331f19353106834ca62cc9f27c4c74e394e71c4894c43d,0x63f5f8812923d47000d8b4058583e9eaa01a21666e6ae3d8f85a10b423d615856e9e1b485ab92640d157f44b4830f6c79889353136894a41a17e8ad1c1a7d1,0x53137b4714daa6ae4a9be9f99114776fa229cde507a7d80ac0af283c7f3fc4597b53533729a9bb486d2550b42319c2369d11a461595a83555caadd26ab2a076e,0x77855871d0683e7f9fe223a81c38278df9bcfe1779b0eaddf941a0f9ce7f3f0fbb89a81c136fdec3ab773e37ef6df99ce66b9ae6b9ae6ee6ef5bf66d9b73b54d,0x319b34cd3d8734e3371b8deff9fe7f13fe27f8fc66ee6ef77b1a7cfb0627294a493ef693ca5249f7b49db362aef7bdef7bdd35316896911fd1aa622291a6511c,0x1fd7f98030409fe63f044073fe3ebb1edfccb3058cc2613fcff3ffe74ff1fc7e332ce38e71044fcf01156d0b7a7daa5d5556555455550df61d47])) (by decide +kernel))
  have e6 : 56 = n21d6.length:=by decide +kernel
  have f7:=S n21cfg (nx:=n21x6) q6 e6 rfl
  have q7 : L n21T 7 n21d7:=(f7 n21d7 (Y n21h 90 256 [0x1755557a156beaf9761722d569555aaaaaaae5557bd5cb15555eb146ec46ec52f4be79c6ec4421084210ae0c1823060c183065c1a191a3228c91c6470c8219241,0xdddd2fc55553b3bb3fd9d8627bbbabb5bbb76d6ee21d777721173176eb80897777911031772eeeed6a2d55555555556e2eeeedd75d755565a1564e2eeeedd75d,0x684210a9ada108426389249524924919624920a4c18c289248d8b9246c917ac922bd5f248e920a4924babbbbb76eeeeeaaa9822eeeeea5e2aaa9dfaefd988bb,0xb447e3dddf81411f8e13f757775337734d6d4ca5326caa5f65f644645a34338ce3219eaa6eed5ad9876acba4d9fb274c16cce325abf14d6d3143b0eed35ad648,0xd53b7b89cccefb2b6b95339ce5bd37dbab369a5537da8d2eddbb2b516ab7f5987fafe3accaf379a8bbb7ffef22120c500e87fe01706b8559a75bf6c7afddfdd7,0x5cef0ce6bb5e446444221b88869e66718739d36f14e510ed68e86bb47da65bb44342c5d5aeda0b6c34140c69554aeede57abd349a54e75339cd76bc850f2aa,0x2fb0f913cf3cee30e739ce739ce739cfd0e754c4924924925b449249f7ba47b8925c92a48d922c915f24749249608bb748995b8bbb9c4dfede3dba56ce969b8,0xc95249249243c92e49522c91d925343a493ef149249279e79c1414141442108421094014204081204058010247092c24a091a122c070482092409e79e76b85c8,0x1926ee66ee679e79e652990a4290a429306e08c938c1830432192b624d492d9269e16492af57c925d2922949906aaa7aa75d75da9eaaa84210aaaa84210a4924,0x3554aab090aaaad30b155eaaf58bf678389c58627105d80109c20e1b60ec6cc4346d134e84a6208883506930b09d3b3981af23189898a7d386060e71b8e37dee,0xacba4f7c9d3571231c645d1745455660abc648c85f22aaaa3aaaaaaaaad2ac7555b555a555558ff63fda9c8aaaa555bc85555a18572bdeaf7ab963cf1e7a648a,0x3f107bf5fc242c9f115c6e2b89c22ee3888375efffdcc4c4d96264c1c553539f5818f1dceda24ddcacaadaabaaaaab1d669565aab2aaae71328f2993b2764b25,0x66ddb9aaaaa95a76965d22650f29954aaa5d2c4893a65f65f6b22461c64686aa60c640c919c67190ce2ece3410763670f0346cf0d6689da717d4343bf5e858f8,0x67dbf800d0a0ffc02e13b4ec6ce2e0469a32407405aa014da6a00d0a117d1fad71b4dcda6b6be800abe0c4e71aa3a392a439c3260c0e79f4e54dddd5b6a6eedd,0x825e11de62de22dc767f7dbac6ec61c538a3800aeb60ece0dc13870c0c0e1c6fedb7f75ada6d2aafd7eb55fafaad2adfedfefdbbbedfbaf76deafffdc2709e70,0xfeff577776eddc7fdfd56d57ebf57a8bbbf7f75ef77bbc3ddd8f7fe3c7ef65013f7f80161610e0ec70fc7c7c02e0fb120b6ececeac6eee1c63829d9a805d8471,0x37776dbbbbbbab6c8b8f6b77717dadddddd35b5f6dd776ebbbbba6b5bf6befdfbf67b97772eeeee9ad6cf53cf3cf3cf3ceaaadbb]) (by decide +kernel))
  have e7 : 22 = n21d7.length:=by decide +kernel
  have f8:=S n21cfg (nx:=n21x7) q7 e7 rfl
  have q8 : L n21T 8 n21d8:=(f8 n21d8 (U 256 64 [0x5e5c6f6a5f5b6e683c3c6c676170837b6073817a10107f79775a6d65765d6b640d0d696313136662]) (by decide +kernel))
  exact hh5 n21B q8 (by decide +kernel)
def n22T:=0x1ea01ea01ea01ea
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n22C:=(BC (JC 64 13 0x11c1819d04241051c94745109614429821050008))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 13 6 10 n22X:=hh4 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=K 45 0x1ec627c99388 1024 409 [0xd61761080da766a004ad06811ab529424f90d3ec601543e80a0152560]
def n22d3:=F Wd 512 ((U 1024 51 [0x669604fa015814a4ad06]).take 8)
def n22x3:=(B n22d3)
def n22d4:=F Wd 512 (Y n22w 528 1024 [0x3b04a783875515632d966f35fc1ca7c63d87f7329fe8ca7da])
def n22x4:=(B n22d4)
def n22d5:=F Wd 512 (Y n22w 528 1024 [0xac382a7cca7f7])
def n22x5:=(B n22d5)
def n22d6:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 7:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 8 170 [0x3d]) (by decide +kernel))
  have e3 : 2 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 32 102 [0x20e01182d420f03214a52008]) (by decide +kernel))
  have e4 : 11 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 64 85 [0x1149009609e09a01a00000088910904924024e3565425c00008820020000000c40c10830030823c220808c30c08208f00e50004c30b]) (by decide +kernel))
  have e5 : 3 = n22d5.length:=by decide +kernel
  have f6:=S n22cfg (nx:=n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6:=(f6 n22d6 (U 32 102 [0x68a42801e0101c008421088210882008420]) (by decide +kernel))
  exact hh5 n22B q6 (by decide +kernel)
def n23T:=0x7bc07bc07bc07bc
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[2,0,3],false),(0xf0f,4,[1,0,3],true),(0xff,4,[1,0,2],true),(0xa5a5,4,[3,1,0],true),(0xaa55,6,[0,1,2],false),(0xc3c3,4,[3,0,1],false)]
def n23z1 : List SliceD:=[(0xcc33,4,[2,0,1],false)]
def n23Z : List SliceD:=(n23z0 ++ n23z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (zAppend (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6035) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x634) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2747) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2665) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n23R n23T n23z1 from zCons (mkMap (m:=0x6264) n1B n1L (by decide +kernel)) (zNil)))
def n23C:=(IC 16 (BC (JC 128 16 0x22128ca4844a3b92242440512090812232408480ca03020010)) (BC (JC 128 7 0x8865058c070a1851d911b1)))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[]],[2,3,4,5,7,8,9,10],[0,1,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 23 8 8 n23X:=hh4 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=K 47 0x74bc9931e8c8 1024 409 [0x4ae00359068116c4bcfb2d09c1803e80e0269cb90c6108059a5248b16d60]
def n23d3:=F Wd 512 ((U 512 56 [0xb04ae0cb4]).take 4)
def n23x3:=(B n23d3)
def n23d4:=F Wd 512 (Y n23w 528 1024 [0x2e4c4b3eb1e993bd1d827beb09ea9b15d827b2b3d3937a39b1ef98e89ec8567a626c57363a27be6398ae])
def n23x4:=(B n23d4)
def n23d5:=F Wd 512 (Y n23w 528 1024 [0x87ce8c457a767beb3d959e98acf4ee])
def n23x5:=(B n23d5)
def n23d6:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 7:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 32 102 [0x2080c0424c845c3601dad03587889e77bcec001c7028c95280049803]) (by decide +kernel))
  have e4 : 18 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (U 64 85 [0x104604504104508104b1e11c04002c075c8801c22c20822c70821c10415df0c000375c3cf7844e81000030c14c248400011769029960a0000d39c3104054094,0x9828c24820550619001200000c000000401f00200200004004810002500801b0040036800000000c00800800010010cd880340006164140658940180780146,0xc31031030c3013]) (by decide +kernel))
  have e5 : 7 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6 : L n23T 6 n23d6:=(f6 n23d6 (U 32 102 [0x83e8c97e1078d8c811106110f2208b41]) (by decide +kernel))
  exact hh5 n23B q6 (by decide +kernel)
def n24T:=0x35e035e035e035e
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xcc33,4,[0,2,1],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n3B n3L (by decide +kernel)) (zNil))))))))
def n24C:=(IC 16 (BC (JC 64 16 0x22251506a2105851a2238486141c488306280102344851)) (BC (JC 64 9 0x189122220517141a5051724541c884945a4859)))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 25 7 9 n24X:=hh4 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=K 45 0x1e2f261f21a8 1024 409 [0x200629604adaa669401f07a16e043583e0f42d84201525a780e026ad06]
def n24d3:=F Wd 512 (Y n24w 528 1024 [0xe3afc743eeab3d0d887ef7a1e])
def n24x3:=(B n24d3)
def n24d4:=F Wd 512 (Y n24w 528 1024 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n24x4:=(B n24d4)
def n24d5:=F Wd 512 (Y n24w 528 1024 [0xb55b1d1aa3b340fba2e])
def n24x5:=(B n24d5)
def n24d6:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 7:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 32 102 [0x7027013a89]) (by decide +kernel))
  have e3 : 6 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 64 85 [0xd05c42200001e40048008259069054d4107907507c619f84274d34009d45214369c5826c26463010503c100d34d3413c13c05d75d83d7]) (by decide +kernel))
  have e4 : 15 = n24d4.length:=by decide +kernel
  have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
  have q5 : L n24T 5 n24d5:=(f5 n24d5 (U 64 85 [0x3145d45886770142c4809022440208220220209ac8b10a0cd08834a34572114410b20a202083cc410410208504504514514164f6da0450c50430c10c30c30c3,0x107a540208298208808241b3678d0b8d28d08d082082082142142082806c08082982c6f121]) (by decide +kernel))
  have e5 : 5 = n24d5.length:=by decide +kernel
  have f6:=S n24cfg (nx:=n24x5) q5 e5 rfl
  have q6 : L n24T 6 n24d6:=(f6 n24d6 (U 64 85 [0x1427021487c509e21d6c21590e28050836822031c3]) (by decide +kernel))
  exact hh5 n24B q6 (by decide +kernel)
def n25T:=0x3fddfa003fddfa
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8),(4,0,16)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x55555555,6,[1,3,2,4],true),(0xaaaaaaaa,4,[4,1,2,3],true),(0x33333333,5,[0,4,2,3],true),(0xcccccccc,5,[2,3,0,4],true),(0xf0f0f0f,6,[1,4,0,3],true),(0xf0f0f0f0,4,[3,1,0,4],true),(0xff00ff,5,[2,4,0,1],true),(0xffff,5,[0,3,2,1],true)]
def n25z1 : List SliceD:=[(0x11111111,4,[4,2,3],true),(0xa0a0a0a0,3,[3,1,4],false),(0x550055,4,[2,1,4],true),(0xc0c0c0c,4,[4,0,3],true),(0xcc00cc,4,[4,0,2],true),(0x3333,4,[3,2,0],true),(0xf0f,4,[0,1,3],true)]
def n25Z : List SliceD:=(n25z0 ++ n25z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (zAppend (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x94630) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x29751) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x49602) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x94216) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x49026) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x92147) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x40396) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4683) n4B n4L (by decide +kernel)) (zNil))))))))) (show hh0 n25R n25T n25z1 from zCons (mkMap (m:=0x27400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x63141) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x60350) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x27014) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20714) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2407) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6043) n1B n1L (by decide +kernel)) (zNil)))))))))
def n25C:=(IC 16 (BC (JC 128 16 0x21b3a1a4c9091a16004030e184820d445408)) (BC (JC 128 14 0x3010e945828ae484cb49141c11d890b4926921348ac5a8c90e1)))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[1,3,4,5,6,7,8,10,11,12,14,15,16,17,18,19,20,21],[0,2,9,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 30 18 14 n25X:=hh4 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=K 29 0x1ccb1964 1024 409 [0x1b2581c969cd610c24841068012b809de3ec7f]
def n25d5:=F Wd 512 (Y n25w 528 1024 [0xef579757095bdc02dee6c5757a51])
def n25x5:=(B n25d5)
def n25d6:=F Wd 512 (Y n25w 528 1024 [0xef732eaf08ee69])
def n25x6:=(B n25d6)
def n25d7:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 8:=by
  have f5:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 4) rfl rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 32 102 [0x25484210922129421273e04220e318d9081c1011800807900c635a424384]) (by decide +kernel))
  have e5 : 5 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6 : L n25T 6 n25d6:=(f6 n25d6 (U 64 85 [0xc34c30d30d30d10430178168514514a14565865875904185865961965810b6e211a10104410510511911814518518514504a04a1451dd1c31c3383008008186,0x81867c00121921921000041061061163e211280d00038c34c]) (by decide +kernel))
  have e6 : 3 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7 : L n25T 7 n25d7:=(f7 n25d7 (U 64 85 [0x18578518a58615729f5c51c31c31c31c31c31c31892202461482c52882480c71c3]) (by decide +kernel))
  exact hh5 n25B q7 (by decide +kernel)
def n26T:=0x2e002e002e002e
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  zNil
def n26C:=(BC [])
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 0 4 12 n26X:=hh4 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d3:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 4:=by
  have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
  have q3 : L n26T 3 n26d3:=(f3 n26d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n26B q3 (by decide +kernel)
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
theorem n27cfg : Cf n27R n27T n27E n27t 0 16 16 n27X:=hh4 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d4:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 2 512 []) (by decide +kernel))
  exact hh5 n27B q4 (by decide +kernel)
def n28T:=0x3c203c203c203c2
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0xff,4,[2,0,1],false),(0xc3c3,4,[3,0,1],true)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x4631) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x275) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n1B n1L (by decide +kernel)) (zNil)))))
def n28C:=(BC (JC 32 6 0x30421200c008))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 6 5 11 n28X:=hh4 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28d5:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 6:=by
  have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (U 8 170 [0x124924ad8c2000040001000]) (by decide +kernel))
  exact hh5 n28B q5 (by decide +kernel)
def n29T:=0x3d5c00003d5c0
def n29R : List Nat:=[0,1,2,3,4]
def n29E : List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x55555555,7,[3,1,2,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[3,4,0,2],false),(0xf0f0f0f,5,[3,4,0,1],false),(0x550055,5,[1,2,4],false),(0x3030303,4,[4,0,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x82640) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x42806) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x42086) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x26004) n1B n1L (by decide +kernel)) (zNil)))))))
def n29C:=(BC (JC 64 9 0x1ac169059c165068808610))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[6,7,8,10,12,14,15,16,17],[0,1,2,3,4,5,9,11,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 9 9 23 n29X:=hh4 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29d7:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 8:=by
  have f7:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 6) rfl rfl
  have q7 : L n29T 7 n29d7:=(f7 n29d7 (U 16 128 [0x33338171313160503030104023222222223212210220]) (by decide +kernel))
  exact hh5 n29B q7 (by decide +kernel)
def n30T:=0x3ee03ee03ee03ee
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n5B n5L (by decide +kernel)) (zNil)))
def n30C:=(BC (JC 16 4 0x47144108))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 4 8 8 n30X:=hh4 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30d4:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 5:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh5 n30B q4 (by decide +kernel)
def n31T:=0xaee0aee0aee0aee
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  zNil
def n31C:=(BC [])
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 0 8 8 n31X:=hh4 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31d3:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 4:=by
  have f3:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 2) rfl rfl
  have q3 : L n31T 3 n31d3:=(f3 n31d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n31B q3 (by decide +kernel)
def n32T:=0x8e8e8e8e8e8e8e8e
def n32R : List Nat:=[0,1,2]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  zNil
def n32C:=(BC [])
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 0 4 4 n32X:=hh4 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32d3:=F Wd 512 ((U 512 56 [0x4ae0cd6]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 4:=by
  have f3:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 2) rfl rfl
  have q3 : L n32T 3 n32d3:=(f3 n32d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n32B q3 (by decide +kernel)
def n33T:=0x37c037c037c037c
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0xff,4,[1,0,2],true)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x635) n1B n1L (by decide +kernel)) (zNil))))
def n33C:=(BC (JC 32 11 0x232515284941491a4892429204a010))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[2,3,4,5,6,8,9],[0,1,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 11 7 9 n33X:=hh4 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33d6:=F Wd 512 ((U 512 56 [0xb04ae0cd6]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 7:=by
  have f6:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 5) rfl rfl
  have q6 : L n33T 6 n33d6:=(f6 n33d6 (U 16 128 [0xa9008706543021220221221221221]) (by decide +kernel))
  exact hh5 n33B q6 (by decide +kernel)
def n34T:=0x35faff0035faff0
def n34R : List Nat:=[0,1,2,3,4]
def n34E : List (Nat × Nat × Nat):=[(0,12,13),(1,24,26),(2,0,4),(3,0,8),(4,0,16)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x55555555,6,[1,2,4,3],true),(0xaaaaaaaa,6,[1,2,3,4],true),(0x33333333,7,[0,4,3,2],true),(0xcccccccc,7,[0,2,3,4],false),(0x5050505,4,[3,1,4],true),(0x30303030,3,[3,0,4],false),(0x330033,4,[2,0,4],true),(0xff00ff00,4,[2,0,1,4],false)]
def n34z1 : List SliceD:=[(0x3333,4,[2,0,3],true),(0xffff0000,4,[2,0,1,3],false),(0x11111111,4,[3,4,2],true),(0x22222222,4,[4,3,2],true),(0x44444444,4,[2,4,3],false),(0x88888888,4,[2,3,4],false),(0xa0a0a0a,4,[3,1,4],true),(0xaaaa5555,7,[1,0,3,2],false)]
def n34z2 : List SliceD:=[(0xc3c3c3c3,7,[0,4,3,1],true),(0xc0c0c0c0,3,[3,0,4],false),(0xcc00cc,4,[2,0,4],true),(0xcccc,4,[2,0,3],true),(0x99009900,3,[2,0,4],false),(0x99990000,4,[2,3,0],true),(0x22112211,5,[2,4,0],true),(0x88884444,6,[0,2,3],false)]
def n34z3 : List SliceD:=[(0x55000055,4,[2,1,3],false),(0xaa0000aa,4,[2,1,3],false)]
def n34Z : List SliceD:=((n34z0 ++ n34z1) ++ (n34z2 ++ n34z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (zAppend (zAppend (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x69430) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x96431) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46902) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x63050) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x63104) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x60305) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x81364) n31B n31L (by decide +kernel)) (zNil))))))))) (show hh0 n34R n34T n34z1 from zCons (mkMap (m:=0x6304) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x18365) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x42700) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x24701) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64211) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x63051) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46824) n33B n33L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n34R n34T n34z2 from zCons (mkMap (m:=0x46992) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x63114) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x60315) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x61344) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x14277) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x47207) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x26412) n6B n6L (by decide +kernel)) (zNil))))))))) (show hh0 n34R n34T n34z3 from zCons (mkMap (m:=0x66240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x66241) n1B n1L (by decide +kernel)) (zNil)))))
def n34C:=(IC 48 (IC 16 (BC (JC 256 16 0x580800305020687978477944796779647988483828)) (IC 16 (BC (JC 256 16 0x209164667a203165201a64657ab020416011201960451165116911401090)) (BC (JC 256 16 0x23196822412099c045601269201aa08e477a8c477a21516a20426909690122316801)))) (IC 32 (IC 16 (BC (JC 256 16 0x7080182299c845631269231a856a7a6a22326147ba8c467a8e467a6809229145231a6311)) (BC (JC 256 16 0x8b651a8b6512651965796a7946196b116b798d461a856b128f451a87691298451969794559))) (IC 16 (BC (JC 256 16 0x69194791473183451283691a4491443180451280691a4579667966196711a889661a896712)) (BC (JC 128 3 0x8de611a4d462292)))))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[]],[4,5,6,7,8,9,10,11,13,15,16,17,18,19,20,22,24,25],[0,1,2,3,12,14,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 99 18 14 n34X:=hh4 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w : Code:=K 129 0x1df2626b227c9f264e4c9c993e4c93324 1024 409 [0x1b2534d23349f27062808d677a043a9a26817f5ea015812b814bf2c48e5994952147519424a8be2c0af234811f8761985b819304b1033f0f734cc02808f1845d1103f0901d84203749a76e59d5b95541a00]
def n34h : Code:=K 199 0x73bc267e264e4c722f12e1da6b9325e4c9c91ef264e2793250 128 585 [0x2819f0efc8ad3284e9ac3567ce991623c70c17ac305e915284c48404ede8d44387b6670c5e320acb050d82e5bb15eb51a0ba3c680d5a31509d29e386f15e1822edab3529cb9526441bf3613e74e5baa52992236480901]
def n34d3:=F Wd 512 ((U 1024 51 [0x6c960518ea801b2581488056051e026c9424acb1]).take 16)
def n34x3:=(B n34d3)
def n34d4:=F Wd 512 (Y n34w 528 1024 [0x7d24c3f4e30fd28d4c7a698d87af623f4930fd38c3f4a35c3d375587a6e2b0f4dd961e9b92c3d374587b0187ec7a5b1e9a63f4dc16])
def n34x4:=(B n34d4)
def n34d5:=F Wd 512 (Y n34w 528 1024 [0x698f02fef4cb87a67587a63587a08c3b1d15336c17e98f43da6378be7e1530e1e990c3f4cfa5b1e98f63f4c787e98763f4c3b687a65d8fd31e1fa66d8fd30e9a,0x1f132b84e980bfbd3298f4118f63a2a65d82fd30187acc6f17cfc2])
def n34x5:=(B n34d5)
def n34d6:=F Wd 512 (Y n34w 528 1024 [0x98f02fd33e865e98763a54cdb05fd97cfa54af7ecc3817cde995ad8f4c787e9875d0f4c787e9871d0cb9bd32bda1e98f0fd30e5a1fee9532b9a1e98f0fd30e1a,0x1792af9d1abec5f36b57cfe4f3e93cfa48b3f0b3ff6a565e822bd662bda626cbf4cda560bf4c86197a63d8e9532ec17f65f3e952bdfb])
def n34x6:=(B n34d6)
def n34d7:=F Wd 512 (Y n34w 528 1024 [0x97f65f3e952bdfb26fd294546fd293d52b1e98f0f4c387a657743d32b3a1e995ad0f4cac39a87a656343d32b06ea])
def n34x7:=(B n34d7)
def n34d8:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 9:=by
  have f3:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 2) rfl rfl
  have q3 : L n34T 3 n34d3:=(f3 n34d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n34d3.length:=by decide +kernel
  have f4:=S n34cfg (nx:=n34x3) q3 e3 rfl
  have q4 : L n34T 4 n34d4:=(f4 n34d4 (U 128 73 [0xcd9318fca94b28]) (by decide +kernel))
  have e4 : 17 = n34d4.length:=by decide +kernel
  have f5:=S n34cfg (nx:=n34x4) q4 e4 rfl
  have q5 : L n34T 5 n34d5:=(f5 n34d5 (U 128 73 [0x180060000014280000600180060328a2c2dc2606001800001dbb00ac003060000300032dab211c66bd75322000c000000c003000c003000c0030000003,0x376edb936e391b377014236e00c003019852e1e88203000c00000ad58056001830000180009356e0891269dba3663de911274d9f580000c003000000a1400003,0x3a64ea00a10c9d3e74e9d3a7d6b34285ab45a8592142850b26edb9a6]) (by decide +kernel))
  have e5 : 30 = n34d5.length:=by decide +kernel
  have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
  have q6 : L n34T 6 n34d6:=(f6 n34d6 (Y n34h 99 256 [0x202cb32b2733727e8d55557daaaaaabed56b6b595f6d155555fec0f57a5baaf0aad60b375d758cd75d758cf1f156b6b19335d756f5edfdf570fd7b1bbaf7af8b,0x1637bcf71ac0f1bd2dd1bd8dace6eb3759b34659b34659be236b4d1975d664d7fb87cdec6ecdf9a6f8e603cccacb32ccab2b1f32f014c04859f2bccedd99f2619,0x7bff6dbeff66f6eeefffe37fe1fdcf9f91729cad1cd5cbf6471729ca01cb72b3f34f53090011470b81b740a61081aa8d5468d29468d296b569b58694aaab446b,0xfe142ff0c3fbfff7f7fec19b7dfe85eaf77efff2dff03ff817bffbfdfdffb7dfebfaf6defff8dff87f74e7df7ffefeffdbeff46f78eefffcb7fc0fff95f7ffef,0x7ff0ffdffa86fdbfcbdb7dfeebacdd66ebaebdf7375d758daf7f61d7eb193583ae6d733ff6ac1cca866b18077b5f3673d9519932077f7fff8599e450381f6ffa,0x7f618b0dfebacd9b3759baf7dc6b677f61767b63b2d8ec765b1f79fba6398e6399328d19933e667eff5fff7e37ffc3ff7f7ffe7ccdf7fbd8fbcdefbfff7fbe37,0x1543156ab80e5431ea18afb44800486be01b6300180847b9320326a4de076bd74c9968e9972e9f333e34f99867ccf7ffe4e673f864e0e3c00e00fdf1870211c0,0x85a346651a347b69efd5fff7fb2dffe07fefeffe837ee9dd9066df7fbd97b8defffdfef2dffe07feffdcfbb6fbfd5551aa8d55557bec6aaaaa595efe8157abed,0x32d5d32f9d3e667969f32067ccf7ff9a734ecbf866e0f7c00e00fde5870008e07f086c7eaaa3468d546abdf65959dfd03aceacd62b359ac563af3b7510b442d1,0x3fbfaff6ffff9be6fdf7fbcf7ade405e0299ea67bfbfaff6ffff0f87f0bc2b7f7f1fc0ef97932d9b5cca224002436700cb07700022dc99009362676876b87519,0x76ff37cdfbeff025053bdc79ef8486100e0117844d8740438083a20bb406dbcefc2453480380c384c09b61d010e036c0a661b991b2ef72e7cef32b8045e8001d,0x10be769ecca9f32a7a4b68667c6ee78e0048a603ccb97b4f6654f99f0ce19b733e4b6c4840807018689b0e808701b7687680c361b1328242e9ff5dfb7ffaffbff,0x22401f61c043cc81fc22103c1e7f3224295c4b97b4f6654f9949b865ccf93e4b6e644872bc8]) (by decide +kernel))
  have e6 : 41 = n34d6.length:=by decide +kernel
  have f7:=S n34cfg (nx:=n34x6) q6 e6 rfl
  have q7 : L n34T 7 n34d7:=(f7 n34d7 (Y n34h 99 256 [0x14b8aa524d2980e4e56a494b8a494f894c2bc9499446dcb6db66e24ceb886e20a20eb88db6de6996db6db6d8944adb15ca6e60f9b96dad4db9f66cdb9f1b96fc9,0xb72e6cb61714b88017136db7ce738db01b6db6db68d888e6c51586dad4db1ecd9b61b61b611252924ca2496ca6524924925b24ed99449263ef1ade2c9d584a25,0xaebb8a5d75a9762d35c8c293e892049111100911222414022444828a06819110099fbc6b78b4756488925c540d1040f230b52240e2888834f0788c04136da6d8,0x5b6b6d6dbcff6ee7fbdedb489e1391762a75dc513a75a93b168fcfe7888fa4977da6d76f6efeaebbfabf5f6fd5c571b5a4db536be7fb673fdef44bc4f25db745,0x59f98f9d39c79b79b9f36be6e5cea58d0c66961a9634319a585b4b0d4b199122c891cc45916c58b230b230b444446d3b7df69dfd4e83dfd4fd3a0fef2bcaf2a3,0x536db6dad69fb1a6d9148adb6db6db6db6db6db6d1cc9cf7cf1cddcdeb9b67379e69296025b25029296025b2502f250292966c42b16c58b62c59162d8816c40b,0x58218c178e0c49244446db46db6d1b4db87e6db6d1111110511111b6db6d6b4fd8d1b6142b6db6db6df815bf1b6db6924db6db69b46dc5736d36dbd92492492,0x3c39fb38ce36b22ebd0b6b10862f9cdb6a0da1b973fde79fef7a4922489249111124926a1b93489249249271492492d4924b64a9a991124bca6629af1789a71e,0x3dfd62fec5f1cfc8bb742dbe4c33e3ef78f65d9665b6d6dadcf9fef5cff7bd033732f45f0485e0826c77da5d761361cefed17b88736e86c16d1570e740a2ff45,0xa4e2038ab6e2a4e6c88bbf4333c108f1fbbca289a651009d3a65198f7d444a25d9372d3cd5ca62fa541724ca2274ee51befb718e6dd4ed2b58abc73b32c5f1c,0x294a2040a5126fe70e622f837fe4994402714e6db21b05bc54938933c5]) (by decide +kernel))
  have e7 : 14 = n34d7.length:=by decide +kernel
  have f8:=S n34cfg (nx:=n34x7) q7 e7 rfl
  have q8 : L n34T 8 n34d8:=(f8 n34d8 (U 128 73 [0xcd9386dd18f7eccf9776b7a448912245e91224489122448bd22444081c3470d1c3748e1a3b50d1c3470d]) (by decide +kernel))
  exact hh5 n34B q8 (by decide +kernel)
def n35T:=0xffbea000ffbea
def n35R : List Nat:=[0,1,2,3,4]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[1,4,0,3],true),(0xff00ff,5,[1,4,0,2],true),(0x11111111,4,[3,2,4],false),(0x5050505,4,[4,1,3],false),(0x550055,4,[4,1,2],false)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x86420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x49026) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x40936) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x62400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20650) n1B n1L (by decide +kernel)) (zNil)))))))))
def n35C:=(BC (JC 64 15 0x1ac169059c165051416205841e30a00818210))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[1,3,5,6,7,8,9,11,12,13,14,15,16,17,18,19],[0,2,4,10,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 15 16 16 n35X:=hh4 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35d7:=F Wd 512 ((U 512 56 [0x1b2b04ae0cd6]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 8:=by
  have f7:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 6) rfl rfl
  have q7 : L n35T 7 n35d7:=(f7 n35d7 (U 16 128 [0xe3d3c2b232a20918010101010144544535732562410401]) (by decide +kernel))
  exact hh5 n35B q7 (by decide +kernel)
def n36T:=0xcc550022fe22f2
def n36R : List Nat:=[0,1,2,3,4,5]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,4,12),(4,2,18),(5,1,33)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x5555555555555555,7,[1,2,4,5,3],false),(0xaaaaaaaaaaaaaaaa,6,[4,2,1,3,5],false),(0x3333333333333333,7,[2,0,3,4,5],false),(0xcccccccccccccccc,7,[2,4,5,0,3],false),(0xf0f0f0f0f0f0f0f,9,[3,4,0,1,5],false),(0xf0f0f0f0f0f0f0f0,8,[0,1,4,5,3],true),(0xff00ff00ff00ff,5,[4,1,0,2,5],true),(0xf000f000f000f00,5,[0,5,1,4],false)]
def n36z1 : List SliceD:=[(0xffff0000ffff,7,[1,2,0,3,5],false),(0xffff0000ffff0000,6,[0,2,1,5,3],false),(0xffffffff,5,[0,1,4,2,3],true),(0xf0f0f0f00000000,5,[3,4,0,1],false),(0x9999999999999999,8,[2,0,4,5,3],false),(0x1111111111111111,5,[3,5,2,4],false),(0x4444444444444444,6,[2,4,5,3],false),(0x505050505050505,5,[3,4,5,1],false)]
def n36z2 : List SliceD:=[(0xa0a0a0a0a0a0a0a,4,[4,1,3,5],false),(0x5050505050505050,6,[1,5,4,3],false),(0xa0a0a0a0a0a0a0a0,4,[3,1,4,5],false),(0xaa00aa00aa00aa,4,[4,1,2,5],true),(0xaaaa5555aaaa5555,9,[1,2,0,5,3],true),(0x111100001111,4,[5,2,3],false),(0xa0a00000a0a0000,3,[5,1,3],true),(0x505050500000000,4,[3,1,4],false)]
def n36z3 : List SliceD:=[(0x303030303030303,5,[0,3,4,5],false),(0xc0c0c0c0c0c0c0c,5,[4,0,5,3],false),(0x3030303030303030,5,[0,3,4,5],false),(0xc0c0c0c0c0c0c0c0,5,[4,5,0,3],false),(0x300030003000300,4,[0,4,5],false),(0x333300003333,6,[2,0,3,5],false),(0xcccc0000cccc,5,[3,5,2,0],false),(0xc0c0c0c00000000,4,[4,0,3],false)]
def n36z4 : List SliceD:=[(0xf000f000f000f,4,[0,1,5,4],false),(0xf000f000f000f000,5,[0,5,1,4],false),(0xf0f00000f0f,5,[0,5,1,3],false),(0xf0f00000f0f0,6,[1,3,0,5],false),(0xf0f00000f0f0000,4,[0,1,5,3],false),(0xf0f00000f0f00000,4,[5,1,0,3],false),(0xf0f0f0f,4,[4,1,3,0],false),(0xf0f0f0f000000000,5,[3,4,0,1],false)]
def n36z5 : List SliceD:=[(0xf0000000f00,4,[5,1,0],false),(0xff00ff0000ff00ff,8,[2,1,4,0,3],false),(0xff00ff,4,[0,1,4,2],true),(0xffff0000,4,[0,1,2,3],true),(0x404040404040404,4,[4,5,3],false),(0x1010101010101010,4,[3,4,5],false),(0x4040404040404040,4,[4,5,3],false),(0x444400004444,4,[5,2,3],false)]
def n36z6 : List SliceD:=[(0xa000a000a000a,3,[5,1,4],true),(0xa0a00000a0a00000,3,[5,1,3],true),(0x5050505000000000,4,[3,1,4],false),(0x3000300030003000,4,[0,4,5],false),(0x30300000303,4,[0,3,5],false),(0x303000003030,4,[0,3,5],false),(0xc0c00000c0c0,4,[3,0,5],false),(0xc0c0c0c000000000,4,[4,0,3],false)]
def n36z7 : List SliceD:=[(0xf0000000f000,4,[5,1,0],false),(0xf000f,3,[0,1,4],true),(0xf0f0000,3,[0,1,3],false),(0x9090909090909090,7,[5,0,4,3],false),(0x999900009999,5,[3,5,2,0],false),(0x8484848484848484,7,[4,0,5,3],false),(0xa5a50000a5a5,6,[1,0,5,3],false),(0xa5a5a5a500000000,5,[3,4,0,1],false)]
def n36z8 : List SliceD:=[(0xa050a050a050a05,5,[0,1,5,4],false),(0xa050a050a050a050,4,[0,1,4,5],false),(0xaa550000aa55,4,[2,0,1,5],false),(0xaa550000aa550000,5,[2,1,5,0],false),(0xaa55aa55,5,[4,0,2,1],true),(0xa0a05050a0a0505,7,[1,3,5,0],false),(0xc3c30000c3c3,7,[1,3,0,5],false),(0x4411441144114411,5,[1,5,2,4],false)]
def n36z9 : List SliceD:=[(0xc030c030c030c03,6,[0,1,4,5],false),(0xcc330000cc33,6,[2,1,5,0],false),(0xc0c03030c0c0303,7,[0,5,1,3],false),(0xcccc3333,4,[0,1,2,3],true),(0xc0c0c0c03030303,7,[4,3,1,0],false),(0xc0c0c0c030303030,7,[0,4,1,3],true),(0xcc00cc00330033,4,[0,1,2,4],true),(0xcccc000033330000,4,[0,1,2,3],true)]
def n36z10 : List SliceD:=[(0xf00f0000f00f,5,[0,5,1,2],false),(0x3030030330300303,7,[0,2,3,5],false),(0xf0000f00f0000f00,5,[0,5,1,2],false),(0x5050505005050505,5,[3,4,2,1],false),(0x5500550000550055,5,[1,3,2,4],true),(0x3300330000330033,5,[2,0,4,3],false),(0xcc00cc0000cc00cc,5,[2,4,0,3],false),(0xf000f00000f000f,7,[1,4,0,3],false)]
def n36z11 : List SliceD:=[(0xff00000000ff,5,[1,3,2,0],true),(0x5555000000005555,4,[2,4,1,3],false),(0xaaaa00000000aaaa,5,[2,1,3,4],false),(0xf0f000000000f0f,5,[1,4,0,3],false),(0xf0f000000000f0f0,4,[4,1,0,3],false),(0xff0000000000ff,5,[0,4,2,1],true)]
def n36Z : List SliceD:=(((n36z0 ++ (n36z1 ++ n36z2)) ++ (n36z3 ++ (n36z4 ++ n36z5))) ++ ((n36z6 ++ (n36z7 ++ n36z8)) ++ (n36z9 ++ (n36z10 ++ n36z11))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (zAppend (zAppend (zAppend (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x96a530) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0xa28471) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0xa87304) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x74a318) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0xa43096) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x96b142) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0xb30856) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x481062) n4B n4L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n36R n36T n36z1 from zCons (mkMap (m:=0xa09526) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x81a462) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6b843) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x142096) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x96a344) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x483700) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x748310) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x742090) n4B n4L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z2 from zCons (mkMap (m:=0x826051) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x568130) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x873151) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x930651) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x96b426) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x207500) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x217041) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x162050) n1B n1L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n36R n36T n36z3 from zCons (mkMap (m:=0x865002) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x728014) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x865102) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x528116) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x641002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x807304) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x403718) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x126014) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n36R n36T n36z4 from zCons (mkMap (m:=0x690042) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x481162) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x409062) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x805126) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x618042) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x318147) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x26059) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x142196) n4B n4L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z5 from zCons (mkMap (m:=0x201046) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0xa6a248) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x60843) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x19643) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x526010) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x643100) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x526110) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x207510) n1B n1L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n36R n36T n36z6 from zCons (mkMap (m:=0x260041) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x217141) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x162150) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x641102) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x605002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x605102) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x603114) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x126114) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n36R n36T n36z7 from zCons (mkMap (m:=0x201146) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60043) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x16042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x368144) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x403788) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x728414) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x609535) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x142696) n4B n4L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z8 from zCons (mkMap (m:=0x692042) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x873153) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x804264) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x618248) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x34694) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x795029) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x805226) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x483730) n4B n4L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n36R n36T n36z9 from zCons (mkMap (m:=0x865052) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x604248) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x468062) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x49643) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x724079) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x749172) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x480643) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x419643) n10B n10L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n36R n36T n36z10 from zCons (mkMap (m:=0x409962) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x847402) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x481862) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x742790) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x494630) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x868204) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x848216) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x848026) n18B n18L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z11 from zCons (mkMap (m:=0x404629) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x448270) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x886251) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x448037) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x338147) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x440683) n11B n11L (by decide +kernel)) (zNil)))))))))))
def n36C:=(IC 256 (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x683c00078ac54070902c4816098401a0a030)) (BC (JC 1024 16 0x21084200a0108b086242145085082141084600614810250220d8))) (IC 16 (BC (JC 512 16 0xcc7230118018038280b854122110e218510c088600424421)) (BC (JC 1024 16 0x683a63041aa22011681c5a0211c2c9a022741904c2604e0f83a2e8)))) (IC 32 (IC 16 (BC (JC 512 16 0x856af5229a5a50845604134a01650a7284598e00a3be51f73886278b5b6410c8)) (BC (JC 1024 16 0xa76908928a069089686e11c59663c5a2b18f00615005aa98f00918d9213e515a4226c104d9))) (IC 16 (BC (JC 1024 16 0x89066b0621a63c4162ac60d14f2af8510a0d146ab36500914f18510594016908504f1651061401)) (BC (JC 1024 16 0xa26a08a40b21983921345ac018822019a16a08a18842008208cd9661a5a871))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0xaa8210aa204026445169098c5a82470ea0401aa8f0698510e2856b3aa1c618f0650cd12808cd1420e51641)) (BC (JC 512 16 0x8314c58062402c939662cc23096990b2c739632cb096516728a594530a2b21691592748601))) (IC 16 (BC (JC 512 16 0x4554915a485c284c23a6034a002581e3570e624224a19a51952c5e18167f5116c6a61cc4cfe9)) (BC (JC 1024 16 0x78109a822631e5890cf2611e50909400e6a0ae8718aba0c2a232e6c9a81ab06a06ac19c62471a50d88f2)))) (IC 32 (IC 16 (BC (JC 1024 16 0x456a0891d69641a58239232a509114044510b9661e504d1641e5a084ba614242985083a401063061)) (BC (JC 1024 16 0xae230296a22089c0226a089a821472e51d41646a08900a16a63089a819643c6ad9c6221665162462))) (IC 16 (BC (JC 1024 16 0x6b1c634616b085d88c1188e10638a1b023401a98f10aa638a2302388c2851c39)) (BC (JC 1024 16 0xb423c1169005a0d9a98c289a81168105a4114008510f9404e5a4a18c066aa301aa64008910)))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0xb87a2160404cd096800b5106383286214770c6846cd0445786920c6866cd94850549)) (BC (JC 1024 16 0x42206ac88227c18439a542089a2b9a01a489618718a061c62ae42089ac41ad8718a1949658100ab50822))) (IC 16 (BC (JC 512 16 0x604211214508a250845f8216cd14408a1980d4d409b04211214850a03188ecab24211450050d88d48531)) (BC (JC 1024 16 0x8910510216a00638118c0463441890468a30424223089ac112042089a0119c1acd14263089098022)))) (IC 32 (IC 16 (BC (JC 1024 16 0xac45089160462419451d986a212a5159022856b1c98509630e5991c6a66473c91628228a105a519894508a05903a)) (BC (JC 1024 16 0x8b105148c22214508ac914226b212a8857963452aabe140263455e915798a1950c02854300abd14228964949851462))) (IC 16 (BC (JC 1024 16 0x69ae67869066221c22808808910d988085a0198f526c9a01aae8810ac1142288106ba2002a04508a2001)) (BC (JC 1024 16 0x8b63089ad19878a08a022822228a089ac896aae48628226b06628216bac62e2822a78908a354966ae6248c22))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x610860841212e5a8e9806008980216a1882163ae6c98022a96008a2c8c2296118d1648b08a2d9022)) (BC (JC 1024 16 0x45660e90cd9aa6408a018c22649058c2145426358c22215061d046a87413c9143944986a98c22a96308a9d8422))) (IC 16 (BC (JC 1024 16 0xa98f2891d99b06a0499021469451d11479a51cf1b26a04a359022b2640890e61b82d8640e6aa3c12)) (BC (JC 1024 16 0x8d086302144385a06834615aa8a62aa594216487089ac2968aa6c9ac2a67a2515118167a2a3ca1)))) (IC 32 (IC 16 (BC (JC 1024 16 0x65821098ab9a28708a889a29e3422878d08a361c22a38d08996b98d8008a348822921ace9228d089a449)) (BC (JC 1024 16 0x2187089910989526ac8422802008a24a18b526c9a0122008616084264ae6c880224742586b9a42c08822))) (IC 16 (BC (JC 1024 16 0x4332484c985526b60022b0680491e61ae8008aa60022238708a1c8c2280230888c216baa48c88228c4630a98)) (BC (JC 256 12 0xae8722ad8722a987228621a385228421aa8422a16b02a58022aa8c1241c123c1)))))))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[1,4,5,6,7,9,13,17,18,19,20,21,22,23,25,29,40,42,44,46,50,51,54,55],[0,2,3,8,10,11,12,14,15,16,24,26,27,28,30,31,32,33,34,35,36,37,38,39,41,43,45,47,48,49,52,53,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 508 24 40 n36X:=hh4 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=K 129 0x1ff49c938e4c0f43b51d8730f858ac670 1024 409 [0xa2075d3769b364d5a44cfe7adc365587249ee5a5163dc31114e580610796037e0fc80106815980fdac68df41a0a020dfd72525428390498a778dd2454f819a77e825389567dd105c6076c960812023592b]
def n36h : Code:=K 1017 0x1ffaf264e4c9f9327264f264e4c79326427f868a751712b350f1f4715938dc993c99389f926326c1b3bb642c93f1260dae85f937932726462df264e4c9e4c9c990adbf9327264f264e279327264f9327264f264e4c9fc99393279327264f9327139327c993932793264fe498d46368a75e3741b726437b9241a5f989748b628 512 455 [0x260fe7bc4cd20ce51989c50415fa9656dc7d15672ff3c1da643fa1c3e02aa39288d3a2a1460385c8e2511467ea718b65e1b8b4541d9d40c6cfd73378e674cfe5adf62a59892e30a451a5515893bdd6cb5d2e55c9c4da54d445110839b58aace246f929e3b04e2232bcf2752ca1499c0942d429fc058981a2c6706feff2f8fc3d2a70f6827b1f79938248937c01f0b1912e0cc574e84414001584e7e6c340f87a0fd1c318c7024fbfdde6f2f8fc5e1edf63a5d1e7f278fc5e1d7d5a9e3eb8ca1c1ddee769b3d8eab53a7ce66f1780bedf2f375ba5c6d96bb3596af51a853a99459bcd6602f190241c44204b2532490c5e2d1182bc9b6d66933194c35ead968b25429146a0489ac71fbfd7e3edf5f3f93bfdcecf5fadcee672389bfdf6f775b8dbed759a6cf6773598c9e4b218fc6e2b0f85c0de2ed73b85a6cf64b0d7abb53a7d369547a2506813e9e4be5b1d89c3610f77b3c5dadd6d35daad067b117cbc5da8510844018cbe5d2d160ac52279347419fa7b7bbdaeaf4395c2db6af2372b758eb55293c9a35107a3b9b2d3562a53e9a46a2d0c230f8682fadd0dded53681385818c66b0520e71a20c95a88391dd2f0258635d97323a8c2c80100ca26d0aa65a97ebd150ca6e38982d16099c29b0b346084782e040e6db3b559f98a826f9f04a350081c0a10021082dcb530ec903106092b70b7630a082940a5924fe219ea2806,0x328e0fcfcfd7eaf4783bdd3de6cb61afcce230d84c1dfef75cacd5aa94998cba4b208f46e330e84bd5d0e468b258eb75824d1e8e439dfd9a5d2655f8fb]
def n36j : Code:=K 1209 0x1fc7b9793272648b83b898ffe4c9c993c9939327c9939327932713e4c9c993c9939327e4c9c993c9939327c9939327932713f264e4c9e4c9c993c99325c2d689cba519eb2932a694f63e261ff264c8b1a4da175494ed17279253592b5e4c9c993f264e4c9e4c9c98f264c9ffc03ea1634b19e4f4c23f60daa4c93764cd9163c7e4c9c993c4c9c91bf1352396b641f623dc98e23a496d468 2048 372 [0x1c2300c60cd1822424b0e706841e6002697011c4184a350062510f001c0400084b1d2190750619ab2480248c0a3348d71971a85f8bd4a40db2f6564a61913682a0151332da4ccb193e01437071026194304e098d2fc1e03903803cb41602664286c0b3118084b693b1561fa598df18a20a7307c9a610a5e4bb930058e58a69c2094014aa076090ad90b9961200603199f23a4f4b59500a404104103332548ec184258494e71fc10c3d11400124e5bcd89872e64682e328380fc9f33d67a8f41e03bc74cde1b23606bccc98830c610c197f2f6570ac9562a85249892e24a4808f11b232438848f51d0390688c918e2dc5809311e238438773d8694d21951f83ec4c07f0f66249a1061ca2fc5292b9d13a65183304e3707d0552732ea50c9d1fe1d83c4a09933165293207f364158069af33671cd028643c808a20d268a6a4ca15402c391422304702e037934250450673a87182d81d99d39660cad0bd23c1503627440c7e8e61bc1cc3a19f32c5bcb114b956188180979bd3765394828c4a88a9121de3ac658ba1722b84e09b12a1a822822040734ac15527048c7c85331c6087104615e1e6489fc0ea166754c7099310429c025138a68c90960050160b519c06cfb9f23e27c0f4cc80832705381e984138090359b86809e91f1e6224379001f02c4910b80cc0444e8570d93ac9fcb49640241ece40d068c8603e95f35a6dc95,0x305002a570c60e0124f79ee3cc794f19e23c276cec1d23a273ce49c738a70caf8ad9280b44f0509bf26c038320fa0be5f0e308125c068443826ecdc9b43666c4d51a934e670cd98b3005f4be1792ea5d0b896c2d6598b29572a2540a714c28a4dc9a9302584a49212122e458889051e436c6b0d2198328618bd16c2d0590a814828c500910d60e0fd9fa3f07d8fa9e73c877cee1d93ae758e71cc390710df9be37a6e8dc1b736a6b0d319e33a668cc193324640c798d31461cc29812f05d8b99702d259cb21612bc574a994f29a528a39442825009f13c25e4b48e91321a4207b8f61e23b46e8da1ae354680cf1882f85e0bb142220420800c617c2e85a0b01582904f09a0e80c9f43da774ed1d53a0728e11b6356644b916e2c6568a912724c468880f41dc364698ac15227c4d08d1162181181f03405cd69a12ee5a89b102]
def n36g : Index (Nat × Nat):=PX 128 96 16384 146 [0x41c22d562450b142068d082c1051e3c1820a0da8a12048020440203002c5041408586143852b14d470b160052e0e242821c4c587082840a50a01090e2c58e003af060040702121c68204041890d7811c0c9810e5600381020000902d408206101c104002090004507022c1041210202043410312000020e2802b100c5810c1850114240041228810060c18814002001c3808a0a16f5e0028408162c204020410214280000e1c489]
def n36d4:=F Wd 512 ((U 1024 51 [0x1eb729604acfc801e55812b44e015812b3f0e21ae007959554d2b805e553d2b44c68]).take 27)
def n36x4:=(B n36d4)
def n36d5:=F Wd 512 (Y n36w 528 1024 [0x16e20eaff4b5a53a81dbb5b8ee8141ef204128e1a3b5e5f1b9f1f6ecf7e82058ed6857ec40e88f4a45ad29fee8f7df43a5496bc97a40f76cfda075ef251b9c0e7,0xab5a940a075afbea9b8637115fabda53fdfe28d63fc95ed4a3a373b720a22f7df411ed03abe35bb5a07506a76b53dfa0f790449ded4a3fddedca75eb4a9b83af,0xcfda9efb1b38fb3dfa0d9fbc857ed9fb94f90])
def n36x5:=(B n36d5)
def n36d6_0:=F Wd 512 (Y n36w 528 1024 [0x1d815634a77e28fc94ef745a5ec7f92b1a9477a5ed2a5642777c1475122f8392a038ef694ea292f792f481ce01bb5e4bb4e92f792ed2cc95e2cc954900dc007,0x282a3da077a5ed29d4d25496bc9501176cfde415ed03bd2f792f4b1aa56749039dae43f2c7f92b1e45fa3e0e498f812ed837fe5bacfb8f2d0ebd83938fadd07,0x16bc82a03ced9fb40ea3da077ffd37fb5ecb1ae831f7e82b20be5eca0751ed03a9d2f6a959d241c76b4119754065dadcb7415ed05431dc1876bc82826ed7df,0x17b4a959d242776c1c8287df05f7d063efa0c963efd71f7dc47ad0465fd6857eac414e88a3da07506b77e414458fbe8231a0757fa522d682068e113b5e4150217,0xbcbfd3a4e3edd9635d42102c76b1282a054ed68287ded2a090e143b5f7d054])
def n36d6_1:=F Wd 512 (Y n36w 528 1024 [0x4cb77bd0832dc9477bc8196ef17bc83c7a43476bc81418dc674151ef288a182ef9fbc8319fc2a2fbde40458f20f1e97c17904877bcdf5f5e511463ca8f1d271f,0x11fdc4876b759f71e5a1d7add07d815634a77e28fc94ef745a5ec7f92b1a9477a7496bce219281b3b5dff51f6ebcdf4c7902bd792b6e11ef37f8f2057adc77508,0x5c41d47bddf43fef790afd8f38855f7bc81d78f4b5ba0fb02a833bb5e414847191dad054141dad054139daf254135dad05412ddaf2a7d8f2a4eac792fc51ef24,0xb320a6c3a2d2d790541eddad4e4147076b1282b1a0751ef20abe35bb5e41506a76b53df41ef215fbdb94fcb701f2f5e4a9b857b52a1075ef207445ef77e831a,0x27fe737d0f7208f3ab3253c9cef766414ed7])
def n36d6_2:=F Wd 512 (Y n36w 528 1024 [0x179052b5daf20a8563b5e4150ab76bc82950ed9fbc82ed2d790524ddaf205057cfde40ebe7f905117b710a7517daf2050578b5e414448a76b5282bde4157c847,0x10a803bde679d17ef7902bd82d388634e2192c6e53ae34a9b853af7953e71bbdf7d05f8a35e4150c976b414ea18eed67f418f238dd8f8be40458f2381d0bb7699,0x1e5b82fcb6edf71e651f8d4f7fc79927e3cb7baf5e5a9dbff5a551dc4320e4e294bb1e4126763c8240ec790461d8f20893b1dff96e7bf2dbc7e5b70f86055ed4a,0xba8fb67d79967f67ef77fd82f71ed9effd77fd9e3d9efd8d7f5e5d9d07bc8228ef790445def360febccf3a64bdb98fbd799f7f589679d31bbefcb755f97bdcff,0xb])
def n36d6_3:=F Wd 512 (Y n36w 528 1024 [0x50283db8cfc6e03e4392f67f412277b528232ef32f215fab67ed4a075af20c97b6e9d063c302a1f6997929c6ed7b65037ddacfe829bced77fd4765975ed96fa4,0x16ce3ecb1aea10d9fb12a7d82dcb7e4fd8ff7a65a9effad4e])
def n36d6:=((n36d6_0 ++ n36d6_1) ++ (n36d6_2 ++ n36d6_3))
def n36x6:=(I 128 (I 64 (B n36d6_0) (B n36d6_1)) (I 64 (B n36d6_2) (B n36d6_3)))
def n36d7_0:=F Wd 512 (Y n36w 528 1024 [0x571e4e2151ed8b13905da5ec4b163fc82b1e40bb75f7bc82bc5f905ffa3ef7942103477b1282a3320a88fa45ec4a0a97fbde41501c77bc82a92f7905039c007,0x517eb2f782a2fe3ef6152b37fbda94150187019daf2545f015daf254bfc0476bc82af804ed6254f18ff20af79050fbde41445eefec59fec5b70ec5b6cfb9799f,0x492958f2527d1ef2545f7bc9531f7bc95122f792a5fef792a030e04bb5e4157c0776bc829bcef63fc82b1e4102763c817ec6a5053a8f79042eddf90545a5ef05,0x610a0abb6ebdc7a8a563414ea3de417a5ed054aca92d79054041db75ee3d452b1a0a751ef20bd2f682a5640e76b3ff20a806bb5e415369031db07962796a771e,0x2f20a1f059daf2])
def n36d7_1:=F Wd 512 (Y n36w 528 1024 [0xa3de4153a5ed054105ded054acbde410347071daf0c0aa032ed32d4a0af6db3ae3c9bfe34e2158d05f8b1a0a6e3a3de4150c677dd7cba2951220c3b5e4150177,0x17b65063c853ec9fbc87af0c0ab20b43d32d053ac7829f0e8f6829d4ffbda07518f20bff63c82aff4dfed7b65065d7b8f51e3c2caf60bdcbdb282b1ae5a8429d,0x854125def254121df0720a88fbda0c9f4cb417d682fc52b2f792a074ef79064a06cef790540a9d22dbaf8e8af5a842a046ed7b2a10c6a10a8113b5e842a03eed,0x182d0f5a0c9f5a87969c429d66414458d053bf147bc8298aef6829d4ffbda0a7517de25054209def20a835bbd89417d681d463c82aff4bda0a829bbda])
def n36d7_2:=F Wd 512 (Y n36w 528 1024 [0x163c853ecbaf71ea2992cbac4f1e6c1f8c4d1e3ccf3af5e5c9f8fb3f3058c16279e7f72fbfcbcc7bf30733fcb595d720e50f20e4e23d786055975ee3d4517e891,0x10b9dad0540addaf20a8153b6ebe3a2bd6a10ac681d47b41511f0a1db75ee3d457af26fc2b1a0a751ef20a8233bcc80b4152b213bb5a0a8133b5e4143ef7b650,0xbc829b0e8f79054319de65ee197905673ef72f4217d78288a2fbde4151e2f7942118f21ff63c82ff4bde54121f1f6bc82a060ed7942142f76bbfe4151ef20af1,0x5e4df8540c9db760bdec17a8a64fde5ec17b97b654218cffcbcdf5c7937e158f20a22c])
def n36d7_3:=F Wd 512 (Y n36w 528 1024 [0x5ee3d478f0b2a16197cbbfee3db3c79bebdc8bdc82f72f6ca8431e6fa0a8f794218f2842196ef7904ffbde4117def21ebc82a3c5ef284274868ed792b2e10337,0x558f20a22c682fc58f20a6c3a3de4150c677997905ffbccbc82afbde4151e3596bc953fe1e3b5e50840dddaf2e3ca10a81abb5e50837ddf75ef5ea3ebc2ca65d,0xabde429f63c83258f0c0ab1e417e28f79041fdded4e417a51f6bc82a084ed79be82a082ed7937e1504076996a5057bdb2a10c67fe79f7b979beb8f26ff8d388,0x2f20a743a0a2ed682a09eed79054131daf20a8253b4d2c60b132f96e73f2d4e5ebcb92ac7949f47bc953fef792a2f890ed6a721c9])
def n36d7_4:=F Wd 512 (Y n36w 528 1024 [0x2158f2841d47b1390563c81dffbde417697b1fe5c7942158f20758f20a22bef7971e508578f4b5e41506576e415169191daf20a8293b589e4cbcb9942150517,0xa0e0ed790f5e181541bddaf20a1f1b1daf20a835bb5e50851a5dac4a9e31fe5eb5394215ed4a075ef20a1f7bc8288bdeefa0c77f62cff62db8762db67cb8f271,0x1414f576301c829dee8fc82a7fdf90545f5a5af20a1f209db75f2eb53bd7cb53a8a6645a9cbd7942107f76bc9507d76bc82a3f20a8b48f0ed77fc82a0eced7905,0xbc9508776bc82a10cedbaf71ea2bd7926afe99cb9942158f20a783a3f20a9ff215daf20a8423b60f305e418672e6508566])
def n36d7_5:=F Wd 512 (Y n36w 528 1024 [0x2c7929c0e8fbaf71ea2bd7c5de410bb77bc82a15aef790525ddef20a84abafb5ed941975ee3d478f0b2958f20a751e2d7942108c76b3fa0a845bb5e414450897,0xbc82a12aedba65ef4cbd4531e5c9fd9fbc832ebdc7a8ae4abccbc829d79978293efbaf71ea2a9f63ccff19ff97d9f72dad75c79c47af215fab1e40bf63c94e37,0xb5e414a576bddf4158f205fa7fdaf20a850bb6ebdc7a8af59ff9054da5acfe82a13ced7905426ddaf20a84cbb5e415098769979057b12c5b88f971e842a12ced,0x854311daf37d0530ddaf2842178ede7df2c7f97af284339f790563c87af20a2285dbb5e4150b276e508542b9daf20a856bb5a842a154ed6a10a854bb5e414a77,0x5dff2])
def n36d7_6:=F Wd 512 (Y n36w 528 1024 [0x16bccfae3c9c42a1a0ed792a19ced794214cc76bca10a65bb5e4150ca76bc82a18eed790e4abd89c82b1e414ea18ced32c4ee3cdf415ef20a1f7bc82fc4c47,0x179064b2ebdc7a8af5e496bfac4f2f33e82b1e40bf63414efc5ef20a6dbbde414d977bc829d361d1af28429aaed79be82bde4143ef7905f89a8ed67fe4150d37,0x17bdb281ecef79053d5def20a73bbeebdc7a8a50fbde414e477bc94e377bc853ecbaf71ea2bd79282febc9387f4d39732842b1e414e88bf9f790563c82889c2ef,0x4cbcbd7943ebc9c417ef67f414fd77cfde5ec17b97b654218cffcbcdf5c7937fc6a543c69c429d7bc829f2ef62771b9af971e8429f0ef67f4149f])
def n36d7_7:=F Wd 512 (Y n36w 528 1024 [0x118163c87af0c0a1eec79218ec799f5c7938864abde6fa0a82bbde4150477dd6a77ad4ea299916a72f5e508409def284202ef7905401df75ef5ea298f24b5cbf4,0xfaf1278c4f2cffcc17b9799175c7a171f5e4a73faeffcb1ff2cfe94d7f5dfd298e18cff62db67c87258f208cbb1a8422eec790afd8c4f2dd07dc6e83e5c7a1,0xbcd73a6ffd6258b76df2565fd79727e3ecec5ba8fb96d7bf2f77fcb639f96c6bf2f306fcbcbebf2f2e8fcbc815c792bcfc792b6f0faf254dfd6252a4febc9517,0x997b9798b759df8f2c6ebd792bcfeb775f2575fd7d9f2571fd792b6feb12c5bb8fb9])
def n36d7_8:=F Wd 512 (Y n36w 528 1024 [0x1db3c6a7932f77f8f77fc798f7e33f9278f312fc7a596ff1e619f8f306fc79817e3cbebf1e5e1f8f318ebbbf1e5d1f8f207865e5a9f865e67f86405e5a1d054,0x3cb761f96ebbf2d8b12eb3f2dd47e6080996c5bc4ec5bc0e7ff2dca7e79f63fe5b84fcb701f982db87e6080996db3ee3cd8bf0cb13cbbff2c7fcb3fcb3c77f,0x537ec77fd47975e6fa85975ee3d452a4ecbaf71ea3c79a174e2c63fc938763c9c52d763cb93ae0feb12e43f1b8cfc7c9c05ef701e7c067ec4f305dff932dd97,0x17a8f1e695d2baecbaf71ea3c79a47])
def n36d7_9:=F Wd 512 (Y n36w 528 1024 [0x3c77fe59ffcb721f963fe59ff51f5dff0b3ebccf3fb75ee3d478f0b2dff6ebdc79a97e3d45857f6ebdc79a87e3d457774cbaf71ea3c79a674afbb2ebc95d754,0x53876313cb1fe5ebca114fbde508455def33ebd7943ebc9c4325ef28420eefbac4a9f6eb3ffb75dff975f2de373ff975b90fcbac7fc6dbbf2eb3fef58953c67f,0x214de76bca10a6bbb6ebdc7a8f1e1676542f627977fdb3ec17bbfebdb2dff60bcbbbfaf336eb3ba66476cf1e641f8d8bdb2c6ba843de508485df75ef5ea298f2,0x182f96e73e4143ed32f20c790e4abde4143e22d794214df76bca1])
def n36d7_10:=F Wd 512 (Y n36w 528 1024 [0x1ba65a9cc32d4ea29e658953eb72df93f6a7865b90fc32c7f930cbc95270f6254f1b8afcb1fe4392ad32d4a0a75af20a733b6ebdebd4530d2f20a1f])
def n36d7:=(((n36d7_0 ++ n36d7_1) ++ (n36d7_2 ++ (n36d7_3 ++ n36d7_4))) ++ ((n36d7_5 ++ (n36d7_6 ++ n36d7_7)) ++ (n36d7_8 ++ (n36d7_9 ++ n36d7_10))))
def n36x7:=(I 320 (I 128 (I 64 (B n36d7_0) (B n36d7_1)) (I 64 (B n36d7_2) (I 64 (B n36d7_3) (B n36d7_4)))) (I 192 (I 64 (B n36d7_5) (I 64 (B n36d7_6) (B n36d7_7))) (I 64 (B n36d7_8) (I 64 (B n36d7_9) (B n36d7_10)))))
def n36d8_0:=F Wd 512 (Y n36w 528 1024 [0x55122f79054bfdef20a80c380ced79054009daf334e831e508547bc82a2f802ed6a720af6272e3ca10a8f7905ffbde4157def20a88fbde415122f79054bfc007,0x16bc9500976bc82a010ed7b9789282a00eedbaf71ea2bd6258b53b97a59e5e24ae3c94d70ac79053ac790527d1ef20a8bef7905422ddef20a9597bc82a63ef790,0x7932f2e3ca10a8f79054ffbde41517ded05448bda0a97f830ed7905055daf20a8a4b5e41500e76b62c4e41500c76bc82a016ed7942151ef20a8bef682a2440a7,0x7d790e4ab1a0a751ef20a86a3bde4150c477bc82a7fdef20a8bef79054209def20a83b3bde4153a5ed054acdfed7971e50854071daf20a80d3b6ebdc7a8af5a9,0x5e508])
def n36d8_1:=F Wd 512 (Y n36w 528 1024 [0x2bef6039054209def20a83b3bde4153a5ef20a88fbda0a9597bc82a05ae916be5e41502376bc82a040ed7905407ddb75ee3d457af24b1fd6279820265e4152ff,0x1627982c722030404cbdcbccd3f2f1279799f5c7943c79388f5e4393ebc832558f205fb1a0a758f20bf147bc82a1a8ef79054341def20a8623bde4153fef79054,0x8547bc82a7fdef72f20a8bef7904e9c7daf2842a05ced7942151ef20abe16bb5e41502976be5e4150287699017905409ddaf20c965d7b8f515ebc92d7f4d2f9,0x5e41503876bcbd794218f2842a068ed82f20cbaf71ea2bd7893c32f2e3ca1])
def n36d8_2:=F Wd 512 (Y n36w 528 1024 [0x2d4e43d790e4aa3de4150d477bc82a188ef79054ffbde41517def20a8413bde4153a51f6bc82a086ed79421504176b53c997971e508547bc82a7fdef20a8bf59,0x16a720af6272e3ca10ac7903a8f7905ffbde4157fa5af20a828bb4d202f20a824bb5e4a8243b5e41504776990179054119db75ee3d457a6901820265b16e73b1,0xb5e41508576b6390545a5a6962c4e5c79421508276be5a9c820feed79421507e76bc82a0f2ed790541dddb75ee3d457af2842a0eced79421507576bc828d2ed,0x17a595c7943c7929ae158f20a82bb1e414eb1ee5e4149f63c8288b1e414e1747bc87af20a85dbafb5e5c7942151e2d79421508b7])
def n36d8_3:=F Wd 512 (Y n36w 528 1024 [0x1c82a0aec79053ac790527d3fed6c589c82a6d2d79054269daf20a84b3b4cbdc7892831e4392af790a7d975ee3d457af24e1fd3480e44079f6c58962c7f90545f,0xb5e4150b776bc82a166ed790542b9dad0542a5daf20a8533b5e4150a476bc82a146ed32f20c790e4abeebdc7a8af5e49d3fac4ee5e96571e50f1e4a6b8563,0x10af6272e3ca10a86a3b589c82a1a6ed7942150cf76bc82998ed79054319daf20a62bb4cbdc789282bd89cb8f2842a188ed7942150c376bc82176ed7942150b97,0x17a8af5e24f0cbcb8f284293ef794214f677bc8287def20a22f7905379def20bf17bc829b8ef7905369def20a6c3bde414d7746bc829aaed32f2])
def n36d8_4:=F Wd 512 (Y n36w 528 1024 [0x17b8f218163c8216ec790425d5f05e41975ee3d457af2842a0aef7cb5390409def205fbe0bc831a9e4cbcb8f28429d7bc829f4ef79053e1def334e832ebc949f4,0x927979bea1f5e4a93faf2541fd7938fac4f265e5c7942a6bfaf2854c70cbaf71ea2bd6272e3ca11c963c8248ec79048dd8f208fbb1e411d763c8234ec6822eec,0xbcb13f1e585d7a6901792befebc95d7f4c80bc9bff5e4acbfaf2561fd792aefee45ee64589a40722030404cb62c4b177f62dce762d4ee5e9679799a7e5ed9e5e,0xbcb3bf1e595f8f2c8fc])
def n36d8_5:=F Wd 512 ((U 1024 51 [0x1e56c987811e56ca05795b262985811e56c984811e56c97e811e56c97c811e56c97b811e56c979811e56c977811e56c975811e56c972811e56c9695812b418d6,0x205795b36ca04795af811f4795b26ba04795ad811fd79605795de815f4795b26b204795b266604795b265e04795b2656047958e811fd795b262a04795b262204,0x1e679605795e1815f781df4795de815e576a05795d9815e5819e5779d3815fa795c9815e572205795c5815e570e05795bf815e56fa05795bd815e56e205795b6,0x795b25ca03795de72604795b3811fd7de057da057fe067fa067ee067e6067da067d6067ce067ca067c2067ba067b6067b2067ae067aa067a6067a20679e06]).take 203)
def n36d8_6:=F Wd 512 (Y n36w 528 1024 [0x17bc8325efe3e47934b1c8dde6ec1e6e997cbac4f2eb739f975a9de9a58e458c16265f2c4f2dce7e5a9d47dbaf71ea2cd3fb75ee3d44929975ee3d478f0b2a154,0x996a720f6a721c956bc8287daf20a6f3b5e414d776bdb298f6ca843de429f])
def n36d8:=((n36d8_0 ++ (n36d8_1 ++ n36d8_2)) ++ ((n36d8_3 ++ n36d8_4) ++ (n36d8_5 ++ n36d8_6)))
def n36x8:=(I 192 (I 64 (B n36d8_0) (I 64 (B n36d8_1) (B n36d8_2))) (I 128 (I 64 (B n36d8_3) (B n36d8_4)) (I 64 (B n36d8_5) (B n36d8_6))))
def n36d9:=F Wd 512 (Y n36w 528 1024 [0x720a83f3b5e41507676bc82a74b5e41511f6bc82a565af20a98fb5e41502d76bc82a245af20a97fb5e41501876bc82a014ed79054019daf20a800bb5e4150007,0x17892bd7943ebc94d70c790e4abde4150577bc829d7bc8293e8d79054351daf20a867bb5e4150c476bc82a172ed79054ffb5e41517daf20a845bb5e41508276b,0x375ef5ea29869639163058997cb13cb739f96a771e9678f334fc])
def n36x9:=(B n36d9)
def n36d10:=F Wd 512 ((U 512 56 [0x3cbb2b04ae0cd6]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 11:=by
  have f4:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 3) rfl rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 2 512 []) (by decide +kernel))
  have e4 : 5 = n36d4.length:=by decide +kernel
  have f5:=S n36cfg (nx:=n36x4) q4 e4 rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 1024 51 [0xcb2c4c6328c5308c224892324b12c4b12c405800887f4c47f0c8208b52d4a52948c230b92f4bc204bb204727f1ff7f8c8530c81c8c47f4ad222002c0ad294a6,0x8f23a0009dfd7f0c8518a6294c8294ad294a6298c7298c230892248c5314a6314a6015fe7f9ff330c832cad]) (by decide +kernel))
  have e5 : 32 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(A (A (f6 n36d6_0 (G 1164 n36g (Y n36j 508 2048 [0x34349e87431fe7243d0c68a1a4eda2237d1446da00c14877b683fd8146cf580d617faeac06bfe45bbe7ac8afc6cf1b3be8a367aeb01ac2ff5dabff5ac7e7af5a,0x3118e88778e89b43689405b4389712624c4aa02da1b4368d7b8ceb9d73ae751deda1b420bc6d19d5b4368a3a52d2950df44487243d0e7f9d2749c90f9a288e23,0x2580e3cd74627d635d02f28a6f701dc05faf2b701af6fafaf5f4f9543a1bf66a7830567c241209294b24c095601c0e070381c08482581091e93d806237d1214c,0x1d8fee6202863077d688778ef3198d567559cc663319fdc3198cc663d74158269f5130984c631318c4dc808ef7fe3f98556227eba3901ae83be73eaba1fae8ae8,0x12e36ae70015314109632e9ffc1c050b644711c47491757574ffe2eaeb2cecb3aeaeaeaeeba3389904e0984c265d132e89a236d03e6db44511151157ed4edb7f,0xc47490d67de100e211cdd3ff8843100e202c41182641f9468ba49fccfe67a2118cfee09b2886fb293f7f3e510990764977ed762c076ccb01e79ae8da8d5eb47d,0x12aac969cec9a9cec917945da03c96bcbbff5dd1f4bd174eb0ec396754ee9d3a74e9d53bb8800e0d29722e59eaddedea6fba374fa9016215cdd2f97201c7be75d,0x724c91ff9ffa7eb3f52aa555b44555939272d92c964a04c])) (by decide +kernel)) (f6 n36d6_1 (G 1164 n36g (Y n36j 508 2048 [0xd2212489d6540b8dbcb48a6e6d22a459252cf9e493dc1aa827eb4b3d5add9eec925a59f2473e709502120927184825506070381c0951a2c0e07039242a0c91b,0x311bff0ef7fe2aa5565012aae25c4989312a809552aa5575f3ac479d73af2f3a9552aa554aaa12c2ab9d46fed03b1aa3ac81ef9b9a81b102e0b9249ddf2a06c,0x14199285cd03929d0a4c30290a5fd8629618a072e684e65325fd964bffdf6f8304a74f94ea316a07ca8c58c56f83077d3a74e9d36eb67fba6f74e8aabff213c,0x195016427284e4f59642684e4f52a19c514535d056218cc4067b904e099ecebddf2a0dc950be201cde303683706dd4118260467ff0b51364f59208c952e2e26,0x2babb11aea0fc5d5d5d88e926bef0ba83f108e429c083b258473d4ffe3ce25c49202480b89712e25e712e25c4b898be7712e25c4b89950de433a9a0559d567,0x94514269700ef5ddd88e2388e922eaeaea10c])) (by decide +kernel))) (A (f6 n36d6_2 (G 1164 n36g (Y n36j 508 2048 [0x1a4d24b5a5beba0738338ea4d25bdbea07dea9f66fb53cd2796f2ab4f21734e0084b54a99701fdc43399d082310ae4a26130510510513d1893122695465fde0,0x506e472d08e4b8ffd65c7fff8c63a2397783db8e7aa0ccdd88dfa9faa9dfaadaff8eac3b004ba17c51f693f2cec40e1dba00282b10b60e028270bdd33d3f1d49,0x12b5ccc51456bbe57ebdef93e84153bf5314e487a77eaa77eab6bffaabc71cc5134f5a2629da6a76a45c75549293d2a76daaa024f561d1d2c7631dbf5adb8e7a5,0xd6bcfce2e88be59e9674378372cf90d625bd9bc0cdff0c80f061bb686b33a29a17629457af038a])) (by decide +kernel)) (f6 n36d6_3 (U 1024 51 [0x50088d2400200a1b23402004010d40a02c6e02c0b0144402c0b0280a010040100402035108081180a020082ccb3010040b4460100401004014440100401004,0x51100401056010041540201444010040100429ca72b4d12b4ad008020380e038d0308c20f443248922489223c9223c922489209dfd09c92248922489224402,0x13803a1a7b85009c560080b39597500270382703a17]) (by decide +kernel))))
  have e6 : 212 = n36d6.length:=by decide +kernel
  have f7:=S n36cfg (nx:=n36x6) q6 e6 rfl
  have q7 : L n36T 7 n36d7:=(A (A (A (f7 n36d7_0 (Y n36h 508 1024 [0x12c287755d4ff22d21269e9871c9e942035f0f68531ffb65c8a2639199bf872b11147bc622d919111115917c97868e48bccccccf6e622d9999999dad10881ac5,0x2052f3ad44221bdf18000b1667ee0defc606667c6666fccccf8ed633d6bb8f88dfd395888a3222d99111115ae0946a10e57028cb6644444659622222e22cf245,0x122228c88b66444570b87e2e4ae143fdb4a80189500522e3f91537bb2a08cb2a0c7f2e3f18fe666733a7206be3be3f9f1fda1b3435fe3837bfe706f223d99dac0,0x999efb7bdd8bd9ecf7bf706fdf6f711bdec8b8c488cccccccf7bf706fdd08bd917b884429488b85c2e1b8a56b16f6676b03ff7bb844cc5b5ab0adc09ae0445b3,0x1b4dada06d6b035d753f302850e81ebae1eba835d7597526b4d69a9faebaebaeb3aeb435d75b85c2e1b8bd70eeb85c0fbf960f5c37178fdad33ad5c3ae1703f70,0x49945bf908f23ab545fb53d5c593dddddd89d3d9d77777bbb1dd267e001e089df97ea1676b5b5b5ad7ec3109dad876b52d4b6b6a612dac1496b5adab5ad6d6d6,0x993002a2dfade41bc5ea60e7bbba9ee8ac1ebfff7eed1a7a6eeed16dbb2eb7636dbda2ba666666671899cf67d9991104a33943195c7379f1cec7333da52c5917,0xdba3f088b5a36a93e83410000fdc443b803102b1510c6e0c62358222228b68d4ba8b740ac45ad0466466667a6151533b978983580cc8a8a033e53cc1c62a7c74,0xa1ae86bcbe5fe63973325324bacceb2cb057777794f3c28505165d42ea672763b19c999999999dac67ad5c3f03398887755111130fe21115f1e91111368d4ba8,0x1d60f3ca661486705737733cf0c180740c36ba8dbf5d753f3376eee740f5d70f5d675d7597526aefabbea7ebaebaebae6bad0d75d4285ba456eddbcb28dbe5965,0xebaebae6bad4afaebacccaabc1c755e5d659d50d7435e5f245e578b399cc931b7cd0999d75bf057977a60ef3332142ccebacea1753c3333333c0a170ccf0f533,0x3ae3ff5d759d5dcf577d5dddf53d75d75d75d75cd75d83aebaeba9df97ea166ee67abbebadf771884f5d70f5d46dfac207d75d6984baea149aeaefaeb5aeb6,0x236f77beefad3beaefabbbbd9dcf31dddde2cdddde83b8dbdddddddddbdf23bbbcb2eeeeefaebabbeaefad3bbbbbeaefad9df5d4e5d75d65f1427aeb87aea36f,0x46dfab76e499941bc1bdde5de0aeeeee79e217eb3ad010bc12798eeef089cdddde0aeeeeeefabbeaeeee248b7c2bb91ddde983bcb2f9785a2f77777777777777,0x723762cddb333332732732cfff337b3ff098424a4f34a4838f29092e666415f2cffbf7ecffbf7efdf94849733273333333333333333333330f24ccf5d6666675,0x18839a143c41ccfe2110854f10884422110885ad369cfc40fc4427cf9fee36a1887440fe9ea7091f6197ba71108d039b179eeeeeeec6cba7c5fb60a7fc8adb,0xeb7765c0ee909bbadd8b62bec5d8ae618399cd8bf17b99cc003996f850ee673399cce67352675beba96f5bd6f733988e65bdccb7b996f882cb800fc6f84cfc6f,0x27bafdfbfd387f05a7b99ba0dddd9b6ecbadded26c6db6d63d19e7d8ae7ae37eaaf3eb5acd6b45a323f47a9697ad109ad6b5aeb76da7ec53d71bf47a7a7eb721,0xacbbf7efbaf25f1a183c97c67f25d17a2f92f25e4bc9792f25ed6c884fc973f359cf9f3fdc5d4325fa4b9f33883892f100c6c638dd88888838b05afe49177775,0x13d1faab8fad6a75ad6ea365c0eb4426b5ad4027ecb85cfd978c00e363634327c6c6003196f860f8d8d8d8d8d8c782b7d2475bd6f5bf1b1898cb7e32df8cb7c97,0x77b2b5a37316d6ac2bb26dd36444645b2d91911146560454bc8a22e2e89448bb965622b4679fd96457f4dc8744447919194b4b222108b447a88b58fecb3d3afa,0x1dee9877bddadb31742]) (by decide +kernel)) (f7 n36d7_1 (Y n36h 508 1024 [0x279e79f9b3cf7c51de79e7e1e7853c001de3bde914ff94279e79e609e79e3bcf3f09e7e1e79e79a8779e79e43cf2dd4f74b4f733741bbbb36dd975bbdb9b1b6d,0xc75d4478a82a0d30d30ef7486cf8d4dee98c0050618d4a529869877ba399cd4a39800a3f2173529488007a8b8d047400f73f63bf8ff9e7ecfa813cf3c779e7e1,0x3bdee34def7bdedfef74c3d4dee9bdef7bd8c3b6001ca1dc77bdef7ee0a8764dee1c3ee9bded04365760880fd04777bdec00306a04c1304c1a8121294a50d46a,0x3a7a9c3c7dd77741821351eeeeeeeec4be7356e96e916eef043dbe0b77bbb45d7765d77636363dbf7538eeeeeb99cdba7a7b1db0d7749aeeeef76e909bb1b1b4,0x10021f3e0852a95b2bad41d7af5eb2109ad2bad6f5bcc1a81c10c4074ac447382706377c3e74a83677ea7d84bc43fddb381f7488b77776952dddddddd8980fbd,0x142bebbbb2e077484dd8dd6916eee9f5025a7e9075ddd965dd21376375a046f808f109f121c978804aee203bfd0908da4d306a04c1307043109d2a95351a92a95,0x2a99659f6eb2ffdf386c3f0efc3a20a5e86e233eeee916e96ef5ff6fdddd0ebba4d77636375228f33cfa81a079111e4652d2c888422c25a2d4fddd74f304f4fd,0x3b1121c8272ee68adeb7b7b15dbb77339b21907339a243b99bb99cce67344a773399cce6a51cce6ca343e7aea8b7ca339b28d0a1dccb2dcce67339a243d82a6e,0x1d3d3d8ed86bba4d777777b777bb749bb1b1ae67337115bb7dee31fffff8c5cce68c631281884f18b728189408c0a062e6a1ad6fd4f71deeeee96ef77749ba4dd,0x96eeeeceeeeee3bdddd4f74b4f77b1d26eee875dd26bbb1b1b4dddd4f76918e9e9ed3777436dd26b763a4d8db6ea7c4a758b4373709c4854fda9c777775cce6d,0xddfb26def7ee0bf7a1dfb937efbde2e786eefdef7bdef7b3077b26def7ee0bcfd0ec04d9e0dc507de0849b26f78bd37b06c1bd96c77bba45bbb4abfd56cbdddd,0x13e66667085c38be13cfc38670ce12613976ae7b573cf3cf3e4f93ce5cf21f84fc27ef7b9dee77bdfbc9f3b01367837bdfb731364dedcd4dec1b06f7b0bbdc507,0x2148b267de7dcf93fdf6aa77ee79fefb39726c93272f84f3f0ec2e1de19c2ab09309cb9e79e7ecfd9fa2cf93ce5cf21f84fc279e1664f9999999921cb90e5e4f,0x61bdf8c20a000101018005798060d03014001e0000a0000c9098012600379400de0400280a0240007300000162414119df4944e503a120a9204702a11663fbf,0xd0301451479e514515ee53242651526514de528ade0428aa17952d1ca928a2a42f28a2aca983a2f93793f8d0e2b13333389980079f18999999c4cc6113b6f877,0x2b2ffdf3bf0cc876f61f877e0b2cff4e2733333899980f3f1b18cccccce0fccccd466667860301e1980079f8c6a33333333332bdca28a2a03ee666579bdcc1,0x203c99658273380200803d978d8d8d151f1b1801c68a4f8d8d8da6d3636363635298d8c783199cf0f9c01ecbc62886183e32cbc6c6c6c69c8f8d161e293c567,0xc4c5bfd4cb79e0e31efc3149e2d385208efc68e345c7a00e25d6f5bd6fd986d99ef1b666666671333333333338b0f1000f2842fdf75dfc565c21d8d179c066a,0x62d3ec88888a6f8acf422d96916911116c4888ac462e18e32d22f65e30c16f2d9119911451464ff78c45b232329288951445dc458b931171420598401208efc6,0x9f10031b1a318c694393183af42c7ff58ef20efd6c7ff1b1a3af1b58c318823bf1a398d189dfce0c52b7790477a37c60735053a45d660d40e32e94399945147b,0xe9b4c60e9a033e9b4da6d3698c57dee3a68c667d3474d8d18dcbe9ae5f4d1a54f109f4c62bc7457004010a142f9a6fd369a6f898a8dfa2bc63191e2782f]) (by decide +kernel))) (A (f7 n36d7_2 (Y n36h 508 1024 [0x2664219f441808f3c8f2228f33cbcc78efc7fe1e3fe79111e4646440a584b0919e79e679e799e001f98f1df8ffc2679e7d2e73cf3e53cf3ccf33c9e63f09f84f,0x9ab190431356b351a8d46a353e2eb8eb182563a2f93792137934708c8dfa2f1cc9bc909bea13de0998a66661831999999cdf8d8c666713b0d4cc818f5d33dee,0x1242333c418c6ac68a8e482086214d414d46a354607351a8d4f8a484647864f481c11890590be6bc18a37c7345f26f2426fd176f86a000d4f8a79e6a354626ac6,0x11de3bcc1304ce38da2f8d86be1af1d17ccd17d17d17d17d178832be1835026483fc3314ccccce94333ca0533a1ee9999dad86a351a8d4f8a79a9fcd479a8d51,0x731fff173333238d1c6cfc5fc5cc3170c53de629ef3170c5fc531718c5c63172388de62a3798b9f8a62bffe298a8df8c62a37c4c5314c5314c58c72bc745e31,0x13cfac0fe63cfc27bb9e6298b3be26a35697d2f37cdf7e84df37e3634ef842318cefa1333be667789fe413fe77cf74ef21091ee84210eccccfc5cccfc5cfc5,0x48c8cb8ff84ae45589c5824584b0919e79e679e79e600198278ef33dfcf3cfdab4fa9e7eba79fa79f10679e799e79e6780f3f31f0133cf3e4f3f53cf5a5cf8ff,0x9fe633cf3eb039e79e43cf3ccf33e5f31f84fc2780079e679e799e799d409e3be9714f3ccfc3cf3cf33cf3cf3cfc2479110088f3ccf28f21609e4122c3cb0f,0x1d972823a199999d2866737d231333a1e99ee86c7a268ed591e2664219d2d63011e791e4451e6794de785ac4e79111e464652852c25848cf3cf33cf3ccf000e6f,0x1d64c0a02802d91199114514651a1f660d088b6470608a4c8a6c44ab444dc548ac33931150ac45b2229bf7123332228a28c8b6572f1222108b48f743a9110a22,0xdad68c408786f8d4f0de62e001ad63635ac67bb1111bc356cfc061e03f00fe783799b26351ab18079e0de5374355318079e0a63531b60d83580d4000000d78c0,0xe1fad6bad6ba7cee04f21f875a3f95000fda8cfa0e5742850bd97a6d36318b998d8d1b1f1b4ffac60031b1ad8c7f1ac7838c7075e3031818daf1b1a237133b00,0x39bdef7eeffbde6f01b3c87ec18db26efe36f71c1e9bdef7b06c0006b5b3fdcf86f3cf0bad1fad1e47ecb5a33e4fa59e43f0968fc3f0fd6a1bcf000fecbd68cf,0x1de31364def1a9bd8360def7a6d36cf84841e63c07c2420f31e08ef4d1d36e38d1c6880f89e0de9a9ba635318079e0a471a34c6d83608822000000210940501b,0x2ff98ff9984cc1de3bcf3c7790779077e1cc2ff84f3f0e1bf86fe12611ded5cfc3cf3cf3dab9ed5cff30ef3c843f09f84fdef79bde6f7bf77f3f36026cf06c90,0x3ad5b884e222b7742199ef1b9fdcfc3fdf799bf73cff7de66c83bc83bf09e7e1de61de1bf86fe12611de79e79fb3f67e8b3f459fe61de79087e13f09e7e661e4,0x1fc528b308f2bc4cafc5fc5288c5c23314f799462fe2947bcc5898a5bd9198bb328c5d95b317662ecc5d98a62e72b1c9f33331ff1b188b7b332cb1602d9b33b6,0x71b1a2220a60a0113b16db6b568247695a374b4b77bbddd22dddb0dd65fbaeef6f4763bb11b1d100b7446e916e96eef7777748b971431f608cc8b0ac288f0a7f,0x188a166016cc2594cac7e794caca656532b2f32a14cad98195b3032a6565e654caca656666666666666666666666672658df333332ccccccccccccccc43be9788,0x245e5fdcfdf917900e45c8baaeabf77777117e92fca9bbba208be4321e2bc767c86432190904f201dfbfc87643c57e90cfddd90c8738afd10c86432185f85f90,0x32b2f2f12f13a5ed1c864757097e95175170b1af23abb65f945c57a6efe5c8eae12ea2fd3221cf1635e3c3c807997891af6495c8be425900fdbd231c9a08b917,0x9372e23d3f4cbc4904f257ca6f96827e49ca2e45d45dad2a2ec45e3229e65dd517078770ea1d4b2eb2ea2fddd1468a34ca8ba8ba8ba8bf28be97517eee88517e,0x32e90bfe2b548bff909b4bc1a9f14d46a55d570a2ba2a6ad908e6a22e2a66ac3382001a8d46ad4f3f5ddbf5ef35457c78351aa63e393945f976b4f2ec1665dd,0x75838eabffffffffbbfffff81c0cbfff33336afffffffffffffaaeabeeaaeabaaeabaaea7faaeabf2afcabaaeabf73f90cfdddd1cabc7b487777ff7ffff55fff,0x1a2cbba4e5c7ffffaaeabaaeabf99578fceabfffffaae66abd2c8be1ff28a3322d172e9096597037fc8428153ff5]) (by decide +kernel)) (A (f7 n36d7_3 (Y n36h 508 1024 [0x3ba445bbddeeed175dd975dd8d920f18be9e1239e28b2f6ddfbcbb62f4596473f76fdee97de938fba88a48d33d3d7faff77753ddda2eeb2eebb1bb11bda4dee8,0x6483f4987eedfbdd2fbd271f7511765e08a20a0888b65b2d28da2ea452944505d05dc5a7a9ee9c6c6eeb05a7bf97ddeeed175dd975dd8dede8dedec2fdedd222,0x1df6f15156e229e1177c4772ed6ee5d854548bb715157fdbfb7bf15156e22b76f2d15bd1651165a2f6f928f249dbc907e92cfcdc45ede462337c5cf023445165,0x3fffffba909ae2fb2e468afcf046d97255e0a371f97822f1b1aef279dde2358822dc6eeec9c788e930f1ba2a64445b28c888888b93722edf795c5455baaf2e90,0x3b222dddeeffeef7777bf7d77afbca078dc74476fdefbb7efb7f6f255d572fcbc507dddfb7ff97bbc5455bb7bffb7ff5b859759756ede3a38b4869028ef71ddd,0x4884144511753dd3dd74f4cbeca07d6543aeeeec46935bb7822dd2ddd2ddeef68baeeeec46934451162157dc47e5e3635de2357755e2088a0a37111d11dd05b,0x1c0c4b1812dec8a8baca517bebbd4b4f44ffeef68baecbae929ff051b897c3bc6bb11a52ca52ef72eb2cbaecb2ecb2c4b12ea4519111b72888b65b2322a5c9e7,0x2abaae52ef74b3a5ca72d2e972d2e966a7fa9fe66ca8759436b7ff5bffa9e9edffdbffb2d1758c0c1c6063030ef1aec469e065397032e075bff7ff5dbff7ff65,0x3b3b10de0561fc76f888771162228b0ef2c3bc444457e7823411a5a29457beca2dec9b947286288cc84ff9ecca55d572895755cbabef74b3a589ff3295755ca2,0x198b5a5b12d6b58ad5ad6b4dad7ed6b6e9696ef77bba45bba41dd65dd7762377b789b1d9995532abaafbb778a94c944008eccedb5ab6eee770af5add32a856ef,0x4d47ef1d762e55495f29be4ef0df1107bb07111114c6c6e563958885176b4a8bb6c75caadcc15fa4c5127a6ecaaff7c6873d225f055ad6bf62ad4b52d7e2d6,0x1c3ff5d9ccf7b06834d4f8a6a354452866ac3dd00353cfd454d44c6aaf7c41a8cce551ce11e6b8d23976b4f2edbb648b2aa87a7bbba9eeeeec6c69ab34d58cb,0xd957e7ec322f4e8733dceeef7ef3105b016eee037bd906db5ab6c9beddaddb8c6ed6eddb74831bfc1162e22311107110ef0df111888888e5637ddbb7ffdfff,0x95867a1119999999eec4e9939d86a6640c7a99f190fb8e2c13c1995b5479cac5085b71b8defdf28c4db88d801b7c5ef436de89add9707b763f6dec9b26d8aec5,0x133970e43393b1eb41835f30c2afed6d758f4f4cccc989b207bb13a199e86c7a268ec4c643c2fe3b1fb19919111147b2622d9008cb4202221e444c442c5d5212,0x10c65434a1a52066e6543376e18a2bdce5e6550bca2af8528af72bdcabe65152651529442b0ab15ad1451525157ca28a3393933339336edca33298de7ee666de5,0x48142cbfccddbcb2ca49685f6d0eb4dca214ddb9d98053332b29ca656532a787866c6f94e594e664cca853b3032b660654ca99532a654cca995330c18ecc0337,0x7dce03ef8bfdfde593fb93dfddbfbcbefb16cc2cc3dfdfdd8dfefefef42ff379adefee57b95ad7bfbf350df915e4572b30a27bfbb1bce64caccbccca99532a4,0x9542ff7f733835cac2ad9ad5f835caf7f72bdfdfdfde7de4fdf1ffee7efefee4f7f7f7965966dfefef42f07bfb95ee51e7fbfb95efee57bfbfbfbcfbc9fbcb67,0x13fdfdf32373e7be7bd0c637f9b2724e5e2f0f32457915ca28ac2a52378fcfffcbffcb7f3285edcac2b3330a2afb7ccf7cf7637c9c9e6437c37933250a14a28ac,0x197445c4429922b11463be44116e22372c50088ec5b6dad5a091da453688f7f728a2bdcaf79f793f778bf73f7f7f7f727bfbcbef8142dff7f7a17fb95ee503dcf,0x122b6b888f4f4e75541b5d9d675d37f13d99dd667587f07b11b0ef1ac461f9e57a07b33bacceafe317efe21fee99911464ff6fdf901ae44fdfeeec805a47b3622,0x40d7]) (by decide +kernel)) (f7 n36d7_4 (Y n36h 508 1024 [0x18f117111443bc37c43fe562223720a0169d8b6db5ab4123b4ad1b3ddd999999c77cb8afcf7767ba671006bdb7db445bbbdddddddddda57763b18dddd2dd9d222,0x27fae170e5f2f97cbe5f2ed63fcbbeebc8e74a318b317c7c1e5cfe7dd2228f776402d23d9b114ba2292e29922b11147dc4445c445b2d91919104a2294a22ee22,0x198cf0a1e20b7c4221dcde5fdd371fa653f5047eeeeeea51bf587e07efbae2bfff17409e35fda86e0defdfbeeba51a633c8074a36827cfacb5167cf9feeb6a1,0xf775bad10a14f1006b044220a5e662110d2ad442d63f10fc38fab50f1bc990c414be1b0fc3bf0317dcb3e0cf506755149e20de20de5eddbf77e1d90c8774d27,0xcc67e8df52c754dd7cfacb0064bc48792e0080200cbfb953774cc7eeee860f25d6f92f25c0198ce00803dda6d377777752800f37115bb78844321903167e2110,0x329fe2eab0e495d9c94a89cdf8f9c1003aca82993c80fb09728dc7cbaa839595d9e9729f793584b339f89321f8fa83af686f5487dd5f7c3e78cea97a683cd47,0x8adc1b98bd062a3c721902132190c8472190c8643c57c86432190998fddd379e3d90b5b2190c875727eeea764321ce2bf138ff2cba78e00725414e1e7780fb0,0x107f936cd7fec989ac13c134cc9344d89b4ab44d6b5854562b3df3a4262efdfbeebfe2e693c827fc5f2cfacb597dc62cc5f768370b8683a0e83a0e83a0e827f41,0x1bc59d578b3aaf16755e2ca479d52fbc59d5dddddcb83ddddd379fbbbbbbbbbbac43f76e0f77777777777777775fbf7db9337c864397a0acb3fdddc570b8150,0xf1be21dad43d10883f88442cc3c422110884422110885287dfc565d86453e0cd47ec8a95eb28f0c1d6f7eb7bf7fb14010066a3bf850eb7adefdfde2c0a79d52f,0x3dcbe5f2fb97cb2dfacbee22fa31596b2d65bfd8babff62ec58f72cbe8ab212604c23671ec63acb8c62b2e318c6310b2e6c3acb881f88772cb8840c7e37ca67,0x719fc6fc2118ce27842942cc2ee88017fb66766d7f52e9d7b773f25a85c4b2eddd080a8adfbe2a2b14aa5622a2b7efdf6f2d85fb095d796c2650f11ba2784ca1,0x5b931337c86435a3ff8b3167ff033fc56d6152b85c0a803fc9b7611f64c4d609e09a6649a26c4da55a26b5ac2a2a62df8ce67bf7e6f9befbaf37cdf1c69c8f1,0xea5d135a4962e1529b13716cb4b488a328ddd900bb488cb66c452e88a4885c4536223be667a7a666711bb13a68e761a999031ea67c643ee38b04f066dd65dbb7,0x7b7484dd8db694644644445b2d919104a2294a22ee228cde45c53b9c88bf83a0d01e2a4d7efdf6e4cdf2190bfa0e833a1dbe822a2bb98510023da4d324db3626,0x99ea7a997d5beb29e06594e5c0cb81d7032ea78177377c0bbe0757777d5df02ef813cd6436b2eb2ebaceb3aeb81d65d5df577d7748b74b77a0ddd9b6ecbadde,0x121209ad13465f465f47bbeb5ad6a35a888b58cbeb5ad68fd4ba32e65cfd645b3fb3fb6aa2188dc6e3700888dee235a18b12356b45a2efdc12095a1e2ef837f7f,0x7df5d5f5aeafd5cfdeb5ad68fd4baeafd5cfd6453dab9ed5f415dc9a77d1fa3f28d0161abc1f04d0bbe9050e9050e8fd61d6b5ad46a084210843c8791df5a778,0x123165622687dcfd68f3f67ee593fbe89af7d9442510ef459e7e8bd6b5ad4effd6f47eb0ea77fea77ffbeb5efb2136421e43c8421084d6896b6b5ad6b7ade8f,0x1288a5288b88a3c45c44445c444445c44467c66a5ccc306ee89ecccc82519ca18caee338f19f199999999991916c88a32152222d96c85608a4c8a6c44ab44570,0x3b332220946728632b8e6f336e7d3c9ccc8c8ccccce073cbc605dc4456d5388a543cbe3bdc4f4bb732a594aeeeedeccc8a783cbf861ddc5c451f76cb64646441,0x3a62ed31116c88c8b71dc74b9b7394a94a0b2fe7887b88b7b33ee0b2fed371716cb64645191048a948a222e894de45d3d1c888c888a48888888f6671899cf67,0x18ef4db8c627a6389ecf4c5698af72b651b9fe57983151d369ba3bdf1f3732ba52bbbb65b2323273fca2f3145c43027884b7a62dec88cc89cff22bcc4511465a6,0x311bbdddddddeddd8ddd2dd9d222d82b6b88a23a0b7ba45c504450445a5c441428597e9b4c17bbbba7d3f2bd3e1f8b3b38b880b136676dad5bb2c0e2984f6eee,0x4b0a965a2305fe284f53d774a2b02711bad5cf3cf60ea7a9d1eba67b278781d68cb6644451d2c8a5e45b23c8c8ca4a2a594a54b2d16e37622388b71111cef2f,0x274b5474ba5d2e9654958515ee57b947254862a9654a552ca94a770b111107d11111b9050088ec5b6dad5a32d3a568288b6519952c882d14a222d91e464654b,0x12bdfdca28cca547ee6552e52a5f7f7a59d2e532a9614aeafefef4b]) (by decide +kernel))))) (A (A (f7 n36d7_5 (Y n36h 508 1024 [0x3a426eeb48f7db5319f9765be2419789db4e9f774b4b77bbddd22dddb0dd65dd7762377b789a46de5c530c40ac441c6452011b11bac1f02b111459488549a09f,0xc16ef77bc786eee875dd26bbb1b622b4457f4f97d1116c8f232969644421168b5d5b4f4ebe8f70e9fb7f5bbb2e077484ddd6916e913afa2dde9fb61addd965d,0x38768a3eb7775a46fb43dedf5bf5bbd5a25f68b3917a2ca4d4dddd954fc61326667c67633d6bf0fc0cccccccfd4b2e7703edeb5f97f1e2b7cd9e1ba45ba44946,0x3addb0d6b47a7b8770eeed1475e1bb8be2fbb3ad9d6dac7ad68f47ad6a967bd43aa30fad6a5d6b47a3d61d61d1eb5a24bf5aeada7ad6b75bb81d5ea1d1e9ee1d,0xb733333ee3333a19d29d42332a00066745019f29e60ee33accfc6743979db47a3d1eb5a0bd6b4568f58758747aa30f2fd6a913cdbf5acd6b5a5e1baeb6dba7ad,0x1e3dfa9eebfd38d8ddd622107a7b1d04377735dd7fd775f8aeec63bb1bbba9eed2803f69c6c6eeb1321e0b777741bbbdbbbbbb1a085b5bd6994eb7820de5fdc30,0x9c6c6eeb17e0c59eee1eed341bbb9aeebfebbb469c57742936ec69ef042fdfcaf95fbae17052ea5cf7f70eaeebf987be2080211eecc3df2cb29efceeee8f1efe,0x3aa44fad689ad68f47ac3ac3a3d4b2fd6b5aeadb866df2fd3d6b5baddfc347a7b8770ee2faddd95beeb4ccce4ccce6b99d28de84400199999d0e9ba9eec847d,0xead6dc5d6b531ad6b031afc0457d6b0e2fad46a75ad6b03ad6a213e1ec770b68556fb58a78377833e888888888e88888888888b58f5866df2f3d68f47ad6bf0,0x1fc2df85c04bd04790cfc25f9bdc1bdc2e170a04f70b842a7b30f2c1eb86e2984225ed66fad6ae1a9d6b54ba5ebf09a43ad6b4b2fad61a5ea5d6b5aa5eb5a77,0x666bccd752f35e6666bcfe1df87297efc14bccccccd79af31af35e35e6ba979aea5e6bcf4ccd79aeaa6bcd78d7e9af1aff84d7b85c2675705570d5c2e170dc5,0x1cd6ad6d19eb47ad7e1a5973b00fad6b4ab5ad116b45ad9eb5ad1eb47ad46b56b7e1a97c4eb5ad1eb5ad61fea1d6a35ad4ef52f3bd4bcccca979952f35e6554d7,0x9146c8a22c5d8bdd01f62f763ba03cb77a45bbdbdba45b1bbcb8dd2ddd9ddddbf7efb7337fdddcdfae170e6fc3abb8b336200476676dad588f49c78bd99d6b37,0x27b363d4ba3b7719908674b5888b74b77a0ddd9b6ecbaddeedd2137636da7bd9ef7ef95f7b88440b60d2d06f677b6d6adb26fb76b641c4113f8338852458e888,0x1d52f44d6b4efab581bf47eb5a8d37d1eb35874fd6b5ad6ea3703a26b5ab688bb155472b1165114c3114382088838c8a46c46eb07c0ac13444199996995000dd2,0x7a24451971508ba845b201191951404529e45c5c54233def7bf706fdec8b7e5b0116837b3bdb6b56d937dbb5b2d69d6b40dfa3f53a1175ad6b45ac2c3a3f47a9,0x189af135f623626bc6b135e26b96f644664fcf665856145ee56ca3c29fc3145984ff7be3e0a6566145984ff7b7e7a5ef99598575fbfc716da998f0c9e37ca4a65,0x18eec46eef7bba7a7bbba9eeed86eb2fdd777b7a3b1dd88dd8a574d4bcef33d3d52fb3a73aaa9afacd7d66bebb3aceba7da5cd4bf4ef52fb33bacd79afac4d783,0xedb77777777717deea1ed8dde5c6ee96ece9111119eecaa9922e893c429799988440b30b7741dc45ec836dad5b884e9b5a774b4b7748b776c37597eebbbdbd1d,0x9e1f3a6e9999eeffbce87a67b45b1ea5d1dac676b1f1f3b19d1673ef518aff3f45978c4b98aff152be5825cb413fba45bbcb82dde837766dbb2eb77bb7484dd8,0x9917ae427ccf7d0ccf75c57da6eed30eadab530bfa5a96a5acfe94e7f426434dd3d3dff7ed377753ddda2eda5dd6ec5b77b782e91b4f8314594f84b9d7213cc2,0xea54003c888b7765e0b7774ffded0c78ddddddddd2d2ddeef7748b7768bb69775bb16ddede2691b4f831ba7fefa19d0f4f7775453b4a7ab1999dbac76b1f0973,0x1a20fa0]) (by decide +kernel)) (A (f7 n36d7_6 (Y n36h 508 1024 [0xece37753d6374cff82dddd3ff7b1bbbbb06671071688b3bc19ff05065401ff106bff7116b4da34ab51615826888883388c6c6388877833fe08a235822d68888,0x4ac7bba9eec367a38fb62d3deedd06eeecdb765d6ef693636da74861defc44b062145f4445927a45ad1111d1439e2001e795f575c0151711d64197b69f3ed127,0xbf1515bf7efb796c2fd84aebcb60781188cdf65f88dd8b9e046ee5f2f97cbe5f72fb97cbe5c199999860c666ff1b18e85a65dc6001ee91ecd8f52e8edc6439,0x3a82beb359d6bad75aea759d46b5d6bad6b522b3333110cef9df110c8acaa9999999554c99ffc46e065e9733ffb97cbe5cc6bf72fa550a8adfbe2a2affb7f6f,0x10411143473e54c3d42a16508ca554c2666736d3a52984fa9b4d9a69bfe133838b53461837f7f305f870cbe25e0be34ff0577f7fd415cf58758751a8d5f82b82f,0x48c466e021e237751828087b97cbe5f72fb1fc8888a3010808488b7421cf96e911114644021010916cb650465362255a221522623e4664451ef1888042021222,0xd88a5d1171108adb9622228c8b6402d23d9b114ba22e22111158c59f22c92b14ec7cb6a2b793ac62edc00a8bb0ae6660ae443dbfb7e44399998ff99992bfe605,0x4f3c147f4e22000cdfd08a083f65caa7ecbc60071b1b1a903e3635287838cb7d1c7c65bf1b1b1b196fc65bf1b1b1b1b196fc62333a0562228f7408b6402d23d9,0x696d5354ecb2cd1681aa69568f5ad6b44d4a440d68f5a22a4530c4531a0e29bb071488888a5b5b36393b1998b47f4a61a52985fbfa63169a854002873be860,0x13c1425060440019d060456b4b47d437e1c3d97ad6b459a2d1fac3a9d1e89aa5eb4447eb4644efa88b5b0f65eb347a3f5875ad6b635ba26b03a33f5ad6a35a86f,0xeef77777777774b767488b776c62e08a2d395f29d78eb20cbc4e2a80e5349f413e2a6674c278023a1c694c2542ca150614a61a61a0c0b457a15000a1cefa180f,0x25b23c8c8ca4a294884445a31622b913faa2d11d3746213b1d8a3dd8dfe79e7a67ba06c7acd1db02643b19d9d73f63c0aa3b1916ed30ef7bdef7b7efb5afd37b,0x9f3b19445b28cc96212888b6479191952c884445abeb2e458a8b447846213d4f5dd28add6ae79e752bea7a9d1eba67b81321e8cf4eb88afa3c93d196cc888a32,0x953a2b4568ad05d0bec03e8ad61d61d2ad1e82e85f3487542fd2ad0443ad1d374ccccf14cf14f14f14f762743d33dd0d8f44d1d8f14c87633b19860df8b3f63e,0x1d6b5ad46a34df4df5add3333dd3288007a47b363d4ba3b7190ccccc306d05b91cc9d8caf7c25146652a3c2655fbe53efc3865e72f54aa5e7a92b34568ad15a9,0xec836dad5a84a75c297e9605a96b4eb5ad68b345a3f58753a3d1354bd6b5a2b868b5bd61d4e8f57f57c89df56b6e68f47eb0eb5ad6c6b744d6075b8ba3d61d61,0xe8377735dd7fd774d5bb1b11bbbbc8b74b77bbd33ff77eeee875dd26bbbb11a5bbbbbd4f778b74f763bb80dddd9b6ecbaddedcdd8d8b699d30d30ee50b4814,0x2a0a83a445bbb4a96ef41bbb36dd975bbddba426eec5b488cf777b26f71defdc458888ddec7740796eec8b777749ba5bbb3bbbbb1a9eeeee8a931eee1ee9c1,0x1dd5ff970b7bf20de2ddfd1ea98fcb7cd47e59ca138318a57598350260982704e0e32e953908a0a82a09a8d4a0931a829c1505415075a83401cc15bd6f99cf8cb,0x14aa826085304c1d3698849ece62b9982a64c2ba6a356e6a2a7bf9e2ba800b7ade008ac5f15af791ff15815d71274f473df3a9ed6eb696fe5db5c48329e6f54e7,0x3a6d344a78e9b4da6d3698c57ea769b457eeae4fa6ed369bb4dda6d369bbbac43c7a823f776c56213c5be9a52eae0fb880f1ed090b2bec6b73eea0bcf08c63c1,0x26743ea1de0de0e31e0ebc6598214c13074da6150005454c13cf9ece62b9982a64c2ba6a356e6a2a7bf9e2ba80070758022b17c56bdf639c560574da6d3001a6,0x1eed311150a9bd99f50888c8b6402322228ca8a40948f2223171717511188ba84462319911800646651306b0199119860c667d14c1299e03bc1d78cb3bc13ebc1,0x69a605014d2e7433c0782986987a94]) (by decide +kernel)) (f7 n36d7_7 (Y n36h 508 1024 [0x709e13cfc384f3f09e0709e197032e1c096c044665ca840032a28253c800000f6e094f04a52cb294a004a72ca603cf0118af42a001439df4301e78292cb2d25,0x1d34ba6294f3e9674b94ca3cf28b4d84b09e7e13a5e13c32d2e5c34b3cc573ccf83ce1a53ccf3cf3ccccc9714f3ce5a28694f032ca729e7e0431e7863c0ca6781,0x2154115156ea0b70addbe9b4c2a2bc42b322a4415dc00a9366766c2ba9742b606e72834c1c0115b75ba5a29479e79e5b3c9b947ca7944665ca84f3cca3cf2a52,0x4fc0997d6b5ad1faa245d59fd9fdb4f8b88dc6e3700888dee235458b4b1ab4747574782345a2d07c18dd2d2dde837748b7768bbacbbaeef6f1348dbb11a468,0x3bdfbb7decb6022d06f677b6d6ac0cdcc776ddbad6d6b5ad6f5bd1fefaeafad757eae7935d5cfa5ef5ad6b47e989175a32fa32fa3ddf5ad6b51ad4445ac4d197,0x64a90c515290a27bfbca72ca494ca94851414295a2fdfdf459aa546510854a424ba126bd99393304c9021936849ad41a1ba484ed287324087b2e562b68f7b333,0x7b7b49bbbb11ba445ba5bbd06eecdb765d6eef6f1349bb16dd4f74f774f63b4d9f6c35dd26bbbbbbbbdbc4d26ec4695efee51466568b3f732a4ac28af72bdca3,0x9389d908c747441e57be667bb049fcc3ab51d5ac631d8ecc47f31389d0c8631d1d111d8eeecac7f3477407c321a1ec769c3eea7b61ba9375ddd3ddddcdddddd,0x1041b820de5eddb96611356f0108086ccecd9bea5d4bedc30a53bb68020c3bbac53f72976fc3aadddcdedd371fbbb8f2bdf333dd6e228ead4756b18c763adc45,0x5b966176c3a7077476633db1b6b56c8642c024c63631e245dbadc4c4d7ef931313135fbf7e82321b0bf60475d190d8256295893bb7f12ef2772fb97dcb4ac5c7,0xeed755751c6da211ba7a7baf77753dddcdd5ff75daeaaead1526dd88ddd2d980fbddd22dddddd9ffddddd3ff62da2eb15bada2eb16ecaf5a2f3c62de316e22b7,0x9376849ba5bba0ddd2ddddd9dd22ddddd9c1ddd8dd06969eceee03777753ddd9db4bbadd6707789bb16ddd2d97cfaf77753ddddaeaaead8dd3d974faf77753dd,0x62222298622860f46ec41e9ab4f65f39ab77753dddd35632f60f7741a7a7a6adddd4f7773757fdd775e32f4549b76362375a83435fecec720a3e4b4a9f89ad41,0x83777753ddd9db4bbadd7491f789a71b6d8b6cd678c5fa7b2e9f17eeeea7bbbb8beba8e36361fc69e80b4f6741bbba9dfdd777676d2eeb7789a71b16dbf0440,0x14a9e0fcf07f779e1daaaa61ede780af5f75f48c781098282fdedf77ecf136aaafbafb271eefe5cfe7e5ee663fe9189b731df1fe4d3852222ddd06969eceeeb,0x6648aa65bdde447fb7aea25de4aea3c2ba8f0aeabbdba552a4c4c141509313452a9589313050a954a85a042085209017908216efda548ffb7d9ff25de4b3fe95,0x93666613451bd2b1ccccc7fc7fcccc23fe611bab2b9e092ef21e0a552a7bcf04f79e09625456223a57b554dc45d2356e74aa5649a66662954ac649a554aa9999,0x5f8c3266633be77c649a554ccccc9154c93b4bf12ef274cc6bf72fb326705628de958e66663fe6664aff98fdfc46e8e577efe3dfc7bfb766777de5537aece95c,0xbfe66664aff98fdfc46e8e577efe3dfc7bfb30b2db10023b33b998ffab6ac4e27116f6665a569e5c9c1dd01f1dd01fb48d2769babfd30c58bdd01f71718ee80f,0x8c08888b60d2d06f7b9ddeef7ab6adeefe4defadbb7661666c4008eccee663feadab111311bfffff48884c49b75ba3ba21780fde60ae6660ac51bd2b1ccccccc,0xdb7db5ddd445d6d3f]) (by decide +kernel)))) (A (f7 n36d7_8 (Y n36h 508 1024 [0x5d7bbe96393a4e3f45b6463ddf7f97cbb28f3f9f7addcbea0cfcb889db72b3519e2dd3b6393b6ac67305c5985105b41b3b059e1bf56d5a573c379389d105369,0xee97ee7fa5ca6d3d3a5f4bf77741af6d411166176838982cece850bab6ac16805bbf7b2776fed836dd6ebbcf02cc28801126bf24db3cb9dbf7f537ed2bafab5f,0x13552769b4c3ab6ad4c3430494a7695a8665985100222b7e7676fdfd5b56bedcf0236c588781388cdf7add105985100233b3a142ea42da597eac165eabaaf9d6,0x1da61d4d2d2d356a612529da0b50a273d8adae5d8a60a0111888db6bbaad5b568824476eda374b2856d052769b4c3a9a5a5a6ad4c24a53a37b8d05a85362b0014,0x48d10a5325200a09989a8d53b3a142cdf37eadab05a137858c66f8c4f489d783c676eb744611907008a52222984f88d6209a2054d51bbb1b05942b10293b4,0x3d379fbbba363c66d6a94fcadb51eb2cf6e8c4e95215ccc4a913622380844a8ab76e959d9d6e22ea5bda5117566edc8d5c1f7bdd8095b9c9c95a98f6eb74d07,0x13f0f57f33f533d9e098a931c5f3af791ff38320009502549bd91a193bfc5f8bdfbfc5f8bf17bfc5f8bf17e2fe95f17e2fc5f8bf860ff81d8bfbacb3c5f90e2f,0x13d330c1b527694f5633305413e21dbac71c9e0888b6467ba445144451ecf048b4ff28330036667ba661b66667b3c133b19f3b442200330001b333333d3d330db,0xf1d88cc306884408881bb01169e911495a52d11465c42222e2e2b14d87b20e0c0595c0595d17273705c5dd95c9488a07acd3c4c7b6bac665a6527b803322332d,0xf6d2ba121175b445ba402d80b74b4f4cc88a4ad29688a32e216e933911588b0f958a6d39f2c01e180cc07ee85a6474dc01969e99ea4ed29eac667c437e6676e3,0xda98494a7102d48dee0ad85b80c9d9d830e0dfab6ad2c1c1bc9c4eb758b7bcd8eca648cf7741895c999d06eecaad5b56992713add6e8815da55be4a4462eda22,0x7ace3830095c025745e0d393a76c7276d58cb30b2be578c6395f70191c9d9dcaf16e22ea5bda5117566edc8049fffffb75ba2302ca16d8149da6d30ea696969a,0x175f5d3bf7cf5801af64538effdd4f3f58bf5efbf07008a6c46c1f1ac5faf7d9278af79600f0c0603cb0045e554704765803c301980f0602ab382203c9c45d0a7,0x153ffa392699998cef9df1926999553333332455324ed2fc4bbc9d331afdcbe88d9ecf74cccccf678306710754e1fbf06c067a7baf41a7dfd6f9fa83506bb7f5,0xed409c1d949bb1b1ad3dfcf33cf7674fddda1fab6ad6b00f21e7e041be963ed4b5b8df4223000c8ccb45981fc06645a9b24260306b981824f40d75027290ce9a,0x4f3ce42f28f53a3288cca4cfc3ccc8aa06a04e96433c3aa5e8f533ddd3f75d3d3d9dd7f3f76921d7774c13077024dd8d8d6ea67bba7eee9e9eaadd7f3f7675dd,0x2679e72f1ca3d668ca2332933c813ccf5aeafd5ce964333d6b53a3eafd5f53dd3f75d3d3d9ddd18fddcdffaeee99732fb81269c6eb635a65e35d592128cca223,0x4f5a3a590f5a29d1ea7a7ae9e9eb57d3f735ddddc093775b1add4f4f74f4f637fe9fb3aeeeeca4ddd6c6b5abee885f281ebd3c1af4b93cf5e1c8b5d65b386333,0x3a9e9e6ba7a7ad5f4fdcd77777749bb24d26ec6c6b753d3cd7774f4f5abe9fb3aeeeeee937652693763635baea6667251eb3465119968b3cf]) (by decide +kernel)) (A (f7 n36d7_9 (Y n36h 508 1024 [0x1d1ea7a7a7e6ba7a7b3a7ee6bbbbb8126ec6b753d3d3f35ddd3d3d55a7ecebbbbb2937635baeaf1618cccce4a3d668ca2332d1679e66666642392190cefea97a3,0x264554622294a96529152f44741e2cc31999b573cf3cd4f53a3d4cca28f4f4ea8c66729e04f37581d1ebabc586333333cf928f59a3288cca48f33cf3a590f54b,0xca422d13fe89e2cddccf5a6ae79e79a9ea747a999451e9e9e0487ad6e68e4a22dc94445b23c8a32323322a59114a54b2c22a5e88b724511116c8f292888ca323,0x1d6ad68dd6935ac0e8f0eb5addddb68b345a3f5875ad6ada8dd6935a948b7ad6b77764a292888b647914646466454b21168b34524511116c8f292888ca323322,0x1f33f98dbfe509e7c046dfa9e7ebad0a1a9bfbb9bb9e7e1d4f3f5d5dddf57775dddd7b5b5ad68b345a3f5860d7d4eb464d6a97ad116f445a377d6b347a3f5875a,0x40021e7e0429e7983a3f5860f8c25b3c88b7407eb5d6baeb3a7eee80f21e7cba3f58620f7f3ccfcd64fd5fcfd51213f53d4f5808dbf5ab4e7eb3aeb3aebe637f,0x13328a3c090ccb997d19eb479009e8ccb9973f0f33cf761039fad75aebace9fbba0010f3f020df8747eb0eb5c6fc27c9e67e1e7bb87eb5d6a7ea7eb3a7e9ab4fd,0xc5f3f0f33cf7442f3f5aeb5d759d3f7740021e7e0747eb0c41e79e7ee1e667ac3d64f5a999e9e9451e0487ac0e8f5a3cf3f0f3844e6ee67a858e7ac9eb53d3d,0x384f3f0c1ec68c7c3b9f1a9f11b1a083f03100df1107c446c583f0f33f35c3f53f53f53d3d3569fb99a9e61853cf30753cfd74d46ad8c8383e30c1f1aec46c5f,0x12845f31451e794c6f114f3e831bcd52a328d4d84a28f3cac279f84d5613c3e6c2228007eb4796cf23cf3cf3f6799e7fb9f2479be29e7990f3e9614f3c2e8fd61,0x242df57222d11614c5a2eafd5c003f5a3cb6791e79e7ad7b9f279e67990f3e97bde8fd61d6b8df84f92b0f28fd9e51e79e7946654947c9e531bd52a3d51ec6f3,0x122f73e4f3ccf321e7d2f47eb0e13ca29288888f2d9e451919199152c8454bd1111149444796cf22328c8cc8a521129ffd11447bfca22223cb67914646646654b,0x77b3cf3f09f8757fe1cc0c79e79e7ecf378b0c7e1e66666f8a79e618f3c31e61853cf0a6f8af8a784f3f09e613c279f84df1709e1bf86f8007eb4796cf23cf22,0x10199119999fa13010cf06ba50f289ccce0433a1aa4343dd2d2dde837748b77743ba9375ddddfbdb779349bb11a001e79e679e409e7fb9e7f4ae79e799f4b3cf,0x24d26ec5b48cca20019100044667e84c0433c067acc132408650266a90d0ce8444645b20119111465a120108f2ddde4dcaef211089521a1111800646651306b,0x1d5a98494a0c28307e301852d4b52d652f4a52214dd3d3d8ed377753dddd0ed89badbbeefbbf77257dbbc9a4dd8b6ee9696ef77bba45bbba1db1375bbbbf7b6ef,0x743626b4c843212942134842136dad5ac5c86c76a5a9b16db5ad6b12c43caf4333dda6429b4da61d5b56a6125291a47211b52d48833df4333ddc86d377698756,0x27a26886d5f09e82ea4d6bad75a9e9ee4370e9343a990864261c2426bad6ba4c86409ba2e43a3d61d61d6b5ad8d6e89a219efa19e9ef8afb4dd05b1356d5b56d,0x3a5a5bbddeee916eed86ea4dd777b789a4dd88d2684361d6b09e8bc272e1c3689a33333d16784c36b418c8432130e1210c84210f5ad6b53d43a3d61d61d78afa,0xc7470bbd9313050a4c4cfeefedf188cf5a9e24c4c1428505e141793421742405e4d0dde781e1679cf0c5cf0c5f6595e3119eb63c7f2f1dadcfba82fd090f08d,0x251111147b228ee245b2d974488c8cc888b4245108a228c9f8c082852d263dd2816fbbba9eeeeec6d2bba5a5bbddef5dfba426eee916ee9077526ebbb11a16ef,0x7ff213ffffe3fffff1ffffffffffc3ffffffffffffdd1181e0781690828dc46090784446c6bbd7877788d6208b710786eeed518b6ab96f957222d91191d4a12,0x3bb11a5bd919ee937b8ee3bfff7bbddefdf5debefffc6e365e20b7b222dd26f75b9f75b1f6503ffeef7777bf7d77afbd7a78dc6cbc475ff8c6333c631dc48bff,0x1b474775342a68b45a352d8528c888d9714a222d96ca50a46451286bc396a60bc17ee9eeba7ad5f6bd3e85d7656fbbbb11a45b05fba5bba5bbddee875d9445dd,0x944378158ff7c52221dc4588d5162d2c6ad1d1d5f9e08d168b444444c4c44229110eeaa235316963568e8e12f1f845a2d11111919125e29110ef911ac8b4b1a,0x34b814111147f8bb85087b811116e088a9488597597597115ee170d0741b5a9488597115fa7e39feee2dc1111464456fc59f22d96ca08ca6c44ab4442a44c570,0x1b85c2383dc3770dd0b803fe343dc2626356d5ae170b86e29115c085499bfffffdae163164cdcb7b2dee6371bdeadab530ec9b7bd8adb76]) (by decide +kernel)) (f7 n36d7_10 (Y n36h 508 1024 [0x384f4f16ef3a3d3be9dce0e2630c4cbb9ee2ee29b7c385bbbeb4ef1331adc5d1eb0eb0eb5ad6a351a6fa6fbd9116cb731b8d5b56dee9849b7b15ddc2dbb529b,0x18844cc5b5ab5ae163f6a5a968b45ad6b58ffe163e2b32515ad145bd9495a9d14466527b32b5a28ae1702597dedb9cc9eb5ad15c345adeb0ea747a597d373dc5,0x310ee5be31e562b7adefd6f5bdf9e5cf2e79797c56feee520a416fe9f4eb7f77772dfdd659fbb7ba5c2910989898a46a6cab56d5b56d4da756fc2e17015fc294,0x18388dc4411442bdc5ac671111110c3f7f0fe23a91488888a61887f1114888a7444469d492f6b44530d30dd21a5294ea497a5907a442d68888a61a617f4a529d4,0xa2f8f5d21854efe3671d17a2f45e8bd17a8af916d91517c597fc7ac43c79fc5179434745e4445b2dc1199111147910a2fdbfa6f7422dd0ced68888dee986214,0x27ec45bd96ed6a141945ad1401ff14370542cfbf456b5adab6adaa16a1ab162ffb34e47ed63e0ff870fbdd007fc50a116d6ac8bd17a2f45efd17bf45e8bd17bf,0x1d14dad168b5ad6b7adfbeb470dfbc8bad6b6797d28afad403ad6b47ad6b587585df5ad6a222d6c8bad6b0cbe37111b88ab11107110af71b88888dee2231be882,0x6d6d6f5a2]) (by decide +kernel))))))
  have e7 : 656 = n36d7.length:=by decide +kernel
  have f8:=S n36cfg (nx:=n36x7) q7 e7 rfl
  have q8 : L n36T 8 n36d8:=(A (A (f8 n36d8_0 (Y n36h 508 2048 [0x4d4ce6731c41ef666830f987f8e459ff3b51adbf32f7fbfbfbf9a9b3b65e043dc7f0eb14d62f71c444008ecceea79faef7c62b14cf5eac5c58b94282c5cdc,0x38c54a16f66796df98828e62d059cff1f3331ff1ff3b9fc0842c0842f71fd3c2050877152910030f28180f3c048647089501d321f2dbdf9ff3db7deff3535eff,0x267862edbcc5a0d3db7e666663fe3fe74086043ddda0e82844fa098beccb2bbde1cc9959850ae136112f8398bc314c5cb6f4007c7e804e948b94ca6663fbfcc6,0x9a0439bf3f873424740c73ee36dfe18c2c31a053f1fa965ccfabb82bb82bb81cdc255986557055700dcaee025fae0d14ead5a003e66618bccc7f40672d070b7b,0x944fe51715f2ccccdef0f30cacc2b333a9b31b61efe61dc2e066666fcd039ccdb7f860b0c7b8a1b71431b6ff0c1618cee17037fcff8fb965f8c376e286420733,0x1e2e884aef79b33afd4ef8cf9ae66a46cbbf088b7b2406723c327e7b327245cc2b0ac2f72b651e14fe18a2cc27fbdf1f0532b30ace2d9fd395fd95f32340872c,0xe117956245835808b8bf13cc91603cf05c5c6245ef662f3330c5db79fe3a0f3db7e64522e3be3be3fe6663fbfe66cbf2023f050b021e2882deccd021cb97dcb,0x731071d009df9ff3ac5b6fb176de7fcf6defcc50837bfe3fe18a106f810f4087b74a6d049d041c8be22f88be22f684cfb22d039c8ba52111e109c8b9064808b,0x42fdf7efbdfbfbef7eea2bdf21f70b515fdf68bd17edfbfdedff5b7f6f7dcff9ff7bf28afee7d5a2f7ead5c55ef7145ead17ab45fee8bd17fbf4517c791798b,0x32cbf3bbb99bbd5dcdc4bf0214a76ccedb5ab19abeeb1fb771fdecec6ba76887ecdc3fa7def6ff7bdef7ddbda2f45fb7e7f0fbdbf7efedbf684cfbb6fddf21f7,0x1c20a4623372711b998293aff5fecc4aef79b33afe0ef90f9ae66a44e38fcbc88e878ccbf7efb73aa371bfeeee6fd70b87737ee1d5dd7f32fc5fbf8f7665f965,0x3ccd7fefff37bff7ffafff4b7fc84d211d215fa419abebdbd7dffbff5fa42ffe90d217ffd585f5fda42bfb0bf480ae6660ac7b7f6f8e66663fe6664aff985546,0x1d21a422cd7ff485ff0acd72f7fd9a37fce172ecd1bffa42ffb7bfedeffc7baffe906f7fc2e90bff2dff96ffdffbff7feffdff6f7fdbdffbff128748690e8f3f,0x399917efe39999999999998ff99d99999dddddddd99999d999999ddcffb90a1fbbbbb3333bbbb3323999af3302f939399939999939d999d999d9998f87666605,0x4285d8a8aedbb76e15bb7504545456f050b9cf30c98576677554ab51515517102a5ef158c4541ac02b1dee8a0153e53c541c4277529dc015c8ec622b80dccccc,0x2798090389c20743a0667bba860ea0eeeea7baddbd0d3827bb87bb3bbb9aeebfebba2ba4db1b1a7b563bbac1bbbb435dd7dfaeeef7ec7636375eee6ed5ddcdd,0x1a02b1915999996554f6cb9349ddbc2aac4fcb50f22a786646646666183199e050a6787a67b9a99bf863d50f1c54cc29319a8b88333ab1306b01991730019f01,0xa8270632706666554aa9fe0c63fc1b167056d9ec5ae73c9c199915a132aa655755f456750c9e48b8a9ce1a83342667599d776fa8b984427899997f1151556a7,0x5de056222a2187f18867a7a4444516d1a97516e82445ad1d68c8dc5e232da673327050c1d41d9d9553310868f27387bb33accea2b24d2a2e2266631505415c47,0x1d4407dddcd775ff5dd438715dd0a4dbb1a7ad3ce086eb513d3777740db742f5bbda25f55c6e9fb6e9fddcdd57bb9ba2b110ef7e2056220e321418495e3623758,0x4f7541dbc1dddcd775ff5dd9dd8d88d3d7f1dd7567bc1dddda2ebbb2ebbbddbacc4ddeddcdd66ddcdd8d8d3ddd4347dd4f750c9f4e3637758bf062cf770f7541,0x3a8a8aa82874e008ac5f1551747fc56056f5c5631151576875045629515209045659651520f109ddc2b82baefce2a2b9dbc2ae3cfc7bbbadf53ddddd15263ddc,0x18d88d3d8c775eb1d41dddd8eee6ea15f7737483aeef9b5dd47fec7636342a822a2a2a2add416e15bb7d3698545541154367315ccc1532615d99dcd45553faa15,0xcc444c443baa7788d6209a2056637763626281ebc440a3d222039e22226d1a55a8b743f0622d683ddddd50765509eee1eeceeeea7bbb9babfeebadd41d1526dd,0x18b744622d68333c33c32332333d3d330c18f0f57f30da9985504c5498e2f9a8ba3fe706671899c103ecce0a1ccc8882519f983194dd47133303be71907142141,0x4f547aa05c5c6371645d2845c641c28bdc4446c6c43bdf7788d6202c134421f3c0aa173a1d3a2f888885062fc5f87f1196d3f68c8dab188d60888802bda3417a,0x312cefefeffa1467f7fd56bbfecafe4d23fcbba343febaf0ffa792667bbb99dcccea83b2aa759d6649a64565bc4c28b8899840791486ac68035805218ef7209,0x39986b5f0e5cc326619039877f30cf30cf35c0daceb3abfc9c9bfececee66a798615b856faccebb33b190717e2fc3bc6bb11b17e2fcc9c06017f7f7fd8a07,0x1cc0c1b3031e61bc5e3c5863c0d878a8f0f0d51aa30d9818f30c2850a14d52a30d9818f30efdfbf7cd52a3bf7efdf997981b0c2f30361e61c04a6ccc38b278a47,0x7302f933339933999933d9984ccceccc3f99933699b5f9a1342666666caad333332de65bcb7b59111e4fccca8bb58f5e943d70bcdf8998b6b56e7e0bf07bad6e,0x19eccc266676661fccccccc99c99c9a134307a8726732672726725fe6733302b70addbccb79cc93f999987d459f516888e7e66fa8b9cc93ea2cfa8b9998e666bc,0x125e4cbb5605c0b97f2fe66664ce4ce4d098e64e64e4e4ce4bfcc9333330912449322b399399991bf7e37e66fce648a9082b3331cccd799817c9999cc99cccc9,0x1cda253e6405e2de2f2d596a80a243a2b3c077805c4587c0a15119c2c042a263854507be1798177e037d151efa273df4527bf4c2f85be161796a80e5aad596a,0x91e578995f8bf8a5118b846629ef328c5fc528f798b131722464658513f9448de8de48df123148c52ccd9e18b95f665618b9b2890d98bbc317662ecc5542746f,0x310de66e3bdc51968cbcf73defefefe7bfddfcf213df18c4f7ffbcf5cf7d2867b33b6d6adc08097eeb5b8feef010c6c473dfbcdc23322c2b0a23c29fff14a2cc,0x12def79bdef7bde6f7bf77fde6fddff7efbdbfdcf218ee3bda32cf7ef7b22d9debf93ef7afbef5de6f3711874a1dfbf95f2bbfcaf70b829752e7bd197b8bb8b10,0x17fcf7de66edbf7bb6f7efdfbff7ccf73fbcccddb7ef68cb3e8cb3e8cbf7ccf73e8cb3e8cbccdc779b57bcd85f7393bcc9de7be6e7dfb7984de676f32aef30b7b,0x1d801bdef73b9def73bdfbef7efef2df7b6e8b4fbddfa1b0002fbdd5dec1ac1bdee77203cf06e3bb8bdd3645ebdef37bde66edbf7bb6fde7be7befdf7bf7ccf7,0xcfbef336a0ef6a0e5799cafef99efbccda83bda8395e672bfbe67bdfbf7efccee39bcd85f5e6f3617dcccef32779ef9b9f7ede613799dbcc3fbcc9d82760deb,0x3b16db5ad6b2303ac53f658b06ce79b867f759f03f3fa4b93f69742e53f69d7c38f9f26b310f9fed3e7ed9af7bcde6e77933b9ded41de7be7befdf7bf79cf77f,0x329fb493e1c7cf9099887cff11f3f606c067a7a8bce086eb06eb37fd9199f56d5b56dcdff64647d69bf181821ac0046270435fd0db6b56b1fc3ac53f63b02d4,0x6c8e4fa2d5b56d1effb2383eac4fef91c5d60023739c587e308b6b5623fa7840fd8ac0b52d168b5ad6b2363c207ed083f3e5acf81f11e24a60f912e4fda520b,0x400ab1ab1a17efa3a3c6ad58df754360177ec236041b0a0ea86c02e85847a3d1e8f47a3d61d1e57cafa3caf95f2beb0eb0eeeee2d808a0c91a9ce2c6b0411eff,0x31dc5cd17300f3c1b7353747351cc03cf051cd4732443ec1bd608c63ac00d6006b731004d71053581201e80d83608c6413188000002ad573501401012066d71,0xc63b4847d60d7ac1ac00d6006bc62009ae20a6b02413d011de0323b047581409e2003f81fc00ab571a80a0080c0336b8801b6edf67b7008a780f6e06e7836e6,0x3d4a52874be74a6d276dad5ba8ae94b1fb5291da75011a53b41b0a60ecf848408f8e780f848408f4e7823bc68c771c68e300f3c1bc6a6e98d4c601e78298d4c6,0x4f94fd83b7dba6cb7b2dee36308b6b56edaba6ec7edbdc4b7db0477be2051fd1fd30d30d3a94eeea529d4a5294ea6e81774d60a0234a7528a0a1f29f40775291,0x209767837fbff7bdf6fa3b26fb7ef7d4d96f65bdeee763bbed823bdf6835dfbea95df2e237bdedfef74c3bfdffbdee9bdd37d4def7ac1b0477b47e7db7dd141b,0x34a2433d1f9e03c14c34c3d4a753a94def74dd29b48a7dd29d1a532c0cb53a800b4ca529141845b5ab75296b537bdef6df6df7bdeb06c11dec577bdfbb73e8bb,0x10000780a104bcf06fbb7afb81c0eeeeee01e7837dc914f4dc7a94ea700f3c14eeea76c1b02b57c0070381dc01870000003bbbba80ea7029dae80a0234a51fb7,0x32f3f0e13cfc38703870387038703e69653dfe594f24a7ca7c9f27ca7b7964f99653e59703a36194f97e194fd60d81fef685cfb177af5800ff59e028412f3c00,0x13e5969640e194f97e194f47a73dab9fe66ae7a233cb29f29f29e7ca7b76eddbb576e79eddabcb45965c0cb8180659653e5c0ca79f8197032e070e070e065f84f,0xb7de8b114f3c45d17ee79fefba5cbb29a59653e5a5cb4b969784f3f0ee978772fc27cbcfc3869786978697869729f87e1f29fe6de1f9b94f24a788b2ca7aa965,0x3c0eeeee01e7837d4df501c0a53a9c03cf053a9d1de0337c027023d209ee04838128241ddc0eee075381d4e04b45f794f3cf94f47c73f67f9b6dfdcf94ff7d85,0x5239f7b7a523ea4d3eec46d02ddebda3eec776d5aeead7d775e01c8dbb16cf77eec6c6eb06c11dec285dc75801189ff48412f3c0000007fd2104bcf06fbb7dc0,0x208a6c46c1f1ac24a3c76fa1acb5eb0215f5e92e75eb2e85cbaf59dafed7ac9acc4d7afb7a0fe9f8eddd2ddd2d4927deeb06eee916eed243baa4f3eebbb4967d,0xecc7675d55aebfd8ec22f3ed08d5f479a125b01169ea483a5775834a921d5289cf206a0d76921d5281f5d2ede938e495d60024c3a576850dd4f3f523fc7828,0x562acb58bdcb17ba3ae3b42343bb4d0c1f64f4e75541b5d55c599d6759d37f13d99dd667587f07b11b0ef1ac461f9cc9ccceb33aef7ccccccc44d03d34907,0x18b99fc52a1d62c6294ceb16311138a5b39d58c41ac118a5a3ec6684c7686b13df79f1d62162c5869c9afa4a3c5bc636160dd432925f358773f21091ee4607,0x3b40cc85b1dddd4f7631d8ee9e9ed58eeeb06eeed0d775f7ebbb3b1b1a7a7b3bbba1d7749aeed7f6e909bb1b1a4ddeddabba4dd8c5bc5d90f99d90f9a2e64aa7,0x1ed12faae374fdb763bbdbaaf74fee9ef66666666754633dc4ceaecc1ac06695cfa6740cf686a67bef3cf589ac58832332d999e84a3320632b8c87c6303211eb3,0x6d1a75f516e8ea688b5a0f946b8dbf107cb69bbba9eed1bbfd38d8ddd61299e0f4f6ad377583777686bbafbf5dd386f7eea5c3c77634f4f69bbba06dba17add,0x1dd7dfaeeef7ec7634f4f67776c35dd97ebbbda0cbde8dda11bbdba7f76aeef6eee220ce236958e7110950f071b8046c46d0d621f79f11bdf118882832dc445f,0x5fc46c003d33da1a99efbcf3d77bce26b14c8ccb666760519cbc3195c7d463e358a7c47acf6819f16de5f77753dd73398e377635858b07a7b563bbac1bbbb435,0x17337733773105cc72ee6732553b99cdbdee6735573557339a850d741261f5c6316e41397a072e417312248b9aad0aae64627d742839b66666667b73419c2c5,0x183f68b744376eddb9cbb72088a72e413976e416e72e418ef7b992c9e2e68b9a2e6397731cbb9aad57355aae6ab2e69aae6aa72ee6aa72ee6d755cc958ee64b07,0x1ddcddabbbaf76d5aeead7d7748db77ec6c6d2222986221fc1c6b04455a46c46c1f1ad1cd1187f488888888c3d33c5f8a444686d1a26a2dd104b692d1d1bd048,0xee9eef774f6aef77583777753ddda1babefdd776df4e1bbde974fb1dd88da05bb40f777bbb1]) (by decide +kernel)) (A (f8 n36d8_1 (Y n36h 508 2048 [0x6524be6cafe28121091ee180c3a162822291b1b48883e235a61888c46f7d12c1e2220e3711142232db968d71b054f1914888cb469ff516e8eea883f68b2b88,0x3aeaad775eebd8d7b42363bdfae20882ac6318cecec62de27ea7eb8a87cd8a87cc667138c62964f18940c6230b168468666e6475c760b1f31271e2de31ccfa45,0x1a1af59759349ae5da11af6846bd06c067a7b3327ceaa8fd41a835d9d675d36edce6400def9d99dd4f3f583fe7838045362360f8d61bc37a07a7af55cd504d5d9,0x20d80cf4f60154a950201d3d0a9f5a07ea0d41aed0d686ba622f98e01d60050807552add4f3f5835341c0229b11b07c6b1e6811681bfebf9ebd54a8100c03a4b,0x300ccc9f00ed0a1a9b7f31c02dcf3dbc03a9e7ebb33b06a68383e30c1f1aec46c79a1bd037fd7f34a07d993e950d0a1ac0300ecadc9a4a12ee8d08c8fb42346d,0x4f09e7e135584f0f9b088b14cefbe81f8785e503df79efbcf0fc34a273d52a3ca6298e5a043c94253c81c28cce7befc2409e7c02799e890fad03f53f53f53d3d,0x1d8c749734359742e5a1acef3f26923dbd07f4fc76d0a018f3cf3cfd9e74031f40f3333329952a54794c618f3c3188be63298453cf114a6354a8f09e7e1335361,0x1aa740f4d2f1f6ac6ac768558e9d0d5f786d63a9075da1ad0d74dfc4e2708c6ac75fbf8bfdd5fc7587f0715623b11b0ef1ac461fd03cd93d7b5635635766855c,0x340f06df8c367afac006e7aede65f80f3c1b58b4d9fa00f82949a2c501e7828b168b1686f019bd6099044f5e41335412094128241dac8026be0750f80fd38071,0x279e0dbfa6e34d60d608d29347e03cf050948c7780cdeb04c8231904cd50482504a0907448021381d43e08d3800d837ba13b990480f5cfa007de78000000fa00,0x10a1717f54ce2f2424ef7909bdf1d71d7199d72424c4848c75c75eb0477ac11dec2cee6758241189f401e63c04048080901f40140f06e24d9091010118926620,0x4ccc0a8ddaf3be26625de77aa54aa77bbf74eff5ff8bfaff9dfdd11d33086b8254a789df3252165309c992865319c93392865311e649bde4def24cef7c9093ea,0x2b78e666920e76b8a18e0218ce0fcd349e26fd1a9cd6e1d339ceaa6d3d5314c59de546351ab4be977c57c5bf434bbfc6c63a50cb30a200469401e780908c6103,0x1233333b5421a0218ced50868086389bf8c4ccd46a30cf8b10c6fd341cccd46a30cf8af8a19fc62fcf0d5954f5d535067f353f9a8312113546a9aaa9aaa9aa313,0x132228a28c9351f660a00391155d916b01119730011404f22240a249d4f08112923d0888b64704c8a4c8a4a22545113715225d872622d049751ca48b591552292,0x82314fc738c5449e844e257044f809f105290846318df6187266e928f61617e524aebd8773f21091ee46c784165c21dd0877475c498c9e29c4fdc45b2223223,0x9c207433389e99ee875332063d6bf8cc8433e883269eb326e664d2314c5bf18a703dfbf37cdf7dd79be6f8e326f3c719fc6fc2118a6e3c211a5225985563106b,0xc771232328945128a319be2512885d991939fe51798a2e3844a337f13f218144b8aac6a911c4cccccc3063339be3138999199558983580ccce257019f013cc11,0x99684a22214455fc444211710c08845c455488845189a723ece6ff72a6fd946e7f95e60c54df1dee3138cde654df37951dee27a5c60654df379519be6f8c63b2,0x9fa84b99aba1d8fd8ccfe9eb326c87333fa45b0a5b2233233273fc8af311445145193c43129bcb7127e1488aaec8b58088c8ca257011404f22c2840a8445b232,0x1a199999d2866630a2733bf3333a19d289b8f44ee723350a7332ab4306b01999f30019f013cc070240cd481e2674333a1b4e3e99b52399ee81b1e82f4766987e3,0x99f6916c88cc88a28a32bfb4e872a115fa1155d916b0111919730011404f22240a254222d941195fb113afa226d47e22f5753112ba111fb11448b8895911f223,0x999999860c666ff1b18cccce8183420fc8ccaac4c1ac06667cc0067c04f30120713840ccfb5cf4cf6c353397863d7b8cf1706599f71c37c3c19f69eb327087,0x13e45548b888c5316947f4a61a52985fbfa6311000665942a001438428603cf0523484088cc294a3883d1c49e9614a525f4a53ba94c5dfd29ae854ea11fa50cc5,0x13f62d7422d9111999922914445145193fde311152107e4557645ac0446465cc0045013c889028961116c8c8cac0a22979445dc458bf5188bb889c59e1022e22,0x172474ec7c6314c5a51339e94c34a5308c06144ec72ca15000a1cefa180f3c148d09022000cc8b95a5291472878f3ff6a69cb1f54b3933bfa51cc9c614a75294,0x6ae32743e305c64e67c630718838c3bf1b19379f1b1890c6c6ab8d571b1a318bb03a783eb305261f5ed2290477c047790490c62459889e8f1c6aa16ae32373eb,0x918214c14f271df728483011de411df728483011de418c490c64f678c71a38d1c61df8c3bf1aad5cc65107cab571aad5c65087ab8d5477bfe32242ff5477e36b,0x9c0ae5f5800485cb992070301e7809fd0a80050e77d0c079e0a1c1f9c28485cbdcb96bd6077273d64dcf5912e8bac1293bc3cbac145266386bd7d4d64e4cf4e,0x18c63ade39c99e41f5e8743ac8426bd0f4759c23ac842d7127fac61ad1bd1bf7ac172e4466470b9706b01926a1027d39e47000358007a6a1027c39e038112070,0x1ea1775284252943f6a5ba948c75c63ac2859be6f0be6894df91c9bca3ac110558c4e844c079e0894de16319bca3ac11027a3c626708980f3c04548d210a46830,0xeaee4f78267170ef1ce66e20f1071a5291a530d294c25942a6b0501569437f4301e7826f9be98d48d1fd2947f4a5291a4694a451bc686d4d1354b75284b112d4,0x93ba39188a2e9eef22e59411a379991183580c8ccaac4c1ac0664466183199fcc0c10133c069fcfad3c1cc90899d0e10a199eb3d6647af4a4cd0afa99c2e3863,0x99b8939b943996c88888ccc8aaec8b58088c888a28a32e60408091e44a00fb4f272381120a44e51228428445b27b47d220b996c74a48aa916bd2b56a44b5ca2,0x3ea7e0d294b5a868de66466556260c01991183580c88cc3063f98182026780ccd411f598264844ce10a19d0cf59a15ccce4cb599486335418cdbb7338bc77907,0x4e042123dc301871efa5285942a00143552908530d28780f05308c061430634a120fdf999d0e87af4a52029e949b14da9ae84f7cf14a4cd226d4d2ad52cdfa94,0x6c5657428c42c4b30a3ac110558c4d46a8920142cdf379e03c01684de16319be3133389c691a42111846310b02cf15067992998eb895099a13216524be69afe,0xe131ff2bf8e042123dd7eff53014053294a6973a1a683d0f01e0a61a5298634a12017281488a854deccdfd2994a5228ff8f196a69ff54b3bb3f52817baa94a1f,0x266dae77cf335e03015723999991a07869a8f98a00f150c73c07830950e679b333331fc8a2537e146314f678c4e11a65210bf98fdfe3fc8e63dc3933749c7ccc,0xf9a6fcafe38466f8cdfd17fa2e30d1733061e6180cf0cc888c8cccfe60608099e0330c18ccf30cf0c1304f28787050e6667866667218cd506336e5ef330af8b,0xc63999937cdf937cdf93792a1cf34df918cdf19be319be318cde708c66f8e4df37e4732318c62307e307f937cdf919be6f8c5fc73313f9f45d411f45f171726f,0x26a35180f3c06804f43a001433550c079e0a2703d0c1ab54c2faf580180d607bc7d660d67ac1ac00d6006bd60d7ac14d6072a7a02318e6558c631cc8c63150e7,0x13cf052fd2fabcaa0caa464658027f016bd65af5950a840cd7bc06b33333ab54d47eaa1028d39e07f001fc003f55081459cf027239982a1cea18e7af5800486b3,0x13d644b80eb03bc3cbaf590b78135eb94a5f4d64e58f4d6599b4d87c0600c8ccb000c000b018791f807f3c19800121814b3308c285301e78280050b28473be860,0x13328094c0d6032e600809e4fe003f8007a6638202783cc4ffe67f229b580101298df7f98c079e027fa15000a1cefa180f3c1475e8eb94c5313fbf82171cd512a,0x4e8613c2ebe175e01804dfdfcf892780a8a39f2785cc04f809f0c4e727c9a5039eef4f2a7c3e3fc87ef0228e3f9a53f46c28e0e7b973e1d18f7f46fdbf80a622,0x93983e12049fe017f7f3e0133d129c3404f37f3cf7f3cf333380c027a8b39e701e601bcc6ffe67f38051e9cf3e0300863cf0c742819bfe13c279f8709e7e1,0xf9b08a647c73cf8094c6fbc299479e516612c279f84f4be13c37f0dfa5430151873ca6298b30f86473544a8d289c9df1e54fa7c7f90b7811479c2ca440e14727,0x75eb045c39eb28bc73d65b0743ac042de04d60d09579c35ebc5e9ac9cc9e9aca03cc0a3f0fc3cfc29b78794c49ace51f013ca23328094c7a8d39e651e795e62c,0x9fa7011be3bd608911992693c41ac0651a840a3ce7902f00358007c6a1028e39e089058c4a3ac004f4789a653c4c079e020b42a001439df4301e78291a0c2312,0x814c9cf06f337caeb0014b9f950afc2bf01e783794d9fa00f829484290800f3c1484290847780cdd506601ec9f5c8275eb0482504a09076b2009af81d43e0,0x69875aa610b4a3fa05def74dd2db3fbb52fc694ca652d68a3ff3c5b5ab753baa943f6dd95d360cde037bccda943f2a0d60e54f5142053473c0fe003f8007a8a1,0x2783794dc69ac1ac11a5277d1f80f3c1425231de03375419808c64131d60904a094120e8c480662449c0ea1f0469c0a665a99605328a58f4a2983a953d0f01e0,0x38481084847335c75c75e1098a70f12331231d71d7ac19bc0477bccdc63ac1ac1189e49083cc78080c0101803c9210798f06f3371212202014e1e3189224880f,0x13c061d504c82272093aa025ceb04a00b9758241dac8026be0750f80fd380a6cf98a74f8490e29f3e610921c53c72613309021204243084cbf997fd57fd57f084,0x1998899af31ac4cd712f135db69e35e6019bc019999cc824067d003ef3c0a80054001f40140f01e61debeb001bdeb9cc980f3c07943a001439a180f3c14bf4bf1,0x18989dd352f3bccf4f54bece9ceaaa6beb35f59afaeceb3ae9f697352fd3bd4becceeb35e6bea7a7aa5f54becf6cebaab5d8d7ed8d78d7d899afa5e0e26bc4d7,0x6317822dc6eaa23ec476c164146e397b11a7e221de358e5c72f76226260a8d13be221dd54444c3baa87788e8ec5e3d7fc6c46c44414c146e2622039e221de35,0x3cae0fdddddddc5d45d5dd90ec8777643bbb21dddd90ec847b21dd90276432190c8643bbb20f8777643bba22fc6830fe1519e221defc445843bcbe1de23a3b17,0x1a52666dad5b755f4d8fda6717c5e5fc5fc72045f20aa4f907f908cbac87212f97212e425c8643590e425f90c82a83f77777773fee54e7eec87643bb21dd90ee,0x33ddcafbba7bba717ee943279558797f2fe554f6ff9997cccf7ab7a7b7b9571e66667a65539fbbb9591c542aaa3c5fbf8cf4ccccb2aa7bbb99bbd5d32737cc10,0x23abb7fccbc7548ea91d53dddeaeeeeee9ee9eee55e7eeeeee9ee1d5d3dddddddcaacea2eab4ea2efd45dfa8bf6ff91d52f1d53dddccddeaee999e9e9e9e9999,0x17dff2fe22f1dd1dc17bb9541fbbbbba2fdfc5581e65551e65f7fcb2cb2f9eeee66e22fdc14b308e2ef7dd4dd6d6ad10afbac7eddc7cba7a6fdfe9297efdfbf,0x1e91599998d0a11915954d48b333333332aa99232b73e91a749c46e6656c7272ac3caaa3f2b43f2a93918a7092bbdccc850b3accebbae18fcb988ea78997dff2f,0x667a6666667b9fc5fc64565599e599642850b2f660bdddddcabaaf1dd01782f7773f55e755c7eeeee80670bd369cb74f485ccee5694eeeaeb6b568857dd63f6e,0xcccccccccccb3217a34cccd3097ccccbf7efdfcccccccccccaa9999999999eeef57777774f4cccccccccf77777774f4ccccf777774cccccccab999999999999e,0x132f2898f33333333333333333332cb81572797032e065c0ccccccccb333332fc0cbf0265f0265f0333332f99999c0cbf03819703100f332ff33300cccd09999,0x19665a5cb4b96972fa585a5f57a5f57a5cbd54aa9a5d2e5f4ba5cb4b965c9c96598847972725964a696597df2cb24966596961640cb4b966984be5a5cb340cbd0,0x1afffd57afffe31ffebe3ff909ffffffffffffd7f7ff5fdffccccb2cb2befeae17abaa63cb332cccb2caa9552aa554b4b96972cb4b574796972d2e5a5aa965,0xaafffab73ffe503ffc557ffd57ffd576943ffaba3aafffcbffcbffffed287ff5727fffff66e55d57ee22eabaafd1e7fdeaf57ffeafffbffe97ff66afaf8d87,0x12376f6a466faabe3f2c43f42bd3c118b3092bbda57667497791b554ab5dd70a7e591a23b1e08dcbee55d9a2abaaecd1381c157382af1fff65d57ffcba99bff,0x3a466facc17fac93ac53ea466faac33ac23c2d23c1185455bb715157fdbfb7bf15156e22b76f2d15bd1651165a29119631cbb7ef646d2337d33ffa46592758a7,0x1d5947dbfdc95f257d2365eab38e517bebbd74d97aacd3ebb2e9b2cd9745d5679d661e5d68ba4808f051b8edfb11aafcfbd0b20f1db0ef1a9119631cbb7ef646,0x3455a27968b2d165a2ca6cba2ad03cb455827e5967e7fcff9601f9bf517a5eafeafeafeafeafeafe97a5eafeeafee2dec9b964afab1cedcdbeef5bb727fb48e7,0x3dddddd13330ef32ef1d1d1d1d3d1131310ef0ef1dd1dc17899c8998c4ceb8999989897798977e899e899e98987c3a6260e0fce0fdbe4aedcd96fce0ddfca6cb,0xbf8bf8cc4c4c4c4cbbaa97797797789779778eee]) (by decide +kernel)) (f8 n36d8_2 (Y n36h 508 2048 [0x19a4d25fbf5b078852ea5e6c5ccc4220b74e705709d6b9e28bce08682118ecd8b9999552aa5fff05fc631187fbe64e6f9eed296d6add225e7ad696e0768c79,0xc97b1762e28d4e7160e2c630b68f32b5cf3207fd52a556a69fe0c63fefe556c9cb30a237bb6b56e38bd4ddd6b71f238b27166fdf38b25266868f34da6caa4245,0x6551ae2cfbcfbccccaa553317edff8315c678ff06216b9ec5ae03d8b29c2dddee101df69e7599d48d377cf2e224cf71b803ff6a603ff6a67f62d6c9ec5c4497,0x4e2ad93d8b7f62e3955c87e5616c1dfbfc3bfd3f2b369cb72b3cacbfb3e672b114a5b5ab772bdd5cafb95b1fb72bc672706677bbd998a483a5752b18ec9c1,0x1ab8beae2f7f56aebab8bddf17e2f77e8e2f8f62feb1711d8bec5d8b528752a7e563cac7958a683f2b270656f9e9148552aa6450c37c8a186f8ffbe3fc15b27,0x61fc3f7f8be317c422f3c43f8e95c850bbc07a577777887782142ef017788bf8bf7f1887efe317e2f877e95e2ef0fec5ae43c58b8c6222221de1de2318c58b,0x6625dfa2649133d131562608b7bdd0ddded249f7bb8ef541def7ef43641dfbf9b7efbdbfdbf8ee3b88dbf5cc7d96f65bbb3bdd7bdebefbd7695da57711cb46a7,0x1d654698989d7133132eeaa5de5de5de25de5de1fbf7efca8daf5951a2661de65de2c5c58b8b17162cfc44c443bc3bc58b8b1617899c8998c4cab89999898977,0x12a16549b76bff64c4cbace64d3324c725132a54a898a26261515e5934499871e2dae4d61604d292526b0e213bb89899899f4126eee26926263a726269e2d6546,0x24525112a288b0b4123c5222d96c8cb4251110a22afe222108b17e2265073c52221149157914910a8a93135fbf7db9337c8642fe83a0ae83b7d04574126152cc,0x2726667266183376e4665654f66672519aa0c653715335da7263393dd040e8667a06c7a0bd1db8c4b9abe3b1fb19df332d91911114642a444148b65b21532293,0xc37d3c19ba539994111114657d019cb4122be148b65b2316645264525112a288854898b088b65b232bf62275f445c5d4c4af888fd888f914912b229223d3d333,0x122e2ea31771138c3e8245c45244f97229223d3d33333333390c1b416e466542ca99daffd9999c9466a831942a64c727bb7973a066761a99cbc31ebc60cb3ee3,0x6234a45f164da1b13689a26b77134d8896269e2e213bb89ac7ec4dc5b23222228c88b41d042916cb65c284c8a4c8a4a22545110a913161116cb6465605114bca,0x5741d771e21fef73623f6dcecb6006efec0af6de82f5bb76e3b57dbb1fb6f62b04d0dc2b76e59844dbdd9539932952a2898982853c55dc76edc5454549857418,0x4f177bd077b7fbdc80880dcecb6006df17bd0836790fd83b64dbfedee3d1e9bd96f65bdee37127b3c5fbdefdcad95ef41749f64dbdb7d8aef62ef7bb2bbdef41,0x64f23230ac2b331fc9b30542e11161683bd99bf53e7c4311cad29cae665b34ffa7fb777577572bebf63f6f8878b7b2def62bbdc9ecf7bf72b657bb7d936f7b15,0x15367cde6e865954d47c9393ccc26c2b0accc7f222c215266ffffff7f3341bf8fe0f84d84d12682e78e66666131ff38842257f15fe26268f67be4dd99bcdd9593,0x664c932617a34cc9c7d3ba63ccc9ef6445b2dc9ecf79bdfb95b2b7bf77f26dec57797f7bd0736fe4fbdef7b00379bc06cf7f3f6087fee3bbfdafbdc7c3d37bcc,0x5fccde2de2e434869390d219fe4e4e4e4e4e6431bfbf9b76eddb86990c73266fefe742850a01a6431cc9b76eddbad79380664e84c9ccb990d2617321a4e64e5,0xe2a3c354527b32b30a2cc20bbdb739932b30a2cc2a1bddf39936f7c2df0a32a5452d7544536d513efdaa2cc39551088aa520b20552a5451f8ee9cea952a237f,0xb76eddbc4cc3bccbbc646831a0c68327e2262621de1de3418d042f13391331899d7133331312ef312efd1324899e98980b9f98989928af7d945bd94947218a,0x1a19689b44463bc43bbbe4405886f1111917e0fc5ad017888c8c8a472b6b5b5ab4775472b88b1fb44697ccd2f391331313132eeaa5de5de5de25de5de34be6697,0xccccca2e2ccccccc9330549124493333333337f32fc6fd08faa6666666645484150bccce4ccc66675ccccccccccccccf4cc926655f4cccc7f39f99998c52c788,0x57b1dbd06ebd0eddbaa63ccaf13b75e070b5ea70ba016bccf41779e642db85af23b7b512e665daa684d090b0b96f2de6d41736ab54d0cc8ce4ccccccccccaa99,0xebb2b333333337f32fd95d7aecaccccccccb7bedef85e66726663333ae66666666666667a6649333d3327e665359e82f73d0978b78bb54daa03342603437837,0x7000c9c9cccc03f802e6370b97f32f85f286f337100220000f3c10ff8c61ffdaf4a76ba6c3ebcca165672666675cccccccaa9999999d6cb99999996f98decaeb,0x944fdfafd3bf28ef713d2f40ca7fe629fc62fe3128eea966e490ae72527ac8973217952905cb012a4b9f90891e2e7e7c8fafb3f16626c3e6bcccb2b80c904d0c,0x18872b573cd68f2ad5f2bb055c110aa5761c7d5f3756aca3bdc48a55099afc395589afe3ecca42f2a02517b95b28e42f2a0218a893f8c4a270deeac4dfc4ca7f1,0x3c25ff0efc1829fbf054e7ee12ff8775877e1cc48ec10e7efb0339f8823039f62c760e7887774b50d87e017f8583e1c610f7e025ff0ee56af9ac9d5f2b8872b,0xaa6ee579d8af95c97e5725f95abe56af95d872bb0e3eafafab569b8f10bf106f7efb063c41299dbc43f0e6436017f8587e161f8587e1cc86c02ff0b0fc3bf0,0xaa6bf617d53582a6b054d60a9afd83aea9ac15372a6eea654dca99849f9532a83f7532a6eb0e54ddddd25d1b1cfdfbf25efdf3f7d819cfdfb054d7d5358772a6,0x7b9889fbbbbbbb9849fbbbbbbbb98a1e3ddcc14fddddddddddddcf877777773b73f777775750c7bbbbbbbbbbbbbbbbbbbbafc97bf25efdfbf7e4ba543b0a3c97,0x3af2cfbcbee5f4003be53f2fb7ad5af2d52d755cbd62397cb4de78c6318b70040161678a553c6318ca6c86754be59d52cea96754a6c86754be59d5dddddc4eee,0xdfbeebcb617ec08ebcb6177b0b3aa93dde4e57a7e25de4ebfcbe5b153b063f2d819d811f97dcbee5f1f0623965984f44e95e5eef83be5f2de61f7972fbcf3cb,0xb722f88be22fa3162e78916dc8b8d291dc6139f6f48ede320e9047a3d563106b0462f3cede333318c8227aa3e20a508b893135fbe4c4d149476207893135f,0x5ff4722f587645e8c7a439e3cfe31ab18c7a318f463d18f46c3a361d18f135fbec3ce9c0f16f18c62de316e22cb612d8376e489389cffa31c8641851c8b6107,0xae83dfbec54efd181cf9f7efe318b173c63916590d879b22d8645b0c8b61916c322d8645964361e6c8b61917b22f4722f76457c197ff74722f764562878f7645,0x1d8d8dab1ab16f7efb183c6ad58ca3286c02e5b096c25b094650d805cb611e8f47a3d1e8f5874bcaf95f2b8f2b57caf95f587587777723639f7e7dfbf8c631eee,0x18d6e5badcf752bbbdddeddcddafdd26edab5dd5afaeecec6c6ee9696ef77bba45bbba1dd49bae99ffd231349bb11adcb77bbd7587ddeddb56bbab5f5dd0bfeef,0x19966665d80b0718bc3578778d762360912b7326bf9936012135b909b12b909acb2eccce8d04d6f04ddd3d3d8eb1e3eeeea7bbba1dd49baee91b776bf789a4dd8,0x7173887459aa54729092bc939081b0c2f08188614f0f0c865310862290872ca6421081210c45210cdab85330ba9036b3acea7a7b3b3a4d0ea7290c92925d6675,0x75eeb6f1deed25cb7d65d0b95beb3bdc4d926cde83fa7e3b49a10c1a59431e8b0a6dc3190319999e8b35461a59431ca4324a49554b290929869650c61429e8b,0x42e56facef713663dbd07f4fc769e570a64c7a6175feb7d36fa850dacbacbaeb7d5beba7c4c64dc4ddbdc4ddbaf4bac741c7476c46c3bc6b1d1ccc79b264d8bf,0x75def9711cb38d533d3d8c76ac74dbea2286d65d65d75beadf5d3e89c7a3dbdd1edd7a5d63a0e3a3b62361de358e8e6e79b86c80fb18d5d9aa4deed25cb7d65d,0x3126260adc989a2954ac498982850b4252085209017ca410b77eff7fed2a4afedfc4bbc9c7871e1d779e05984954aeccebaf3ea5489524013be63a549a4d552a,0x61fc6358235b10d9931f5625b43625b436d5b56d6c4366487d5acfd704fdb718da365c1045706968b45ad6b6e2ff6f81f7e7dfc41ac1188bf8b6b565c18dad1,0x24893621d0b25393427d704fae0c5704fc4fae09f5c1d0908b82cc466233448cd12331198842108b8243e43f67fb3f67fb06c1b5c15c106e1919e1fc1fb1fb3f,0x1228cb4245108a22aa31115797108845c781116cb64eb0fa441732ded2922af222695ab5225ae5116172ca0b5c75c5749c28564478ebd7126c43a164e726849a1,0x9ef6667b8ecf67bdfb95b2bddbede21dec9bdf0c37be8ef7b78a7dee40520d9365b0036eb8edf7b99dee41b3d51fb047645ee9b2d9111916cb646552848a2,0xbf785f7f33f7fbbf7f6f7d17efdee2fdf17ef8fbbf7bf7fbdfdedfc77b88c1f8c1ffbbf7bf7fbc5fbdfbe2fe3b8ef7b8ee3b8ee3efb8fbef3323b8ecb7b24e47,0xf9fe4180ca418f47a3d1e97a5e8f55e6527e6fc41e97bbbba356ac5969dbb763e7f3fc832c06520d7f45989e3dcc00ecacfc163b0bbd858ef71f7defdfdf7bf7,0x7a529951cbb9979c2f1477be3e6e6574a5777777147754b36427527392936407225cf9fe54a4172c04a92afeafe2163303c78bb8f91f6587e28d5ab194832c65,0x9525dc42c2692ee3e47d9a1f8aa9477577126e486ce6dcd971ca27b394bcfff3fc82540603294412f72b651f9fe540431512afee662766078c78a3bdf1f44ca,0x183fe53393945ee56ca383fe533838628bb89b889b7be3e2632ba529999cb99b1c293fdef8f9b995d295dddddc51deb2d7b89331c94990897307fca9482e566e7,0xec5f3ddfbb1b117e056231488877116235458b4b1ab4747334122d1683e0c441461256371b11b8bec745b1788edb6b0ef1cb8883816ce1b22263366a727e7b32,0x3af871f3e4d6621f3fda7cfdb74b4b77bbddd22ddd58876cd00fbadd57e7d57c76867d3c3489511f60fedb5811e1ce9cb77bbdbfbbdbb6ad7756bebbade4e46d,0x1b3423e8b56d5b5621b3413eb4afdf23c37b67e7d55473c36dad589021f967ec56dda9b16db5ad6b3033f2cfdb96f973e51d9fdd7b8edf3fa4b93f69742e53f69,0xf70eab1843dc7fadc7d7cc10a53b7a7a7b7adad5b755f758fdbb9b99c55ba9cfbf3efcff75168a7e59653f45d97edf571feede3e4e3e5bd9169ead73eef49621,0x3dbdcdfb6dad58c21eb1fb7374399fd6f0733fafe87f5bb9e87f7bb4a57a29fb4bb4c253f6a2e9f3f666f51f3ede5eddb9f7a8dfd29dbddcdfb7adad5b8ff71f,0x634db17420d294f352947efe948c694d74a52867be867a7aff69ba295ecd24fab6adab694af66907d6d9029f8fd8ed4b5235fa0fdbb6c22d8fdac7cd1ce6fe94,0x96b9a39ecccdf2e519b9f386329ba1db99ccdd19cf14cf0ccf999eed30d30bf7e60850f77669b6d6ad40429cfe96b29752f4a52910a5a96a39a3d1cd9e87e9b4,0x3a7a7b1d7fbbb45d7765d777bb759bb77b749baaf77b7634e9ba6666aace7ba081d0f4cf740d8f417a3b718973b19f3b1c6b99860cc10e7ecacf8f9d8cf9e99f,0x31d1da7a7aff5fe8122ebb2fd77bbb7bd5dbdbdaaf95eef3783d3d7faff753d1e43bacbf75ddedede3d3d04369bbba06dba17add9d38d86fb1bac746abd83fb6,0x65965e41eeee8f0c3bbb8ff6bd03f34d3f76f373caefccc790eb2f0da8ead4756a7dc7ddddaf76a7a7bdbdbdaef6bbddd1dcd54f071d1d1cee3aa358eee8edee,0x16edf861d4a77732939f73503dfe3043b667740dbb417aeb529cd58fdca5d4bb7ee1d4c14fdddd657dc7fadce70e2a159f9e28c4e082de08462087710482de5,0xeec63bb1a6666667dc666081d0f4cf740d8f417a3b71999f19860ddd6567c7cec6466513d999d14a33943195dc66cdc67c467cf4299f16f1a733820dc106f2f,0x6efdd8dd3dda69e9eceeeea7048bbaeeee81db05eeb5f820ff7784be9c6c6eeabd83fb6dd622107a7b18eebd73821bbbbdba7f755eec77483aeef9b5dd7e8ff,0x27a7a086d377753dddd03b60bdd6aac3eeac03ef7ab44be9c6c6eeabd83fb6dd61831e1ce9cb742e7ba95ddeeef6ee6eabdd3fbb6ad7756bebbadd8e46dd8c07,0x2667a7a661836b409d82cf56337e081f09737e6676567c7cec66a5ccc306884408cca31338227d99c48cf9ec19399c4b4cc82519f983194fdba8ce31333d73dd,0x999d0cc103]) (by decide +kernel)))) (A (A (f8 n36d8_3 (Y n36h 508 2048 [0xd2867be8667bb3b4ddda61d5b56a6112f4a73f7e818f4b52d4b594ba97a529460e7a6e9068fb8d2943e0d3f4d22e89bfc143e179cfa01bb9dfd29184e30a5294,0x16f076ea7330a14ccf99e57a199eed269b4da61d5b56a6112f4a74bf40e7a5a96a444d294a51bd3748507dbfa529ac1a0ab4d9a48287aa3e806f7174a4623c694,0x15418cdb97bccc2be2cce4f74c10a19d0f4f7775a04ec167ab19999f097355a73b2b3e93b1d8cf9d8e35ccc306be7df2e66787a7cf5cd9ce0d1cccf0319bf8633,0x774a6653740029daf4c050f7f3e803843fe940b1a5294dd39a1999e9ec9eb409d82cf563333399393b49cc9d8ccce4cc306beddd29ccccccef5ce8199c8633,0x343fba368da4b0b3f6a6129f3e4d8c6721f3f2eaa556a02066743a4ed3756d5a9869844bd29c30befdfda96a5c293be94a5297e8ea0f4a60370143f4d73c7,0x69ba42c7b05eadab6adba06c17ad397bae6fbe9497ecbd52a97edb5ab582f463f63b52d4551af0aada36d955955ad60bd18fdb4673e737fd7f33fbe6a1fd85e7,0x38753a9d6a74689d68dba0bd19ab9f5a33a139bfebf9b413ec0385191f6261f0c03a1bfc2da51f5a368db4c2569076e4d8c8723533cdbe5d99d19efa19e9eaad,0x7094da204813a612b493cbc9a8ca723543cdbe5d2a55a3caf84f489cfa85eb5d6bad4f4f6770e85e81d4dbbae7430e16faeb5aecbe665fba0bd19ad9f47ac3a,0x4efdf37df870cbce5ea954bcf4ab4ab5ad05902d70fa3d61d615440aa55a204f41640b583e88174870b6967d6682f02f417a74473cd61b423e8a6c28ccfa8a87,0xdac25f0bcfdb0bdd19ccfe8533fb1a1fd8c27a4770bf0bf437fe84fd89b18ce43f6d0ebe1ea3e7cf9fb05e810d875ac277f09aef386d05e8ccccd51e130dad06,0x7ac7ff0eb19efa19e9e8c369bae886cd50fab6adab6f44366a67d69fa84b9897f5529ea186fabd425fd5b6d6ad6f56179fb1da96a46bc6bc1fb617edbd563f6,0xdb56d0d21b3573ead64287e3f6eb52d4b4f44dba2caacaad6fc3bf0efc294e8eefc3a2dad595abe8f073f63e7ed43f69027a5bba0fdac7ed67c38fdad36eb71f,0x1d998d4d956adab6ad36b4dadb369d69b76e6de946e25e6d369d9996fb6d6ac7a7b4da6ab9576957b36d556d3e7f4f9fda4429106f0de221148d0d21b3583eada,0x13e770b81acbd28d58f0abceab8eb2ed54f16d6ac173e7ed69b1fb47939f3b1f33f6a1fb4853d2cad5c1fb58fdac7cfd8f9fb19efa1d9111e66c76a5a87a7b3b4,0xef7692e6a57d65d0b942f59dee269317ede857b319aad5dc296b50ee1433f3169b1f838385b078a42ab5955adaee4366b87d5b56d5b5dc86cd6cfab0973f63f6,0x26d78fafdfeb603bfd3a95f50b0dabfd65faed4afa85eba7d7cdff3fedeec5fb75ec5f5857cd84f071d1dbd11db0ef1ac2bef5473e5cf364cfec5febdd6d7cf1,0x1d7686b435d3e89c694edee8f6eb870eb1d07148a6f4476c52358e8ea079b86d8cfb1a55d9a477bb49734359742e5a1acef713491ede857b31da795ef9f0a13d,0x6942229348a4530eadab530b7a51fa083d2414905a900d6089a1e7b7a6e90a4fbea529ac100ab489a4d0079e0b8ba468001c6867a7b18ed23a74357df875a6b4,0x18998b6b56b20939167ec45db5d0fda96989b45955955ad6610722cfd88b72073f96c3e7edd43f6d748dba26d30aed3696d2da6dc7c9621feb4cda88b4f46cc7,0x1d45ba0e22223a2cae20fc5a0e230fe362368bac44aef11d1d1db07e0afc4769445010a02131313148d2aa1b3683eadab6ada554366ce7d5860fc60fc10a5010,0x1eeeeb2bee3fd6eee8a3739c55bce2c62715c01c55bb3f390483948b2cb2cbc83dddd1e007bbb8ff15febfdc5c14ce222239999ca22f9c11c58dc445fb469d7,0x1b1116cb64646545288a5288bb8899b88b888844ac8b88b093a1ce2a5639c5b1432fb1432fe007b7be65472ecbf9c4717a39b59e2fdbb4ebebadbdf705eee6127,0xc46afc59d78d59f9c58eea683888b45a24bc1c460e2c6c46c760fc15f888e9107588f33bc423fe2311044519117116cb6504657ec44ebe88b08b88bb895971f2,0x2584445045b2d941114415f2b3ae5a2258272ef517531141112b283e562bf045b2d95fd22bf05bda5244ac88fe95ab5225ae511118aef28288dc14191c588833,0xecf547ec1717b8ee9b222d916c8cca0c888a28af959d72d1147b38a5dd4c44660444acb8f958a4bc97228ec8afec8b888f912b228911919104a22f31444dd451,0x3b3e57e1512a83e44bbe7ed29f2110fca4feff62dec8ce23671771b8def56d5a987a9b7bedd37bb6ed4886147a6f77f7b90148367f65bd608055dc3813ee7720,0x497e5d3fbfe8b7b22832b5346e0afdafe8b56d5b4b58f6bfab13fbf902fdee5f12f05f16d6acfe40bfbfd8812b6ed4b45a2d6b5ad7c813f620481204afecf95f,0x20bf0e197bbeb4ef12f05f0ffa33fbfeb463d61d61d6b5ad46a34ebe8c0bf5a368da31c03851c1f4ebe18074e1ceebdfd4e82e6fe9d7d3af13a986827d4b7c9a,0x1204b5bd61d103a3d5f2042e8810dff7efe8812048a6da39395fd94c57cd512a36847296f90897e52ccd1bfe13d5f77bfa3d3be9dce0e2d4d1862fdf7737f7f3,0x1eeeea1fb4823d2ce08f1683f63f6b1fb59f0e3f6b65badc7fac7d5375afdf28ad68a2dec9781cad5fd1446656a63d995ad145984177b979cbc29eb5ad610399a,0x1b62b2d9f2bfb2bf0507cb2c4ff623e47ca925e925c2c5f892f148d05b05d5b56d5b416c0bf56b67765bbad4b52d168b5ad654dca9b953529d1ca9a2dad595ab,0x1e89b4c2bb12e4fda5b05ca7ed36e3e4b10ff5a66d999bb5a85bd945ad05064b64f1b8b5ad62cb668b56d5b5967fd5ba9b2d96c2cc20bbd8580a162dad595e2b,0x1b71f25887fad9963ca19c1c4c52357ed7f56d5b56d5fb3afab1e6185a51bc4cc5b5ab5b332c76a5a96989b45955955ad6bedae7ecdafc796c35768d0fdb5d236,0x18d5fb5fd5b56d5b57ecebead7f31f9c5a50e2c3f0b16d6ad6cccb76bdb5d0fda968b45ad6b5aff6b9fb76bf76be5b315dba87edae91b5f89b4c1fb4da5b4b69,0x384a89746251def8fa26561c25177538a9bdd0fa865528553a9ddc51dd52cdc4af9c949b633912e6f952905cb7ca92ee21123c5d456594e2a650e2df8c838b14,0x1be1c86c02efd8500e43601742c23d1e8f47ac3a3caf95f2be57d61d61ddddd56356356356361120d87463dd157c51dee24466513d995f2af94542b651df29d7,0x49fef7c7d8b995d7ca256afbafabe257bdf1f2b32bac0ae57deaeeee28ef596bdc4af9c9499f225cdf2a520b96f9525dc4225fe257caf95965f572542fdf6dc7,0x1857d5f1cdcf370db91f62ff5eeb6f1deed25cb7d65d0b95beb3af8757f1365bd7f6f42bd98ed2dec8af99b71393f3d995f2af945ee56ca3be53ae18ac5cbafdf,0x912e6f952905cb7ca92ee21657f1772b2c57c4795ef99e9ebfd6fa6df511436b2eb2ebadf56fae9f579d7f57f6d7f737afedd7a5d63a0e3a3b7a23b61de35,0x1bfb26e477cc9f9ecc99a86fd8157cab02f72b651df29d70c517757f157ef7c7d5e6574a51772be257bdf1f2b32bac0ae57d5fdddc51deb2d7b895f392936e47,0x1158f6fedf11515bf7efb796c2fd84aebcb60781188cdc9c46e663c09dcbee5f472c8d0598495def97b33adc8fbcbee5f4043be73f2fb7b554ab588e5f2ce05b,0xc69c1f9c1fb743876edd8efce0ddfca52bd16984b45968b2d165295e8b4c25a29fe3fc7f8ff1fe3fd45e97abfabfabfabfabfabfa5e979f0ee7c3b85456fdf15,0x2b5f5dd236ddfb1bba5a5bbddeee916eed86eb2fdd777b7b17dc5f48b7b61bd1f63970dc4e5adbcfbddbe0ef75af1f74feedab5dd5afaeeb3e391b76331eefdd,0x417171891733ba7a7b797d6f67dddd4f776c37597eebbbdbd8be832f4e377637b61bf1f63758e5c371396e85cf75b71d2bbb7c1deeee9fddcdd0beef6edab5dd,0x2ad5eb6d3cab8957b3aeaad77b7b4f2bc999eecccede5f6554eb3acc832e6788b6fe7898e88a4cd2648b7fb22e151f6dc0f245d589160d6022e34a4824f547aa,0x156ad5c3442d10ab5707d5c2b77856ef1d1d0795ef9c5f998389893d3d9d9d99839d5506d6759d65de2635d9d675d3ebe6ff9ff032e626276677599d4f4f55abd,0x1bf10fce5832c1398898838387f0dfcf0a9de1543b9df77be18dd7fbbbaff778beeeebbbc032efc032e38e5832c137fcffa3a390c3bf3aff77beae2f9c1ab8,0x1d65d0b96feb3bd7c9a4bfdb319a7e3b53a9dfdf7f37e42f3425faab5485aa9552aa66d5217338bf5fe7fcff9bccf4f2a957caf95f2be5733d3d613dddddd2c1,0xedfd5d7d74efdf3495d1f9d2577007d5607495f75bf7f58bea2efc1c28b85167f60fc6c3bc6b17d45b823c28b5679b27db5637efebd8567d77efc74f9fd25cdf,0x684bf94a50c85cb32ccb32528642e66bfabfabfabfabe67a7a5957caf95abe56af95ab9573cae795d84f7771e57be662cf4efeada3eb813e9dfd6f86d6feb7f5,0x348a8b3177efdfa186c2fd25eebe1a47bb7f44f08f46f714ea71661446cceb633ed3b97d018efa0f4edeb56bcb54b5d572f52372eefe5ef6707f7dfcdf970c79,0x12a5fa38a3d1fd2949a52934c34a5294c2fe94e22e949052414a035829343cf22e9b22e9b3f4a55a501ac14a5269320a1ea8fa0291a1160018b3177efe8262e34,0xee3b22f6444645b2d919692291444519581152f2288b8bb172ea311114171738d3972cb96148b65b26bc7d220b9969fd29220b917695ab5225ae511118aef2c,0x4c8d596144fe51717116f646667bb17b3d9ef7ee56caf706fea36f7dbdee845ef7c45ec8b7fbdb693ef7202906fb65577b06b06f6d80fb9dc8367aa3f60b8b,0x157caf95f2be579caec33bbbb33379bc2decb0f0c8cc9f9ecf0ac28b0ac28bdcad947853f862ba8d999985984ff7be3e0a656614db0f8af31596d593443b26c27,0x7332ddc7edd43f6ea1fb741fb7465bad2db2dd6eeeb776658e198fdbe638e3bf38377f9b0702f325c9725d838172e57e677aabfabebfabebfbd55fd9d2e2bcce,0x1bf16b5ad6bea2cfd945e65a9947f7e321fc52357ed7f56d5b56d5fb4bf56ecceea53a3ba2dad595db332ddd1b750fdba87ed3136e89b75a5b4dbadddd6ee3f6,0x56d9e291abf6bfab6adab6afd9d7d5afe65f0b4a38f3c2b13858b6b56576cc9b728b8db5d0fda343f6989b5f89b4b696d36eb10f92dc7ed99965176a5a87ed16,0x1d5b56d5b44bb4bf56eeeeea53a3ba2dad5a36cecb7746dd425ba91b4c4dba26dd696d36eb7775bb8fdbaddd6ea46d43f68b745ad6b75baddddd6a652f98b8c8,0x5fd08b6b563f6c3f9672273f1b6ba4dba91b4c4daac4da5b4b69b75887c96e3f658b658b6d743f6a1fb45a845ad6b5962d9629f3f6a46916f0de23148d12ed2f,0x487c96e3e7ed0859c59e10b6ba1fb50fda2cdf0f16b5ad6842d081f3f6a1ebd0f5e84508a07af14291aa167dfab6adab6a85a86ac307e307e7ae900f4a503d78,0x37e16e1f95872a7a46bcffd9cc1f56d5b56d79ffb3973eac307f7dff2a904f4a3923f2b0fc6116d6ad1b642196aa7e36d74cb750fda626ce0cf13696d2da6dd6,0x18998b6b563f6cecb7746dd43f6ea2bb4c4dba26dd696d36eb777759f0eee3f6ee3f6ee3f6ea1fb750fda626dd136eb4b69b759f0eeeeb7774cda9cad3955d478,0x1e23e4840fa0c7939f3e47f7bd04f413e656827ca3ec48fa0c7839fd0649081f3410bc7739f3fc543df47f31313148d0243697eadab6ada0486d2fd5bbbbba94e,0x56e9cf664f9729d11ca2f72b651be5ca74270c515fbe478bbdb9c39ab239e2994ebbae51f3e51deb2d7b892b39293e225cbe5ca9482e574072a4b99e1c8443c5,0x1b4c4dba26d2da5b4dbac43e4b71f3f64227d04fd9c61f413f635ff43f6a143f6989b37d3c4d955955a6c7ecc4cfa09fb37d0666c9dce5b73c7d9118b3373a72,0x1d0bba4ddb56bbab5f5dd36591b76237623687be94262626291ab559d39f56d5b56d5aace98fab1e2dfbede8528de2662dad58fdb341cb3e5cfc6dae87ed1a2b,0x1dd65dd777748dbdbccda4d66a72dd0b9eea5777bba4ddcdd66ddeddb56bbab5f5dd9dd8d88dd88ddd2d2ddeef7748b7768bbacbbaeef6f3aa3e9199a9cb77bb,0x1e88e7f1118d8d7788d5dc2c47447444733a3c465b72d1d1acd8e16233223958a44465a34ffa8b7444441c743553c4445a2d1ba7a7b1dedfbbba99522eebbbb45,0xe8d12f8975fbf7efe1bc3787f0fc4ff6eef2f13fddc4ff7713fdddde21dfbbbbbbbbba3a39dfb9dfa3a3a3a1bf473bc73bc4ccc747474737e88778778e8e8e88,0xeb286d6759d4f4f676765a2ea78194e5c0cb81d66759766665967073975fce5d80659771ff2cba87fe597524bb333181838c0c6061de3597ec378d8c0c6065d,0x4f2b82f334507]) (by decide +kernel)) (f8 n36d8_4 (Y n36h 508 2048 [0xd2e5a5ca72d2d54b2b3b3cb286c30bc9434a6ce4e787872994d2ca78ff965324a72cb4b0d4b9431d2c29f57a5f57a5cbce972f5474ba5d2e97299034b97d2e53,0xeceb3ae9d7e853d8ed7e9754d7cc93675d55aec741c74744c4ec46c3bc6bb85f1185fb2d143069650c7d5c29af13cadc31ca1a533333546a8c352e50c74b94e5,0x3af75bad3c7484d25cec1d65d0b97786b3b22b9a4276c05838c5e23ead8f546c3bc6b048153fbd07e3b4e214ce64e666664f4f67676664e75541b59d6759d675,0x60e2ac47d5b142361de358246f79fde83f1da710a62a7a6eb0fb14ae7d75c76fa7b075de01b526a4d7760ebbc35d31521922489345484dd484d6bcf364fb631,0x27b18ed58e9d0d5f786d49a935d25d020eb43520e9ef790c9bdf125589377bc84dd484d681e6e1baf3ec635766af6909a4b9a1acba172d0d67677bc9a4276c3f,0x1e8bb53939971c92b8fb8f89524aa576675901f52bc95e81877d674af6f5ab54aaa5aea92baef695762767e7e7667e61672343183a57977c14ac72ce354cc2e85,0x2ffaeb5281782f77774803f2bcd58fddd657dc7fadc9e4e9515156eddba5454562930e9549674ac629515156e22b76f2905b9065116520919db1d2bbd9189c46,0x1eeee57ddddddddca5ce17958f2b1e56217956e2addd91d2c1f95948329042850b2f885eeeeeed369ba94e66470bd96ecb777732f385eccceee57a3a069e32dda,0x6f17f909065f78a41bc520de2906f17f909065f78a41eee1877333feeeeeeeeeeeeeeeeeeeee7fddddd038fdddddddddddddd200fdd1eeeeeeeeeee6287eeee,0xb313b303c63a68e9a3c421231e8dc78f474dd1974d1ed369bb801d369ba31e1847861cdfb4dd2e9ba3d1ee46e75bdfadefdfec543a7d8aec4efd189d6f5bdfbf,0xb7ea2f4bdd5fd5fdddda653878c63a68e9a314f678c74d1d34631d369a2df4da676c78a593c6318e9b4da6d3699650e9bcda6d34ba6974d2aca1d379a5d34631,0x1b5997ff1fb76bb97d772edd0f1dbbba3dcbebd772f292e8aef8f2d165a2cb72f292e8aef4f2d16bebfabebfae5fb5f57f57f4bd2f36a3f3bb3f5cbf6be6987e,0x9fb1fb3f87fb831ac11a814367887d5a5b516d2da8b6d5b56d40a1b3c33eadbe7fb663efcfee0f001dd1cfe2dad5acff8fdb7b83b836dc1b703707a968b45ad6,0x3af5ee0ca4ba2d30968b2d165dc1949745a612d16bfabfb707b5f57f57f4bd2f1fe3fdb83c7f8ff1fea2f4bdcf873e1dc7ecff67ecff60d837dc0dc3c23c3f8,0x703299111916cb6464445195148a948a22222317173311088b65b20ba4414cb49a5244cc45da56ad4896b9445845cf18e45cb82d7b83af705ba1f3b77827dc1,0xe05fe5965c0cb810d819431e065324a700cb2982f965364279650d2617328694db9c9c9ca72cb813c0bf9997c0997c086c0ca18f02dcf0381c0e0653d1b032f,0x69729ec19652892914db9482ee520a7292a394b330acc28b30babef74b3a5b73a5d2e974b94881a585a5ca46fefe661434a18e50d286333332e6dce5a28694e5,0x4ad947853f862b60e57e610a3b2dc48ebc82996144fe5166661661477be3ebe6566145dc52d14a2bdf6516f64dca3943144665d5cf6656615296664b92ef74b3,0x85241988422121bdd5899204328842884170906666213889f8528ef713d2f40ca210a3e5cfcf85e224084243333379bcc2decb0f0c8cca27b3c2b0a2c2b0a2f7,0x3c441429477b89e976e6510851f2e6e7dbf10a9082a51dee24466513d9905282945ee56ca30a502f0c510851dd52cdf1053929375e7225c852a520b942952442,0xc6aaf7a263b63a38b7b2215336e513d9937282945ee56ca36e5370c510851deb2d7b89579c949f112e5b952905cadca92210a90844dee262a4328842a4b05484,0x8585935b0d63873cdc37967d8c75eeb79a78ef7692e64ffd65d0b942f59d3e219389c4d2ea2eaee66213b75e26a4d2ea9e6666213b63a0e3a395ef42b8ed877,0x327fd8102c9604e271389d61c4e21757331395f2be8f2beb0eb0e57cafbbbb8e37cd759cefedf37987d8c52d1f5e79dbc74e4ffd42c36a4d49a9364ff93fec35,0x2425d80592c2ac6ac6ac6ac6c084b0271389c4eb0e271389caf95f2be57d61d61d157d555f777727e3c6fc4927fd80592c09604b06367bf7de51e2918ef38f1,0x78a3bd65af712be72526f2ce44b9be54a4172df2a4885c421137be3e2195c428859c42711772be28ef7c7caccaeb029597762be2eeeea17efbd13909760164b0,0x3db1eedd7dda4ed25cf6bda172f6b3a7dc7dddddbdddbaf76bdb3ddddb1d071d1ddb1d1b0ef1af6cc7476c74716f64466513d995f2af945ee56ca3be53ae18ae,0x19b744dbad2da6dddddd4a747745b5ab774dbaddc7edd6eeb750fda87ed16e8b5ad6eeb75baddc717e67a7b1d7fa6f48759786d49a935d7a43acbf5d60273cdc3,0x3c5ddc5dbdf1f7195dc57167777171777176f7c7dc657715c59dddc5dddd43df47ede1bc3f8a469c50da5fab6adab69c50da5fab1fb6765bba36ea1fb7509698,0x3d16d6addd96eb771fb75bbadd43f6a1fb45ba2d6b5bbadd6eb7716f64466513d9905282945ee56ca30a54bc3144e28ef8b5ef8829c949f112e78ae20b978a92,0x18d63a3890488e5c053c2220fc5a2dd111110468a1efa3f6f17e1fc523416c1756d5b56d05b4bf5625b3b2ddd1b750fdba87ed3136e89b75a5b4dbbbbba94e8e,0x1b482920b75294002949a3f01e78094a752347e7e96a5ba948a4833d228fe94a523488bf04d118a4443b8588d6862c48d58b20a37095d88d26dba20916ed8877,0x182604981261c38177d69de30248213020bf581d4bf03a97e1f36b0935ad134d5cfa8d4be259752e89819746c0d2fd1ea1e9188a469148a61d5b56a61dbfa6c94,0x32fc3e6d616b07d52f52fa5cb2ea5d129729034bc2d5f0b57d0577269df4efa776f0de1abc6182685dc9a7fc09352fc09352fc24d403849a9d4e89a26a62752f,0xaf239344d102dfbe1745e1c3a2c9acd6689a26b2979a0b4b26a5f849a29b0934aa964d4be972eb54b252c94b261c34b252c94b212964d6b44d05d52f41697a,0x4b63bdd7aa7deeeafc396ef52f1f775ee916ee90775f36ebbb6add56beebbb4aebfd7f1d8eead53e91a349f6efdd88dd5487d8be0ec693424c3ad61c3a2f0e8b,0x31ba7bbbbd3d8c775ec1d2bbbbabf0e5ba173dd9dddd7bb9ba17dd8eeea62b8bbaeee90775f36ebbb6add56beebadd2baff51ff1d8ee91aefdd88dd88ddd2ddd,0x18dabb1c90c6c3bc6b1187f0d46e562231b1b11485fe788cb6e5a231abf4f191cac443bc46aef0df11ac8b3fc6ad18847fbfe563bbaa22220e395888b2b883f16,0x17be78d3fbd07e3b61de35861878bc139933d3d9995fc73d3ababe8f35666ae9ceaa836b3acebb3acebbb3aaad74dfc4e66651ff3b33bb18eeb33ac3f838989d8,0x3a6857d6191c36aa0ebaf5d42beb0c4faecba4b42bcea170c0f2eb3a7782f70e6a0a423ebd6ec0ea0ed0a1a4debc123db3f6eafbdf7eb0828f071ae14169c7d8,0x3d138f47b7ba3da4dee98f6ebd2eb1d071d1db11b1de83f1db0ef1ac7471a83acce09e9bda3eade3a83af75bde3ebdaa79b271d95bc7507342fadee9f5c775eb,0x6421e0e1a8d0d463fb07e363b31563b61de3587ed467f0d4638c4cf4f631d8c75b9e6e1c76624d8c63bdda6df511436b2eb2ebadf56faecba4b8cea1719759d3,0x7370dfecbfbcbf6ab56ff5c74f9fd3a143ac34386d6f2faebd76850eb0ccfaecba4b7f3a85bf9759d37efcef2eff5eb7f797d7eff49bcfc8ffb757eff587ed46,0xc46c6fc430b98f148e88887786a77788d6235a7fe2d118f1ab5df104685907858878da783c208b71bbba7f6d0de8fb07797d667a7afef2faf75be13ebd5f273,0x1d42ddfac72e3967862e7862f177c1e059051b84ac44c444c1ebc522fc4443baa7788d6235316551ab5df10469886f1dea87e0c6eec6c5a2d059051b84ac45f,0x7777edf49d2b779313056f3b3a4c4d149a781e78f1188c4c4c142aad556a141793421742405e4d0905bbcaefdedda9f7755b1eefd2691649d629c8cea8fa46,0x94111984083916494a613ee76fa8e9599269999998d0a115a8795a679269553aceb33333245532deefddd9d2312bdbf12ef2744c72cf0e3c3aef6e5984954be7,0x1b43153c1116c8b644446664978e5a1723d228ec8a091f645245acb42e4512d322228a2b516ab5c8a228c882457988a2da5488d77913f26ea8944891d1cb977c1,0x6371cbdf5365b828dc46e236362370fe20fdb4fda1fc6d5dc46b044446f6ef11ac4680af160b8d59911e2ef8878278236dd89e1fc70c2231b88888dc595c41f8,0xef646daca3efb7c6f3ee079f71b8e5c46d519e9b2decb7bdef6de777bbdbfdec80d2036ff7bb00364dbdefdf5debee0bcfd0ec04d9e0da577bd91b75fbe26c9b,0x1d7de4f9d8156cf05dfbd91b6df77171c0fb8ee371cb88d9174d96f6445bbbdee84eef7777b8ef7bd60d7aa7de8a43bdefdf5debef0d8e7b9ffd82251f6782ef,0x1c85f0788c8e5629110ef11abbe446b22cff1ab5df1046859678e0b1dd50445051b8883e568b2b282dec8cf777bdcee77bbdded739f7bdeb0682aef677bdfbebb,0x736fb0f8955007c9d9d26ccc6f8df09a2938f098f1cccd73585c5ccccc7fcccc23fe61116111aef76c756e7bbc95eb18fc4bbc9d191cbbfd7fa33710958d8d88,0x730c8a48f0f64f66173333bd73a066676a3d56b986d4e4f55461b53c329fcc314726195186339933cc3399336e65ef0a6f8b389838c83399336d7be798a74f9b,0xc4c1c5f8bfb11bb11b0ef1ac5f8bfbd9116cb73bbddef79437bdef6006f37efaef5defddfcfcd81ff6782efdec8dbcd9c370ff0bb8ee371cbdf6bd37ba73b33,0x5b850a456614732659857f7bbe57ef9159855fbf7ef9cc9cc9cece85e42e743686ce69ceb21b59d675d9d675dd9d556ba7326ddbb76fb33baddbc6a3b7dd6675,0x1d7f1d26f3f247b757f8eb19071b88ec469fde83f1db0ef1ac461fe619ceccb7b20be05ce64b65b23c2b03145856145ee56ca2c29fca239932cc20bbdb7258e7,0xebd2eb19071d1db11a7f7a0fc76c3bc6b1d1c7bd99e6e1ec63bb8ec9e6e185f63babb3b8ee669d0d5f786d7df5debb435a1aecba4ba13a85d09759d3cc38ef71,0xec3bc6b1d1c798679b87aff5bec9e6e185f62ff5eeb6f1dccd36fa88a1b5975975d6fab7d765d25b79d42dbcbace9e61d7f57f6d7f737afed26d7d7f7379afed,0x1d8bfd7badf81e3b99a76ad42c36affabfebb6ad42f5d974976a9d42c2e5d674f30dff3fedee0bda4daf5787ee66f5102f6ebcffac641c7476f4476abde898e,0x1d25daa750b86e79759d3cc30a90ce15d91f5599c2e93795d9c817b757f7fd6320e3971cb3fb07e34fecc1f8ed8778d63971cb3cc33cdc3d7fafc4fb279b8617,0x6359167f8d582c4058eeea8888838bf07e2d683f168b2b883cc33cdc3d5be7d7e87d93cdc30bec5729f5eeb7e678ee669dab587270dabfeaffaedab58707d765,0xe6192248934ba88ccc426934baa48ccccc4276ea426b190717e23ead8f5469fde83f1db0ef1ac1208d18a60f10fc8f196dcb4464c4646472b148b59de23577c8,0x60e35c2576234fef41f8ed8778d62fc5f3cc33cdc3d8eb7d93cdc30bec63af75bf73c77334ed5ac3c386d49a935db55ab358767d7365d25daa750b87479759d3,0x13d4aebdd7af64f370c2fb295d7baf5c77334ed5ac3f386d5ff57fd76d56acd61f1f5cd974976a9d42e1e9e5d674f30d2baf5a576805d26f76f205edd5fdff58c,0x199999573d3333333d33333dddd986678695a180dc06660013943799b8801100335cd733300fe03f300fefe7802e6050b9187fc61ff1917e9daf4ed73cc33cdc,0x79ff1f99999e999999999eeeea198fe6726642f333ae666333933333333333332aa66666666666666666665be673fe7fc499999e99999e999995799caf95f4ab,0x63bdc4fccee77d33333ef33eefe317f4331fcce4cc85e6675cccc66726666666666666554ccccccccccccccccccc936671371371266667a66667a66666fe673f,0x19e999999999eeeecafbdeeaee779b9d85f73babb9dc77bc999dccef719999dcfbaaf7dfbef7ef3ef3b9dcfbccfbccfbef3371dee2499dcefa66667de67df799b,0x129fc62fd409e318c6333933217999668ccccc666666663333333333332aa666666666666666666663d1e8f478933333d33333d3333230e187463c308f1f9999,0x3261722b5150128bdcad952912ed52505c0652a48ed45404315127f189477b890abce1cfd9a359c91e2399329544a27efece51dee27cb9f9f7f47e239932952a,0x128ef7129928eea966e2524726527b392c3]) (by decide +kernel))) (A (f8 n36d8_5 (Y n36h 508 2048 [0x4e64e64ce432a0c721a434992e64305cc8693390d218cdbb73bd7d7aef5c873333c673261a6431a0b3bfe39debebd77ae7ce66678da91ce664c34c866eddbb7,0x6666517fccc85ccccc9389c4e271266667a4933333d33332af95f4795f4ab99999573d2d68f2ae666667a66667bbb8ef5f59c9e1c9d5399d67331393330b9ceb,0x1924ccccccccfa9f857f1ab5627e66667a7d5333333333716cc4237b8ba11bf199c9990bccceb9998cccdf9997de7999a13331999999955333333324b9990b999,0x8527fbdf1f2ee3f008fc47326574a57777558d58cce4cc85e666acccc6642ccccccccc6666666554cccccccccccccc92e66666648dee2d98971648922499999e,0x25af71292393293d9c961c985c8ad56a92a211ca92f72b654a44bb549417104f2952476a2a201c31455fdd1b0f5fc55fbdf10abebfba361f2bf88e64cae94a2e,0xaa0c721a434992e64305cc8693390d218cdb97bd988648922439999e321ccc986990c61429c685089f39999e3f51ccc986990c5ef210bde702d9c3653251deb,0x1bf2505df94a928be53aeef05d7c9fef7c42ee25fe289982b95145dd1c51b8e565d191c511110ef0547471c429c9e1c9d79cceb39989c99985ce681cc9cc99c86,0x9b76eddb9226667a22661de65de1b5e0e1b5e1b5cfc4c4c741f8898887787786d786d72deca64a3bd65af71292893298dc49644c05c8af957ca2f72b654a44b,0x199e99999e9999957caf95f2be5733333d33333d33333dddc77ef9c9e449ab899d7133189383bf1313133072eea831cbbcbbcc12e65dc2e65de6225de5de0efdf,0x19999e9a61c34a75395d28ae945749a4d3a9499a74d294a53a9d41fdf7f33933217999d7333199999999999999955333333333333333333335fd5fd5fd5fc4999,0xda65bccb77e0f3f07a5bdac676eb71c9f2e91a466993340bccd2ad2691a4cccccd2919999c334558694a5293425ccd02e66934c3349c348f47a34a71266934e9,0x1db72173721e1c4732652a5451f2e59f3e47f7be59f2ce59f3fc4732652a5451fe59fe5c95afccda77ba16b1ebd287af937e6666626266caad25495a99b2a55a,0x27cfd8fda2cdf8f16b5ad6e5db965bd94c9477acb5ee2524726527b392c3930b915aad52544539525ee56ca948976a9282e221e52a48ed4544338628afdf2a1b,0x317e1701e29131969b05e35a7fed120fab6adab4b69b4b69b6b4ffda239f563c2fdf78c73c294766721feb12dc7e15a1cf08b6b563f6e5d9c69f976d3fe87ed4,0x8690d264b990c17321a4ce4348633ebe6ff9ff10e66678ce6678c34c863e566af95f2b39999e33999e30d321bbbba87be9020f36ce5e582e7e36d743f68d3e21,0x105a049e94de537400293148a76beadab5309e03c14c2fc1a538617e34a43fdfbfb52d4a5294bf437f7ce4f0e4c2e733ace6627266617399397e7326721950639,0x1ab190b2fa8f35662425cc04924ab3549324b980cc90e08ff66223fc912449328ff92127d4fc2bf8d5ab1f54cbf921251fecc427a91ff43d7a5294bf49a5b0149,0x199999998ccccccccaa9999999925ccc85cccccccccccc6bfa371e3d1e8f1266667a66667a66665b59fa069faac7a071eaf1f99999e999999999e6227eeafeab1,0x19230a502f0c510829199884226f712105c233333109c47326510851050a51dee27cb829f0bc473265108511884232843d58d5ab199c9990bcccd59999ab19999,0x275fd5fc439999e33999e30d3218f829bfe7fc7ce66678ce64c34c86eeee2deca64a3bd65af71292393293d9c961c985c8829414a2f72b654a44b0b25058594a,0x5fe398dd4ff95e57bbab888b08cc37bb2be578ff2b6e3337e14e4f0e4d98e6759ccc4e4ccc29c9c9cc99c865418e434869325cc860b990d26721a4319d7f05af,0x188637f04ce7437b7f54ead5e486af24354cd04282130d27fe4ff867f18bfccde6e34cca2a03e72b4a666973c3e56099f95884a78c2b0accccd6659fdff56c,0x6a91e97be656614fe317e79bcd9ebaa742aecccce314109d033aa674033ef0c6ffefb7fd863aa1aa8633a01a806337f138b756f6dd4fce3133410a084c349ff,0x1ab169e77f41fe3fbfe3f8c5fe66d509f2aef2a950c3cd99199119967b959b28b0ac288b0a7f288f0a7f0c5666f6dd58598451891bf899598566f785984556ad5,0x1d652cff4d5a98634a3fa72bcad29d4a52994b50fd2d6574a1fa5a947f5732343302f1ab56396ac80e6470838ff6ac80bfe4731fc6318c5fc5fe3fc72fe63f8d5,0xd5caa4c212f2024c2663751224891ba88dd584265fcc7f1ab56ad58fa9fd07f8426375108dd54ca65a996a6535d294ca65ad42947e47e569cac52294a529875a,0x13c1bccd935f0080ed61541d60d6076875042d00b78203cf06f29b3f4e01f07508ffd3583582fd293be97c079e0a5fa5fab572ae468663ec3c6ad58e12f203984,0x4caa140ac485869de99f121aa0cdc823bd60cde02081f7980de66e541d6090215f5ae23a83ac1ac0f58ea09f6a045239e094120941207f0601fc1803ed408967,0x5f79452912e8494174252a4bdcad94740aa018a2c4860b1c885d409438acaa443ef742ca9d0a06550a05120c3c15391f25743a84883d03f438acaef7654f4bd0,0x3af804076bb2bac006f655bccb701e7836834f4d9fa700f83a94002949a5001e7828c38f46faf596b2debd94966f5ee244704ce8149553938950b2a74366540a,0x18d3807c1d48d01ac14a4efa3f01e78284a475833780a1bd60d8286e641b3833b99aa09046cacc8241654fa007de782504825048000000fa00a07836de0b9f64,0x132ba52bbbbb58337808ef583608ec8406dbb7dcc781208c63ac008c4f6e0114f04a0904a090000001edc0dcf06e24d909c09074484010112449101e7836fe9b,0x18ec8859b8ee244665248f0e7271289ecc8965798a29489719282e329525ee56ca32595e60c5177478885dd91e28ef7c7d132ba528b82944bb8fc78a3bdf1f37,0x4118c75801189fb041e63c12824128240000007ec10798f06e24d909c0c074484010112449101e7836fe9b8d3807c1d48d01ac14a4efa3f01e78284a47b8a25b,0x764d7c0203b582000020307f41f80f3c1b424722e429e9b3f4e0483a87e803e0a508ba11603cf0518b1c8b9027a117c0cde023bd60d823b2101b0a17731d609,0x80f3c14bfdaf208f4ed7d60cde020c1f7ac1b04113ecf9f06d101e86e410e04815eb0435800f5ce081e9bfc1150e782504825048000000f4dfe089873c1b7e30,0xeb0481f01f59c5000e29f7c17cf04a0904a090000001f7c0eb9e0dbfbfb26be0101dace280071460fc60fc079e0ddfed7bf4d9fa70301d43f401f0529daf4ed7,0x25710bfdedfdc426fdf994fdf947c9f99848639f3e5127f866155fd53fc5710ef666066607cca3303e51f7e660fcf998703378057bd60d82fecf9f06efdfdceb,0x1bd76d7be7973e7cb596f5ecb8b36af71223329246873937e4fee2138587d9930a12a2a9ca294896fe4a0b7f29525ee56ca36142544d386289fbf22173f23fe,0x665fccd9f9bf3cc3044116d76d7def71b89393c5f8bf4057bf60bbfab5fbea832a0d7e847a3c15919df17510be2dbbc2397bf62ec5b75b917a2fbd7bd7bd76d7,0x32652a5453761e77a876f240dcec00066f7acc00333d660d82a9ef73b9dccef67b3defdcad947cec0ab6783de5bef6df77171db663ef6e28fb22e9ba1b883e76,0x2527b32b51515ce514a44bb549417158f29525ee56ca3b515138e18a26f07ce442e6e483a7e24aef69539932952a289071e0f1c8f9722e39f8387e24aef69539,0x64305cc869390d218e43486337f1321ccccf1c63189cccbf30d3218dfc25399f39999e38d5ab139930d3219fc62fe64b596f5ecb5966f5ee2524726525872617,0x2002558f1e850ede03cf06d079e9b3f4e01f07534ffa03582949df46f6701e7828c40f4edf27872617338d53aa733331393330b9cc9cc9cc4ce432a0c7264b9,0xc51bf9e419bc005f7ac1b04123ef5eb06c521a1b94ae024017d695d6003d83a54f73fe08b073c12824128240000007b9ff044f39e0df6f84c7d935f0080ed695,0x461cdfa230a11734065a93604233d294ca41e3eba0280ab4a52099e226947e87a72b48a41e03c14c3ab6ad4c31a52e2fbaa94edef74dd0fd2d4b2ba5237224fb,0x1b588bb1171b8b988332338084878b726cc83e7d710441563150e750c78c62de33196f18c5bc62780f0371165c971bb7def71dc4912712bdbf463fffff48d08b,0xfbf7774db37360bec1b06e758371313313008d4d956ad369b4da6dab6ada9b4eadb7edf6cd2499b4d9f09e93d7000f5e2662dad5ac45db727ed605a968b45ad6,0x723bc8ef79bcdcef32702fbde66e3bdc7373ef9ef3bde7be7befdf7bf7ccf77fcf726f3333b7bcccedc63bdc7a3d1ef7ccf73fbccccedef3371defaff5fef7cc,0x4f67864bc90c17981a4cf036063f7dec31e067f0c643cccce33cc3bd7deef5cc28530d9818f9e666719e61debef77ae77ef986cc0d7efdfbf99b66c8ef379b,0x398ef98ef8ef8ef18eefeef04cc8c8eccccc7fcffa2661df31dd5c64647446647647476978885710ef0ef1d1d987acf373b89eb3de6ce4f0e4ea99e19d03bd7,0x39b0726732672726725fe64999999d99999d84dc4dc4d33d39927f33333b33331ff3febf33d3993dddd333af323223999993191301789989989898c7798c8977,0x726725fe64999999d91ccccc8c6318ccbf9cc93f99999d999991ab5637e65fce64bf8c5fccca933e6bcccccab91c38666664ce64c85f2672672684bfcc99cc99,0x3c45707e6627666662bccccc579d9999999d9157d21ceaf9ac9d5f2b57d9999dddd33395733332ae4733333323933993217c99c99c9ab31cc99cc99cc9cc9c9,0x1ce33cc38dfbf13bf7cc366062f79085efcccd7999991ccccc9ccc9c0be6666452d9e139e3984bc9c0bccc9cccccccccccccc7fcc266666761333331989c476e7,0x3990ff2121ff987acf33322679872787275e67866dce26dcf0c9792182f303499e06c0c781b031e067f0c643cc9ce321e66192248997517bd98861b3031f3ccc,0x4fb6be6655ccccc8e66664727332702f999991ab563993999399999999999998ff984cccccec26666612248921fe487fe6661fccccceccccc8d5ab1befefbfcc,0x99e1985cd709ce141cf0c9792182f303499e06c0c781b031e067f0c643cccce33cc30a1428530a14c366063e79939c67cf330cfb6b9f6d736d73e61b3031f6d7,0x19ccc9ccd8399999999999998ff984cccccecccccec0b5fd5f5fd5f5fc16bfb33315e6666766666762be57caf95f66667777661eb3cccc89a8539e661c9e1c9ab,0xe063c0d818f033f86321e66671853ccc37fcff8f82986cc0cace73338cf3338d5f2be3e5661b30377776666bccccc8e1c3333327332702f8df33331f9c1bbfcc,0x732994ec8e66664694e8f47a9870d15d32994ea53329d94574ab4a53a9d4a5294ea7661eb3cccc899e61c9e1c985ccf0cc2e6fce151cf0c9792182f303499e06,0x78ebf82d7986cc0c7cf33338ef9e661bfe7fc7d7cc36606eeeecccab4ca65234a66523939949a05f3333234a47284bc9a05e65269872998694a5298728ff8684,0xe765fcccccec8f55ebfd7fb3333bbbb30f59e66644ce079987278726cc678661737e6dcf0c9792182f303499e06c0c781b031e067f0c6439ccce33ccce3afeaf,0x733332ae471441f2ae666664727332702f8df33331f71f2356ac73097938179993999b0733203999999999998ff984cccccec8e66667647a3d1e8f66661fcccc,0x130b99e1985ce2754f0c9792182f303499e06c0c781b031e067f0c643cccce389e661c63189bf8986cc0c7cf33338cf331f9c6ad589bfbe61b3033f8c5fe66655,0x1ca64cc4c4c4c5226d369b4db536cd5b56d5b5369d5893369b74e66637a51bc4cc5b5ab49fb5b2d96a5a9368b4c5ad6b59b5ecdaf98754e73322679991393c39,0x360bc6e3239580465a6d969b6b2d9ab6adab6b2cffab3361332d967c33b3799be5400e561f858b6b56c3f6b65b7605a968b45ad6b5bb5eddaf393ae9369b4694,0x737333b99dc80132090482407c830f0000001f2093c04990483a7799bbd7002f5e6664079e03f490483a9bca6e80052934901e78297e97f3379ac00d83731969,0x6318df7f7dfe66645fbdfbe2a20f5732ac5be63f63c6ad58e6c1c80e64b92e4bb072032e4733a3d1e8f47b3a5cbf99d1eabcd40fcdfb3a5ceeee9cdceb060360,0x5a89efc0a3dfc7f7fc67a7be16fe666655cccc8e66666647333333332318c7333333333333331ff33333333b323917ef8bf7c62fde708c5fbe39999999999991,0xd58888883e010c5ce45c833c117af32081c2f98175c47d7adee9f2d59164f98ff8ff8ff6ac8a077fc0b98142ebd6ee0e155a9c2bab3e3fbfe5fccbed94faf5df,0x75ab06e317c55ab8bf5c6b88d6f84f07e0a1045a39e00000004402305082289cf8dbf186f5f001daf5eb88d7ae317e2f801e7821099c8b91278deb8e046bea55,0x151278df8cdf985a79a131222ff90b249249328bfe42e649c4e27138933d3c4957cafa3caf9ad1d5ccabe9eb09eeee06c1bd71b88587deb8e042b]) (by decide +kernel)) (f8 n36d8_6 (Y n36h 508 2048 [0x3e6da4f3ec4a3efcda4bb55ab57f7fd27f7f205fbd88baaa55aeaa55a4d59e759879445de11c4e405f2e93fc146e1d78778d76235a01f65f1118f12fd875e1d7,0x19d766749ab40eb34f2b7de11c8e405f2ec3fc1c3af1421de35d88d6827dd1a2239e346d875e1b96f6456ad56b945efaef5544ffafea8d56ef6d5aead7d7552a2,0x2a951b42391037e241e1a9c812116f85be6fefe676ad56b86d6759d64dff5fe4e7676d56ad664e01a0940fb13cf0d8f00edaad56ad5fdff4dfdfce83705edf59,0x96f656a28d6b86295161e2a3547b3b55aad452a544536d289ca2c1f653166195985166105dec45354a8c84b44eb38f288bbc2399c816522b30a2cc27dfbddf3,0xccea8619d40386753a9d4ea6262630c4cbbccc376eddbb7c385bbbeb4ee499d4ea5989996f1ad1b5a36b0eb0ceb5a9d485ea75313a346b46d68d6ab51457beca,0x2a952a955ad2a116fdf6f430e16e4552e89a9552a55332f55ad6b5a207440eb0eb0aa0bd2ad2a95440aad103a2070d0c34348a4eef3a77d3be9de74ff33a8867,0x124ccccccb20bc285c5dabd0a0d5e66666df33333a34ccccca4211bcb333875ac386fe1a0ab59acd2ad2ad62acd4453aa55a7df85568a6c333a9d2a9552aa70e1,0x9c43a2e6de4249248122a9955290841165a0d5c2b5790b3333333332ff3320be665311e84cccc0601999999999999999999999999237948494929259999999,0x925948174585d1649c97248424e13242909298cfe621093012988499966492aa554aa9d172cb32cb2ca40b2909292524a42108496554b2925948142850ba2f17,0x5dd77f9975dfe65d929d921c865e5d1354c1e19e532f00cbcf3e5f00bbeb4ef065e84682f469147d68d00c03a8075a31f00e8d875ad6b51a8d79b46f36b46999,0x4f3f0e13cfc384cbe132f8498654707d3f9977fd44d39973e013e01d1b463f48a8eee17a779d05ea7417ad1fa3e84508984647d4ea199e20300c45139f016057,0x16ae7b579653cf0a421e493c87c9e43cf3cf3db856e0be4843e4fc7f91ab9e7b572684849492908421253e0196594f3e524a4970997c265e6df848790fd1b0e1,0x9f27cccccccccc9f00cccccb76eddb9264f93e59804f3e0193cf99999c20df841bdb39f0c9f27e8d868613e289cfc384f3f0e19c3385be16e43dfc843c1790f,0x177d69de25e161fdd7d3fe9ff1ff467fd3af86451f585ff5ad3fe9ad9f51a75e35a36b4693dfe64f89c7951673e013e8403340f3d159e64f993e4f93e4f3e4f,0x492ca475efb7bf29092bfbfe2993e17fd3fea01c38730bfce9ff53a7fd6b1df34efa77d3bcc3fea750e0f0ff1910df186331dc8ff2e89a95fdff31fc2e1c32f,0xcca4c9c21254587c26661092925249099390ece47fcc7f6afe66ed5f3308421092e3fcb2909293cd2cb2cb2915c9e5212575c84c2668c47fcc7f6af7d77fb57,0x64348699393937f939393990c43999994cf30dbb76edc34c86399375ce66674633cc3a17e85f0d3218e64dbdf6f7e59714f1c9e62130990124024f33fe3fe357,0x1f33fe3fe3fc0279f00bf9e7bf85a01417baf85fcf7f3f46c38730bfe13cfc384f3f0e1bf86fe1bf86fcbf9d039999804cf30e4c9732182e643499dab24348693,0xe8813ca62070e881d103af3103e6d102feff8ff013dfcf7fc7f805fe4f7f3e4f7f3cfccc3dfcf3cf3e5fdfcf93e1f1dfdff31fe013cf8073308ff29e43e57f,0xed57574667d2ad4343f578094c7c5a39e537beb5efbeaf7f6c9cec98e4eaf2e89aa60f10f2f5729a5e79f2f298e21eae710f57d6b5ad0590322cfad94c5368a6,0x659492925c279f877d5f0ee6df848790f2070e13cfc387abe1eaf8498650b02bfb85eb359a0bd2393eb379a8aa7d9fad1e7ecfd902409ebccfefa0bd7beefdf,0x62d1cfc38670aac222e16e4d0fb90fc3f0f21e43f378785d9e79e79fb3f72ca7af43fb9e43fdf6142ed5108790fc7f93459e7e8bf73cff7dca4d908421253ca6,0xaa3d469cfd9efbf6a9f79f3ee7c9fefb553b54aa554aa3ca654abdcf3fdf6dc45d9154a790f95514c79e532a995584f3f0ec1bf0edb41f0aa3d51e40e17df84f,0x70e186fcd6b0999acd4b99998170e10a142850b9ad6b3597f59accc207357f0c8b3eb0b5c3e881d5f207440e88199f7547e1f87aa3d51f9bc3e2b9f6a8f3cf,0x124a4f34a457479484973332fe666610399999a2efdfd177efdfbf29092e6b359acd66666661d6b0a9a3e1cd668a6c38730e2f53e6b358ab3359a8727ccccc86f,0x986cc0c79877efdfbe73277efdfbf999999999999999998a7cf9e6ccccc80e14d9e6ccccc5ec7ccccc55999990f0f99999a2fcc22e8bccccccc26666664b84,0x9e7e1c37f0dfc37f0dfc325ce060b9c0d879873219f79e4e494c61b3031e61e2a3b56486390d8787878a8e4e4c8793932986cc0c798615b856e73277cf272481,0xe7be404fc3cf3f0fc3f378536d5661f87c3f3e2f73fb9f87fbef336531e794c4cc3f0f973dcf3fdc2ef3336531e794c142850b7f0e1f879038709e7e1de61de1,0x3381a70c34c86a07333340cf30ed5321a64e4e4f24e4e4c34c8621ccccca67986ddbb76e73261a6435f39999be679877efdfbe73277efdfbf87e1f87e1f99bc,0x1d71d715d870a162e9e3af5c49b0743bc09a126849126c1d0ef026848cc466233448cd1233119884213d4142e2f1d7ae3eac5fd58be8484d0b3108cc4b990d6a,0x2142c603c52e1e311e24e88743194e4d093424893a21d0c6439342466233119a246689199988cccc421087f0bcfe17c70bcfc4fe179fc2fd090985e7c84c2f,0x2142e905ffac733945efaef50baddfae85ffac723eba4dd8217fe875de11c4e4d743a4160a3707845df0786c46b433ee2f11b4f18bec3bc6aa40f10b15da7,0x7178e2e308b3108cdeac5fd58be8484d096f64416ef2bbd301f7b8d078ce7948482e858d4735c67ddeab63eddfb290ca4251da523ec6f3ee3b5eb24e6cb58a7,0xd7f57f674b87f338ff1fe3fc7fb3a5ceeee5227885891988cc4668919a3290850a17fc52e9e381e2cc42331360e877813424d0922421084d83a1de04d0fa8285,0xcb32ccb32090cd3099afeafeafeafeaf99e9e964ff1fe3fc7f8fccf4f4b3cf8773e1c70cc7edf323a1df9c1bbfcd8394c3325c9725d8394c25cafcceafeafe,0xaa9552aa66d531f4f32ca0ede3d9dbd06f1e8eddbccb7954aa4fa1139f8ee73e8ece7e81f996fa7954aa4fb1a39f6e707e707f2884f31d4f3425fca090cd30,0x1d5b56d2d21b79b56b3fe8dba36eb5aad5eb46dd4b47a968b45ad6b645ec8bd1c8bd6b1feec8bd4a77476458b6b568c79491e847c3d090bc85e684d0556a98fc7,0x1d1f21b48a3ead13f68d8fed17a2fd9f3f6b1f3fcaa453ef7200fcac3f3cbc5b5ab1fb1fb3f3f48d23dd45dc783cbc41fb59fc463120cf48d2d21b79b56b5ad6,0xab568bcfda36b553f56c7ec7f7690c73fb3fb8dac7e34def7b56af716b46e117c41fb5a421e1721f9589127dc5ad6b68f90da459f56b5ad6d5b56]) (by decide +kernel)))))
  have e8 : 415 = n36d8.length:=by decide +kernel
  have f9:=S n36cfg (nx:=n36x8) q8 e8 rfl
  have q9 : L n36T 9 n36d9:=(f9 n36d9 (G 1164 n36g (Y n36j 508 2048 [0x9f487a57a5ef2f79690f8f4018ae3a9eae78924079247ff15cf12548853d452167573ce8ea7e438ea7b31c1d4f66f83a9e707ab9ea0f573cb4f07e19e0f5792,0xc14b4e9ecc30b4b4f67185a5a79c1e5a7b273cb4f2d5baeec575beaa7b96c5df85a783cfee42f1fec8500e3c7f310163c7eee73d442f8f7c7beddce7a87c7f7,0x2ae7c1617b28502e3d05c9e3d939f556134f34f35939f554d3d939696969eb782adcb56e5ab740d8b7a41a7bf3e90f4af4a81325ca5a41a7a8a61969e74b4b4f,0x5fa14c7e83b1fa12c7e7be7c7a0dc7fddffa8990f6a3875919190f6f38d5319190e9e3f564645e0e190f643c5a50c87b21e5bdf0cfc3ee5a7abbf643d7863f,0x4e9eae74e9f90e755cf41590a13c646464643d9191066209c42b88470fba9e85f217c7be3df5d4f42d8f8fef0f7ee8233ba10cee82f3ba0fc3df3e3dfc2fe881,0x27d2e1ecf039ef81f39f4b7c7f70bddc1c1bddbc7beecf7f0bdd9d02a1dc78cbc7be7c7bd06f62ce74f3a0565f874e9ece70e9d3ce0f3a7a83ce9e5bd9d3f0fb,0xcb059aa2bc8f2a27c972966f29b2a8a358ced6ed973b5be196f6c7b3b5bb3aced6e706adce0d5b9d3b2c96ab2af1c96490e61d3a74f0299850f676740a783e7,0x12d8eae65116475e58655e3a26c8fdc782f79208cc914e7689723c782f669c4dd16e1b37366e6f669c4dd1661b379acd4e96f65bd9d966b3536536545192a2ac,0x4ca36c3f988f311c61d8f1cea35c32651be19fbbee330546588eb20ad570cb2476cd86518647459d1f6473a74eaf070ea232a238b4a11fe19388e5a670e3e199,0x63af3c4a58af1e39d8e74ca09c328ef0ea31c3a8fb239d3bf73a88ca41cfb8c9d8f1ce9975119481864ca34c82a3dc829d44b91e3a39c3a8cf0c998299fbbee,0x34ba5cc582a49c4ad9053a74ee2ce98723b1dc4af8c91d9e6259c46191d783898b3154471694262ca59c4760985a95320b871dc9661a65c4ab85b1d5d286223c,0x2bb39d8ebb3c73b4b98b31531e52e62a4bc4999054bf897720a75136478e94f0ea4ac82a5bc82ce8a0b4b82a4ec3fb8973128e1d8f1cea4dc48d896b127e4c5,0x151468383ac1b3e0eb03a3ac321c75802ceaf03882bc14415e05a788619e20af248730e9d4c391ce9d491882b12f6258c48f8763a60c8e769731662a64ca5cc5,0xc0b56eba315d6faac1cbe2f4c2d3c412363cfde83f826cc81983c57173c14158158154f173c14267495fcaf4af4b9424d262b0929292924d78ae3ac24a4d0b0,0x532d5ba77c5badd6e3ea5a5a5b05bc98d8271c9539e4af4af4a9c3137e413a649a4c6c9937628b767f85a5b06d185a5b03a5a5b082969d86196c0e205b05102d,0x12a560f41bccef0e9d8369c3a760740a8b39d81c40ec1440ec0b7b3b0c3ecec15ce9d86439d578415e82bd0417904e59033078de3cf04ed86c0d81a9f1e78275c,0x164648398c5ed8c8c8af048f8053a05820cc827ec3a8c70e9d8014a9de7852cac3b8154cef3c2969f6f76f7707069bd02bdc13ee3c9ff1e029d5018054f989bd0,0x12a560a1b0ff628cc511866d0151586542e26a1f2054ac325078a27321fab2321d32c906ad864ec3d44c905e0e1920c90169432419205b961c30f22d82e6c5764,0x475926f78cf7075925e0e15e16485a50af0b2586ae789249186547619646464648323240cc0c95bac1486158158154eeb051f89a84cc946e6467251799649e50,0x18550dc2b89c586df894d67893764b86e28595c4a6724875da4929dc925318ae78928596165d564a4a498862bc936ac579261f8755fb92c87c8757ee4987630dc,0x16db5e61e1b605c36dabe7675b2d2d2d5e0e30dbc36c5a5186de1b78786dabe1e1b6adc3576d24e76ffb5079455379da32c5399db7739e154370adc2b70addce7,0xe5df25419da33ccbb6d0811baa2c6c6ed8ddbedb42046ea871b1bb65ad96b7db7d8fa9696e1b65a5bb3b2adefdce9d9d393dab72c8e837d91b96ec96b0ccc3c3,0x16cb5b2dd9d956bdddeece8155af19780fb2072dc3d95696b0bc3a75b6d9874eb6740abff0e9d6d9f61d3ad9c3675b386ceb78675b573a75b569d576d25677dfb,0x5b68198786daf07186de1b62d327c36f0dbc3c36d5f0f0db56e1abb6050299efdd52e76740ad9c01e96d81db03b7db67007a5b6076e0a5b86d969d2deceb605,0x5938deaab6376c6edf6db271bd556c6ec9cb4b70db2d2d6fb6fb6cb5b2dd9d956f7ee74ece9c9ed5a74569d06fb2372dd92d2d2d2d02e1b6d673b3adafecc3c3,0x9b2eab25aacb24add5755955baaeab29dd5755955baa9d955baaeab2ab755d565383755955a6eaa7892c3d56549789333b5559dfb5099dfbaa8ced1a62a9cedb,0x44727986b1315baa880b3ac6c120af415ec906e64abb1e82e4f1bf39e6fe24d9b9b37366e6fce79bf89366eb75badd6eb75b9b29b2892892892892892892cde5,0xac6c10751056757159c457114c62bac5c115d7ae2b4c6411b6e2bec561821d567888b046b58af30e88ae3aaf07021c43a8105a50b07141c08b830b55962b1cc3,0xabdc5738a0438875878a043a810ea043a810e21d6162810ead4098ad5718ad44f8ad56f8ad4e189bf15aadb15ae2b542b443887ff15d63e08ae22b88ae9af075,0x11d4ebf4478235bc7e7445cf8fd9046858fd58608bc1c6491fa8105a50b4f1f9c085aff0c4c37faa890b3ad7c1126e21dc5818aef142e20ec57f8aeb13e6235c,0x17f9247eb5728bd27fd27fd2c923f5a99d27eada2acec56a28c56acdc56a71c56accc7fd2e93f40183aad7c1075115c457115c457115c457114ce2bad6c1075,0x1365929292929292859616592922d925bd8af24dbb15e48eabc94155e496ee2bc9343c5792388592510b25aaab9e24927651568e286ca2ad0c4fb88db16962cfc,0x1c87c871d648438eabc1c2bc2c90b4a15e16496f2586783c49415e7ef65455bf8f417278de1cf0aa0d853614d8537873c2a836156eb756adcb56e5ab756ade165,0x179fa2e78550fe15e857a857a45cf0aa1ea14e92bf95e95e94e929d258594e878925cb92525243ac92e4c1d61649442a924ad516e62bc936fc57925b78747592,0xed0f0783c77247475929285961655145b58af24dc315e48eabf6b2715e49a262bc92f070af0b242d285785925bc9619e0f12493f1e7ef287ca2ae2c791be2e3c,0x15792c8757925918af24d2315e49783857859216942bc2c92de4b0cf0789202814cd1574e76740afd573c2a87f0bdc281e14caae7855066166b359acd66b3585,0xbcfde5119455d78f238c5d98f3f1dcf0aa1fc2bd0af50af43b9e1543d429d257f2bd2bd29d253a4b0b29d251d64976e0eb252525250b2c2a924ad532483a9d,0x12d36536555b85ab76e385ab73a5ab782969d970cb4b578382d356e2d282d356e5ab759992af9c95e95e955b62b5c957d6652cde5365514d5659262592c9251c,0xab7c972940f29aa29ac516e76553d8764b21cee43cb25057a0af6483f325f18f417278d03cf375f986cdcd9b9b37340f3cdd7de1b375badd6eb72d2d5bafdc2d,0x15bb03c9a814eca74b7b9acd4d94d9555e2acc3a74ecaddf1b961d3a7653a05549874ecad2f0e9d9578383a69d945a5074d3b2969d9566e4ac07253b356058765,0x8b4a0b4d5b96add6764bde57a57a557192e52cde5365514d5659262992c9253c029d02e4843326019da39c3a740a6e9e703d2cd039a0737b374f381e96681fb,0x72ef9307c7a0b93c6c5e79bb09c366e6cdcd9b9b179e6ec230d9b9696add8561696add6eb75b9b29b2e196969d2d5bc14b4ecaa8f0b56ed370b56ebc1c169ab7,0x1970db3b2e1b69ef25c36d88e4b86da8970db38f178bc5e2f178bc5e23c492d6c125115bb456cae67049562e09288ad946f2b8b55d565d565922d9282bddde,0x2ae71e32f0155cee439d57ec0ef78c0ef41bc95b3befda89cefdd8ae768eb18b676d84e71bb18c6c6ed8ddbedb09ce3762f8d8df0db40f92e1b6c4f253ada2ec,0x9d029d02ba88e9df18de703d2fc607ec0e07ecc8de703d2cc81c0abc1d38038b475401cec1bddbddc160cec1bddbc052def0fb3b06f760759f8f31bc7bb3a05,0x594e2ebc933c99d92e2e9c57589b3190e2e2c5618abf15d36e347c6418aeb872eba96a57555d8a6f18ae2dfc02814ca11c32c6b00a74e9d6398754be1d02b73c,0x3a92f03f538ba8b4df3146a4717555188171956307c54b88a71936300c54189cb191e2f8cc353f89eb13ce16a78c72b8e5330d91616af7cbaea5a95d5686201c,0xa1ec6598c9319191919197632dc65789fb11de328c6358c8c8c87540e230c45f8d87193e1d6338c8c8c9a90fd6eadfb352baea575d4aeba90fd6eadf7352baa8,0x181582881c41440e13059e0dff1356e4adc8ce4adcb0f2d5618702dcb24e989afacca054ac0457115c457115d6360871163608af05c983ac0a95808ae22ba58c,0x4e9c9ed5b86af0c382be1ab533a436605b87b2ad2d4b5865a4e19648219c4318dd320d1b1a2e1d8243c32d932074cc10964190e40cc0c8eb02a0b3c1c0615815,0x3de1c1a561dc3ee1de0c8f20661d9696c1b43cf07058dc1b8370510c3861c0e1343cf070389b681b0b70db2d6fb6fbc3c36f0db2d82fdc2d2d86cc15bdfb9d3b,0x8140a5bde1f6760deedeedeec0eb471e69d8f76740a054498755cee439dc873aafdabbc78cbc077bc6077a0de4b79df7ef0e086b30f0e0d3330cec122e244cc3,0x5a861d3b314e9d3a053284f0cb24c029d69f80502a42c3ad830e817c7f79c0f4bf181c0a07a581fb02af074e00e2d1d50070299fbce07a59903f6f76f770583,0x1e4bca9f153661bdaa89862306c60b85af1d45791e3b02c3bc97b92f725ee4bc2203c57735822b9d3a74e9d1d4e8ea22b88ae22b88ae229dc57733822b9d3a05,0x111ae63d1cec73aae3aa8ac4298d77192e282c7911608d930463f8f280c3b1dbd6473aa187395138ac50544a1e381140870f1d8f1cea861ce544e0f14151725e,0x2de1b671b2376fb6dcf38ddc2636376cb5b2d3a75b3ad96f674b7b6cb5b2dd9d956bddde56e1abb786dabe1f71e3f6ad795af0df646e5bb25a88f0443f8f375c,0x60aebab3f673b1dbd6473aaf7135c7902a561929cc62d9961b705c3c36e0b871fb8fd9696f6a2f3bf764d905c3c36f0db82e1f71e3f6db9e71bb8bc6c6ea1bc3,0x1823ec8e758e61d2a8b3c1c661582881c41440e20560553459e0e171355399363ccb0f22d861c0b723b1e39dc93ca054ac1696202c6c58bb3165e2cac578364c,0x1c9208b5f04573d76e0ea23aceaee6b045758f822b88b9715cf7cf8f115c457648221c4418ddb20d7f1af6260c8e763b4fc3a8fb1d451e085720ca30e9d81d,0xb32c6678a332165389ff11e6362c6378a0f383d41e710c2ce7b8dc85f1ef8f7d0b39ee1b1f1f87df553f0cf2defde1efdd156776039dd39e775f387be7c7ad7c,0x70dbedb6079db69df0b70db2d3f64f56e1ab9f867abe1bf85ff6ff93dab5fab5f9fb2796ec968ea7a66c4cf874f6eb879d6a589732169d8a471496321edd30f,0x27b53cc302a5fc4bb87b78c3fb527987867e19ecd330d46e42cab3b47b8d8f3b507e19f8679c42979cf71d90b67b67b6979cf70f8d9f8786de1b65a7b0ac2d2d,0x3112b02a9fa8a0e2313c3c8b618702dcbbc3977cbbe5927940a9582d8c7eaf06e99057a2c2fccbf6bb8fd5fe26fe054ac327fddf96969e9a730d3467674fc3,0xc2fcec78e756063f6938fcf7cf8f82bfeefd9190f4d5864ec1bb640e994bd909964648324190f65d8cb7195e40cc0ca882f1ea23880b4e471440e069ea2838fc,0xc2cb30ec78e7541e707a83ce21c59cf72190be3df1efb1673dc4e3e3f0fb969f86796f75559dcf6f187f73b1e39def05ef053df3e3d6ce3f573dbae1eaf45,0x2a140b4a8713ae381c5f78b5314386c514b50e0f142850a142c2c50dff1478950c5f141d3a7a61c98b1d30e473a7b50c3a754ae296c643dbb61ecd719b628ec,0x34b50e2b142c3c50e031478950c6314263ca5b89ca5a843782d0b4a05a514b514b51f885b1c4637dca5a40c70b94b1697816aaad5570f8c232968b31c2652c5a,0x150a296993296e43296a5305a502d28169486217c71f8dfb2969071c6652c5a50a05aaab555c76309ca5a2dc71794b54589db1c162fcc50a14285ab8a1c6e28,0x8b4bc0b54b])) (by decide +kernel))
  have e9 : 40 = n36d9.length:=by decide +kernel
  have f10:=S n36cfg (nx:=n36x9) q9 e9 rfl
  have q10 : L n36T 10 n36d10:=(f10 n36d10 (U 1024 51 [0x1e07a230741e0741e0741e0741e07a220741e829fd87e14826008721382204866120781d0741e835fc87a1120c8386e10832038620f0781d0741e82e078560e,0x2027fe2186a067fa2085e058061d8581d]) (by decide +kernel))
  exact hh5 n36B q10 (by decide +kernel)
def U0:=0x55ffff33eee0ee20
theorem B0 : baseOK U0 n36R [(0,4,5),(1,5,7),(2,1,5),(3,1,9),(4,6,22),(5,0,32)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n36R U0 11 :=
  hh59 (show hh20 true n36R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],true) from mkMap (m:=0xcb8743) n36B n36L (by decide +kernel))

def raw : Nat:=6196952210801225248
def wit : Circuit:=⟨[⟨.and,[3,0]⟩,⟨.or,[4,3]⟩,⟨.not,[1]⟩,⟨.or,[1,0]⟩,⟨.or,[3,2]⟩,⟨.and,[10,9]⟩,⟨.or,[8,7]⟩,⟨.and,[6,4]⟩,⟨.or,[11,5]⟩,⟨.and,[14,12]⟩,⟨.and,[13,5]⟩,⟨.not,[16]⟩,⟨.and,[17,15]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh6a legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh37 (T:=raw) (Tp:=U0) (V:=13) (p0:=5) (p1:=7) (p2:=15) (p3:=63)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128281__k13

theorem PEqualNP.Outside.V_meta_128281__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196952210801225248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196952210801225248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128281__k13.upper, PEqualNP.Outside.V_meta_128281__k13.lower⟩
