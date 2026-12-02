import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127673__k14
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
theorem hh78 {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
private lemma hh7c {u target k S} (h : Live u target k S) : S.card ≤ k + 1:=by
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
theorem hh7e (a : Sig) : nrm false a = a:=rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh70 {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem hh71 {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact hh70 h
  · exact h
def prime (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem hh21 (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh7f (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,hh21,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
private lemma hh2a {w : List Sig} {a : Sig} (h : hha w a) :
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
  rcases hh2a ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases hh2a hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem hh5f {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh7e] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh7f d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh3e a,hh3e b⟩)
theorem hh1e {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=hh71 hp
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,hh21,bit_one,Bool.and_true]; simp only [ite_true,hh21,bit_zero,Bool.or_false]]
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
          exact hh5f d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact hh1e (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma hh60 {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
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
    obtain ⟨l,T,hl,hu,hT⟩:=hh60 ht rep' hs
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
      rw [hh21]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [hh21]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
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
def hh1 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,hh1 u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ hh1 u bank a ∧
      hh1 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : hh1 u bank a) (hb : hh1 u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : hh1 u bank a)
      (hb : hh1 u bank b),motive p bank h →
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
theorem hh26 {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh5d {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem hh19 {R} {a : Wire R} (h : Constant a) : Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a:=by
  have : Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh19 h,hh19⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh18 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh1 u bank a) : hh1 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh19 h))
  · exact Or.inl h
theorem hh4a {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh4c {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : hh1 u bank a) (hb : hh1 u bank b) : hh1 u bank (combine op a b):=by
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
theorem hhf {R u} {bank v} (w : Wire R) (h : hh1 u bank v) : hh1 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh6b {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : hh1 u bank a) (hb : hh1 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh1 u next (combine op a b) ∧
      (∀ v,hh1 u bank v → hh1 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhf _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh4b {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh1 u bank a) (hb : hh1 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh1 u bank x ∧ hh1 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh18 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh18 hu ha,hb,cost_inv a,rfl⟩
theorem hh64 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh1 u bank a) (hb : hh1 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh1 u next (comb d a b) ∧
      (∀ v,hh1 u bank v → hh1 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4b hd ha hb
  rw [e,← cx,← cy]
  exact hh6b roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh3b {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh1 u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh64 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh5d a (kept kb b rest) ka
    have hlen' := hh5d b rest kb
    rw [hh26] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh26,hh26]
    omega
def observe (a : Sig) : Wire Row:=fun r=>bit r a
def table (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh13 (f : Wire Row) (r : Row) : bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh1f (v : Sig) : table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact hh13 (observe v) ⟨j,hj⟩
theorem hh51 (f : Wire Row) : observe (table f) = f:=by funext r; exact hh13 f r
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
theorem hh81 (f : Wire Row) : table (inv f) = neg (table f):=by
  rw [← hh1f (neg (table f)),obs_neg,hh51]
theorem hh68 (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [hh13,hh21,hh13,hh13]; cases d <;> rfl
theorem hh1c {u} {bank : List (Wire Row)} {a} (h : hh1 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh1e
    cases b
    · exact Or.inl (bit_ext fun i=>(hh13 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh13 _ i).trans (bit_one i).symm)
  · have:=hh81 a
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
    rw [List.map_cons,List.map_cons,hh68] at sub
    have rep:=hh5f d (hh1c ha) (hh1c hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh60 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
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
theorem hh72 {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : hhc T = true) (nR : roots.all hhc = true)
    (h : Reach u (roots.map observe) p bank) (hit : hh1 u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1c hit
  rw [hh1f] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [hhc,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh47 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,hh1f,List.map_id']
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
theorem hh34 {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v) : a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=hh14 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh27 {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh1 u bank (observe T) → L ≤ p
def hh5 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh42 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh31 {u roots T L} (hp : proper T) (nT : hhc T = true) (nR : roots.all hhc = true)
    (essential : ∀ a ∈ roots,hh42 T roots a)
    (noRun : hh5 u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh72 hp nT nR h ha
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
theorem hh23 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  (∀ a ∈ rootsW R,hh42 (W T) (rootsW R) a) ∧ proper (W T)
theorem hh20 {T R E} (h : baseOK T R E = true) : BaseP T R:=by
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
  have b:=hh20 hB
  exact hh31 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh5b {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh77 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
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
    have hz:=hh3c tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,hh5b (hn.erase _) b,hh5b hn a]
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
    have sc:=hh7c tail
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
theorem hh6d (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem hh6e {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh7b {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [hh4d,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,hh6d]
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
theorem hh75 {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd : l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,hh5 u (W T) k (s.map W).toFinset
theorem hh6a (u T k) : LevelN u T k []:=fun _ h=>by cases h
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
theorem hh6 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh3 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh52 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh3 rows) = kept k (hh3 rows a) (ws.map (hh3 rows)):=by cases k <;> rfl
theorem hh2b {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh3 rows (comb d a b) = comb d (hh3 rows a) (hh3 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh59 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh3 rows goal) s (ws.map (hh3 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh52,hh2b] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3a {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh3 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh3 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh1 u bs (hh3 rows goal) → L ≤ q) :
    L + mass (ws.map (hh3 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3b nc (hh59 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh2c (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh1 u (roots.map observe) (hh3 f (observe a))) ∧
    ¬Constant (hh3 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh1 u bank (hh3 f (observe (W T))) → s.2.1 ≤ p) ∧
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
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,hh1 u bank (RF f v)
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
    (h : av u d P v = true) : hh1 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh18 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh1 u bank (RF f a)) (hb : hh1 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh1 u next (RF f (nb o a b)) ∧ ∀ v,hh1 u bank v → hh1 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2b]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4b (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh1 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh7d {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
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
    hh1 u bank (RF f v):=by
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
      have out:=hh18 hn.1 got
      rwa [inv_inv'] at out
    · exact got
theorem hh2f {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,hh1 u bank (RF f v)) ∧ acc + sumc d l = s0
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
  | cons v l ih=>rw [List.map_cons,hh26]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh5c {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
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
    ∀ p bank,Reach u (roots.map observe) p bank → hh1 u bank (hh3 f (observe (W T))) → c.2.1 ≤ p
theorem hh76 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh5 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh1 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh1 u bank v → hh1 u bank' v) ∧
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
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh1 u bank' v:=by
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
    rw [kid_map,hh26] at bound
    have m1:=hh5c dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=hh5c dom kb b (rest.map (RF f))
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
    exact hh18 hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,hh2c u R T s)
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
  obtain ⟨bank,b1,b2⟩:=hh7d q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh57 dom b2,lo⟩
def rename (f : Row → Row) (a : Sig):=table fun r=>bit (f r) a
theorem hhe (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a:=hh13 _ _
theorem hh73 (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [hhe,bit_bin]
theorem hh74 (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [hhe,hhe,hr] at he
  exact he
theorem hh35 (f : Row → Row) : rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhe f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhe f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh65 {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh74 f onto
  obtain ⟨fz,fo⟩:=hh35 f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh73] at fresh ih ⊢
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
def hh63 (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem hh36 : ∀ (i : Fin 5) (r : Row),hh63 i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold hh63; decide +kernel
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
theorem hh5e : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi : i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b):=hh5e l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [hhe,hhe,(hh36 ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh6f {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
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
      have onto : Function.Surjective (sig i):=fun r=>⟨sig i r,(hh36 ⟨i,hi⟩ r).2⟩
      have r2:=hh65 run (sig i) onto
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
theorem hh24 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y:=by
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
  have hadd:=hh24 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem hh22 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh16 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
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
def packU (Ab Ac : Nat) (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then Ab else 0) (Nat.mul (packU Ab Ac w ms) Ac)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,hh23]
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
    simp only [List.map_cons,packU,tb_lor,hh23]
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
theorem hh28 (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh28 w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh23]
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
    simp only [List.map_cons,packVraw,tb_lor,hh23]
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
  · obtain ⟨v,hv,hvp,hvq⟩:=hh27 run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
theorem hh29 {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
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
def chkBr (u : Bool) (Aa k rlen n0 n1 nl : Nat) (cuts : Index CutV) (Al : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (Ae Af : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m Aa) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts Al perms nx (Ae ++ Af) a b z ka kb h then some hs' else none
    | []=>none
def hhb (u : Bool) (Aa k rlen n0 n1 nl : Nat) (cuts : Index CutV) (Al : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (a b z Aj Ak Ai kz : Nat) (Ae Af hs : List Nat) : Option (List Nat) :=
  let m0:=Nat.lor Ai kz
  match chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z true true (Nat.lor m0 (Nat.lor Aj Ak)) hs with
  | none=>none
  | some hs1 =>
  match chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z true false (Nat.lor m0 Aj) hs1 with
  | none=>none
  | some hs2 =>
  match chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z false true (Nat.lor m0 Ak) hs2 with
  | none=>none
  | some hs3 =>
  chkBr u Aa k rlen n0 n1 nl cuts Al perms nx Ae Af a b z false false m0 hs3
def pairKill (u : Bool) (Aa k rlen n0 n1 nl : Nat) (cuts : Index CutV) (Al : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va Aj b ub vb Ak Ai : Nat) (Ae Af hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb true Aa k rlen n0 n1 nl cuts Al perms nx a b z0 Aj Ak Ai (Nat.xor (Nat.land ua ub) (Nat.land va vb)) Ae Af hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else hhb true Aa k rlen n0 n1 nl cuts Al perms nx a b z1 Aj Ak Ai (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) Ae Af hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else hhb true Aa k rlen n0 n1 nl cuts Al perms nx a b z2 Aj Ak Ai (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) Ae Af hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else hhb true Aa k rlen n0 n1 nl cuts Al perms nx a b z3 Aj Ak Ai (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) Ae Af hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb false Aa k rlen n0 n1 nl cuts Al perms nx a b z0 Aj Ak Ai (Nat.land (Nat.land ua ub) (Nat.lor va vb)) Ae Af hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else hhb false Aa k rlen n0 n1 nl cuts Al perms nx a b z1 Aj Ak Ai (Nat.land (Nat.lor ua ub) (Nat.land va vb)) Ae Af hs1
def goBK (u : Bool) (Aa k rlen n0 n1 nl : Nat) (cuts : Index CutV) (Al : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va Aj : Nat) (Ae : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,Ak) :: bs,_ :: Af,_ :: sfs,Ao,hs =>
    let Ah:=match sfs with | x :: _=>x | []=>0
    let Ai:=Nat.lor Ao Ah
    match pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj b ub vb Ak Ai Ae Af hs with
    | none=>none
    | some hs' => goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj (b :: Ae) bs Af sfs (Nat.lor Ao Ak) hs'
  | _,_,_,_,hs=>some hs
def goAK (u : Bool) (Aa k rlen n0 n1 nl : Nat) (cuts : Index CutV) (Al : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (Ae : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,Aj) :: as,_ :: Ag,_ :: sfs,Ao,hs =>
    match goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj Ae as Ag sfs Ao hs with
    | none=>none
    | some hs' => goAK u Aa k rlen n0 n1 nl cuts Al perms nx s (a :: Ae) as Ag sfs (Nat.lor Ao Aj) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u : Bool) (Ab Ac Ad Aa : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw:=packU Ab Ac w PM
  let vw:=Nat.mul (packVraw w QM) Ad
  let vw' := bif u then vw else Nat.sub Aa vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl Ab Ac Ad Aa : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (Al : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let Ap:=s.map (mkWI u Ab Ac Ad Aa PM QM)
    goAK u Aa k (s.length - 2) n0 n1 nl cuts Al perms nx s [] Ap s (suffOr Ap) 0 hs
def hh25 (u : Bool) (T k n0 n1 nl Ab Ac Ad Aa : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (Al : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al perms nx s hs with
    | none=>false
    | some hs' => hh25 u T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al perms nx ss hs'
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
theorem hh6c {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ s ∈ next,hh5 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh5 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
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
        apply hh6f l hsym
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
              exact hd.1 ⟨y,hy,hh5e l hlt5 he⟩
          exact hgen _ (hh7b nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ hh29 hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact hh76 (ht.1 q (hct ▸ hh29 hg)) ho4 nk hi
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
  have hvw : vw < 2 ^ (M * N):=hh32 N M (packVraw w (Q.map (Nat.pow 2))) (hh28 w Q)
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
    rw [hh33 N M (packVraw w (Q.map (Nat.pow 2))) (hh28 w Q) i j hi hj,hh3f w Q j hj]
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
theorem hh62 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh4e u P Q
  | x :: xs,hxs=>by
    have ih:=hh62 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {Ae Af hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh5 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (Ae ++ Af) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (Ae ++ Af) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (Ae ++ Af).length) (hfit : (Ae ++ Af).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((Ae ++ Af) ++ extra))
    (hefin : (((Ae ++ Af) ++ extra).map W).toFinset = (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      Ae Af a b (nb o a b) ja jb m hs = some hs') :
    hh5 u (W T0) k (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (Ae ++ Af) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hh6c ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact hh45 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem hh55 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {Aj Ak Ai kz : Nat} {Ae Af hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh5 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (Ae ++ Af)).Perm s)
    (hfit : (Ae ++ Af).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts Ai (Ae ++ Af))
    (hka : KMaskCov u t.mts t.xts Aj [a]) (hkb : KMaskCov u t.mts t.xts Ak [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : hhb u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) Aj Ak Ai kz Ae Af hs = some hs') :
    hh5 u (W T0) k (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk : opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (Ae ++ Af)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (Ae ++ Af) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((Ae ++ Af).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (Ae ++ Af)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (Ae ++ Af) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases hh6e hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold hhb at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (Ae ++ Af).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set Aa:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=ct
  set Al:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor Ai kz
  cases h1 : chkBr u Aa k (s.length - 2) n0 n1 nl cuts Al t.perms nx Ae Af a b z true true (Nat.lor m0 (Nat.lor Aj Ak)) hs with
  | none=>rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u Aa k (s.length - 2) n0 n1 nl cuts Al t.perms nx Ae Af a b z true false (Nat.lor m0 Aj) hs1 with
    | none=>rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u Aa k (s.length - 2) n0 n1 nl cuts Al t.perms nx Ae Af a b z false true (Nat.lor m0 Ak) hs2 with
      | none=>rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (hh9 hkR hkz) (kidW_append_fin (Ae ++ Af) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (Ae ++ Af) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (Ae ++ Af) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) (hh9 hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (Ae ++ Af) a b z true true) h1
theorem hh66 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a ua va Aj b ub vb Ak Ai o : Nat} {ja jb : Bool}
    {Ae Af hs hs_out : List Nat}
    (ht : TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (Ae ++ Af)).Perm s) (hfit : (Ae ++ Af).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a,ua,va,Aj)) (hb : WInv u t.mts t.xts (b,ub,vb,Ak))
    (hkR : KMaskCov u t.mts t.xts Ai (Ae ++ Af))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va Aj b ub vb Ak Ai Ae Af hs = some hs_out) :
    hh5 u (W T) k (kidW (Ae ++ Af) a b (nb o a b) ja jb).toFinset:=by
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
          a b (Nat.land a b) Aj Ak Ai (Nat.land (Nat.land ua ub) (Nat.lor va vb)) Ae Af hs) with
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
          a b (Nat.land a b) Aj Ak Ai (Nat.xor (Nat.land ua ub) (Nat.land va vb)) Ae Af hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) Aj Ak Ai (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) Ae Af hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) Aj Ak Ai (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) Ae Af hs2) with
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
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh22 ua ub _ ha.1) (@hh22 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh22 ub ua _ hb.1) (@hh22 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {Aa k rlen n0 n1 nl : Nat} {cuts : Index CutV} {Al : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat}
    {a ua va Aj : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs Ae : List Nat) (Ao : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q Ao Ae →
    goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj Ae ws wsWs (suffOr ws) Ao hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW : List Nat) (Ai : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (Ae ++ ws.map Prod.fst) ∧
      KMaskCov u P Q Ai (pW ++ bW) ∧
      pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj w.1 w.2.1 w.2.2.1 w.2.2.2 Ai pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs Ae Ao hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=hh62 u P Q tl htl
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
        cases hpk_eq : pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor Ao sf) Ae tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨Ae,tlWs,Nat.lor Ao sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor Ao hd.2.2.2) (hd.1 :: Ae):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 Ao = Nat.lor Ao hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u Aa k rlen n0 n1 nl cuts Al perms nx s a ua va Aj (hd.1 :: Ae) tl tlWs (suffOr tl) (Nat.lor Ao hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: Ae) (Nat.lor Ao hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,Ai,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {Aa k rlen n0 n1 nl : Nat} {cuts : Index CutV} {Al : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs Ae : List Nat) (Ao : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q Ao Ae →
    goAK u Aa k rlen n0 n1 nl cuts Al perms nx s Ae ws wsWs (suffOr ws) Ao hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (Ai : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (Ae ++ ws.map Prod.fst) ∧
        KMaskCov u P Q Ai (pW ++ bW) ∧
        pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 Ai pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (Ai : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (Ae ++ ws.map Prod.fst) ∧
        KMaskCov u P Q Ai (pW ++ bW) ∧
        pairKill u Aa k rlen n0 n1 nl cuts Al perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 Ai pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs Ae Ao hs hs_out hwsWs hws hkP hgo x hx y hy hxy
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
        cases hbk0 : goBK u Aa k rlen n0 n1 nl cuts Al perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 Ae tl tlWs (sf :: sfs) Ao hs with
        | none=>rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u Aa k rlen n0 n1 nl cuts Al perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 Ae tl tlWs (suffOr tl) Ao hs = some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs Ae Ao hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,Ai,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs Ae Ao hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,Ai,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor Ao hd.2.2.2) (hd.1 :: Ae):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 Ao = Nat.lor Ao hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u Aa k rlen n0 n1 nl cuts Al perms nx s (hd.1 :: Ae) tl tlWs (suffOr tl) (Nat.lor Ao hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: Ae) (Nat.lor Ao hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: Ae) ++ tl.map Prod.fst).Perm (Ae ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,Ai,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,Ai,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,Ai,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh5 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=hh20 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh75 ha
    have lt:=(asc_ok ha).2
    have hTm : W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let Ap:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : Ap.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ Ap,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply hh77 ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac : a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ Ap,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ Ap,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc : xa.1 ≠ xc.1:=by rw [exa,exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] Ap s (suffOr Ap) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok Ap s [] 0 hs hs_out hfst.symm hwinfo (hh4e u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW Ai hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts Ai (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 Ai pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        hh5 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW Ai hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact hh66 ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,Ai,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,Ai,hs',hs_r,hperm,hkR,hpk⟩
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
      have hfl:=hh78 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh30 {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    hh25 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh25 at hl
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
def cfgChk (t : Tabs) (n0 n1 Ab M N Ac Ad Aa : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq Ac (Nat.pow 2 t.xts.length) &&
  Nat.beq Ab (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq Ad (mkRep t.xts.length t.mts.length) &&
  Nat.beq Aa (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 Ab M N Ac Ad Aa : Nat) (PM QM : List Nat) (cuts : Index CutV) (Al : Index KwM) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  Ac = Nat.pow 2 t.xts.length ∧
  Ab = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  Ad = mkRep t.xts.length t.mts.length ∧
  Aa = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ Al = toC16 (t.kws.map mkKwM)
theorem hh4 {u R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hf : Index.flatten cuts = t.cuts)
    (hc : cfgChk t n0 n1 Ab M N Ac Ad Aa PM QM = true) :
    DagCfg u R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem hh39 {u R T E t k next Wpart n0 n1 nl Ab M N Ac Ad Aa PM QM cuts Al} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts Al)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : (Index.flatten nx) = next)
    (h : hh25 u T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al t.perms nx Wpart hs = true) :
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
theorem hh61 (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh80 (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he : sample r = fun i : Fin 6=>r.val.testBit i.val:=funext (hh61 r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh80]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates hh7).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,hh58 _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh5a (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh61]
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
theorem hh67 (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [hh5a]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh69 {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates hh7).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates hh7).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← hh67 x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh20 hB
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
  have nd : hh7.Nodup:=(hh20 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh3b (hh1a (hh20 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh79 (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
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
      exact hh79 g (hgs g (List.mem_cons_self ..)) a b hle hj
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
        hh17 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh2d p0 p1 h01) C.output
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
        hh17 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh2d p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh2d p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh2d p2 p3 h23)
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
          apply hh17 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true:=hh1d g hgop hpre01 hv1
        have hstep01:=hh50 l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply hh17 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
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
def hh7a (base width : Nat) (words : List Nat) : List Nat :=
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
    (h : hh3d R T R' G d vs m fl = true) : hh2c true R T (d,k,vs,fl):=by
  have bp:=hh20 b
  simp only [hh3d,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f : Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r : Row) : bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ rootsW R,hh1 true ((rootsW R').map observe) (hh3 f (observe a)):=by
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
      have av : hh1 true ((rootsW R').map observe) (observe (W (xN j))) :=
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
        exact hh18 rfl av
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
      change hh1 true bank (inv (observe (W G))) at ha
      have hh:=hh18 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
def U (b n : Nat) (ws : List Nat) : List Nat:=hh7a b n ws
def WX (len b n : Nat) (ws : List Nat) : Index Nat :=
  toC16 ((U b n ws).take len)
def PX (radix len b n : Nat) (ws : List Nat) : Index (Nat × Nat) :=
  toC16 (((U b n ws).take len).map fun w=>(Nat.div w radix,Nat.mod w radix))
def hh15 (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=hh15 w
    let d:=hh15 (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,hh15 (Nat.div w 65536)]
      | _=>[a,d,hh15 (Nat.div w 65536),hh15 (Nat.div w 16777216)])
def JC (base : Nat) : Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map hh15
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
abbrev Z:=hh6a true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e):=hh49 hd he
theorem S {T R E t n0 n1 Ab M N Ac Ad Aa PM QM cuts Al k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 Ab M N Ac Ad Aa PM QM cuts Al)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : hh25 true T k n0 n1 nl Ab Ac Ad Aa PM QM cuts Al t.perms nx d hs = true) :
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
abbrev hh0 R T (ss : List SliceD) := ∀ s ∈ ss,hh2c true R T s
theorem zNil {R T} : hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h : hh2c true R T s) (hs : hh0 R T ss) :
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
theorem hh2 (z b) : Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd : Index Nat:=WX 757 18446744073709551616 32 [0xfff00000fff00000ffcc0000ffcc0000ff300000ff300000ff00ff00ff000000ff000000ff000000fafafafafafa0000fafa0000fafa0000faf00000faf00000f5f00000f5f00000f0f0f0f0f0f00000f0f00000f0f00000f0c00000f0c00000f0000000f0000000eeeeeeeeeeee0000d0d00000d0d00000c0f00000c0f00000aaafaaaf00000000aaaaaaaaaaaa0000aaaa0000aaaa0000a0a00000a0a000005f5a5f5a5f5a0000555f555f00000000444444444444000030300000303000000ff000000ff000000f0a0f0a0f0a00000e0e0e0e0e0e00000a0a0a0a0a0a000000f0000000f000000000ffff000000000000aaaf000000000000555f0000,0x20202000202020000ffff0fff0fff0000ffff0000ffff0000ff0f0000ff0f0000faaaaaaaaaaaa000f0ff0000f0ff0000f00f0000f00f0000f000f000f0000000f000f00000000000f000a000f000a000f0000ffff0000000f0000000f0000000f000000000000000eeeeeeeeeeeee000e000eeeeeeeee000e000e000e000e000ccccc000ccccc000cccc0000cccc0000c000c000c000c000afffa000afffa000aaaaa000aaaaa000aaaa0000aaaa0000a000a000a000a0008888800088888000555500005555000050000000f00000005000000050000000444440004444400033330000333300000ffffffff00000000fffafffafffa0000fff0fff0fff0,0xf0f0f000f0f0f000f0aafa00f0aafa00f030f000f030f000f000fa00f000fa00f000f000f000f000f0005000f0005000f0000000f0000000ee00ee00ee00ee00ea00ea00ea00ea00d0d0d000d0d0d000cccccc00cccccc00cc00cc00cc00cc00cc00cc00cc000000c0c0c000c0c0c000c000f000c000f000ba00ba00ba00ba00af00aa00af00aa00ae00ae00ae00ae00aaf0fa00aaf0fa00aaaaaa00aaaaaa00aa00fa00aa00fa00aa00aa00aa00aa00a0a0a000a0a0a00066006600660066005f0000005f0000005500aa00aa00aa0055000000550000004400cc00cc00cc0032003200320032003030300030303000300030003000300022002200220022,0x5500ff005500ff005500550055005500505aaaaaaaaaaaa05050a0a0a0a0a0a05050000ffff0000050500000f0f00000505000005050000050500000000000005000f000f000f00044404440444044404040c0c0c0c0c0c02a202a202a202a2022202220222022200ffff0000ffff0000ff00ff00ff000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00aa00aa00ff003000ff003000ff000000ff000000ff00000000000000fe00fe00fe00fe00fc00fc00fc00fc00fafffa00fafffa00fafafa00fafafa00fa00fa00fa00fa00fa00f000fa00f000fa00aa00fa00aa00f800f800f800f800f500f000f500f000f200f200f200f2,0xf0f0000000000000f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0cffcc0f0cffcc0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f000f000f000f080f080f080f080f00ff000f00ff000f000f000f000f000eee0eee0eee0eee0e0e0e0e0e0e0e0e0e0e00000e0e00000e0e0000000000000e0a0e0a0e0a0e0a0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0b0a0b0a0b0a0b0a0aff0a0a0aff0a0a0ace0ace0ace0ace0aaa0aaa0aaa0aaa0aa00aa00aa00aa00a0f0a0a0a0a0a0a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0000ffff00000a0a00000f0f00000a0a00000a0a00000a0a000000000000088808880888088805ff000005ff000005f500f005f500f0,0x22aa22aa22aa22aa2232223222322232222a222a222a222a222222222222222220ff202020ff202020202020202020201e1e1e1e1e1e1e1e11ee11ee11ee11ee11310030113100301111111011111110111110101111101011110000111100001110111011101110110011001100110010f010f010f010f0103010301030103010101010101010100fff0ff00fff0ff00fff0aaa0fff0aaa0fff00000fff00000ffa0ffa0ffa0ffa0ff0affa0ff0affa0ff00ff00ff00ff00ff005500ff005500ff000000ff000000f3c0f3c0f3c0f3c0f2e0f2e0f2e0f2e0f0f0f0f0f0f00000f0f0f000f0f0f000f0f0a0a0a0a0a0a0f0f0a000a000a000f0f00000f0f0000,0x370037003700370033f300f033f300f03366336633663366333c333c333c333c333333303333333033333300333333003333000033330000333233323332333233303330333033303322332233223322332033203320332033103310331033103302330233023302330033003300330032fa32fa32fa32fa3232323232323232322232223222322231313100313131003111300031113000310031003100310030f030f030f030f030f000f030f000f030ba30ba30ba30ba303230323032303230303030303030303000ff003000ff002f2e2f2e2f2e2f2e2f222f222f222f222e2e2e2e2e2e2e2e2a2a2a2a2a2a2a2a232223222322232222f222f222f222f2,0x5550fff05550fff05550555055505550555050505550505055500000ffff000055500000fff0fff055500000fff00000555000005550000055445544554455445500ff00ff00ff005500550055005500545454545454545450ff505050ff505050f050f050f050f0505f5050505f505050555050505550505050ff505050ff505050f0f0f0f0f0f0505050505050505044c400c044c400c0444c000c444c000c4444cccccccccccc444488888888888844445554444455544444444c4444444c44444444444444444444444044444440444400004444000044404440444044403f2a3f2a3f2a3f2a3e3e3e3e3e3e3e3e3b0a3b0a3b0a3b0a3a3a3a3a3a3a3a3a,0x55ff50f055ff50f055ff000055ff000055f555f055f555f055f500f055f500f0555f5550555f5550555f000f55550000555f000f00000000555f0000555f0000555f0000000f0000555f000000000000555a555a555a555a5555ffff000000005555fff0fff0fff05555fafafafafafa5555aaaaaaaaaaaa55555a5a5a5a5a5a55555555000000005555555055555550555555505550555055555500555555005555505055555050555550505050505055550a0a0a0a0a0a55550000ffff0000555500005555000055550000000000005554fffcfffcfffc5554fffc5554fffc55545554fffcfffc55545554555455545550ffffffff00005550fff0fff0fff0,0xa0afa0aaa0afa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0a0ffa0a0a0ffa0a0a0f0f0a0a0f0f0a0a0aaaaaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a00aa00aa00aa00a9988998899889988989898989898989890909090909090908f888f888f888f888f008f008f008f008a8a8a8a8a8a8a8a88f888f888f888f888cc88cc88cc88cc88aa88aa88aa88aa888888888888888888888880888888808888444444444444888088808880888077707770777077707766776677667766770077007700770076767676767676767350735073507350707070707070707066666666666666665f5f0f0f555500005f5f0000555500005f555f505f555f50,0xaaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aaaaa00aaaaaa00aaaaa0000ffff0000aaaa0000afaf0000aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0ffffffff0000aaa0fff0aaa0fff0aaa0afa0aaa0afa0aaa0aaaaaaa0aaaaaaa0aaa0fff0fff0aaa0aaa0aaaaaaaaaaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aaa00000ffff0000aa88aa88aa88aa88aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00ff00aa00ff00aa00af00aa00af00aa00aaaaaa00aaaaaa00aa00aa00aa00a8fca8fca8fca8fca8a8a8a8a8a8a8a8a888a888a888a888a2a2a2a2a2a2a2a2a0ffa0a0a0ffa0a0a0eca0eca0eca0ec,0xae0cae0cae0cae0caaffaaf0aaffaaf0aaffaaaaaaffaaaaaaffa0f0aaffa0f0aaff0000aaff0000aafeaafeaafeaafeaafaaafaaafaaafaaafa00f0aafa00f0aaf0aaf0aaf0aaf0aaeeaaeeaaeeaaeeaaafaaaaaaafaaaaaaafaaaaaaaaaaaaaaafaaa0aaafaaa0aaafa0a0aaafa0a0aaafa0a0a0a0a0a0aaaf000faaaa0000aaaf000f000f0000aaaf000f00000000aaaf0000aaaf0000aaaf0000aaaa0000aaaf000000000000aaaaffffffff0000aaaaffff00000000aaaafffafffafffaaaaafffaaaaafffaaaaafff0fff0fff0aaaaffaaaaaaffaaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaafaf00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000,0xcc00cc00cc00cc00c8c8c8c8c8c8c8c8c4c4c400c4c4c400c444c000c444c000c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c000f000c000f000bbbbaaaabbbbaaaabbbb0000bbbb0000bbbabbbabbbabbbabbb8bbb8bbb8bbb8bbb0bbb0bbb0bbb0bbaabbaabbaabbaabb88bb88bb88bb88bababababababababa30ba30ba30ba30b8b8b8b8b8b8b8b8b3a0b3a0b3a0b3a0b0b0b0b0b0b0b0b0b0a0b0a0b0a0b0a0affaaffaaffaaffaaffa0ff0affa0ff0afafaaaaafafaaaaafafaaaaaaaaaaaaafaf0000aaaa0000afaaafaaafaaafaaafa0afa0afa0afa0af8caf8caf8caf8caf00af00af00af00aeaeaeaeaeaeaeae,0xe2e2e2e2e2e2e2e2e0eee0eee0eee0eee0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0ddccddccddccddccdcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfcf0000cfcf0000cfcccfcccfcccfcccfc0cfc0cfc0cfc0cf00cf00cf00cf00cecececececececece00ce00ce00ce00ccff0000ccff0000ccfcccfcccfcccfccceecceecceecceeccecececccecececccccffccccccffcccccceeeeeeeeeeeecccceeeecccceeeeccccececccccececcccccececececececcccccccccccccccccccccc0ccccccc0cccc888888888888cccc444444444444cccc0000cccc0000ccc8ccc8ccc8ccc8ccc44444ccc44444ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc00ff00cc00ff00,0xf000f030f000f030f000f000f000f000f0005000f0005000f0000000f0000000efeeefeeefeeefeeef00ef00ef00ef00eefeeefeeefeeefeeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaeaeeeeaaeaeeeeaaaaeeeeaaaaeeee000e000e000eeeee0000eeee0000eeee000000000000eeecfffceeecfffceeeceeeceeeceeeceeeaeeeaeeeaeeeaeee8eee8eee8eee8eee0eee0eee0eee0eecceecceecceecceeaaeeaaeeaaeeaaee88ee88ee88ee88ee22ee22ee22ee22ee0eee0eee0eee0eee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeaeac0eac0eac0eac0e8e8e8e8e8e8e8e8,0xf0f0fafaf0f0fafaf0f0f0f0f5fff0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f05050f0f05050f0f03030f0f03030f0f03000f0f03000f0f02020f0f02020f0f000f0f0f000f0f0f00030f0f00030f0f00000ffff0000f0f00000f0f00000f0e2f0e2f0e2f0e2f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c0f0b0f0b0f0b0f0b0f0aaf0aaf0aaf0aaf0a0ffaaf0a0ffaaf0a0f0a0f0a0f0a0f080f080f080f080f055f050f055f050f050f000f050f000f030f030f030f030f030f000f030f000f00ff000f00ff000f00f0000f00f0000f00af00af00af00af000ff00f000ff00f000faaaf000faaaf000f0f0f000f0f0,0xf555f000f555f000f500f500f500f500f4f4f4f4f4f4f4f4f4c4f4c4f4c4f4c4f44cf00cf44cf00cf444f000f444f000f3f2f3f2f3f2f3f2f3f03300f3f03300f3c0f3c0f3c0f3c0f3a2f3a2f3a2f3a2f333f000f333f000f2f2f2f2f2f2f2f2f2e2f2e2f2e2f2e2f222f222f222f222f1f10000ffff0000f0fff0fff0fff0f0f0fff0fff0f0f0f0f0fff0faf0fff0faf0fff0f0f0fff0f0f0ffa0aaf0ffa0aaf0ff0000f0ff0000f0fef0fef0fef0fef0fcf0fcf0fcf0fcf0faf0faf0faf0faf0fa00aaf0fa00aaf0f5f0f0f0f5f0f0f0f5f000f0f5f000f0f50000f0f50000f0f2f0f2f0f2f0f2f0f0fffaf0f0fffaf0f0fff0f0f0fff0f0f0fafafafafafa,0xfac8fac8fac8fac8faaff000faaff000faaafafafaaafafafaaafaaafaaafaaafaaaf000faaaf000faa0faa0faa0faa0fa32fa32fa32fa32fa0afa0afa0afa0af8f8f8f8f8f8f8f8f888f888f888f888f6f6f6f6f6f6f6f6f5fff0f0f5fff0f0f5fff0f0f0f0f0f0f5f5ffff00000000f5f5fafafafafafaf5f5f5f5f0f0f0f0f5f5f5f500000000f5f5f5f0f5f5f5f0f5f5f5f0f5f0f5f0f5f5f500f5f5f500f5f5f0f0fffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f0f0f0f0f5f5a0a0f5f5a0a0f5f50000ffff0000f5f50000f5f50000f5f50000f0f00000f5f5000000000000f5f4f5f4f5f4f5f4f5f0f5f0f5f0f5f0f5f05500f5f05500f5f00000f5f00000,0xff00000000000000fefefefefefefefefefefefefefe0000fefefcfcfcfcfcfcfefcfefcfefcfefcfef0fef0fef0fef0feeefeeefeeefeeefecefecefecefecefcfcfcfcfcfcfcfcfcccfcccfcccfcccfcccf000fcccf000fc0cfc0cfc0cfc0cfafff0f0fafff0f0fafff0f0f0f0f0f0fafefafefafefafefafafffff0f0f0f0fafaffff00000000fafafafafafafafafafafa00fafafa00fafaf0f0fffff0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaaffffaaaafafaaaaafafaaaaafafa00fafafa00fafafa0000ffff0000fafa0000fafa0000fafa000000000000faf0fff0faf0fff0faf0fafafaf0fafafaf0faf0faf0faf0faf0aa00faf0aa00,0xff50ff50ff50ff50ff44ff44ff44ff44ff3f3030ff3f3030ff33ff00ff33ff00ff32ff32ff32ff32ff30ff30ff30ff30ff303030ff303030ff2f2020ff2f2020ff22ff22ff22ff22ff202020ff202020ff10ff10ff10ff10ff0fff00ff0fff00ff0f3000ff0f3000ff0f00f0ff0f00f0ff0f0000ff0f0000ff0eff00ff00ff00ff0cff0cff0cff0cff0aff0aff0aff0aff0aff00ff00ff00ff06ff06ff06ff06ff05ff00ff05ff00ff050000ff050000ff04ff04ff04ff04ff00fff0ff00fff0ff00ffaaff00ffaaff00ff30ff00ff30ff00ff00ff00ff00ff00cf00ff00cf00ff00cc00ff00cc00ff003000ff003000ff000f00ff000f00ff000000ff000000,0xfff0000000000000ffeeffeeffeeffeeffeeffccffccffccffeaffeaffeaffeaffe2ffe2ffe2ffe2ffcfff00ffcfff00ffcfccccffcfccccffceffceffceffceffccffccffccffccffccccccffccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0c0c0ffc0c0c0ffbaffbaffbaffbaffaeffaeffaeffaeffaaffaaffaaffaaffaaffa0ffaaffa0ffaaffa0ffa0ffa0ffaaff00ffaaff00ffaaff00ff00ff00ffaaf0a0ffaaf0a0ffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa0ffa0ffa0ffa0ffa00000ffa00000ff88ff88ff88ff88ff70ff70ff70ff70ff66ff66ff66ff66ff55ffaaffaaffaaff55ff50ff55ff50ff55ff00ff55ff00ff550000ff550000,0xfffa0a0a0a0a0a0afffa00f0fffa00f0fffa00aafffa00aafffa000afffa000afffa0000ffff0000fffa0000fffa0000fffa0000aaaa0000fffa000000000000fff8fff8fff8fff8fff5fff0fff5fff0fff5fff000000000fff5f0f0fff5f0f0fff5f0f0f0f0f0f0fff500f0fff500f0fff50000fff50000fff5000000000000fff4fff4fff4fff4fff2fff2fff2fff2fff0fffafff0fffafff0fff0fff0fff0fff0fff000000000fff0ffc0fff0ffc0fff0ff00fff0ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0cf00fff0cf00fff0aaaaaaaaaaaafff0aaa0fff0aaa0fff05550fff05550fff00a0a0a0a0a0afff00000ffff0000fff00000fff00000,0xffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaa0aaa0aaa0ffff555055505550ffff3300ffff3300ffff3030ffff3030ffff2222ffff2222ffff2020ffff2020ffff0ff0ffff0ff0ffff0a0a0a0a0a0affff00faffff00faffff00f0ffff00f0ffff000f000f0000ffff000a000a000affff0000ffff0000ffff000000000000fffefffefffefffefffefffcfffcfffcfffcfffcfffcfffcfffcccccfffcccccfffc555455545554fffaffff00000000fffafffafffafffafffafff0fffffff0fffafff0fffafff0fffafff0fff0fff0fffaff00fffaff00fffaff00ff00ff00fffaf0f0fffaf0f0fffaf0f0f0f0f0f0fffaaaaafffaaaaafffaaaaaaaaaaaaa,0xffffffffffff0000fffffffff0f0f0f0ffffffff00000000fffffff0fffffff0fffffff0fff0fff0ffffffccffffffccffffffaaffaaffaaffffffa0ffffffa0ffffff00ffffff00ffffff00ff00ff00fffffafafafafafafffff5f0f5f0f5f0fffff0faf0faf0fafffff0f0fffff0f0fffff0f0f0f0f0f0fffff0c0fffff0c0fffff000fffff000ffffd0d0ffffd0d0ffffcf00ffffcf00ffffccccffffccccffffc0f0ffffc0f0]
def n0T:=0x8e8e8e8e8e8e8e8e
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
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=hh4 n0B n0tp (hh2 _ _) (by decide +kernel)
def n0w : Code:=K 7 0x64 1024 409 [0xc15fd6a561]
def n0d3:=F Wd 757 (Y n0w 773 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f3:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 2) rfl rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n0B q3 (by decide +kernel)
def n1T:=0x8ae08ae08ae08ae
def n1R : List Nat:=[0,1,2,3]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1z0 : List SliceD:=[(0xcccc,4,[2,3,0],true)]
def n1Z : List SliceD:=n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  (show hh0 n1R n1T n1z0 from zCons (mkMap (m:=0x4216) n0B n0L (by decide +kernel)) (zNil))
def n1C:=(BC (JC 16 1 0x0))
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,5,7,11],[0,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 1 6 10 n1X:=hh4 n1B n1tp (hh2 _ _) (by decide +kernel)
def n1w : Code:=K 9 0x1c4 1024 409 [0x1a958705995fd]
def n1d4:=F Wd 757 (Y n1w 773 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 5:=by
  have f4:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 3) rfl rfl
  have q4 : L n1T 4 n1d4:=(f4 n1d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n1B q4 (by decide +kernel)
def n2T:=0x2e2e2e2e2e2e2e2e
def n2R : List Nat:=[0,1,2]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 4 4 n2X:=hh4 n2B n2tp (hh2 _ _) (by decide +kernel)
def n2w : Code:=K 7 0x64 1024 409 [0xc15fd6a561]
def n2d2:=F Wd 757 (Y n2w 773 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 3:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact hh6 n2B q2 (by decide +kernel)
def n3T:=0x22e022e022e022e
def n3R : List Nat:=[0,1,2,3]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false)]
def n3Z : List SliceD:=n3z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  (show hh0 n3R n3T n3z0 from zCons (mkMap (m:=0x4271) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x642) n2B n2L (by decide +kernel)) (zNil))))
def n3C:=(BC (JC 32 3 0x4100))
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 3 5 11 n3X:=hh4 n3B n3tp (hh2 _ _) (by decide +kernel)
def n3w : Code:=K 25 0x1f0d1b0 1024 409 [0x6815161994bcc16f86a6f5ab14295dfd]
def n3h : Code:=K 7 0x68 4 2048 [0x1b]
def n3d2:=F Wd 757 ((U 512 56 [0x7f57868]).take 3)
def n3x2:=(B n3d2)
def n3d3:=F Wd 757 (Y n3w 773 1024 [0xb0ab323705ff99af])
def n3x3:=(B n3d3)
def n3d4:=F Wd 757 (Y n3w 773 1024 [0x1d32b20be61dcc2ef])
def n3x4:=(B n3d4)
def n3d5:=F Wd 757 (Y n3w 773 1024 [0x1617])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 6:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0xf]) (by decide +kernel))
  have e3 : 4 = n3d3.length:=by decide +kernel
  have f4:=S n3cfg (nx:=n3x3) q3 e3 rfl
  have q4 : L n3T 4 n3d4:=(f4 n3d4 (U 16 128 [0x14253975003a0]) (by decide +kernel))
  have e4 : 4 = n3d4.length:=by decide +kernel
  have f5:=S n3cfg (nx:=n3x4) q4 e4 rfl
  have q5 : L n3T 5 n3d5:=(f5 n3d5 (Y n3h 3 16 [0x26b29348d72affffe8ff]) (by decide +kernel))
  exact hh6 n3B q5 (by decide +kernel)
def n4T:=0x2fe02fe02fe02fe
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil))
def n4C:=(BC (JC 16 1 0x0))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 1 8 8 n4X:=hh4 n4B n4tp (hh2 _ _) (by decide +kernel)
def n4w : Code:=K 9 0x1c4 1024 409 [0x1a958705995fd]
def n4d3:=F Wd 757 (Y n4w 773 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n4B q3 (by decide +kernel)
def n5T:=0x202fe000202fe
def n5R : List Nat:=[0,1,2,3,4]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0xaaaaaaaa,5,[3,1,2,4],false),(0x33333333,6,[0,2,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false),(0x22222222,4,[3,4,2],true),(0xa0a0a0a,4,[3,4,1],true)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x83651) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x42701) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42071) n0B n0L (by decide +kernel)) (zNil)))))))
def n5C:=(BC (JC 64 7 0x1a49610228800))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,4,5,6,7,9,17],[0,8,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 7 9 23 n5X:=hh4 n5B n5tp (hh2 _ _) (by decide +kernel)
def n5w : Code:=K 11 0x724 1024 409 [0x995fd6a561c16d1]
def n5d6:=F Wd 757 (Y n5w 773 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 7:=by
  have f6:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 5) rfl rfl
  have q6 : L n5T 6 n5d6:=(f6 n5d6 (U 8 170 [0x59a54ac4a526c26124b449000000080001000]) (by decide +kernel))
  exact hh6 n5B q6 (by decide +kernel)
def n6T:=0x1a1a1a1a1a1a1a1a
def n6R : List Nat:=[0,1,2]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 3 5 n6X:=hh4 n6B n6tp (hh2 _ _) (by decide +kernel)
def n6w : Code:=K 23 0x7c9868 1024 409 [0x709a96618b39cc7c15fdbd6f676161]
def n6d1:=F Wd 757 (Y n6w 773 1024 [0x2ff1c])
def n6x1:=(B n6d1)
def n6d2:=F Wd 757 (Y n6w 773 1024 [0xa54dcc9bc8b])
def n6x2:=(B n6d2)
def n6d3:=F Wd 757 ((U 512 56 [0x7f75361]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1 : L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh6 n6B q3 (by decide +kernel)
def n7T:=0x606060606060606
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
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 2 6 n7X:=hh4 n7B n7tp (hh2 _ _) (by decide +kernel)
def n7w : Code:=K 17 0x1d264 1024 409 [0x1fd9388fbd6576a56121f05]
def n7d1:=F Wd 757 (Y n7w 773 1024 [0x26e9c])
def n7x1:=(B n7d1)
def n7d2:=F Wd 757 (Y n7w 773 1024 [0x27abf4])
def n7x2:=(B n7d2)
def n7d3:=F Wd 757 ((U 512 56 [0x7f75361]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f1:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 0) rfl rfl
  have q1 : L n7T 1 n7d1:=(f1 n7d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n7d1.length:=by decide +kernel
  have f2:=S n7cfg (nx:=n7x1) q1 e1 rfl
  have q2 : L n7T 2 n7d2:=(f2 n7d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n7d2.length:=by decide +kernel
  have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh6 n7B q3 (by decide +kernel)
def n8T:=0x6ee06ee06ee06ee
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0xff00,4,[0,1,2],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x1642) n7B n7L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 1 0x0))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 1 8 8 n8X:=hh4 n8B n8tp (hh2 _ _) (by decide +kernel)
def n8w : Code:=K 9 0x1c4 1024 409 [0x1a958705995fd]
def n8d4:=F Wd 757 (Y n8w 773 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n8B q4 (by decide +kernel)
def n9T:=0x1e1e1e1e1e1e1e1e
def n9R : List Nat:=[0,1,2]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 4 4 n9X:=hh4 n9B n9tp (hh2 _ _) (by decide +kernel)
def n9w : Code:=K 13 0x1b18 1024 409 [0x1fdc14bcbd5a9585d8]
def n9d1:=F Wd 757 ((U 512 56 [0x3fbd8]).take 2)
def n9x1:=(B n9d1)
def n9d2:=F Wd 757 (Y n9w 773 1024 [0x70e23e5])
def n9x2:=(B n9d2)
def n9d3:=F Wd 757 ((U 512 56 [0x7f75361]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f1:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 0) rfl rfl
  have q1 : L n9T 1 n9d1:=(f1 n9d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n9d1.length:=by decide +kernel
  have f2:=S n9cfg (nx:=n9x1) q1 e1 rfl
  have q2 : L n9T 2 n9d2:=(f2 n9d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n9d2.length:=by decide +kernel
  have f3:=S n9cfg (nx:=n9x2) q2 e2 rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh6 n9B q3 (by decide +kernel)
def n10T:=0x256025602560256
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0xff,4,[1,2,0],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x426) n9B n9L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 4 0x2312210211))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 4 5 11 n10X:=hh4 n10B n10tp (hh2 _ _) (by decide +kernel)
def n10w : Code:=K 9 0x1c4 1024 409 [0x1a958705995fd]
def n10d4:=F Wd 757 (Y n10w 773 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 4 256 [0x3805]) (by decide +kernel))
  exact hh6 n10B q4 (by decide +kernel)
def n11T:=0x16e016e016e016e
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x563) n6B n6L (by decide +kernel)) (zNil))))))
def n11C:=(IC 16 (BC (JC 64 16 0x22851c1440509923448c12324891456505981821448400)) (BC (JC 64 10 0x6144098510a47851c9208484121251994425121)))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[],[0]],[1,2,3,5,6,8],[0,4,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 26 6 10 n11X:=hh4 n11B n11tp (hh2 _ _) (by decide +kernel)
def n11w : Code:=K 129 0x1e6b928f650bb23a4c6fa279327262cc8 1024 409 [0x1a9c15d8be1913589a259f016e59bdaf9939eb31e3c722f7586f54b58f518d02ca909e84a969de725804e2ac7f4d27c5daa7a8695dbb6ddb05d94c509233e0d72789b25087161c4a5efa958bca225e6d265]
def n11h : Code:=K 53 0x1dfd4253729068 32 819 [0x174c5eaf530ed71ad2827338a0ba20861]
def n11d2:=F Wd 757 ((U 1024 51 [0x286969d8]).take 3)
def n11x2:=(B n11d2)
def n11d3_0:=F Wd 757 (Y n11w 773 1024 [0x1f5299e4f5295e42bd4cdf16549b685e97368d930f36b6c9726e24abc9ebd4cd2a25492a3f8e8f36b6cf2f28f2b2cf71189fab28fd6968a9e1cd22f761936c487,0xa66f202f18616ceaf9a5e9b8f5be326da52f26da50f26da4cf241632357d99b4d1e5526d4e27944f381e4ca6ebc8bbb65c9ea62bc9ea5cbcef52e1e4df12c5e4,0x1609e644599884cdeac199211a325878e1ce558d11438e7c3884c875fd466db67322ed46426ed1f27f5922f7aa901794379112aa4dba9064db4d9e4db4d5e4db,0x3687a9f726db8ef36b6c2a4db])
def n11d3_1:=F Wd 757 (Y n11w 773 1024 [0x3242681b4da11c691b3e390bbb])
def n11d3:=(n11d3_0 ++ n11d3_1)
def n11x3:=(I 64 (B n11d3_0) (B n11d3_1))
def n11d4_0:=F Wd 757 (Y n11w 773 1024 [0xf99b6d377d987337ec4cdf8266f5e5ccde6a3e1d5917ea66f3f9ccde2a337cc4cdb9d33d69466efc2ccdb151ec326f510de4f5a5082f245fa99bc5467ad28407,0x1c5488b28e6f28ef53dea7b38caf320d299b7c4cf598c2e65b6d03ebaf51f4dea66df13debf47bd4627bd4968a937a8aef26f5141e4df8266f5139e646d999c27,0x15659a27e152e6d1ea4c3cdadea66fd04cdbe24b937a92af26df1336b3a67a95ee4a93077c91793f96a473c9bd48c7923ad445d6983be66fe59889a22f5344f9d,0x4dfb4f685d4cf539dccf])
def n11d4_1:=F Wd 757 (Y n11w 773 1024 [0x1337ec4cdec23988b348bf53379fce66f1519bcf5730279dcf8526f52cde4dbe231937ea58bc98854b07936f895ef2ebd44acdfab2a5137e6ebd97a8958bbeb4b,0xf99b6b31923bbccdea67bc98094cc7937a992f289b6604db4c42d35a9b3739eb3b26f5311e4db530de4dea60bc9bd4c07937a97cf33fb9591dcd47d177ccdfcb,0x19549bd4e37937a9c2f27a9c0f32334db5e54a26d9baf64669b6d3562efab2e4dea6abc9bd4d47937a9a6f2602690a3d685ef0fb3bbeac6e5fd7ea4dea68bca26,0x4db])
def n11d4_2:=F Wd 757 (Y n11w 773 1024 [0x3222caa1bc943eaa937aa80f3236cc82ac35b6983be66f351c834d1d5ea8326f54cde4dea983c81f5d159059a6a1d99b61466db7ae622cbc64dea94bc9bd5257,0x4cdeca399bd92739199073027ec4cdec7399bd8c7344f62dccfe5b14e67b06e66f609ce46c1337afee66f5e9d6646d9ba379917ebaa937e09f0ef558c9bd5457,0xc6cf590b3d6424f9aebd44bd3511ee76d92febaf65ea22eb6d0f53b4cedbb4cecbb430d73abeacbd562ed78f5b699ca7699c576bac14d3382ed337ced209bd7f,0x4])
def n11d4_3:=F Wd 757 (Y n11w 773 1024 [0xb74e66dba8e987f646023301366e723362e7235a8e947375a470ed910a3b64406ed9215606d572e1ae53bbd6ebda71fda49fda45fd9edcac05d647ef591cbef5,0x648d768db991b066443ae602d136442ef8e41a6c8451672f6947f784ac459b2f48bd992dbd61ac4266db8ce72db0a3919c373310b78e61acd36fd472334db])
def n11d4:=((n11d4_0 ++ n11d4_1) ++ (n11d4_2 ++ n11d4_3))
def n11x4:=(I 128 (I 64 (B n11d4_0) (B n11d4_1)) (I 64 (B n11d4_2) (B n11d4_3)))
def n11d5_0:=F Wd 757 (Y n11w 773 1024 [0x19dc549bd46579376b44d59b7ea66f5e266f5c285c9ab36fd51526ee69b7e607148f435bda6f661d4cdeb3a66f523dccdeb0b337a8a8f61991bd4417991bd4407,0x26a1f53379dce66f5fa337acee149b7ea31936fd4af7947d2b44deb4b936fd4cf541337af1337ae112e4dbf52549bc8b7944de7235650fb4decfba99bd7e8cf5,0x4d43ebc64debca94711bd59721af4ddd59b7ea66f541fa937acc64f532de4db6812b96244d59b7ea66f55899bd4f67337afd4ec9bcbf7944de607148f435ab])
def n11d5_1:=F Wd 757 (Y n11w 773 1024 [0x1350eda60eb4db0a699c2769b6debf99bf9666fd899ec5b99bd847337e099bd7973379a96646f5d5486b7aac64deaa936fcc355c8ded37b3eea8326d98137af1,0x19069a22c7236ccc42660232417690a3b5d7b64be20389d6296247d42f6d7bc3eceefecdce572c489bb591dcd47d2b44cbad0389d624711e905e9bbab])
def n11d5:=(n11d5_0 ++ n11d5_1)
def n11x5:=(I 64 (B n11d5_0) (B n11d5_1))
def n11d6:=F Wd 757 (Y n11w 773 1024 [0x81f512b37734d42d36fd64deab1937aa0c9bd78c9bd7ea4deb3b26f5c2937a92e4deb8a937ac2e4deb61])
def n11x6:=(B n11d6)
def n11d7:=F Wd 757 (Y n11w 773 1024 [0x26f5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 8:=by
  have f2:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 1) rfl rfl
  have q2 : L n11T 2 n11d2:=(f2 n11d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3 : L n11T 3 n11d3:=(A (f3 n11d3_0 (U 32 102 [0x1a18d6318c7a18c6318d03]) (by decide +kernel)) (f3 n11d3_1 (U 4 256 [0xff]) (by decide +kernel)))
  have e3 : 69 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(A (A (f4 n11d4_0 (Y n11h 26 256 [0x1a99498455bddb7b4f539b76ed80ac576cd12cb603f64452b21599079205950752041f4891a78fa5ee1b7f22bb1c41b4569499d8e2765e6cf98b548529784b1,0x8eaf63652bde764bd650813a488c824e974149902244888d5254c1a9942d6f6114cfdebd7ae69]) (by decide +kernel)) (f4 n11d4_1 (Y n11h 26 256 [0x966b2f05308536ebbb4b4d35dbbd85444178b31d966b954b2cb2e512e6ca6cb914b31616c494b61b07d434b934d48f13e5091e430f256952f65290eb1a8af1ac,0x922708d2b8911b26e97fb7f77668ddddec10bb99344081027324b37987c8a7d7767]) (by decide +kernel))) (A (f4 n11d4_2 (Y n11h 26 256 [0x51d7851dfeeab2d4a889aa336cc5965a2a58acb2e512e6c8979bb7a48a5590a4bca88f57d5a0b8edeba91527a9d27291c24ca025d6d2e4fd577ac244480db0ed,0x405b42f5e02f630e4b8bd58b4ecb298fd3e4f59b9b254223c70445697bb98382adddee3d986e41cac91c9b9]) (by decide +kernel)) (f4 n11d4_3 (Y n11h 26 256 [0x541b76c2464ad96cbf2f46971c48b672aaddd474886d9f48857fd85c02384173c88fc458b79944a4f55cbad0a8b36f61aabc0a4af22ea18c630112025bb79ab,0x1f3ead3e8ff28489652275751a5612255da6aed912aa54d5dbfed3d]) (by decide +kernel))))
  have e4 : 238 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5 : L n11T 5 n11d5:=(A (f5 n11d5_0 (Y n11h 26 512 [0x2767677c876f81622d78b9356553e692ec44989de2b7147a4e7e43be2a4dbce1c2078a531b0661f78a1a8b35c70f0ea671bbe5d68690e21b7b85713c25ccba9,0x8e570a3a4d8afebd571aa3a478ca91ba7eab9d98813b3b3b11a76762c75f3be1d9cccecec3e8bd1122d7ff6bc8bcafafff12bcecd830851322478bdaee17d3a9,0x90dbbbb7b305de3cb55b604b26d880905d8d8a0f3a36b87c63d708196a187438959c0c4b5c63f653110f9632335088887c9b8a342cc597c3aa0d11da3664ec91,0x4c03fe7601fffcef5812135bd90dd7f0759ebd7af5ebf9ba575e2df19dcc753b5c0115088cdbd812526f3dba1366d15ed80dc8ed67dada4763919a452792eebb,0x46cb28dedb6db6db42dc5a75eb35eb1a278a02524a2b0dcce753bdfdd46ca48fbeacc0652b86d7298a2994dc7ca470d9b9b5f8f0e26b89ccf127a172a00333,0x1f5cde9a1942a894fa3de5f372623606a999570af27c0935088c4b2165b9e0f791b1b2b3084ba9617b7b7b1b7b1b2aa5e46825a75eb7b87a5c5edec6cb68d95d,0x7fffffcaa96704e29755ad79ffafe4ebfed79a9e6775cedcd454d69a5e7dc2f3713a95cebfd343efdd1b06a3625f39263b5d0b33b2acb2ce6965d165978be5cb,0x95d91157f64fd48b7222fc888356bbaaa7c74ee0cc0be718c1b8db7821a7d74c8df4fdf7045558c7ef26a3da6b078bd431988431a1dc60ccceaaaaaaabffff,0x1493ccfcb93360d6f3aec66fe146c9d7370bdfeff02688701af107aedb4ac46a0d2f17775650498796ea64af6d8db87aaaa3333aaaa00000023e244e488449f5,0x6938fc529f7076ca44d4abb5614a34146c6dcccb05e5651cc254929368fc4948b57520d7f46c385]) (by decide +kernel)) (f5 n11d5_1 (Y n11h 26 512 [0x95111167dc6953217ef6d7ed529d7708e28c614caadc327390dcad3d53754346c90a28f95129f4ca8dd50a9e4c493d5029d7ff067f2ff974cbfa894dbb737226,0x6852f6500e385c2f362bfa143d86d0a9daaaaa32b27acd5a37d68ee4edcd4f8762f2b52eaaaa8bdb17fffcbdb17ff2ca491112a98daab488952972cbd891595,0x1e2b7be97606e7bc8555500005cdbb5db7755775576007b64d3f0db606e8ecb39a33db0d9b5eebb52dd223182de4cd83f2f08a9edab14b62aaaadbedc028e8b35,0x7ccaa1aaaaaa362a645988e17b35fc8fa4f26335c09807df0b9f1a0154309c4444449d4cebfa3625b8174f47ae1799919f0a6f7c0998be65618c96fa617601f6,0x37e54296564a74e168729a41aff98e170a66c53fd22fffb522af5ffe661282730dc1552a04d8c209acba5fe0282dc42a7e25fd4a7d3fccd8a3f5e8ccced291d,0xb49d02fb7dbee6df736487dc9c5f4a00fb8a2d15f600fb9b68336001594e0cdfa164b365a469b890fbdd66667663a3b4cc9468f8e09f6a54497d65263a58aa41,0x5c2d219713ffffffb6d8cf66d9ed16d731a3cbb9cffec1e736dc5bb76f1820a78fafeff07360008069b8d4c90cccc024a4d80569393ea714cdcde2da5a51cc29,0xd385a3e7ffd7affb507d8003ec046b5ce6910b953aefdf7e07fec7fc5471867a14d723555555ffffff066b80006ad4875c685e9edf789d583615faff8c23da,0xedb7ffe4ffb6db7ff8e91c38c2e30d644928f700df508296dcd37069b18c1bf5d0e5302d54bab49493a16fed770be94efd2e2d1522d5fdf077fc5b71868223d,0x4789bd9b76f02feb478bd83b6b556d51999999998d9d2f95e8ffcffffffffc588fec7d772ec4b62fffcdfc8b622e5fedb1999edb7fcffdb6fffdb644b2b73b2b,0xd3576c0cb76ceddb20283f6ddbb7716ddb5336cccc0309ba001999dbd2130355c845402aa9893e97da47f9f3]) (by decide +kernel)))
  have e5 : 115 = n11d5.length:=by decide +kernel
  have f6:=S n11cfg (nx:=n11x5) q5 e5 rfl
  have q6 : L n11T 6 n11d6:=(f6 n11d6 (Y n11h 26 256 [0x76d10ec3b6c018001c833c9813e818ea569805884da5095252e00280d740e0322018ea46998e24498fa3c90a409fffffff257fff923fc03f9f7dcf5ffd67ffff,0x7f7c7ffb49fef0cefcee2ffff30d80ccccdb55a19999b6384a94d9394dd036d5b6d976df6cccedb6318a17b22992609726d8ff99bf9cd83ffcf6cf6edb6da6d6,0xd555078f187e699f333694f9809c824349ad140024a3ea629485c805a347ea7a96d180fa80060e034201b250a2a84a03488d1fb486d7fd19fd05ffff5ffff9f,0x5755c405e43ffc00e7fd7dfcc07f400280de40c06e94ab4acb55555555ffffffffeb6d7e7ff7e7fe7df73d7fff33333aa33aa486955a3333bc4bd54549a4054d,0x6a29e5693d4b6b89d26bff8c923ff5727e137cf6f57df55555fadb5f99999999a5346b0b9efff9fffffffe7fe1a7fbc3bbf3dd35fff12f03fffff384005264d,0x92bffd797801b1cb67b7bc00c300066665220014e9445a75a019998628001a273f91e102d5425b9594e52a5d16e4cf927499855cd36c43d71ab9c11a95365d,0x7422ecbba3aa656c1a6acabb51ac2b04d6aa72ac0a698d2bdae8266667f9ff8099bffd797dba8cffd5c9fb16bb63d8b13636ca8ca2f4ea2a2edb6ac6db45321,0x1036db0182c3b6dab1cb3ec9a726d8cb76db7c646c1a7829b62e1455d15a7fe769e38e9239]) (by decide +kernel))
  have e6 : 15 = n11d6.length:=by decide +kernel
  have f7:=S n11cfg (nx:=n11x6) q6 e6 rfl
  have q7 : L n11T 7 n11d7:=(f7 n11d7 (U 64 85 [0x75ba25829db27ebd71bda9e3b9c9a2b5e921]) (by decide +kernel))
  exact hh6 n11B q7 (by decide +kernel)
def n12T:=0x1818181818181818
def n12R : List Nat:=[0,1,2]
def n12E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 2 6 n12X:=hh4 n12B n12tp (hh2 _ _) (by decide +kernel)
def n12w : Code:=K 41 0x1cb9327c4c8 1024 409 [0x1a9bd561851c362d444e0ee340c7308bcbd9d84b487c16f7939fd]
def n12d2:=F Wd 757 (Y n12w 773 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n12x2:=(B n12d2)
def n12d3:=F Wd 757 (Y n12w 773 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n12x3:=(B n12d3)
def n12d4:=F Wd 757 ((U 512 56 [0x7f75361]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5:=by
  have f2:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 1) rfl rfl
  have q2 : L n12T 2 n12d2:=(f2 n12d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n12d2.length:=by decide +kernel
  have f3:=S n12cfg (nx:=n12x2) q2 e2 rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh6 n12B q4 (by decide +kernel)
def n13T:=0x118011801180118
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5555,4,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xf0f,5,[0,1,3],false),(0xff,5,[0,1,2],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x4260) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zNil)))))
def n13C:=(IC 16 (BC (JC 32 16 0x460b1a2e90824192120d20848224043245090904b0439218c100)) (IC 16 (BC (JC 32 16 0x438a0c5a88e445945cb491c9a48a4d245a454b491e915044ce832634591145052471)) (BC (JC 32 15 0x23e51e285960459312249191e48c8fa4342932a049072851408a2a0a99d0748b1))))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[],[2],[0],[0,2]],[3,4,8],[0,1,2,5,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 47 3 13 n13X:=hh4 n13B n13tp (hh2 _ _) (by decide +kernel)
def n13w : Code:=K 129 0x1f7c4c9c993e4c64e4c49eb1699276a24 1024 409 [0x1d826848adeaea6e7e8de356fd9260176559444d1233e0b326c94188400a6fab3686a12778fd4f35cd02f06597af56a6657f69795c4a9bec9c152d87614821ca3608fbd961bde9e1626c72e90be64ebe2ac]
def n13h : Code:=K 95 0x6fe24d49b892fa0ec8f26314 64 682 [0xbdb3d535f9647869934911d03ad85410314bb2b657289aa9a2281d69858c22e9dc8c0081]
def n13d2:=F Wd 757 (Y n13w 773 1024 [0x4de4a0e7a9797d4b0fee9165ab946b97fa3efef747])
def n13x2:=(B n13d2)
def n13d3:=F Wd 757 (Y n13w 773 1024 [0xc3ee92376d7491b96b17250d62e4aa927d3d8187569889ee9cdf7bf1fd1286a327bd197de8f74fcef6ae7f597e0e6938fe938875e2cfaf1bbd7880d9d74fdef,0x21e2502bf25f8efbcbcfcb2fe7b18fec3dcd7a5ccb5d27c5f61b2eaabed01ea6a379fd0739d52c9dabc79e574b49667ba51b35d3f49ad72e7f57e8f])
def n13x3:=(B n13d3)
def n13d4_0:=F Wd 757 (Y n13w 773 1024 [0xf3650c26554ff3565d264275afd16e3faa1e3c43cd94f1f9d526cfaf5c789c4cabc4c1f54993d52777aa7fcf1206ceba4c843b5d260fdbdd264185ae933facb7,0x498c89ee932322d614997b6b032075275499eb6aa4a9f1ee932fbdd264465ae9321a6d6610f29f9d0120753d4309955278e8f74991dee9345264305aedc79e3f,0x8ea4d9eedc7f54393c7d858a1cff35d26494dae9fc3ec750296290f293286b0f46bd2554966a7ba43fa3293aa1cf29ff02c5])
def n13d4_1:=F Wd 757 (Y n13w 773 1024 [0x781b2015e2df40a6ca785e2cfb51df4b7d8b28da35f49a6c48bcf1619b4585ad160ab47b18f29463aa4d94b5527cfaa4d7ab55b8d3caf5e8162dc4c9f6061367,0x1f5272abcfec3d756be365bb9eb4c683d1af62c1363fa0a5cdb553f17d5b8b616a0f40184])
def n13d4:=(n13d4_0 ++ n13d4_1)
def n13x4:=(I 64 (B n13d4_0) (B n13d4_1))
def n13d5:=F Wd 757 (Y n13w 773 1024 [0x4e9e56149933ddb89963ee9fd052659ac0de932a7bb4a42644f7484e82d2dc4cb1eed2909923dd314fccab2e90f29f9d7a96e265549903675fa932dbd85264b7,0x1f5b8d5b8fe80c81781d41c1628781c6fe3732d28724557c5268b8c7806f6943d290fcea9])
def n13x5:=(B n13d5)
def n13d6:=F Wd 757 (Y n13w 773 1024 [0x858a43ca7e65749966ba4cb1ee932ce])
def n13x6:=(B n13d6)
def n13d7:=F Wd 757 (Y n13w 773 1024 [0x6932])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 8:=by
  have f2:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 1) rfl rfl
  have q2 : L n13T 2 n13d2:=(f2 n13d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n13d2.length:=by decide +kernel
  have f3:=S n13cfg (nx:=n13x2) q2 e2 rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 64 85 [0x35c72d72d8d095576982d72c79c8ac34c0a8afbce1fb]) (by decide +kernel))
  have e3 : 43 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4 : L n13T 4 n13d4:=(A (f4 n13d4_0 (U 256 64 [0x3a2700393b01380037005c070000362f000507313501070753d107000a350e35300f010701073235150115333401052100310534b500303201b400be13992798,0x83460a6f2f577f45445a82547000003a6501143a210529283f003c4a0d01003e210500000d00000011213e05002a179fa301a00a0e93406b143c003b01230238,0x4898a70ac4063c47005658]) (by decide +kernel)) (f4 n13d4_1 (Y n13h 47 256 [0x650e911baa5ef5d2eb3d4a44fe97a2c6e283b1cfe881b1ceefbafb1516895b71151a97cb62ae2b31169a9f2608fbf6f457c149dd37edecbb9fe2d3c4ff9ee6a3,0x5573bef359cdf56d4183e96bad61eb60824489910c7d7dbfd3f94deb705e701f5f627ec1c9829bbd7aacf553cbfcb6a7ea3d3d33]) (by decide +kernel)))
  have e4 : 104 = n13d4.length:=by decide +kernel
  have f5:=S n13cfg (nx:=n13x4) q4 e4 rfl
  have q5 : L n13T 5 n13d5:=(f5 n13d5 (Y n13h 47 512 [0xc2aa5fa33c738dfd75d751efaea40c77ea06baeba9e31aebaeba8e787da23ff65d4fe45108bc67daf1a7238e1d72e18b9625d70c7a541e876bca745fdb76dd,0x4a180d252c4fb6e46e521e9de2dca44e0c33cf05080a522645e2b90b980a64eddaba3dc6d8fbb5e776c034aaa1f328f391ae3ee59481ca3bc698ffa96abdf13,0xdbf2fe06d225656e6affa0068dab1fc9ee1a4a85a6953115b2bebfe8bc80e942f1db95791fed3b90b475e29d3b7499dd25e4ac9fed26f2a019744c525749b93b,0x135e69e40f4a1f8efd55ff987316cac455984120aaaa953306240155542130f14f3b74d2df2b2b346cd1a36cbddedec972e7232dc7c81b516b02977a4af6d3977,0x6173173ea073e965a2a73ff0509655175bc000063766fdaf9e9ec9328d1bc6cd136fd545113e35a6beb7e242da5fc6b5559abada9fbd5495e8d1d70983130e,0x3555550eed876ed5d3c659c53f170ced55555ec529e30d059df94471e1847e90df1d5fec1f2335f32cb305160940b54b0a21551598a5cee9cb35266ae0142af,0x13db5632d059f3267384e22b0faeebd62c7ba5b3d9b612f959f113d5055e89779e7d5924e81e785dfd00001555495c5247d01cd8335dbcda9a051346baf1b587,0x1634ed8d55563eaaa89b9d5afb4cb99f31e1058a162639e95baff1dbc7699ba0f31cddc94741722bc35662c3b7d65de68d1a3ef95cb7eaa289e937bab3cc9d03,0xbeb50e863fa3f15f18046d25ca9456f051fefee5fd1b79518a88a8812a53b56dc9b63162c3d11ed79732e37f49eeddb64f6a272bf60d61b8a1b71616c509b171,0x409910c99073fdc4710c428529ff508196d258e7fecbb]) (by decide +kernel))
  have e5 : 41 = n13d5.length:=by decide +kernel
  have f6:=S n13cfg (nx:=n13x5) q5 e5 rfl
  have q6 : L n13T 6 n13d6:=(f6 n13d6 (Y n13h 47 256 [0x19a9d7aa5499d42aa40cd3be6a0431e2683ac54cbd5479d0aaa99aa54dd3aa92a9f74bea923aaa4ec9d99933e64e98e659d9aaaa8d7aa8d3a9a9525750aa5faaa,0xca95199e75468dd28a938b329be6dbd6e1ccb0560d7f51d1f82cb0d87ff0702d7e15b98c5529a768edfc2aef5468dc000290b15a0f0a0fc2000001555554858a,0x1a4c4b73334fccc9343924792e2fd4f52e44e6655799923f7246e77a4e83cdd39ce353d439bb247ee4aaec269fdd3ecf7157a8e9b895e57724974d7aa74ee924,0xc92649924921fe81881e97]) (by decide +kernel))
  have e6 : 6 = n13d6.length:=by decide +kernel
  have f7:=S n13cfg (nx:=n13x6) q6 e6 rfl
  have q7 : L n13T 7 n13d7:=(f7 n13d7 (U 128 73 [0xa09a020aee2850505f820abdc8504d598278c1931]) (by decide +kernel))
  exact hh6 n13B q7 (by decide +kernel)
def n14T:=0x7b007b007b007b0
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x5555,4,[3,1,2],false),(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x2640) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6241) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n12B n12L (by decide +kernel)) (zNil))))
def n14C:=(BC (JC 32 13 0xc68b2604592323c91d1a4c48926144923c51a28b1448c100))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[]],[4,5,7,8,9,10],[0,1,2,3,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 13 6 10 n14X:=hh4 n14B n14tp (hh2 _ _) (by decide +kernel)
def n14w : Code:=K 49 0x1cd9479c4e168 1024 409 [0x2657f561be4a916d2a392f56889020876bdef68f14f3faf8ab1a92588bc15de]
def n14d3:=F Wd 757 (Y n14w 773 1024 [0xf7ee8f7e8a7bf347bf053d4e6aa66ab83c66e3dba83dbbb1edcd8cd565])
def n14x3:=(B n14d3)
def n14d4:=F Wd 757 (Y n14w 773 1024 [0x1e33084ba898498b5efda4bb9d12ee344ba984dc1ed6ec35c7b094126ae1366fabd66e25])
def n14x4:=(B n14d4)
def n14d5:=F Wd 757 (Y n14w 773 1024 [0x12ed6ec269ee6e0f7365])
def n14x5:=(B n14d5)
def n14d6:=F Wd 757 (Y n14w 773 1024 [0x3dcd])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 7:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  have e3 : 12 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 32 102 [0x113d262b62b75e02cb0140501cf8445040520482934a64d]) (by decide +kernel))
  have e4 : 17 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5 : L n14T 5 n14d5:=(f5 n14d5 (U 32 102 [0x225b1ad1e6c4411059d103708020c0084ac39b354b01526310c43082400f42018daf75aa630ea4b184230021035ee8c0a5244702884500420]) (by decide +kernel))
  have e5 : 4 = n14d5.length:=by decide +kernel
  have f6:=S n14cfg (nx:=n14x5) q5 e5 rfl
  have q6 : L n14T 6 n14d6:=(f6 n14d6 (U 32 102 [0x1cd83c421084210820080200804100440]) (by decide +kernel))
  exact hh6 n14B q6 (by decide +kernel)
def n15T:=0x73bb000073bb0
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x55555555,5,[4,2,3,1],false),(0xaaaaaaaa,8,[2,3,1,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,8,[0,4,2,3],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xff00ff,7,[0,1,2,4],false),(0xffff,5,[2,3,0,1],false),(0x22222222,4,[2,3,4],false)]
def n15z1 : List SliceD:=[(0x88888888,4,[2,3,4],false),(0x5050505,4,[4,1,3],false),(0xa0a0a0a,4,[3,1,4],false),(0x550055,4,[4,1,2],false),(0xaa00aa,4,[2,1,4],false),(0xaaaa,4,[2,1,3],true),(0xc0c0c0c,5,[0,3,4],false),(0xcc00cc,5,[0,2,4],false)]
def n15z2 : List SliceD:=[(0xcccc,4,[2,3,0],false)]
def n15Z : List SliceD:=(n15z0 ++ (n15z1 ++ n15z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (zAppend (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x26480) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x84261) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x48613) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x4287) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n9B n9L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n15R n15T n15z1 from zCons (mkMap (m:=0x64211) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x62041) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x20640) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60241) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6351) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x60412) n12B n12L (by decide +kernel)) (zNil))))))))) (show hh0 n15R n15T n15z2 from zCons (mkMap (m:=0x4217) n7B n7L (by decide +kernel)) (zNil))))
def n15C:=(IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x6569344225a4c885080c78b101c7090c0800)) (BC (JC 128 16 0x6952d2d4a8861d845b4c7a29baf4569368be51b8a37944e28acad26d9515a4db4b29a216514ca4229a50a2f1))) (IC 16 (BC (JC 128 16 0x4746e4d2d489a9ad13534a244f2d0d289a14c232b49b65a284693918ca422d9630845b2c2349b6b6a54d6a5a5a1123f1)) (BC (JC 256 16 0x818668236880211145018268228682682385a284691c45a284691c624472508c210a682184691a658f210b6587691b)))) (IC 32 (IC 16 (BC (JC 128 16 0x85846936c08bca3484535b4226b6854d685a1ad134b42a6a42d6d489a1a9147908aa3866847410cd08e19a15433422)) (BC (JC 128 16 0x8d8f21170b0ed26e11a5546a29aa38469474108d28d1e4c234a28483694700d2aa01a51424034a3856934d0d2aa3630845c646908b))) (IC 16 (BC (JC 128 16 0x8669351d1e422e1a1da4da323f24647f48e8de9a94c3b49a858761171b1e8a6ea234845d1c6a29b8fa08d453906d28a823514db4b5a2)) (IC 16 (BC (JC 128 16 0x67130ec22a3d14d30c7908b65876116c08bea1584532c7a29b6b69448aca6b032a29a61128a651fcc7108a)) (BC (JC 32 3 0x40b3aa259b4cd9))))))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[],[2]],[4,5,7,8,9,11,12,13,16,17,18],[0,1,2,3,6,10,14,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 131 11 21 n15X:=hh4 n15B n15tp (hh2 _ _) (by decide +kernel)
def n15w : Code:=K 109 0x1f5e4c9c993e2613e15926d1eb20 1024 409 [0x2fa0f52d4b0e839ce61503c0e8390b82a0a02709023056ccb0674834a31ac2b1c2f6995a90d02fbe2f9bb1a87790e36c8bab161b46e7beef7bd55f07f05aa5a3662a0bc5fd]
def n15h : Code:=K 263 0x7e3c3e4c9c4e26ca949fc9a3631bb2267c99393279327137c99389c93c46f44c94 256 512 [0x113e3d73060a4a7978665e4841302c1e1d80754f40237e2b2110473c050d228104081f83027269604e0f71564d1855342e2d120b19247c7b7a6c533229355c6b6764625f5b5a59575451504b494543423f3a393736312826258277761a6e6563524c38271b161474706d6a611c156f5d3b2f68440c00012a137f46177d58330e09030720]
def n15d3:=F Wd 757 (Y n15w 773 1024 [0x1cec982de460b7fd2305bce6227dc])
def n15x3:=(B n15d3)
def n15d4:=F Wd 757 (Y n15w 773 1024 [0x514f60ccf3d818538312e7062a7de40c6fe3cb14c6ffa5606f7a5606f63cac1deae560efa3cac1df879581be0f2128940fc281a294626e5cf8a637dc2b31bc0f,0x38614dcb93dec19fef60a4e07736714cab1295661c13d83f0f60fcf3d83])
def n15x4:=(B n15d4)
def n15d5_0:=F Wd 757 (Y n15w 773 1024 [0x77de6c1eba5dacb1d4cd465833e9b0f55cb4d87a47969b0f50f2aea5dab01949fd7f58944e9fd7f583f0fa96a7ea0c4b9ec18de7afddc18fd3eb02f4fac1abdc,0x20ca4fd73748944e9fae6e907e1d3facdd2626e5cab84a27ae07e6b927f7e7ecfd831bca596632796b1289f583f0f60c6ffa59ef360f5d2ed658ea66a32c0bd2,0xe9b12f849fd66e9b12b9e5acdd3625452d66e9b076796b374d8974f2d66e9b1e4296a58eeb3bba8c])
def n15d5_1:=F Wd 757 (Y n15w 773 1024 [0xe9b071c2aea5856977b733a7f32c4a249fccb0674feb5897c])
def n15d5:=(n15d5_0 ++ n15d5_1)
def n15x5:=(I 64 (B n15d5_0) (B n15d5_1))
def n15d6:=F Wd 757 (Y n15w 773 1024 [0x3f4aabacd4d20c4b92570313d703137d72ae96e9776a6fcb2c189f5acc4bfd2cdd2dd2cb02f4b374b74b2c1ab957f5d2d4fa6be9be93fccb0627d54d560c7edc,0x1aeb4955fd74b1d4fa6fa4b2ddaeb70674fa55afe6a55a6c4a249f4ab5fcd4ab4d83f0b5a5d4fa555])
def n15x6:=(B n15d6)
def n15d7:=F Wd 757 (Y n15w 773 1024 [0x35d2ea7d2aaeb3534b77f4b2ddd76e0c4b556b0625cab9bad6dd76e0c75cb7f4d831fa5bfa6c18dc])
def n15x7:=(B n15d7)
def n15d8:=F Wd 757 (Y n15w 773 1024 [0x3acdd360c4b5831d7])
def n15x8:=(B n15d8)
def n15d9:=F Wd 757 (Y n15w 773 1024 [0x75831])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 10:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 256 64 [0x8786858483]) (by decide +kernel))
  have e4 : 29 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(A (f5 n15d5_0 (U 256 64 [0x898d8a8b2d2d8f3f021705013d018e02382737360203273d013e008c3839423d0143191918231888a501880187a40087001e852f888687852f842f6aa0832f2f,0x5901574e010306015b637a4e9288010188011087630000870003859f8510010092af93999597a0839b060105009aa09c83b98e9d8c9e91b5ae98949690a0ad83,0x544e645a]) (by decide +kernel)) (f5 n15d5_1 (U 256 64 [0x317102099101a01100105970307014e004d4e05]) (by decide +kernel)))
  have e5 : 73 = n15d5.length:=by decide +kernel
  have f6:=S n15cfg (nx:=n15x5) q5 e5 rfl
  have q6 : L n15T 6 n15d6:=(f6 n15d6 (Y n15h 131 256 [0x5a34639747a3491bb6d5dd11a12ed076903c12d21ab4cfad09a7ae5ca685c5dd39a6bca7269ca721531c54d3ea63fd4d0542a2e85ad33a8d6cef8d9d49682c3d,0x734352ed3a5dbb74ce5d218ba6799f70f491bb867da1ac8dd8ba4ac40c36d226b463e952e39e42ec68da739ce2decd226f4fa3768fbb5a329db463ed1d6945d,0x656cfd9924924c444124e666666608421084210842160842108c1d97a613362238ac2211110fc7e2b56ad5c0a05e5e5e5e59760cb583b31611c362161a56cd5,0x924930f538f509273333333092733333333333330c259ca5679eb52a71f9ec3c3c3d4e3c3d49792f15ab56adf8fc56ad5ab93b294cdd84b3b567e3f35e3acfc7,0x9040c4ea0624eb3ab29d6afab2981ce89b696ae82c6b4f5d637b7ebe7d557ea6ef7bfeb0261a9047a070b4907a464dcebe7d157e86c7a6724607807d9f56b609,0xc0a05e5e5e5e5776000d07156dad2a94d3b4f4aa5435a89ce06a1aa233a26e756dbeb9ecebc6b0b73dce2d8222fadadb7cf3d955ad5f4ef5af5b7d7d7cf3bce2,0xc178fb0fb20502bcb108421111111119999999999982108421084210858210842a1b1b71ad75f7baeb7b857350d8bbaec5b0d744417a11088883ec3ec56ad5ab,0x215937bc815ad6b7935bde26c56ad5ab9792f15ab56aee6dfd8db176c297be6eb994ca3ec3ecc4b92ce31e6532a1196c297be2dc5c3b9a20bd0d743cac795888,0x17df5c3bbd856b26bcee4f3bbc9bc815bc0ac9792f2eae050ad64d64de4deb793799999999999999999999999999999945642e45b1bf5724ef6e15a2b1d7263d,0x44e0f51b1acb528c2713d3dd9f60fa077e3d9cbb7f16cbd3c69a8cfb564607d18464ff5be2497be42c75b3a15f9723bef72dea9792f312e3d583751f6ce857dd,0x18840944a2617d946791bff41e1e1fd05badd69da21bac0f3178330607eb758991b0ba80f95771cf5dccd4ea4b51696da5da8eaf4fda0fe87509f22cdd1389f67,0xc2271cf5adecc133302633254e552512baaeab7b8]) (by decide +kernel))
  have e6 : 49 = n15d6.length:=by decide +kernel
  have f7:=S n15cfg (nx:=n15x6) q6 e6 rfl
  have q7 : L n15T 7 n15d7:=(f7 n15d7 (Y n15h 131 256 [0x185b0962ac4587b0d5fb5c658bafdb6daf5dedbcbaf76eddb6bddb6ccb664c9f996ba54a952a4fd4b5b265fc3d2921ac22369c70d71086e8e71ad94e6ca33668,0x5fb76bd7b6bd7b6edb5edb32d996dbb6ddb6db6d4a952a5b9f9fb76daf5ecc996db3265fc5588a7746d3d70dc7686e8f5c6d8c9df677db190a94ba52e90a941d,0xbb924449964460ec2d84b2b4994b0b97a002f916bd5eaf017af01f14f8a8a85c52efca9f954aa172a5e2a2924a5fff95bfff2d435f1ec54e71519b343f3f6e7e,0x4bcbcc1cc4e8924982e1c095c325ef7be4f093c1ef26b686600404924bcbcbe5f24924924935e02e02497bdef7bdef2497df7df7df7df7bdef7bc93f92b93849,0xcb47123c64cc5be99b7c492f7bde492f7bdefbefbe492fbefbef7bdef7ce3249249ada492492480af00e074492404ae1bdef797c9e12783de912127f30495c9,0x19c2e51ef2919b342e1ea7687a5c0b817d0175c00280280d034000008e8e8e8fa0c3d0175c050a00050a1d4026b95ff9fa1c00aebaf00c28ee0770614123cb47,0x2eefc05bc0f017df2f86fea5be241a5be2419f5df002df7bc160b00030f53f67287a0e6ee4d5f2681702ebd050d70140144747474728521ad1899fe72c132757,0x187a8f967cb4e46c85969cb4e5a585a5923eae7d5d9a3ac6d888aecd0ae165724969621eab68649804d7261a5d7fc3801205c9d2e00d70124bde5fa7e9ddf80b,0x5ef7bdef249263e91124659117df7df7df7df7bdef7bc994b0d6c2d7daeabca5d7ae1a8b0b595b1a2d52a4462d09a49c1224e3bc55243c3c269223168e21ea24,0x1dffadcd5a6ad3a7b5155b6adb56560d5bf887b3466a1b4560f1e3c78f067bf5656249249162493033332492494849260c66324c3d44950924992a70ccbb925ef,0x21c3f8c381d1d675ccbfc7f3fe093b3bfffb3a1fef553d54f019e036f79a33449e12782a9550f75995abcad8ab1161ed85afb5d579aab87fef70bcbbffe1eb5a,0x53435ad71375ef739579fb3943d061eb3ae7dff2aff9577feff0e699e99f556aea6da6da6f7f9f3466a4b4b60f7ce7be74c9a10d46e3ffff9c73d6b7b2676cdd,0xef6f7bdbd1575c459fab861ebfd685fffff7fef5bff734cefbc4cefba9b597136d36d36f5bd6f7bd923d2cf08f4b3d4769a88f1e3c78f6830f5bfffda64dbda6,0x997b1bfe7fcff32f632c5dfcd95b1ba37f8dff3fe37fffbb3bfee38e3def6f6f7b7b7bdbdedb55b6ab7bdbdffb4e84e4e84e4e4e4e4eba5d2e974da77ffffbde,0x638e3]) (by decide +kernel))
  have e7 : 17 = n15d7.length:=by decide +kernel
  have f8:=S n15cfg (nx:=n15x7) q7 e7 rfl
  have q8 : L n15T 8 n15d8:=(f8 n15d8 (Y n15h 131 256 [0x67171739c5c58e8e389a3a325788a635c7465ef2f8df1bd4ef5cbef97c73f1be747d753bef7a9d4f1c64744d1d35e1a98cb0f6654ef999bd4e4e8f92249f3a1,0x18fb1d6368e1d1c9d1d1ce736ede7495bce38e38e39cdbc739ce2e71739c5c5ce7171738b8e63a39c5ce6de712244884a244884a244891c41c38747388ddbb7,0xc450e4287355bb79aade736f39b76f3a4ade739ff7f4e7fdfd3fe9ff4ffa61ce73992f7f7f725efefefefefefee1fbfb8736ede7fdfd39ff7f43585b0960ec95,0xce738ab17630e4ac8d8c3]) (by decide +kernel))
  have e8 : 3 = n15d8.length:=by decide +kernel
  have f9:=S n15cfg (nx:=n15x8) q8 e8 rfl
  have q9 : L n15T 9 n15d9:=(f9 n15d9 (U 256 64 [0x830b880b860a850a0b0a840a090909090b09090b0a09090a0c0c0c0c0b0c0c0b0a0c0c0a090909090909]) (by decide +kernel))
  exact hh6 n15B q9 (by decide +kernel)
def n16T:=0x23e023e023e023e
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,0,1],true)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6420) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x274) n6B n6L (by decide +kernel)) (zNil))))))
def n16C:=(BC (JC 64 5 0x18810008))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[]],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 5 6 10 n16X:=hh4 n16B n16tp (hh2 _ _) (by decide +kernel)
def n16w : Code:=K 13 0x1d24 1024 409 [0x16195c68997057f5a9]
def n16d3:=F Wd 757 (Y n16w 773 512 [0xc73])
def n16x3:=(B n16d3)
def n16d4:=F Wd 757 (Y n16w 773 1024 [0x6dc7])
def n16x4:=(B n16d4)
def n16d5:=F Wd 757 (Y n16w 773 1024 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 8 170 [0x5688]) (by decide +kernel))
  have e4 : 1 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 8 170 [0x71c69a8aa000040001000]) (by decide +kernel))
  exact hh6 n16B q5 (by decide +kernel)
def n17T:=0x1798179817981798
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x5555,3,[3,2,1],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[3,2,0],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0xf0f0,4,[0,3,1],false),(0xff,4,[1,2,0],false),(0xff00,4,[1,2,0],true)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x2460) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2406) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6053) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4163) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x527) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x1427) n0B n0L (by decide +kernel)) (zNil)))))))))
def n17C:=(IC 16 (BC (JC 64 16 0x44248a123848d923248592125820870a38810200)) (BC (JC 64 12 0x44648a947a482944a58912a23c48716a236917147651c9)))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[],[0]],[3,4,7,8,9,10,12],[0,1,2,5,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 28 7 9 n17X:=hh4 n17B n17tp (hh2 _ _) (by decide +kernel)
def n17w : Code:=K 129 0x1dde4c9c93c993926d0bc7264e466e590 1024 409 [0x2654b52f4a52548ce3384df344c430095232fa8d9ca6f99f6618152d44340c9308bf22e904e23734887702acc15fd778c7be29795d9e519274905b12af9a164e25af76a561bda864c8bc689a16698d762f5]
def n17h : Code:=K 57 0x1ffc1c68ab209e0 32 819 [0x136552bde958cde2e83ed4934e80706231424]
def n17d2:=F Wd 757 ((U 1024 51 [0x2858ddd8]).take 3)
def n17x2:=(B n17d2)
def n17d3:=F Wd 757 (Y n17w 773 1024 [0x1e9f3ce1ba40c73c8679340c6933df5e7cca79ebaf291a763e64c624091a769232e591])
def n17x3:=(B n17d3)
def n17d4_0:=F Wd 757 (Y n17w 773 1024 [0xa158f72e58f5281f52b3d5ede7cd76e47b973622fdccb1ee4cd8f46ec2772a58f7281f628aa0b92af3d2779d76e488f72a6c7b91363d26258f49dc48c9c9109,0xf67e743ef92631b83e85165c9a763dc9db1f3cb3d277923dcadb1d3b3f3cb3b3e902c720e4d3bcf964a48f7b36c7b96b63dc95b1ed4a96c7b52b4c7b90b63f9,0x59f090e87df587d71461f5c1187d75ecf73243cf731c3cf73183cf73043c69dabcf72fe343dc945188be3448fdd2b1ee4a00c7b926631ee4980c7cc24f8f4,0x7c2c3])
def n17d4_1:=F Wd 757 (Y n17w 773 1024 [0x7a7cc3e3f1b3e391b3c3772])
def n17d4:=(n17d4_0 ++ n17d4_1)
def n17x4:=(I 64 (B n17d4_0) (B n17d4_1))
def n17d5:=F Wd 757 (Y n17w 773 1024 [0x11ee4cb1ee54b04fd67df383e9ad541e932cf72ef3e4e73dcaa111ee44b1d3ee0fbad6b3dcb4ea63d2659ee5de7b954891da6e0fb8d6b3dc9ce5c88e7b911e309,0x1c1f75ad058f724c463dc92e18f499f3649c6fa46ff1f9d67df3967b82fb1ee5de48f967e3ee5da48f46e59ee417a63d42b1e8b317ee59ee4539eaef3dc8f61b9,0x1f987c1030cf4367a7d1a1ef38c3e8f9093f59f7c9365dab43dc94f18f7253063dc9563dc94a1827c7b4dc8a47bb3dca563dc94218f724f863a7d])
def n17x5:=(B n17d5)
def n17d6:=F Wd 757 (Y n17w 773 1024 [0x49f18becfa343ef90fa4c87b9148f720b1ee5d8f72d31ee4e47b9541ee4447b954c7b9448f7209])
def n17x6:=(B n17d6)
def n17d7:=F Wd 757 (Y n17w 773 1024 [0x1f72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 8:=by
  have f2:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 1) rfl rfl
  have q2 : L n17T 2 n17d2:=(f2 n17d2 (U 8 170 [0x7]) (by decide +kernel))
  have e2 : 1 = n17d2.length:=by decide +kernel
  have f3:=S n17cfg (nx:=n17x2) q2 e2 rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 32 102 [0x1f87e1ce7e1f87]) (by decide +kernel))
  have e3 : 13 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4 : L n17T 4 n17d4:=(A (f4 n17d4_0 (U 64 85 [0x71c77c70279039871c71c78039440001000807e59871cb01d7871c07c71df8241c77a67471e50001c70015ce40e7031041c70871461c75821e10472c41001dc,0x231215440c30d44c94c20040c0007880a1f0090018c7a07]) (by decide +kernel)) (f4 n17d4_1 (U 64 85 [0x2809910e0071e7]) (by decide +kernel)))
  have e4 : 68 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5 : L n17T 5 n17d5:=(f5 n17d5 (Y n17h 28 256 [0x2c9732db63d58183659e6edb9fa0daf394acb3b34ad88ed58a2076966255185146fd3a1a3859c345bc485072b82c42fa0e56fe7e7c1224067a67e37e16f0c74,0x3e6e0cb663436e4b66683717da2c5ad577efdf57efdf7f78719f22aad52621acb48a8e2de769b25d63f1f8e57fc7e4348047e4cf93ef3fbf961fb82c495db155,0x3e2daffe25fdfe56c1f24bf97f96d8b97596a05c3fe59c32a9590d7bdef7f7bdecf2bb7ddeff79ef7a7a1d7bf92caee1182a594d2fcdc0cb2fcd36dc4d5cd93d,0xf9bfb24927c4f992db3bbe66f59ed7e6d9c539aff3db33caff3d9d56795a1544aff3db399593a93afc9669ba9d6cd7d8c2df492be95f7777beef7d5f49fdff7f,0x5f9b6fe4d22a0d0638b23d70cf6afd7f9edb5e6e064b6ccdf9b6ff15df3db7d68d49e56def45a58b5cadef7b6dddb6f607db6ed9fd6cdea051fff9fff9fdbfb,0x16edb4de6836daee3ce6eb2db6ee064b65bf376db9b856ddc0c96d99bf036c8a8ed48a8b5249e927a3fad1eb3ba755a4d46ad1b54577cdf5b6937cd02b5fac9e5,0x8e25aab833f4dd6b7659aebb3d9eeeeef7bbbdeef5a6d6e35ed99bb76f7bb569d5b8d7b6cdbb76e065b666fccb6efdf6de6e065bbf34db736d99b4564196037e,0xc7cafc96d02cd1cc52298f920a8b1571ea9169254692492e739c4929249240d9a6b002d9f9bb0072adb8016cfcdd811d03cc00b67e698100b002cbf376067e8,0x2ccccbff2ffccbff2fdbcff6ff6cff6ff67e6ff60000cccc013ee7dcfb9f60000049200492eeee817ab1792a400003e3e00249f77fdff827cc7c9858ff7f1f]) (by decide +kernel))
  have e5 : 64 = n17d5.length:=by decide +kernel
  have f6:=S n17cfg (nx:=n17x5) q5 e5 rfl
  have q6 : L n17T 6 n17d6:=(f6 n17d6 (Y n17h 28 256 [0x2598a6994522d34dcc3199a4a2ab3b76664b08000049200492c348691d22a0108fa03809f40400ed000007a8e520a3f4400269a69812f4802d560090a0380e0,0x1777777772cae9a69a6e924edce31dd9776ce5a4902bb0804b976839c534b33170ed0739a696662d14a295d2aa490226b3b3b3324d64c99998b124ab949a92d,0x11c07777777039c692538a6f5ddddcee5ddd9cb808b5d3a77729a4925dddcb924931a3d4d299d249ad25dddccabc9d712159a124925c946a4944928a434ba96d,0x924a69925945b2a68f6b71184b24b8525b92d8b2aa4550a9f57f3f8cabf9df6f934dcaa68f6b5e76895d271e518835ccee93aa7359add643a7f4b4bceedc0e,0x12daa94fa95d23aab552a4213914c9229dddddddd3a49249249249225749ce13a8e7038ceb2d4db0f520109a69a6922e66ce2dbeb9dbb9cc024937abf522a3d,0x198b11440008492492484272662cad4a6471582ac58da6d53a4928caa2ea35a5998a49124948a2924480462407038932d49259e9724b81c4956a4924f4a24b6d,0x40180008e004950023a8598a0014a8009d42cc5ba97555a85406000800e0048d000d2b35]) (by decide +kernel))
  have e6 : 15 = n17d6.length:=by decide +kernel
  have f7:=S n17cfg (nx:=n17x6) q6 e6 rfl
  have q7 : L n17T 7 n17d7:=(f7 n17d7 (U 64 85 [0x7ddaa78abe3486ddf3c5ca65c1ea24be09a3]) (by decide +kernel))
  exact hh6 n17B q7 (by decide +kernel)
def n18T:=0x7f207f207f207f2
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6431) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n2B n2L (by decide +kernel)) (zNil)))))
def n18C:=(BC (JC 32 10 0x8d2891238a325a88e4c28ca82300))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 10 8 8 n18X:=hh4 n18B n18tp (hh2 _ _) (by decide +kernel)
def n18w : Code:=K 31 0x77262c98 1024 409 [0x6a6f6ab24e5189612af89966e87887c1561bd5fd]
def n18h : Code:=K 21 0x1ce4a4 16 1024 [0x2176543980a]
def n18d3:=F Wd 757 (Y n18w 773 1024 [0xe4693e591a4f1])
def n18x3:=(B n18d3)
def n18d4:=F Wd 757 (Y n18w 773 1024 [0xdace9ba7ca9f16a9f66a9fba7d154f93])
def n18x4:=(B n18d4)
def n18d5:=F Wd 757 (Y n18w 773 1024 [0xd3e])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 6:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 8 170 [0x965]) (by decide +kernel))
  have e3 : 4 = n18d3.length:=by decide +kernel
  have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 16 128 [0x10011811ab0076076cd329]) (by decide +kernel))
  have e4 : 7 = n18d4.length:=by decide +kernel
  have f5:=S n18cfg (nx:=n18x4) q4 e4 rfl
  have q5 : L n18T 5 n18d5:=(f5 n18d5 (Y n18h 10 32 [0x5a378fffdff3dca27130590274fbf]) (by decide +kernel))
  exact hh6 n18B q5 (by decide +kernel)
def n19T:=0x2ce02ce02ce02ce
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 1 0x0))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 1 6 10 n19X:=hh4 n19B n19tp (hh2 _ _) (by decide +kernel)
def n19w : Code:=K 9 0x1c4 1024 409 [0x1a958705995fd]
def n19d3:=F Wd 757 (Y n19w 773 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n19B q3 (by decide +kernel)
def n20T:=0x11fabb0011fabb0
def n20R : List Nat:=[0,1,2,3,4]
def n20E : List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x55555555,6,[4,2,3,1],false),(0x33333333,8,[2,3,0,4],true),(0xf0f0f0f,6,[0,1,3,4],true),(0xff00ff,6,[0,1,2,4],true)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x26480) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x85307) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x87053) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x80753) n18B n18L (by decide +kernel)) (zNil)))))
def n20C:=(BC (JC 32 13 0xce9654b1a58524296b4b4a708a9414a200))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[4,5,7,8,9,11,13,15,16,17,18,19,20,24],[0,1,2,3,6,10,12,14,21,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 13 14 18 n20X:=hh4 n20B n20tp (hh2 _ _) (by decide +kernel)
def n20w : Code:=K 11 0x724 1024 409 [0x995fd6a561c16d1]
def n20d8:=F Wd 757 (Y n20w 773 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 9:=by
  have f8:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 7) rfl rfl
  have q8 : L n20T 8 n20d8:=(f8 n20d8 (U 16 128 [0xc5b5a1915181222252251221706050401030220220]) (by decide +kernel))
  exact hh6 n20B q8 (by decide +kernel)
def n21T:=0x3ca03ca03ca03ca
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],true)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x463) n2B n2L (by decide +kernel)) (zNil)))))
def n21C:=(BC (JC 32 9 0x8a1420a08488242106208))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 9 6 10 n21X:=hh4 n21B n21tp (hh2 _ _) (by decide +kernel)
def n21w : Code:=K 9 0x1c4 1024 409 [0x1a958705995fd]
def n21h : Code:=K 19 0x76468 16 1024 [0x1765432980]
def n21d5:=F Wd 757 (Y n21w 773 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6:=by
  have f5:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (Y n21h 9 16 [0xee5f6d7bcc7c54c2a711]) (by decide +kernel))
  exact hh6 n21B q5 (by decide +kernel)
def n22T:=0x676067606760676
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x427) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n7B n7L (by decide +kernel)) (zNil)))))
def n22C:=(BC (JC 32 7 0x11c5851a50458a018))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 7 7 9 n22X:=hh4 n22B n22tp (hh2 _ _) (by decide +kernel)
def n22w : Code:=K 21 0x1f2384 1024 409 [0x2f7bd64e761616e8c7c15a9995fd]
def n22d3:=F Wd 757 (Y n22w 773 1024 [0x18eb])
def n22x3:=(B n22d3)
def n22d4:=F Wd 757 (Y n22w 773 1024 [0x35cfc1cb7c16d])
def n22x4:=(B n22d4)
def n22d5:=F Wd 757 (Y n22w 773 1024 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 6:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 8 170 [0x5]) (by decide +kernel))
  have e3 : 1 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 16 128 [0x431618]) (by decide +kernel))
  have e4 : 3 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 16 128 [0x40020272c20101a1912181]) (by decide +kernel))
  exact hh6 n22B q5 (by decide +kernel)
def n23T:=0x30ee200030ee2
def n23R : List Nat:=[0,1,2,3,4]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,0,16)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x55555555,8,[1,4,2,3],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,6,[0,4,2,3],false),(0xf0f0f0f,6,[0,3,1,4],false),(0xff00ff,6,[0,2,1,4],false),(0xffff,6,[2,3,1,0],false),(0x5050505,5,[1,3,4],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x48630) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86431) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x48602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84062) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x80462) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x4279) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n12B n12L (by decide +kernel)) (zNil))))))))
def n23C:=(BC (JC 64 13 0x19414505a41210584141070028810218))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,5,6,7,9,10,11,16,17],[0,2,3,4,8,12,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 13 9 23 n23X:=hh4 n23B n23tp (hh2 _ _) (by decide +kernel)
def n23w : Code:=K 11 0x724 1024 409 [0x995fd6a561c16d1]
def n23d8:=F Wd 757 (Y n23w 773 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 9:=by
  have f8:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 7) rfl rfl
  have q8 : L n23T 8 n23d8:=(f8 n23d8 (U 16 128 [0x43c340b030a042943283027015651436130610156512]) (by decide +kernel))
  exact hh6 n23B q8 (by decide +kernel)
def n24T:=0x2ee02ee02ee02ee
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  zNil
def n24C:=(BC [])
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 0 7 9 n24X:=hh4 n24B n24tp (hh2 _ _) (by decide +kernel)
def n24w : Code:=K 9 0x1c4 1024 409 [0x1a958705995fd]
def n24d3:=F Wd 757 (Y n24w 773 1024 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 4:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n24B q3 (by decide +kernel)
def n25T:=0x11baff0011baff0
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,12,13),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x55555555,6,[2,3,4,1],false),(0x22222222,4,[2,3,4],false),(0x33333333,8,[2,3,0,4],true),(0xcccccccc,8,[2,3,0,4],false),(0xf0f0f0f,6,[0,1,4,3],true),(0xf0f0f0f0,4,[3,0,1,4],false),(0xff00ff,6,[0,1,4,2],true),(0xff00ff00,4,[2,0,1,4],false)]
def n25z1 : List SliceD:=[(0x3333,4,[2,0,3],true),(0xffff0000,6,[1,0,2,3],false),(0x11111111,4,[3,4,2],true),(0x44444444,4,[2,3,4],false),(0x88888888,4,[2,3,4],false),(0x5050505,3,[3,4,1],false),(0x550055,3,[2,4,1],false),(0x3030303,4,[3,0,4],true)]
def n25z2 : List SliceD:=[(0xc0c0c0c,4,[3,0,4],false),(0x30303030,3,[3,0,4],false),(0x330033,4,[2,0,4],true),(0xcc00cc,4,[2,0,4],false),(0x33003300,3,[2,0,4],false),(0xcccc,4,[2,0,3],true),(0x33330000,4,[2,3,0],true),(0xf0f0000,3,[1,0,3],false)]
def n25z3 : List SliceD:=[(0xff0000,3,[1,0,2],false)]
def n25Z : List SliceD:=((n25z0 ++ n25z1) ++ (n25z2 ++ n25z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (zAppend (zAppend (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x64280) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x85307) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x84217) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x78053) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x83164) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x70853) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x81364) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n25R n25T n25z1 from zCons (mkMap (m:=0x6304) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x18634) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x42700) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64211) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x42060) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x40260) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x63005) n6B n6L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n25R n25T n25z2 from zCons (mkMap (m:=0x62015) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x63104) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x60305) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60215) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x61304) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x14207) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16034) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n25R n25T n25z3 from zCons (mkMap (m:=0x10634) n2B n2L (by decide +kernel)) (zNil))))
def n25C:=(IC 160 (IC 80 (IC 32 (IC 16 (BC (JC 256 16 0x3045114111104090207848587038286800b0)) (BC (JC 256 16 0xb8a0450168316081441b6081441381441a81441250884011186711631121116b11))) (IC 16 (BC (JC 256 16 0x6b82441322094321ae85401b6821ac85401bac85401385401a854012086785401b8147026a214701c02109)) (IC 16 (BC (JC 256 16 0x9840192041406b1a406b12209140856b1b6b401a6b4012606801410182441a82441243316b82441b)) (BC (JC 256 16 0x40218f454a2187411b210121411a411940671a406712a84081671b4081671380651964401a6440124441))))) (IC 32 (IC 16 (BC (JC 128 16 0x6592c2c50488920911a21412447848b0a03161424624870a2c4109b214524428a69164b4c9)) (BC (JC 128 16 0x4560350ad64a350d142a1828d4364c5068a4d8a0d14db2c3a09b8741350e824a0d14922b39a61413445068a6e2d96522911a))) (IC 16 (BC (JC 64 16 0x2185436e051da8147491d1416749059da4562491589a4585626d9d0526541499505a634549161581b638515812)) (IC 16 (BC (JC 128 16 0x45632445063d141234961328605811cd302392224734cd24851cd22909221328e6605ac91140a39b)) (BC (JC 128 16 0x2168423642d0844da108d34211242331c8c4a0518940a31a4222ce8e6a0d94d23c1634734c68e49a98a3c2b19b)))))) (IC 80 (IC 32 (IC 16 (BC (JC 64 16 0x426749099da4662491989a4281664d0a0599b6542499509a4281644d0a0591b6442499109a63c48509221426904852)) (BC (JC 32 16 0x2168d10b449ac8644240d1b212068990346881a24d19a78168dd0c2b46c8a05a364502d13218568dc0b46a05a24d11))) (IC 16 (BC (JC 32 16 0x8769943b4ea861da76d24526922d51c3b4eda4864d243a6921209b490906da4824d241a698b4e5a08b4d0452)) (IC 16 (BC (JC 128 16 0x206b34d405ac80d35901241b28b669e05acdd0c2b59b22856b371c8688828615ace1042b59b20856b2702d669accb511)) (BC (JC 64 16 0x2120488481a20448196b2269ac892216b4885ada8d216a390f26b21688481ad321206b6dac8481b6b21204c81ad2))))) (IC 32 (IC 16 (BC (JC 32 16 0x208f219904790ec82ae348795a4241b20a98c21e104610cc82308764116433208b21d90574590d0822887641591243ca92120d90444790d082208764110433)) (BC (JC 32 16 0x6121d45c790ce322c8671643a8a21d45c510ee24875111e4338f21d464410ce2087511591243c898821dc410ca2c864411c43b))) (IC 16 (BC (JC 32 16 0x228b3c4916d96248b71245a8563940b3ca388751d1e43b8f21946c610ee308651843a2167d10c2b1ec861d8764316c3b)) (IC 16 (BC (JC 32 16 0x8761d43b0ca2d86516c3a618c0b24a0593512c1a608b0659c8b44502cfb228365d9145b2ed948b4459)) (BC (JC 256 9 0x6719ab81671ba881671b81671a22a9621981661281661a6211)))))))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[],[2]],[4,5,6,7,8,9,10,11,13,15,16,17,19,20,24],[0,1,2,3,12,14,18,21,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 313 15 17 n25X:=hh4 n25B n25tp (hh2 _ _) (by decide +kernel)
def n25w : Code:=K 129 0x1d37b271287f88f264c8ed327268578a8 1024 409 [0x2d17f5a95864e4610e3fcf439c1fbee888aafaa821fbe2654e2dfb9e0d41ef9b26a4749965e57742c6bbb14fbc63bbd5de69641885955f4d916e817411c3f8ee0d20ca42acc16f68f158761542a5e55f2f7]
def n25h : Code:=K 627 0x7a6ff9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c9939327f264c9c993c9939327c9939327932726437fc993927264c66d19164b5e9912ee4c9e4986d6d0dc9715915ce24 512 455 [0x81f1082e632f9449247218f47639188b44a230f87436170a8441a0b037fbf9f8f5793c5cae270b75b8db6833d9ccd6632d94c96431d8cc56230982c05faf978bb5d2e570b75b2d568b3592c55aac55aa952a85027d3c9d4e2692c9549a49208f46a25108742a1104803f9f8fa793c1dcec753a1ccd4693418cc45b2d1509a49241188a42209007c3c1d8e872381b8cc642c150a450271286c34190c03a7135984b6592a94c9a4b229046e331489c4219098240a00fb7d3e5eef67a3cde0ef773b1d0e471b81beda61ac15eae53a994aa45128536994c22cf87a391c0de6e339940d3900190c05d2e148964a218d4602f0acb9bcd96c355a8d3691acb0d60e14422714704c253795c05188130880982e0608c68260403c21278fc5e0ef87697caa4f048fdd6ea74b9dccd768af52e943d94e34662c959060a010583c2b368f62a861681c481d519782efd489b09c0d9b4d267320280c02222822828472b8c46c44]
def n25d3:=F Wd 757 (Y n25w 773 1024 [0x79075b9b9071b98a20d5adfa374795603c3701e1a80eb35b418db523b1bf540e98c4d5a574])
def n25x3:=(B n25d3)
def n25d4_0:=F Wd 757 (Y n25w 773 1024 [0x48f4aa8dc983132391ac72395b81c9a81ddc60e46e072cd6c72356e472609bc906e47a5446e47a3fc6e6edc334636c3609ee507b1bc750f63a3ddd609e9e51b5,0x4dd03a637eb6876adfada072c6e41c0f35be072880393c7363f5b4239b456469b9b48216b1bf5b40b48dc986c73d4e2ba31b6a01bcd695b1b930d8e5b1a2ae37,0xde6a391b1120db50435b9b3747e9803f4e7407eb6806f35b41b9b608ec6e6dd391cddba0db56d5311b6a8fd1a72eadcd9ba756e41c654c6dab4756fd6d03b237,0x3caa39e06dc8703915b3737376e5e23728830822a524ab6a8e51f404778ea1c720eda87712915])
def n25d4_1:=F Wd 757 (Y n25w 773 1024 [0x790e0722a0e607976e])
def n25d4:=(n25d4_0 ++ n25d4_1)
def n25x4:=(I 64 (B n25d4_0) (B n25d4_1))
def n25d5_0:=F Wd 757 (Y n25w 773 1024 [0xc73672e18634ad5367a1ec6e5e07b4a6e6cf42c8dcbc0c1ecd5c0366b6cd8fd1ea741b3ddd6391ec8413dcaa547e8f4298dab72f038e47b2006c6e47b2003c,0x1d8e47ae11c8f53a391ea6f2391e9f4723d2a8e5bdac72d8d483723d9029e3723d9022a372353d2023723d901fa3737b5b1cdec68668decf467832c6f67aa4c,0x37a66c6e6f6a8b78dc8daea5b46e628971c8adec737b4239bdaa2d23723d2ba3736c3639bded4ad8dc8f4ab8dc9801fd56d79c8bca54bc9e4860e5b40e46c4c,0xf22b7b1cded08e6f6a8e58d5d4225e64085e438bc968bc8a97981e5839b5e20395abb639bda11cded54737b3ac69b98b25e99d1b915])
def n25d5_1:=F Wd 757 (Y n25w 773 1024 [0xb72e8f4f98dcdb0d1d5b912f37c7a7946e6d869e11a3a549ee53737b5476c6e6f681d91bbb89792d179152f24ab073610d8e6f684737b551cde8eb1cde9e13b5,0x13669cbab7321c0735a079ba1b38e6cd5391cd9a4125cdcacd5d1eb69d1ec7e8f68472e8d38f9b97460e6f6b6756f58c25e6269671cba3708e6cd1591cba33e2a,0x3b5b41b97803d831ef5d43671cd9acf223bf47a9cdcd9ea7f1b990e1ea771b9b3d4763736c01cded6d537367a8dc6e5d1eeeadcd9a2b1b91b611cba38e5d1ec7,0x1e57b4ae8e5d1aeb239b35ce47366b948e5d1808ded2db239746b3cd6e5d1abf1b9b600e6dce80e6cbdee5d1839b])
def n25d5_2:=F Wd 757 (Y n25w 773 1024 [0xfada17d831ef5d47bd6308bc9dc5e551c2fea1af471cc810bc871792d179152f303cbda8e62c96cec8e456d9c91cacd7e91cdb0072b3084737b4bc488ef66aed,0x4d9eb9bbb89792d179152f24ab6111dc8bca57c01c8381ca3a80f35be072a2e17d7d1ef5ec7bd791ef59425f47cbe2f302cb0736f4c072880393c701c9e180,0x3ec1846d837ea3144b36f404])
def n25d5:=(n25d5_0 ++ (n25d5_1 ++ n25d5_2))
def n25x5:=(I 64 (B n25d5_0) (I 64 (B n25d5_1) (B n25d5_2)))
def n25d6_0:=F Wd 757 (Y n25w 773 1024 [0x9b2f2e8f639b3d4e8e6cf4aa3913dca8367b4a8e6cf4298dab723ea7a0cc6e6b47a0c46e622967a0bc6e6b47b1eaf144f49a80ac6e7c2ce39747b06cf4ac806c,0x13432473672e8e6ccaa39b3d28e479d25bdede287a50412a379ad9e88f1b9b3d0da372e8f639b3d4e8e6cf4aa3913dcaa53795365e5d1ec73665414c6e429efee,0x18fd567a0f67aa4c3e8e4f4a391c9e935239f53d17069b9b3d8e6cf4a0827c6e6cf44d8dcd9e8971b992259c73669a8e6cf5d1e748f795abe7185ee6facf639b,0x791ad9ec7367a7c30c6e6cf45e8dcd9e8b91b3b9f52f325c2f37c5e60885e5ff85fd4f7a2a55f4043660e6cd35b1cd9abd239b307367a864])
def n25d6_1:=F Wd 757 (Y n25w 773 1024 [0x4f5db1cdf1effa39b3d2a8e6cf4f191c89ee50b9b9b3d19a3727b91f52e777b93cfcb5b567abe6a85ecefeb67b1cd9e9410658dcd9e8c91b9b3d18e37367a30c,0xb472d73b93dea88f729525e60187b1c89b8472267d94dcd9e95b1b91ec837367a46c6e7d6cf4818dc9ee7d6cf4708dc8fa97cd5ee6428f731ec7b982259839b,0x1ff47367b547cdeaf2367b3ab72156711cb57ef57ca9b2f2e8f63d5e46cdc2391b33e2a6f544367a7ec6e46cf4f98dcd9e8eadc99f1e71b9beb3d3c637367a784,0xf366a3497373144b38f5b42f7321c7b915b2f27bf55f47b1cd9ed08e46cd3a3f51b307366a4c])
def n25d6_2:=F Wd 757 (Y n25w 773 1024 [0xb737d67a9ec6e6cf53c8dfa8d9ec7367aa4c4ee37366b2c8e6f8f7fcdcd9ea3f1b9b3daa6e46cf7756e46ce391b3d5d5b93de8284bc8d6ce391b3d8e6cd4892e,0x3cacd5d1c8d9aeb2391b35b6472366b3cd6e46cd5f8dc8d9abb1b9b3d7472e8f5c1bd5e46cf68372145fee36711deaf95365e5d1ea737aa21b3d53a37367aa0c,0x45180a5839ad3e701c55bdb01cdbd901c8515fb8a2f5c07ea36f440736f0c047557f77bfb88bca54bfaafa38e46cd351cd98421f8d9af7233b9b3d747366bc48,0x3c8c4d0bc968bcc4522085e454bcc1d0bc51be2f24a2bf17b9f582e173b982217981e17981a178a30242f])
def n25d6_3:=F Wd 757 (Y n25w 773 1024 [0xd5f58c27bd5e4ee7bd5e551c7a3aabf55fee9525e65385f62cabe54fa97993617991e15faaf2322c2f32042f21c5e63485e62e85e62c85fd446a57e3134b3d,0xf2f003f727bd531ee52a28bca8d85e42a8a85bb655cef352f9ad0f0bca7485e53742f9ae178a9a21794cf0bec78f7b0e3deb68f7ad23dead8f7b0655f5d4])
def n25d6:=((n25d6_0 ++ n25d6_1) ++ (n25d6_2 ++ n25d6_3))
def n25x6:=(I 128 (I 64 (B n25d6_0) (B n25d6_1)) (I 64 (B n25d6_2) (B n25d6_3)))
def n25d7_0:=F Wd 757 (Y n25w 773 1024 [0xc7367a2e8e6cf4342546e6cf4458deaf2367b4a6e46cf4298dc8d9eb6adcfad9e8331b8a367b1cd9ea8d239b3d3da47367a254056372365e6fa3d8e6cf43406c,0x13073669ad8e6cf54791cd9effa39b3dca17372f73eb67a32c6e7d4b9cb57f7abc51b3d8e6cf5c239b3d3e8e6cf45c1a6ce5abf7abc8d979b7ce1ec7367a504,0x12f37d1ec7367a9dc8e6cffc7cdeaf2367a54dc9e9e71b912e772f73304b3d8e6cdc239b33eca6e6cf4ac8dcd9e8e11b9b3d1ba372abc517b9f57b9beb2f36f04,0x79b35926b7366aec6e46cbcdf47ae0dc8d9ea736772f73304b3dff37367a8f46e6ce39b3d973722f7235b])
def n25d7_1:=F Wd 757 (Y n25w 773 1024 [0x192e1799221797b9f5916179ad179f02f2352f31342f31142f37c5e60b85e60885e60185e5ff960e28dbe701c51b7ae03915fdcdf471cd9a6a39b35ee47367aed,0x1e428be6a5fee7a396afcb57f7abfdc4f7aa23deaf29525ce5abf7abc8fa979])
def n25d7:=(n25d7_0 ++ n25d7_1)
def n25x7:=(I 64 (B n25d7_0) (B n25d7_1))
def n25d8:=F Wd 757 (Y n25w 773 1024 [0xbf557f77b912f3eb60e6df380e6fa3d6e6cf5c1b9b3dff37367a7cdcd9ee537367a2e6e6cf434dcd9e8951b9b3d05637367a06c])
def n25x8:=(B n25d8)
def n25d9:=F Wd 757 (Y n25w 773 1024 [0x79b3d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 10:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3 : L n25T 3 n25d3:=(f3 n25d3 (U 64 85 [0x20820820]) (by decide +kernel))
  have e3 : 11 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4 : L n25T 4 n25d4:=(A (f4 n25d4_0 (U 512 56 [0x50a822000080894300502753f9e080413b173f440269f4e8413c104f27ad5a15028d400b4e42c20100804020]) (by decide +kernel)) (f4 n25d4_1 (U 512 56 [0x143]) (by decide +kernel)))
  have e4 : 67 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5 : L n25T 5 n25d5:=(A (f5 n25d5_0 (Y n25h 313 512 [0x2aeb40510ef7555bad7402b8b1eeb574f8e5fcfe787353d3cae574b9d9ab11be9a7ae7473b3dd67473404e4e787b5efb5f5e0f0476db40500e94795a02847483,0x69c73254d32f6967a9354c3915540a31eb5b504d5555a49ca2981a03406b5473d5f5a555a49aba0159f9db0f5a015555a09e80540d2ba572bad50cf5ad01ad95,0x1555d598dbd6c66042ae65567ac1eceddcf747d6ec77aa1da8c7d7747d6be706c1bbc4ac27df59efacedccf1bb1d44ed47ac51f5b11d525f529e7aa81c97d2b7,0x3b6d302f47593]) (by decide +kernel)) (A (f5 n25d5_1 (Y n25h 313 512 [0x1f9b06a43e953aba3e95d6eb79b06af06d48eeaeeb5eba56a27593979a9f9e9d6abc7adabcdd6ba73393d3c3b21975c32f5b8eadb6997bb5a3555d663d2cbd,0x3683d01673d2c188abb6babb6da0955ea9e7603d5c0f4d94f17b2c478bb56b1981ba2f64e8f75035533d712b09cbdf5abd80e2b7e25ab01dd5d7128ae035603,0x1be555d6a6a22af5c4d157bae80bcd7d6db6d693d6da0eb67bbae97543b39eebbaaaad68ed27baeeb5c3]) (by decide +kernel)) (f5 n25d5_2 (Y n25h 313 512 [0xc92ac7a555d5d0e4aa9eb6936da807af7db6da6955eba935a548aabaaf5559570ab900d514d5a01ebc1c8356f3d036f67a06ede8ef276b5e97bad67baea6c495,0xb2aee5c13ae67b25b72348395d70388aaaecacfcf560ede7b6bd78f6db6d3b3b81aba22aedb6db55ceae974aae9797b24]) (by decide +kernel))))
  have e5 : 170 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6 : L n25T 6 n25d6:=(A (A (f6 n25d6_0 (Y n25h 313 1024 [0x7606a0d766b59af7b93fc1a835997d0c1aefffbedb64ecc5af7daf85823b6db6c9d1ebdf6bedb64ecf6daf9c639363b6730f6d8eb6000db6daf7d7d85b6db6be,0x1982599d9753d37b0eeac46555e73f4f4e69bebf9269828c7182787ab23a2d443db5113c98e7db69058fb692d6c597b6db49bd407c73edb482c7db496b62cbdb6,0x18cf1b1673ef7aa230903574cf505e4bdee9f1def7bdd3c3500eea19cbd62f5c9957d7bec757b8005f5aed91e500edeb4fcf6e7d591922f34e7b5ae3d8fad413d,0x30aa29eb9579524738e166a6a68db9cd7cd28225d291b63d48d01a7a70b761cdd33da827872667af5b4d26db39072f24734f4c75201a93477af4c71cf924ea4,0x60905d39e0abfe373fff9275fff3fffa9b5cfbc1493e4bfffa0d7570e157017ffe3bfdd7385ffabeafdfc3d8695f566baebdcd9f24d9a9a4cbc9242f2af5a85,0x1fdfff055fbfd6babd12ffa912dfcfffc93fd12fdfba87fb50fdfde6c073ce4f9fa5082aff9a9d07f7ffeff209feeffc157f9fe0910a6735dd05905bc97dd0505,0x3fffa4fdfabf49fbfcfbc25128fb6da367effee936eec597b76ee82afdffb47efffe93f77fcbabff7feeff8b413bd3b6db68271eaff3fffff881fe0abfde03ff,0x37fdfffbfefd5f3f1f9f885f16a4d5fe2e02a697cfcfb467f8a05306a999fc5e081f999bd5ec4aadfafff16ffb25ffa6ba842ff10bc1ac9e217e3c154fd53bfd,0xebdf6db764db6f93d306affffc5c5a93077f3ff3f4affabfe7c5eea9f8a7fc0ab7ee91fc3c078f279f9fff7fdeadb6bfefffefdfabf7effbffdea10fc5ba6aea,0x19838bc57ed7bdf6d7ddfdf9ba4db8bddfb497ab6bfefc9a4fdfabf7efc5c7c838b8b8588ebc3af6db6de936dbfcf5629ea3facff21ffa5ffecb5d5b6d26fde2,0x19277ad4a418854c5524ffbd6a]) (by decide +kernel)) (f6 n25d6_1 (Y n25h 313 1024 [0xc9f094f82adfffc25fffb24c394be7de425f231d756dbfdf9349fbf57efdf097c156fdb7fbfffa4fdfabf7eff93fbd6ac5c5abbd45fbf26f933ff7eafde7f,0x4e7de7f39cf09424a59a987b6f67efcdd26dc5eedb4911d4936d2019b6d34c2f84a4ff84aaf9ffaa66b9ff9fbfff84a49935ea6934db67c98cf93f490553a7a3,0x7649230d42cd67d7b3e4c67c9eacd27e39cf37ffefabab870ab80bf7ffffff1dfeeb9c2ffd5f57efe1fa4fd3f783be7e3e93e7ebd0fffffbfeaff3f9fd0242df,0xaa260680564f5a934aa1a746ae9aae6a99c8ab1aa47a015e3034ad1a726ae1aa078e38e80034aa9aaa69aaac1a9e673f0e029a717fcd27e967dde7db4d2797a,0x37bcd35ed67b5ee8842149b0ed7db5ab2cb2cb28842c111694237bc4559655555555558f8d53dd53de2b7becb01ac27b76e2ff9a4fd2cbbdf76fa6fa27c715b3,0xe2dc55e48535dd2952bdeebc9b0a77dfc2ff16936dcbddbcd610e1622aab2cce7319de22aab2cca6adf4a12b895e6b9aed12b095ef621085c1e0c8c21e5696f7,0xb14726a15564935a653126d719ce739cfd2e92f46c418b74e2ffda4da59f74cf3dee76fa977bd7d714f8a59e220f8a207c56fae2e2d7d716f7bdcf7157c5b977,0xc932c87d7b61b65954cd6b8ab9915aad58a3630e69955aaab55664753238abd36877bb127b6556aaad55cae80035241332ffc93a965d6ee16d2cb18727cd6965,0x632272aab268b910b8870d6f09c9673dc46bc52f6356335d8fd6b363ce596764eff16936965eecb35903df2c97ffd20ffc46af97fd556099974db1c1332e9b53,0x37550c54cad6562855f5f3146c89ab7555bacae657b35a6d61b2471cb38c99b127850ada00047ac0c750f5deec99c122d29c53992f5cf5648d5574bd8590d773,0x139cfba739c55cf198387bee9cf049f71ffe64f3ba73eec1304c44bc277bdeeb31ccccb2665eec2aab5c6deba91056f0ab5c726690e70745eedf6594d783]) (by decide +kernel))) (A (f6 n25d6_2 (Y n25h 313 1024 [0x304ecece9ce793ccccd99ac520e1e66b054906a09a9366ea4bc926742a64055555668d562927d5940d6ea739cfba739c55cf199387bee9cf049f4473c9cf3279,0x3184f924670fe30d6a4d668e49f562ab39e99b39919a357d59a674f492fcb250353666b2f184920a3c61ad49ba8cb1c92aab15355e8177735999797d2b4a8260,0x1e974ba521ce739ce738282edd38be0b43c8c7d2cb39f74fb74f3cf1ea296c3684ef8b8b75ecda23dfb02f82d26d2cb5a0cbdd60cf6efa7e7b67cdae39240d4d,0x1f8f10b49b74422cb16cddcf99ed2a09b887cc21f541bae690e60149c7304f6b8f5ef7d2085ba044210ae21084209afc6ba95d2e974ba5d2df4ba5eeb9ff49863,0x64db3547b7caf5b667cf5f2d72bb6760f6d8eb6000da4926a40e5654d706f739ce7e1c05ba7811ffefb49b4b3ecf3e926048ee89cce96942e2bdc4210afbf842,0x2d61ce80fff17f94d757cbf2cb2d52c6a0e7c8af5ea699e392cbf2cd4ad319724cd1ed3407f34b0735266f5ed84eb0d94baed41403698d563c4f5fcaf6644f6,0x1db6cab9ed3ad4ebdb6be630f0476db61599039363b6764f6d8eb6000db6cc1dd5ad3cc1dd56d36acd5555557c36c0e36617f8b49b758232cb2daf3d9bbb75cc1,0x193e69413db686d99cb2697e58d91cc8d71e80969cd5566c613e491b13f8c35a9365934bf2cd4b3654a9a4902228c35a9365934b2cb352ed04ee8b6d3bff6da09,0x4ebe9b7867f87d3e8847d9cf27939f693c9cfb508267e6f9c3f5ecb79b7473fb85f36936e2f76dbf76a846dc981cb71b7072e576d9943db6db7e6dce5934bf2c,0x389574ab03406b2b29893ce51eca768e9564ab9ee59fcdedf83d2bfcbd73d4bd73d5a57a541a534ac40f339ea5ea73c9a53cf3b766738b74e2f9b49b4b3e9ce7,0xdddb3d73d7b4bc71cefaf95d3b8170357c6fabdef7b8abebebdd5baa575e5d72f1c93915f3921240157ad49ad4845ac932aae81572f7925ef9594ad9e5656ca,0xf8bc5ffffe2f1446a17f8842fff1084217fc9fff9fa5018df6730c5afbba7fef935efb76978bddb6da5e492f16239797026a4c66afad5d9c38cd9c8d89cd1a63,0x3241ad49ba935326993a5a91085ff85fe23cf8282dd905975db1f57bd5ed17b6db6d84907616fd535a41d85b6daf715efbfa7f8be4d7b8b45a588bd108505842,0x664d3a5a5bae7cc290bf374e2ffd3669ce5e9f4e73a41987cbf1bb87050f249249a50d269f3797a904f4fdc2ffd366ae06e01ed2f76db6da6cdcf9a6e6e7c8f5,0xeeef7f896ab59b35723708cbd2f5d05d05755d677e600dde39376ec4ff14f99713704cb5a4cbd2f5be3dbebe39f456edbebdd7f3774e6c3cf9be487d6a4d3a41,0x9e4d8a034c69c4]) (by decide +kernel)) (f6 n25d6_3 (Y n25h 313 1024 [0x1926d02cd913e0a47ac9068b9a9366ecd9269326a66ec4ff14f9a8d51a96b5197a5eb7e7ba8d777df5eed2694f82bc420a714e0d4154ccd2415249bd491349a05,0xc9334926c7936938233770bff63cdb1a6ae86e21ed2f4c6bdb2ebb7edb4eee9ffb6764c5a7ccb99b867b76978bdd716db76eddb69b0f3e0a1e43e8b9a9366ecd,0x1afae6fe492492654d282887361e7cd0e7921f5a9364c9b3674b4a13e6fd3a69a49bba7fed401cf9a753aed2f76fdbb76da7ee17cd3669d4ebb4bddbb76da6924,0x2d41c9366dc83034c71c4dddfefecd9ac1817a5eb0613272aaaaab026ef9eb8e73777fbfb366b0605e97ac25974d2cbbf2c95c63518e28e73e49248b8fd8439a,0xcd913e491cb3f8deba2e6a4d9bb364995f5669bd66c8f9366e491ebbd173526cdd4d9b24c0b340b366e7c8c35a9365936a59b1839472d49bc4724d9b724d7539,0x33fe894c8894e91299d6fffeffffe3f85e91abcffffaa05af7fff7ffc5ff8fe6157e97e596a966c99f251d7ad49b259366ea59b27e4d9b937ad49b264d9ba50,0x3e2bfff8842d95a06b01ac5516216161084292f24d9f2498fcbea224afde68beb9367c9263f296bd4934bf2cd4bfbfdcdcdcf9a5413a99d55ffad49a944a512,0x3ffe2ffc7f21d757ffef97fe596a94420f5f17fffdfefff8bfabfe4beabd5211fb4bfe3f5da5534bc5ffff1ffff7fbffe2feaff92faaf54847ed2fffd76954d2,0x2ed1ab95caab95760f4455555555555555caaaaab954ecf2aae555cab54795572aae555deeb1def11a9597f7ff1fe2ffd42baaaffffdeb5aa857f9595fbff8,0x545350cddb3]) (by decide +kernel))))
  have e6 : 235 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7 : L n25T 7 n25d7:=(A (f7 n25d7_0 (Y n25h 313 1024 [0x1db5efb76978bdbedb46c9d9edb6be1616db6c76ddaf21edbb71c76000db616daf7bedb6dafbba5db6e2f76daf80ffec76cb81edb1ab6000db6c7f6ed5d8f6dfd,0x3bbbd842164e8c598302f4bd612cb2cba5d2cb2cb2cac2582ce0a39766c22725d97688197e163f96587196602725976ba96510409752cbb27462c9c9df6eeec2,0xea44e738111cf4199ce25a9e64e780b39e0473cc9c5223e9f688339f45a4adb128947db6dbddc91db6dbbb0006dd8170bff6d2556c597b6db47eddab09edbfbb,0x9691a853223ed8e73ed8fb63eee3ec76c9f1edb776000dbb1f0b1f6d253b165ed1b6abcf6d1b6edac8f6dda75a9ce75a9ce739f1f7ed6fb59f74fb63ad769c0,0x75ac7b7b6934eb68276db6deeef648c8245229e9a78721a43190d2120914881a069ce7c7c8b5c2d69148dda6248efecfa4745b44491f85cfd2229048cd4912e0,0x13dd4733dd830d91dd91d514d423520d4638bcd493510e343d91591936529801ff038c98ed74c00104061a9583ac72cccdd98fa7499413da09db3bb6db6db4852,0xcd7aaca54d921a3f9829c9a9a92c760e4508e29873e4914b3f9ef5eb52694a392c89a5f966a5838e309324327f3043936ba9041d492c50cd84dd8c3fef790e7,0x19b9b9f2177bd6f7aabff5a935bdef6c4bfd8942c90bbd6d437adef61abdfd41dcdd170bd6c8dcc9dc450cd849bdc9f248a81fcf55eb52694e3914f38e0fd4d3,0x1c6aff02affdf3ff1fe507fe3fff7fbdef7b10ff10826a99aaaffaa6a9aa784f099ff10e13c2784d5c266adcca0ae7e1c6667f0337b4e667f6a9f9ab7e667f7fb,0x5593fabeaf8dfeaf1f0ffdefff2dffff85f62cff7bfea157f9fe7ff7ff2ff8ffa3ffbfd56babf7fedb2b47e4afffdf57d5f1bfd5d3dfeb69fdffff1dfeb89eff,0x86d6c4ba1d0e8743a1b5112a67eae1faa86205255459756e87436f77a0eb5f42f25f7bd0e82801d0de874373a117f9f8efd089e4afffcdaeafe1ff57017ffef,0x587c3ff13e67c7f8ad7ff0e3f30439ffb5d7f88357fcbfb12b7430bff6c6b5ead7aa2f2ebb6d1b2be7b6db7bba436db6f68def71ed1bf7bb0006dd895895a36b,0x155cc940b8160171c1414e0a0b7319281767ec05805fdee82a4416f25f741414456002e9cfe4af56cfffc5ff47f4ad7555ff52ac7f2ffc7ef97fe596a96e33f,0x1554fff7d12feaff92fa895555eac1fb4bfe3f7b4bfea6920afff7ff7fe3fee43dffeeffffdfdef3fddff1fad5fe7fdbc5e225740958958b2517517244aa8944a,0xc0a999151322b115ee09b5a62a67efffff0bff9abaa15643ab35607fff1dfeb91c2ffd5f57ef5b0ff7bffcb7fffcffbf57f0f628ff7ffbff97fefffc5fffe4af,0x3a5db6e2f636ce99eda36c77bb47b46f1014285760b60df5f08080abe2e2ddb07b076a205673f5bcfd68303850ad5000760818d4d837bef7775822850ad2cbd8,0xfef90ff7fad557fd5e07fff62e2d4ff5b6cfd23f1ff3ff3ff1fe683fe2fabeaf817fccff8b6de75b9d7b5f07ae08edb6c2b01ffd8ed9733db6356c001b6dbdd,0xdb877ffddffffbfefd5ed2f76cff6fbf81bebe3def702e0557c6f55ef7157d7d7c59bac6ebb74ef7ddfddbe37fbeedd85ef7db97b179bfdfd6e3ff594fe43ff1,0x1c5d8bb1c75fd7171fd71743a1cd35c30da870ec5d90746da37dffffefeb31fdfff1fdf7ff03eaffc7eabd4b51fad27feb59fefa375d0ea5fac357ffbffbffbff,0x2be9ce9d3327e69984360ce6d04eaa76db6db6d6b9e3ae900eda2690edad3b6d9643292e8652c5d8b80e2ec5038feb9071720dfd71720e2e41c5d8b8bb1762e,0x9e77fc50652608fca4be1e600f4a0652f604ff40ae0aa0283555ff56aa0d3a74cfcfedb628356815cedafc7bfabf9efe67f1d1f1b1fda8bf2eadf8d3f3a3e273,0x4b2e770e1a31f7c3dc93e078df7a95ea50ac31a4af2579ae6b0bc217864ad257bdc2ee5b0bb3ff9f870de0f076d06172aa57be8585d25973a674e3ee17da0385,0x9f7a73a86cfbfe211cfb67c72cfbdf0f3c6f939ee2b8926b89aea570e1c217870e1bdde144fc3d8e3fe0785e1bde1c14383c3787010af7c742c2b8670ac49e9,0x1da81cf7bef7e7defa82739f67ded9f1ce739ce7dd39ffce7934cf0bbb3e9cfffb50ff39ce73ecfb3c079839cf33fbe1e711c4739cfffc381f74e7ff3c29d8d3,0xe8b2f5a671ce739f74e7ff39cffffe73ef4fac399cfc23f3624f6a0739cf89ce7dcfdeff5b3e8fb3eee7b9ce7ff3ee9cffe7ff39cfb3ea81f7b1f1c29f831867,0x1abfea2f8ff9ffdff8ffff90f7ccfeafabe05ff33fe75291d4a5bddd9ffceb21b1e7c3830aed0783bc1d858585e10bc2d0585652291d4eb699e3ccf987defd26,0xffffff9ffe8fc2daaeaabff5883ffe147d86363ceab5581fcbff73f67effffe1c7e60a73ff5f57cbeef1ffe5bffbdfa47ffffe673ff85a3fff5aaaffdf3ffff0,0xd5bf079f93c7feeef9f2ddc8ffe7cb7772dabff60d836777849fe7cf3c2781dd7bc36eb9dd9f7f777fbbf89d513f7d0cf8fee97e5d5bf079f93c7fe5bffbdfb0,0x97bd97745ddee2f3b9bc6ff777cf96ee52899fd913f3e5bbb96d5ffb0bb3ebb96ee47ff3c2c806c81c2cfaecfabfd73ebbb3efeeeff77f13efea09f1fdd2fcb,0x6fb37b884de66f1179bcde676f94ccdce06f7d9ef8defbb9ef0df7bbdf7b3ef67bef77da7277bef67a344f7861bef7b50def7bb81becfb7d9f1beefb7ddf6ed0,0x12ef7adae4b92e7497a622346d1823b44688d7ddb7c1ea11c1108e88d3a7404766b7be6b7bdee2855d963157826f7999999bccde22266666f322a66f33333337d,0x1a95ef9552cac72b334752cace2bf159725ce6b9ace9d942ca178adc57bddd8b2aa42d8b2a72b5c4752ca91610b783c1d296566b7be6b7d7c1108e65cc239b6b,0x1840aaaaaaaaaced70ab7bde16f7bd4afafaecd9c172ef79bcdef379d78bebdeed2bdf76b5daec83bdf7f6fde6fac73bdf776f73ffdef7dbf074eb7a95ef5285,0xc9444429a6a21b386cc9b0c75266cea58e3898ae22ac46c56ac45588ab115622ab2c6acaab2e72ab12ab12aaacaaab2d8ad594c56acb0ab0ab621c3081855561,0xab29538ae35d635d55e9d7360c1a138965971f57e881565031590e2ae800352510344090d65c917835c917245c933e71111111111111110e30e2071871922cb,0x32cccb8d666659999773b3b33312ccc331312ccd1989d99999d9999538d4536a4da735aad6a552a92d5a63a92d75578d609825a33690d4a392cc9955f6a8fd5,0x11088bc445e62f11788bc4435c72d79cdc548a157961ae6686b986dce1883a95267529ccd6ad41ad6a4b5c6ab58266666666666666659694e59558e599966413,0x66f337998dd810155018a999d998260d8ddbcc45f6714e5c639999153a640999c666f786a2a6a55ef52af7bdc55c55d46b2ef791ae4b92e6f25defb7dbde8a3,0x4b915b00a2f6faf8e7bde6f313178195f4af6022101077cc41b23163850ab28c553a7b1c2a454bea629b439d3880003d60638fdd77bef72918a82666fafa6993,0xb6c621bdca674e9ccc130413b333b33b059059a68e666360544ccc8a990505ac4e5fa39c4548a993333a4f599986ba9991429b331015bddd880a142ba5632b,0xecaeb04bd2f584ac25968ce6261b038a04c415544196314aaa2ab076572cae89ba06d89cc984ce36c72d09c81ff038c98e841031eb036ba0c160c2376041773,0x766777772059955cc1665b83059990cc16645028eaf676417b57333bb00bbbbb1206666e739998059986b313bad09999945d9dddddeeec50a10101014d99880a,0x276817b2cb3a2eef70788d3c465bb965bb94aa629bd31596eee5b06c1b06c1b96ecb7272de1c8a96ece77b57323abdcb772cb772950c537462a0ddd9d9d9d9d9,0x110ad531085b10a05aea310a05b285bd10b83c11688470273ecfb39f67a344fb2ce7decfb2ce5ecbdc41cf107883c444444444441c09f67d3c9f13ef6fe99f7bd,0x37a8ceed2d78bebdef7bb49a4d2ab4ef7dfdbf78bebeede89eff0e1fdef7beedee3f5e0df5a5710ae2e021085b2b38d76358a4b154a10b0b08594210b7ba2022,0x45565c91724d81cb2c4ce71c965f73cfe596574725155ea5974e01cac259c6b2d1032fc3f2cb0e32ca325976ba965104097520857e1715c57d7c5dcbbde4af37,0x752ca20812ea5976748c5b7bdb96ec2db49d6275eded2f17bb5f0b6c11db68db6158585b6db1da367f8f68db1c76000db653cd463734dcc3d8421672cc5b5eb,0x31bbdddec210b3a462d67599d65e97b2cac25694da43974b12ea08c3d6596565cc232cb2cb2860cad61b5672c4d0a9c9625d440cbf0f9fcb2c38cb30a392cbb5,0x3bb67627777634cac07a640e9d1a363917676734266776777774ce9abcf4edb1d3ba6777772ddcb2ddca56308ba8611cb7772d2f4bd2f4bd8dd8888888888d88,0x396ee596ee8743a0ddd9d9d9]) (by decide +kernel)) (f7 n25d7_1 (Y n25h 313 1024 [0x3c2786e78284f099d3c9e3831465276cca50e87430e861d04cccccccce99d33bb677a24a0e998d3a346c76cce99dd33a5d33d2ae9e99d3b6c74cceefae6674ce,0x64e7df03abc7c264f3c2784cf099e133270273ecfbd9ddc33ecf4689f7049ce5b5ee64f301e0982664f07d9f4f07c4fbdc0c67def4e5c059f6664f27e07e1279,0x373def702e05ef8df1bdefb7d82e5edc55f5f5e2f1379ba5d71759ce73ece7d9d6c3778cf049cf327993ccccc9f4fa7d9e0f91f4f0793c9c7327c674f3327d99,0xe30e2ca1c30dcac0c40795e20620638c38c38e2d99a746f11ba46d31a966f09b9670e30c4670e2f2bc40b95818ec715c57d7d7bbc467bb2a77beeeddbe37d7dd,0x15aaeb975d312029909110af05722b8b690798c53fa7e45ef39fc84fa624888056215110be3c42ff8245322148aa805221085858421084210950351cde33780e1,0x1d2f4bd2f6c2e6ee936377468d1a2448da248d1ba2377bbbda4122919090d21a4240e6b909c0c5213fa7e4362d44521f109fc8092291c1590ac0d034ba8ba975,0x197806fbb32dddcb40e81d2f5b0b9bba9372ddc80d1a2066f12645d983bcc08e5c025bc1ffaf83b96ee5b9bbb3780c5d4f422700e9bbb345c0f602736eccb7772,0x1293de652dcddb3780c283a663a69a2e27b0439a2212d65e8bc5af45e8bd17b61737693468d11a2346891236892346b446cb740ee6eecddf731bc300de6eecb81,0x1505d5a868e04e7d9f7b3813ecfa7d9f7b3be267d9e1689f7bd3d413ef7bd9cfbd9f7b397bd3967ddef7bdece7d9e8d13cee0f278dc2c8a6f81c2ef7b50ded8b3,0x3a964573a39ce7dcd3ecd9c0cc8fb313ee1e6f7172385c14e1f7b8babde8f50747d2868bd6c2e6eb526b673eceac9be6679678e24c8720e1647391c3385a83a,0xc44446c440a88888888888a206881dcd4fcf66df63898ad6190062d62d40c5ac02066648ae0d40a2bd41a8345eb617375a93532ccb32ccb3312644b33264aa2b,0xcc4d82a01454cc9828161ae8153d675bdef7110077bddfa7bdef7bdbf27bdcb0629f83153bddc35def7b2f65ef65ecbdb436597bb2cb45deecbd97b888888888,0xe3a674ceda3546bb89a8d7646c0c5e4d78384ce01b40f711acdee5a382a59462a6627ac1a821aea0d41a6827a97ad85c4586bba835209a905905905905c9bb39,0x1d1a344688d1a2448d1a2448d1ad11a88a88a6776cef48a34080e8743a1143a233a30c3a34e8d8e826666453229c8b3b2d0999dda674a767a6748b080e99d3b6,0xc0a7b76936127b4d3413a676d4ed823b6db6db6d440d103b9bb66f4cc74300e9e4e27c7b0738f51e0328ea300e888bd597a2e7abd17a2f45ed85cdc5e9285c92,0x71d333afeb999dbdef7332077bd7f9ef7b7bd009ef4b27a003d1b746dedc1306e609824bdb25c1bb4c1a674ce9d3a76e9d1823b608edce509d3334cc9d3a4296,0x12f6c2e6ed268d1a34608c6d91222304744911a35a236cea75dcceed9de995e8f4c81dbc75d0e8746dd1b1d04ccccccccced999dda674ce9de957cf4ce99d3b6,0x3f251032432192430c861922fd75a935a935a9353264899556630c564974bf5d9d4ebb99bb66f018bd9e854e01db9a6f45ccf6147344483acbd16075e8bd17a,0xc1d75ef7695da4f35dcd733207214a64d93648926ec9009ee4600e1e490eb2192413524cd1d75a93664c9134bc90174335c3ac810e68c2400732449324491813,0x19610396843880d993c2cca53aacea753afcd6753a9d4a52759bfb7e406675dbddd9d823f5f4fe89ed139a65d0f0d36934a03a97a2e4eba3a9d783bc1d93ace9,0xcee373b8daeaad9dde6bae548c7021e56f7b50def7b8c20936124d60c3ff2b2bc0f8191755d663315d729e035d729d56529436a1b034069a73530e073730da13,0x312643946068d102cd1e54c30e6536af5c1ad5f075bdef7bdde67bdef7bb877bdef7b820f7bdef77477bdaeb9452b2b7bdef7b2f7bb2f7bbdef7bdef7bdef7b,0xfc555eb526b526a6359931ce392abeacd2aaf73586cdef60586f1cad90c02077184def7b8066540206b57bd6db57a2f5b0b9ba03a03ae0ea7066b6c186e5a23,0x161bb20d361061ef777e07c0def31989ce7bbc467b882c00d01b561a60c0bd2f58060b09584b3130aaaaaad75d5d718483ce290720738918139f3e6c392491e13,0x1a1cfd9c39a2c198ee4d9364a324dd92083dc644e7c946019792461249213c1066a4dacd30d6a4dd46f4e374723a87256a0e405a18e22386693eb965544d84dd,0x193e48413a99d4eb64cdd55ffad49a996659999ff966496752ccea30dc93764126c232273e7cf8724923c67f0419a936b34c35a935bf38df1c8ea9c95a9391cd3,0x3455555955565341aa5dfaab52a47159c3a70d9c38c38c38c38ff565c916fd5c917245c917245c9444444444444444444444cd9d9b9f29794a4a0fc90921202b,0x3ea49fc407f161fc3c78fc7fc431f3d1c8444721468d19bce6e3c7fe179cf190dfac46a889a0d557fd557fd511aa2352b2ab2b546ac7fb9e712d1]) (by decide +kernel)))
  have e7 : 98 = n25d7.length:=by decide +kernel
  have f8:=S n25cfg (nx:=n25x7) q7 e7 rfl
  have q8 : L n25T 8 n25d8:=(f8 n25d8 (Y n25h 313 512 [0x675796e5b1965b783ca372ddcb2ddcb3673939d9ce8f2dddcb4bd2f4bd2f72888d88888888888d888dca368c46f88e236188dc01c46a2a2c6c6b42eeb8d8d888,0xc22a2c444343857111111196ee5943965b9630e30e396eee5a0681b8ee3b96ee53d39e1cfce7c78c30e33abd0202406e596d1cb2df19e596c39628a8b96e5ad0,0xe30e310c38de4e18c68e746987469073c3a59d24e8d18e9474796b2e48be15c917245c917245c94444518888888888888888f41c44651103d5c44311182388,0xd1a91d1871871a30c30c30e31ab03100e471031031c71c71a71ce4ea274f3a3463a81d187186a670e27238811ab031f29c39639430e3b5861861c5171871391,0xef7bd35da86d436a1b50def2cb7468e75d3a3563d51d70eae7a6bb50dd5a86e8d1de59650d68e887bc21d6ce1da2ef4d77a6bb45dc560e8a7bbd9d64e374d3,0x304c1e83304c1304c13623989b19c4c4c43110cc47a0cc68ae63b870e539430cd18619f39c30cc4422cc33e8330cc128672a3965951def2cb7469a75e3a3bab,0x66279871623989b51c791988c198888a3cd3a29cfa4f9e74661b59e9ce70e76d3865165a1e463067c8ca2a2f919cb29ab1e7ceca7643871871861c6cc70e3a2b,0xc44444444311111111d33888ca223927462223327eb38888862115162221a05f58888888de596f7965bd81d38edc76c38c18260f23304c1304c1394465311c43,0x31111163388888888888f231146223de71110c44634e22115162221a052b8888888ab9e80ee67723871871871871d1acb922cbeb245c917245c917256a388888,0x28b0a2e2d0846471871b61ce8ef877530346881c618718718871070c6232388072b031de596f7965bd89d3ceec7753e3acbd9652bd97b2f65ecbdc4446511c53,0x77bcb2df18e9277f3ea1e30c38c3b8871870c6ee476016ac0dd103440c38c38c2061c6fa746186c270e58e50c38d1840c30e272b031006471031031c71c71871,0x65166094a2cc1304cc4c4c4c430cc33110c4412989facc6f2cb70ef2c72872871871a9ac3ba30c3bfa9c30ef2cb12d5ef7bb91d81b0378ef1dc3b45ddc8ee1,0x6cc70eb0ff878e3876bb5da883b5dad70f427903f09e9ce72a01e538b3c51d19aa9d50f307347c07bf3871e70ec8ea670ff0f1c70c444fd60982094c1304c12,0x1e01c3963868d1a3468c30df4e8c30883b5daed76bb5daed5176bb5daa2ed68ed76b461daed61b71cecf2a7763b49da0e2847983ca1c5d0f907469479a3f81d1,0x761cb2ddcb667513ca9df0da1954af72dcb517245dcb7772d8360d8360dcbc8ce531b9444c4c4c4c54af602eb9da21d0cf2a09e5973c91e44ebc747f07461861,0x126bb96e5a8b922ee5bbb96935d26bb0e935db81e56f3ca372dbb9e51965bb971ce967f23ea9c3ae3c79c24d749a88ac9aec46d7cf2cb72da3965bb9704f2cb72,0x72cb6c07965b96d1cb2ddcb2a9ae596596e50e5b43872c70b432]) (by decide +kernel))
  have e8 : 15 = n25d8.length:=by decide +kernel
  have f9:=S n25cfg (nx:=n25x8) q8 e8 rfl
  have q9 : L n25T 9 n25d9:=(f9 n25d9 (U 512 56 [0x9ed26ad52a64ea8f43a5cf28b420a030180c06030180c06030180c060327f39a35069b3ba9d3e7d4aa2500180c06050180c]) (by decide +kernel))
  exact hh6 n25B q9 (by decide +kernel)
def n26T:=0x2ccee0002ccee
def n26R : List Nat:=[0,1,2,3,4]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x83641) n24B n24L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 1 0x0))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,5,6,7,10,11,14,15,17],[0,4,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 1 11 21 n26X:=hh4 n26B n26tp (hh2 _ _) (by decide +kernel)
def n26w : Code:=K 11 0x724 1024 409 [0x995fd6a561c16d1]
def n26d4:=F Wd 757 (Y n26w 773 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n26B q4 (by decide +kernel)
def n27T:=0x3fdf10003fdf10
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x33333333,6,[2,0,4,3],false),(0x44444444,4,[3,2,4],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,4,[1,2,0,4],false),(0xffff,4,[0,1,2,3],true),(0x11111111,4,[4,2,3],true)]
def n27z1 : List SliceD:=[(0x22222222,4,[4,2,3],false),(0x88888888,4,[3,2,4],false),(0x50505050,3,[1,3,4],false),(0xa0a0a0a0,5,[1,3,4],false),(0x550055,3,[4,2,1],false),(0x30303030,3,[0,4,3],false),(0x3333,3,[3,2,0],false),(0xf0f0,3,[0,1,3],true)]
def n27Z : List SliceD:=(n27z0 ++ n27z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (zAppend (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x86240) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x68204) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x62410) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x84163) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x90536) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x8742) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x27400) n6B n6L (by decide +kernel)) (zNil))))))))) (show hh0 n27R n27T n27z1 from zCons (mkMap (m:=0x26401) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x62411) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64130) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64121) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x20460) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46103) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2406) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zNil))))))))))
def n27C:=(IC 48 (IC 16 (BC (JC 64 16 0x66859616485ae16a85a6168851a1478516144858a1618604285061)) (IC 16 (BC (JC 128 16 0x4245458286810d625a84b4896812e2c400040c33a1)) (BC (JC 128 16 0x42031a8409888919942474488663505145b0a2e047063509144b1228f42448e8489120a2a122)))) (IC 32 (IC 16 (BC (JC 128 16 0x6146748f651aca2d9f089663908123396b02d645a48b48142231a8449880b001)) (BC (JC 128 16 0x412308d289443b4a29112c88989911306a23348ec59989131332264624489248dcc7a0a2))) (IC 16 (BC (JC 128 16 0x84691506d229a5a0551c3340b8264451c844a19a054723a221330cd089808c2b4228a64451a8e898510d11c9)) (BC (JC 128 4 0x8267448e8d69ada8534b50a)))))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[4,8,9,10,11,12,14,15,16,17,18,19,20,21],[0,1,2,3,5,6,7,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 100 14 18 n27X:=hh4 n27B n27tp (hh2 _ _) (by decide +kernel)
def n27w : Code:=K 129 0x1db94c5e494ba3f1073f4495c4f055b18 1024 409 [0x2d1bd5b91ac151cae37e8baa5ef7b6a966b0d2b65f67cdde4e265be4bc16f0500edf780d916598beaf86a6f603664159f06d41b9c6d49eaa90fc1daa1b810afbb905f982ec7f56131ed803088b85f7665fc]
def n27h : Code:=K 201 0x1f8fe462c69393f9264e18c3373a1e432e27673641dba885750 128 585 [0x128714a13262859a2e893048c45a044d17877a942d8af59fe3bf72d54a526032ab39c53828c9e4049dd8c06995e06ed6dcc345c4aa58386c7842034a3c5882d14faecf88a1b0f221259f378af4586b8acd9075980c2e5e46]
def n27d2:=F Wd 757 ((U 1024 51 [0x2d89e859]).take 3)
def n27x2:=(B n27d2)
def n27d3:=F Wd 757 (Y n27w 773 1024 [0xfaae06f05561ec57ebd6f04a9f9e135b05010dfaad25ef0551af62bbcdeab2dea4b65bc1ea6884accef05837a92ce3bf4fa056fd4cb8a])
def n27x3:=(B n27d3)
def n27d4_0:=F Wd 757 (Y n27w 773 1024 [0x7db2c815bf5902b8adce89c8835b15b15d9cdee5cfdeb833e33a56d106b3275be2ef5b7b81cdebd59abdf941b567e809fa470635cdab033faddab106f58e83f1,0x1aba1bd41f75106f6165bd825b2dfb81cde7d487cf29b0d47ce0f6624a20debd596f54fd552da744accefdcb80b49dfa83eea20dec12ce3bf7991f5bf507df513,0x1b3bf640bb4efd4946f5586de507dab3f404fd23825efcab0506df1b2763b09e6b397d4b58c61ace3b92d644257bc164fdeb837aa596f544b6bdfbd73f5af4f37,0x3e809fa470])
def n27d4_1:=F Wd 757 (Y n27w 773 1024 [0x58d5963edce49b398d5e408d8b007cec9b185ee5b60e7dc06c01c1ecfdc086dee5bba9617b3f52eb6f55a9fa9921f39a422b567ed5d4437e50b9fa928de55859,0x115f173a3e707aacdf176606e8fd8f5bf5ebaf6e547662ba94672f67e80cb672f67e809faf1eb])
def n27d4:=(n27d4_0 ++ n27d4_1)
def n27x4:=(I 64 (B n27d4_0) (B n27d4_1))
def n27d5_0:=F Wd 757 (Y n27w 773 1024 [0x631617b27ec3837bcc98d236ace9fb032dec633f640e9bd633f78cd5feb7eb19fbc66af41b348dab03e80e86f67596f780e7ec40cb7ac62adbd9dfa6f67683f1,0x87d7ae9fbccda662f58c37176596348dabd13f7ac996f58c1d55efd9d00a277eb18ab04d3bf67558229dfb3a0104ecd72e489afcf95cdab27ec013f611f30bd,0x1b18c30ac0fa461f61c41bd90b2dec825b79d12b61222e706c6313b220d6dec4273a1acc9d6e8fd93f72e7ef5cfd9639fb1ab4f379543e664f3efa81f4007d23,0x22])
def n27d5_1:=F Wd 757 (Y n27w 773 1024 [0x8a49dfb3a7ef2040a29df455e6f7990989dfbcc8494efd0fbd0c815bf6593220a762b3a1ace86b0793bf67437b220c56e8fd93f665cfd9d73f658f9bde4083a,0x1e7d5cfb543ea41f6141fcfb7513f60cb4c1b8bb27ec2cb7b04b6f780e7ec41adbde864677eccbe1693b3567437b106f780e7ec40c9c77d1561bd8642aa77ec32,0x3eb186f780dbd0fbd106f43eceb2cb7e87d9d02ea7747ec9fb2c7cde994f3dc764dc91f1fa112503e800faf41f5e3d3f790218489afcfb5780dbd41123e344d7])
def n27d5_2:=F Wd 757 (Y n27w 773 1024 [0x6204ba77e559cdec382836247f2247a36744af7ece86f64406c4efd9d7cdeae4d581f2eba1bd503e5d441b8bb27ec8596f6412dace895b5efb8ecc5f9e2ef432,0x621bf6440c64ec5c587d5637176436f63d339226bf3e573e684d93f6009fb08e7ec78f30bd0fa949fb0e1677eab185e87d4a4fd8704bdfb3a09c4ef8b9d0dec3,0x1b893f9f4d2687d98921f5722a949891f404fd239f8f9123e3fcf95cfaa87d7e530e761c2a7d281f61dd4fcaa1f4007d23e])
def n27d5_3:=F Wd 757 (Y n27w 773 1024 [0x1f63ea99fb1e64cfd8efa7985e87d83e406154a4fd78b16f7901974c6fd23e03dfb3a0de4ecd59d171df953a0c7bf6741949dd1f383d8dee5b7bd6de507dab10,0x2c2f64fd90763edf4538eb0bb8c3e93487cf29b1bd8f7a5bca161122406b9b9528dc4946e04fe7d549e7d349e454aa7915aa1f5241f618487d855327ec7e133,0x1a3e2ecdf17675ec57c8a8fd8c2f665b7b301a8fd93f72e0dbd996eea585e87d4a4fd83eb])
def n27d5:=((n27d5_0 ++ n27d5_1) ++ (n27d5_2 ++ n27d5_3))
def n27x5:=(I 128 (I 64 (B n27d5_0) (B n27d5_1)) (I 64 (B n27d5_2) (B n27d5_3)))
def n27d6_0:=F Wd 757 (Y n27w 773 1024 [0x7d9d07557bf67437b3a2ac134ec5e87d4a4fd90e7ec83e6f6316f641bd9cd6dece32dece3a6f6755feb7eceabd06fd9d156042762f2f67437b3a0cb7b3a2aff1,0xf1779e940fb08c3ec861f635c9e9fb18c37b380dbd9d1716f607d9d106f67596e8ff2b3a1adbd9d064eb62f220e8f17607d87d3f58c37b3a0c6deceb2def4196,0xfa940fb061f63629e86f780dbd9d1716f67418dbd0fbd106f67596f6743599dfb3a1bd9d064e3bf52902aa77ea5384c4efd9d064414efd9d00f2762445e441d1,0x9ae8f168fb579])
def n27d6_1:=F Wd 757 (Y n27w 773 1024 [0x77ec0fb21f412e9dfb21f2837ece81bd3b17e45d1e2ef35281f641f4fd8c61bd9ca3a5bd9c06dece831b7b03ece8837b3acb5efd0fa907d9d0cb62f220f67419,0x607d907d171d8bd81f643e831ec48f8ff3eaa1f5293f61cfd90a9fb2ea62f79f5281f61f4437c5d8c2f43ea527ec873f641f37b21677ec825efd81f641f41589,0x3ec7a9fb1e331793979107478bbcfb2b2641cfd8ee267ec854fd9753f63649e6f6734096f6733696f43ece40617a1f528c6362f43ea5380f62f6741b49d8bd])
def n27d6_2:=F Wd 757 (Y n27w 773 1024 [0x448b92222046db4a3e344d7e7cae45c5f3e954f3e7c4f3eae7dae7cd09a1f663487d9852117e4488ba3c5d4a4c5e5ec013f63f699fb08e62e8f948f17643e8,0xd1fb1bd996deceb6f658fb7dc767dc7528dd15529dde9])
def n27d6:=(n27d6_0 ++ (n27d6_1 ++ n27d6_2))
def n27x6:=(I 64 (B n27d6_0) (I 64 (B n27d6_1) (B n27d6_2)))
def n27d7:=F Wd 757 (Y n27w 773 1024 [0x112241f9e2e87d4a4fd90e7ec83e6f6318dfb380f7ece8b8efd9d063dfb27ece886fd9d677ece86bdfb3a0cefd9d075bf67455efd9dfa])
def n27x7:=(B n27d7)
def n27d8:=F Wd 757 (Y n27w 773 1024 [0x3ece8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 9:=by
  have f2:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 1) rfl rfl
  have q2 : L n27T 2 n27d2:=(f2 n27d2 (U 128 73 [0x47]) (by decide +kernel))
  have e2 : 1 = n27d2.length:=by decide +kernel
  have f3:=S n27cfg (nx:=n27x2) q2 e2 rfl
  have q3 : L n27T 3 n27d3:=(f3 n27d3 (U 128 73 [0xc9463e4c9923e4]) (by decide +kernel))
  have e3 : 17 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4 : L n27T 4 n27d4:=(A (f4 n27d4_0 (U 128 73 [0x53566e7d28f139ba3f0dfa36e7db9b611d7ab594d451569cfa166938b3766d07a1c2cd473672997664cbaf265d0863468f1e3478f1e1c5]) (by decide +kernel)) (f4 n27d4_1 (U 128 73 [0x72e9b7a73d2a90a1e5b1fef28955743a8f3f155cd1a52258a1d22723c7dd4e3eb]) (by decide +kernel)))
  have e4 : 99 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5 : L n27T 5 n27d5:=(A (A (f5 n27d5_0 (Y n27h 100 256 [0xcb058ccd5830638b530199b3b039c5c5a71c71c71562b1a1f1c9aaf38aad3875569e473387e7191e565a5a70f87c3b4e1f3cd3acaee1eaccad659918cac646ac,0x15ee56747a943b6b43ab158fbf29a530b2e5df36b712c886a72c5964b2060ec7ec7556977ad58d0fb8d2ed1f38035b0048025a44b4b4891226259958ee5cf33b,0x1707d2cdbdca36f70b7be7f6dad69d0fce739ddce2cc21d4b73ea7ffffee8412c3aff76c74b87c3ff76c75b2c7d8971f676a0ded6c709fbea72b636e6ff0b060,0x1ddd01171744ff4f71736ff4f]) (by decide +kernel)) (f5 n27d5_1 (Y n27h 100 256 [0x1e34f93e4c172b11cb9eef2739ecf473cf672001880e72f0de5ee3bb355777b8ea91acefd895e0995f5d5b92fc1d18e3b92bafc1554a6727ce736e2ffe7aee8,0x151df8e38f718def17b81ab63dcfce58675c3160003e37d7a67b708088000003d1e3004717bc411c8e4723f3e233dcb9555523e72aaab95c71fe3e38c5bbf27c9,0xbdf1876cac08378bdf1866362f7000c5eef7bf9defa76f8de838bdde824faf7c5efc609f55caef7e30aec1faafffbdf8e2fc605c037e308f1c6c18ceb7b7ffef,0x310e15a551f15b96ab1c71ede7bfb837db04f7b7adda70b147c460e3317bbdf8bde4ef7c0bc5f56df5eee2f837ab5437be2fa97ccf6770bdf17e300f9f5eccf1,0x1555555dd5caae73d9e3beee73d9eece62dc633bc4b856ddce5eafcc533bc6b3bf3d3bb9579ddabd3e8a6b1ef93df82272f2a68f8abdfb47c55efda380bf0]) (by decide +kernel))) (A (f5 n27d5_2 (U 256 64 [0x2a3b483b2748483b3b27271e997f4d9496951e1e98022d92ba01141d75914c2e74904c7d7c1e1e14919201271d14909392017b1da11e9748481e273b273b1e1e,0x222222818022222211c41c112b11019cb6ad8901a0111c1db5ac01017b9e1c1c2a9f1c1c2a2ab1b02a2a2ab2af2a002a1e0e9a0404469a462a462a0403032a2a,0x1111c2c11f111f1f1111c0bc111c2ea6a432141da3bba2111c1e27ba141d01a3ad8a01a5111c1d14ac010127a41c1c1c1c27272727272a000190a01c20229f1c,0x2464646464646460b1c1c8b4e117c46aa2a421c5151a43c1ca33c1c3c1ca23d4d1e562d0291a51c202222222211c51c112b222b2b1ea61e146c208220222020,0xa09483020202100e693c1c1c3c9c02020202683d1c1c3d9b1c0a1c1c2a4246091c1c460f0a422a2a42464646469a3c461c7d422a1c9f020b422a2a1446464602,0x4e02271d140255542d02538c11]) (by decide +kernel)) (f5 n27d5_3 (Y n27h 100 256 [0x160f3907e70ae794b2924a10524dc5d6bac707e0fc1f83ef4f4f4f5ffffadd0000166b681ef5dd77413cd6000a87bad4c0e0800000704000054c03e9dd5b3bceb,0xeeaaaae72abbbccfddccf8edbb162ef8f410f4f4f64dfa7a758574ffdc532c574eb043c9bb674f4f64ecdd3d3d3d8bb074f08e9ffb8a649623a75972768f3c,0x4052220040795554054040405555404048e03c8e4723c3323e72f791c8ea0202aaa0202ab38ebbd33d1c7166e8f07f75f8f50e35aa562744b044897255f844b3,0x5fc668743f2f5da36d74f10e9d0f4f4efbf86ec9d389a7a714dfdd701aa843af9f39087217ae7b2feedd6b8f7fdfb7e0f558faf1fffc21087777727effa5ee01,0xf72abf86d613795db9d5eaf57c16aaf57e7f19a7face853b9bbf68743a1d0f04dd0e87]) (by decide +kernel))))
  have e5 : 244 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6 : L n27T 6 n27d6:=(A (f6 n27d6_0 (Y n27h 100 512 [0xb4b48dd2af8371ba49b4b48df81739d8b5d1ed20d4c1beba26a7b437945132b408a26968063635b289a9bd27c1f7e06766866b66c6b351ac6679ca0323191cc6,0x1e883d3e73979733f7729df7295f43a1ce720def9ce1c1f179ce32bcf7215655a46e957c1bf383749b69697f9ce739ce7326d7ce70dcf987e738c8f3dcce5676,0x1e738941284744656225e33ce42c2c42a739553261526f7ce739c737cc79c3e383a332b4033f33ab8e739ca92b48bf382fce176d31780bc23ba158ac38b39397,0x3cee73a1d0ea5353933cb5e1c1f39ce739ce2aaaecbb2f171a76db686d0e739ce717686db4327167879e739c3bbe70e6f9ce73296524b8b8d29282849df1739c,0x32f5372f2f4b7111d11d12c9670ece33c8e446d0aa1632b1d64c767b9791ce739d07d71c83bbe2f390ab0d39bf38d2d39baaf3b9c8e3fb8e739dce72ae69ea83,0x7753394c71e305f8dae13775ebce50ad1af532cfda8e8c830c37338c3733a290a0c8f44904e441b4cb3f228d68f744474770caf87b69529e19e5cbc1f8209797,0x2b83832b933a9c9b9e1f8116f5fe440bca7fffea867ff0225ffff07ea374b34a3ffa9fffb00dffff8d2e0efbf57a4f83efa09bea03737b310ccc843b4438dd55,0x3aaa373359b75d72fad463e044bcaca11ad9f5bb0916b11110abbbbbaab9caa15a29af02af02af02f02a9c1e1ccea57a9c3f53875e0c3f061d77772667941b5,0x7b92ee87743310b958898226b33955448884e37b384eb4e34e98399de8d2ed1136d32d34d3a60ee981138fa604479b73b44bb4c3ed4873a8e68a7a8e8d9ca097,0x1e6729ca65a89e465034c318e2d9c618626674f34544e1cc718ca17bba30d07df827bd1327db3b3f441ebd27a47a2f777727d9372a1a99f1374bf77415ffff6cf,0x1e1936140f99d1e7a22a69a8daa158c4c4c4c4c3131c9b38c3131322a370a8dba33c9899f07df867bbb86186e671bb99d1e87a5cc6eddd1867f2e87742148c6,0xae769be755b56349132d9b124942fd869b3dd4234945af04a09c68a26a366a7b8d4ea23224271a71a98545e675448a936f95121111132b10899ee584d84650b,0x2f85850887df885c35cb85db45a4c5cc45121211108eb66995bb423a4426c9cfa7267922e579512121113c958b4cac9a79289b22a454cac43e9d9ee5c7156be6,0x17ecfe6433ffffffee661360bff1fff176dbfff17ffac02ea697096bfffff3d256b5b3f9a0fbf04bb5f35fb693d17321dcf51d5a165d359565a21659561846168,0xb11e2cd6c978e26638b01e3246c86676ca6ba6b87bbb8bddef8e3b735bb0de38f363cd8f363cd8bdf160bc71331c71c5acd1ef4ddec45fb155dd7f3638ecfe64,0x8bf0bf70bf7622fc663cce6686cf6b97bbaa3e38a8fcf8b8b8bf638b45e8b9912c70b472d718f6a2d89d7cd30d98d8edee737898f7c5ef8bdf1633c596f162b,0x1d69bc71613d81de7d921daf5ef3365b219d18b98ce66b703355af5ef3361b1d8b99c3235deea63c672719bbbba9b8e24eb997ef9a0fb151f151f947c785c5f8c,0x53510d94cead9ee13635db]) (by decide +kernel)) (A (f6 n27d6_1 (Y n27h 100 512 [0x15cf43986215eb851c2e170386171b85739dde13bc30b89c3cde6778775687746851e9673b3f307dfce5432d57ad46cc6d07a8ead3b74378ee22e662a92ad09a5,0x2f50557df5842395a42ac22b91a41d9f6ee7784ee456fbeddcefd1986117ae14557b573cad5af6ee77cac1f2242422222d9a2b99a2a4422c5a76ee9c9cbb0c39,0x72b00be6b672b2ceb6ec6b2e99d0e1ca395b756d5d358050ce763f9827bf2ae97a676b77bd32a755f94f4fa87c2f2f2ba9ba5aaabc1aa5553dd2eb047ffeaf55,0x15585515983597775659eaafda0aafbeb08e88cac4672ab112f19bc7bc7858587d5319ecf2fdacb2d9caca954e9a1e472b6eacfca7a867262a7304e7ca729979,0xaaaec4ab0bd564b347baa4f0bcea0aafa58271c656233955d456888844e3849740ab709b6ea7b428d927d1111132a899ee548d856884478c54d3555596555596,0xeadbab3e1614221f7e21111e32106191f6c61b99c61b99f46476141b7467a248272423e9f33a3c8e739ce87cb8e43e1f179c8558e34f38d2d39baaaab92e4aaa,0x184a5a82828499febffffffffec097ffffffee869e6ff6fe7fffffefd7ffec07fffffef4f4f4a00debf5fa50943505050933fd7f60491165965a216595614d591,0x15fff57abd57ffd52c1f57e160cdffefff5e853efffffbbbfffb6e7ae5dd5174c7ff7fff43a160e74b4fb81b813ffffff80bfff60bffffff7a7a7a50d6f5fafd2,0xf2aaf2f7e697fc19a7a794c39c0d94bf07e12f5474e72e532fdcbcbdddfb7df379ffdff7776dcf5cbd026bcbcba0ff7429af97bf5ffffffe5843efd5618e02ff,0x5624c055004a895015ebb00f5555580b512628957aabdebb2bf74489492753e873e5b2aba25d5e18eae955e16d55d84eafc9755dae4b92e5dcbbaacd759d62ee,0x5d6e28c9e26d8ad88c9c9c9f2f91b7a0bedc9dfbba4e4eb61393bd3e1b1ea09ef793bdfcef7ec45a7a794c0da07a7a412ee07b97a7aa7e04cee93a689e877edd,0x80f8624c60811560098db8cb0226c4c5d89d80136f166009304897eb129293156024b19a4f4be1edf226f49dd49dd9240ce52525e9f0d8f50cbdef497bf5def,0x17bdf0069f9ce63ed6c8d984063b875c2f30ec3b0e7395986ccbf08618a39037acaa33cbf30a9ddfcc05038d303775f4d74c092b8c30003bb126304060896089,0x5fafafaf1b7197aecb7afb1ea0f4f82d9afaef497bf2f4f54daef7bdea96fcbb1c81be079e2ef767f3ef3ef3b35b25f3f3f3ad9b1ea0f4f873f3a7bc9def4fe7,0x50d63c9a66d19741327a913869c62a4ad89e7e1272d144c6cad9513cc7dea3a8ec75c79a28c69b31a2fc1f81e1a04517a7a44a503fdbd99e2def90bdd7dd7db7,0x57657d1daabe15555d960fabf086155e1b2b67b3da8ea2d068a7a7a28cbc25e12e811979741dd9e5b86ee875c4fa1d8761edb9eb97430f679740cee843dc7729,0x5168f29d31acd9e9dde9ce7674ae9e95d2927f2a1959828d8cab2a8dacc5ea3a8a29a252f2979494a252fc1f81e5a0451292955598b594655875c6d61d876155,0x127414d81483ba82b620a0a41e494142148e66e238152c254b19e98cacde65efa52cf02c25b142492a492ec59ca5d39e98e968be9993ce574ae9e9e0e95e9dd49,0x93e93f6c272744907d3939e88888b2299dd885cac6baa4c46730a20fc2855844489a064511254f7539d113f6cd9dc921c88b682829cc920a4141840b9fb841dd,0x30a430a6c8f48a9110c28920fa7272a4a4f4c244f5a24eea4c443d2527635f5275262125261441f850f7bb5a2139393c2501a20a6c4e9ba4e4e888f2727d4e7d,0x540a8181483b03b03ab66c8150302a0a10b6924b4349acb6ec3a8adab42cb4c1aca9f97e72b2cfe5f865661047a64596446bb5448ab8ce744ee7c51396419377,0x28c702d370308474171bcf03b028c748c7]) (by decide +kernel)) (f6 n27d6_2 (Y n27h 100 512 [0x1e9d66d66d55666654b07d541551ac6193511b46dd84648e31a20c6193d3cf4d9c61a5cc6e7e0fc20ad9e068d39740344245c61be5a07e3850fb744627649f863,0x3487da9a5d013391c0ec93fc6a68ec799e3a39a2d468e8c8eeac8ea26a71d68c45a28a7a79eda03c7450228bf07e10668159b75d9b5167cd1995555266566665,0xeec2322430c3bbba430ec2b8e89b23d224861eca2483e9c90c3c77447b37bb888cc4444656222339558479b7ab4446ab444448fb98b44d4ddda9a11e8dcad129,0x6221441f87e2185556dd8739ca3ab6acb2c9f97ac758eb2d9cbf97e195982cb41de9915645851347d1f5bad1b8f53511115139d2293a5e544907d3936772a656,0x150d89285537c3bdce9be0779f79f9f9deb79f79f5e4e9ef7f3f3ad8fbd41e9f0e7e786b7a7bd6889dbd1b618861877778861d86163687a858923856184f8e060,0xd11c95a31268a27d681f83f0451843410f5b2b1cf1ada1ce22278e06da1dcec4442a46ba8549cac442883f0a33955819188888d5a3d9ab294b9d13a48a56c50,0xe5ef7bd6bebaa6d77bef507a7c16cd7d77bcd8d1d1b61773a1bd1b461864f4f963a131867e0fc100cfcc58ce2c18684b67d191d8885922d1d47514514f4f95b,0x145145aed14f4f4517e0fc0fed0228c29a047a5554b2e81116445113502f66ed6ba4948a522950505b36249eccf268f4d7dd7dd9fafafaebaed67afbafbafaf49,0x2b92e4ee4d88040572242426ca88995017334cd25a00a4472a24ed89c99e4484593778506486145bb47d25a2a44430a2c9a40c4e4e57ab1aa294196d4751351d,0x1fdfb02fffffffd54ae96d53749b4dd5376d34de94d76492a49249ba6fb25d952aa4ab6549374df654942ac42521a2a2401c80c00a403456a02d860290bb6285,0x1e71a4ce73905e3853df1733b2cad96d277c5ce739ce25050d9e0d4ce9ce9aff4a3ffffffffffffa63fe0fbf55707e0fc1ffd7e9e9e9f7d59a7c99febfffffff,0x2927df7df5543aa35a77dfa7a937e9d2ce9d69db6e9ea2d254952aa554fad5da594b54f4efae54eea6f3c4abe739ce739ca83]) (by decide +kernel))))
  have e6 : 161 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7 : L n27T 7 n27d7:=(f7 n27d7 (Y n27h 100 512 [0x132378bc9d59d1e9edeed94686b3b702c98f9863f90746963736b35b39b393e1a9f0e2f86c7c3835b2d96cb63735ce1bdec6038383a0750360fce03a40ea02d2,0x463ab4d8992244bd9173e8ff24c9d99f9e777774f6f74eef77773c07d793cbe03e3e0ddddd3d3de0dc9a98dcc33260dcc1beeeeeef01e18dcc306fbbaef79333,0x140340b48347b463418ecc645318fec64433264732642646b442b423186443266735bebeecfc9dc97dd9c6190ef89906fafbb3f1f748347b32518d1ced16f46d,0x536f9944f9934f532f777774c3631730c17305cc17ddddd4ebd17de64c31730c1779350b33332b7c351b4b34abdddd4fbddb99249a4f3db990bbe63e6217413,0xaa74ca9b274cb2cad6a9554b54d93a6532562e0fbad1acdb89e756d592ce365509768074ae6a97e0c7ec9d3284bb3fb52b503d3bbddddddddd4fbd4e3e6523e6,0xad96cadf660b5b2f1afffb7d9f075046fa7d3ea04dffff0756e0e904d00d02d68d66d62e16cad0b25dacb070ab0ac6ab26aab6aa6b2caf6b06d6a9b274d1a6,0x1d4adde95bbd2b77a56efdddddb7d5a92d892496eeeeea7af1a48c4927b6dbd27cb7a4da6f49e6de96adddd4f31249e0e9254b41b6035fbfcf0ff5f3fd30ff5eb,0xa4d9235dad41d4148925c9172455b42b65b643dddd63bdd4d3ddddd86e68cd8b62d8b7777758cd329a62b4c96b6df51892eda55342362361bdddd613dd4cbddd,0x14a924bb286c34a1e8d286b36ab59de9dd5d2a1250749283124a158d19ad104f2d0598d0536d05124add24922482836e92ed8b93b936241415c9725cd96923e9a,0xedb2b5a1db49b45eeeeea75eeeead96cb65b6eeeee8383a301d03a075a0fa81d1894219b3dc74e7a63a538fa59cedd2a550952a5d3d36eb096c50925b174f4a,0x1dddddd49b18e9baf6430e0f8c3393b93777775f45cff2431d7af8c3395ed10da8da6f4f4f77777776df6b7dadf6b7db6df5f37bd8c7f67f67f6dddddddadf6b7,0xeca9768838bcdcc320ccdcccdf777775f8075b359b9863e62855f3cdcc31560d1c2d37777753ef777574d72cead1f8dc0db8d377753ef59ccc76fb31d0c76f34,0x78c93bc27723e80e936b8c325fe48649de185a2f957ef8c93bf4229b99c6e9edeeeeeeeeeeeae1adda59c3ddb95b71c69edec2ac331ab91ab1deb09eeeeeea8,0x540c0a4982d24924b1708c68ee6ed6ec764ac5c5f746348730c42a070a6c2a86a76a679d7f3d85b8d2156115d6d125ba51ecb006ff6976464361b86169b58393,0x41d2462492aa5b12a496c4cccc92a492a4916927ab4b268d6f66eb6b65027c702e47b0296c0b8da81513816f356e92492492b74928181b7492d892492492496c,0x54ba039b973ee825d04ba0973ee81145a4e5ca580e5cfba0975b2ad5aa493c1aaa39bedaeb325acce86acc7d6ccacca46ccdf692a54b6e955baa4a933335baa5,0x1bee8f6b4764acdad1acda41a3dbb9bb5bb1ea2666677a8ba5ba9a27e68b99a2a568b85a683d8a53f5ec52cf652fb652cd652f6652cb6c468a2d4652fa052efa0,0x1483]) (by decide +kernel))
  have e7 : 18 = n27d7.length:=by decide +kernel
  have f8:=S n27cfg (nx:=n27x7) q7 e7 rfl
  have q8 : L n27T 8 n27d8:=(f8 n27d8 (U 128 73 [0xd19baf20594171059c170da4ba12d84b992d7a8102de48ae4266ca932a4ca933654102dc4c969266ca93]) (by decide +kernel))
  exact hh6 n27B q8 (by decide +kernel)
def n28T:=0x5554a0aea0aea0a0
def n28R : List Nat:=[0,1,2,3,4,5]
def n28E : List (Nat × Nat × Nat):=[(0,4,5),(1,16,18),(2,1,5),(3,17,25),(4,1,17),(5,1,33)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x5555555555555555,7,[1,2,3,4,5],false),(0x2222222222222222,5,[4,5,3,2],false),(0x3333333333333333,10,[3,2,4,5,0],false),(0xcccccccccccccccc,9,[2,3,4,5,0],false),(0xf0f0f0f0f0f0f0f,9,[1,0,4,5,3],false),(0x30003000300030,4,[4,5,0],true),(0xff00ff00ff00ff,10,[2,1,4,5,0],false),(0x3300330033003300,5,[0,4,5,2],false)]
def n28z1 : List SliceD:=[(0xffff0000ffff,5,[5,2,1,3,0],false),(0xffff0000ffff0000,9,[1,3,2,5,0],false),(0xffffffff,5,[4,2,1,3,0],false),(0xffffffff00000000,9,[1,3,2,4,0],false),(0x4444444444444444,5,[5,2,3,4],false),(0x8888888888888888,5,[4,5,3,2],false),(0x505050505050505,6,[1,3,4,5],false),(0x202020202020202,4,[4,5,3],false)]
def n28z2 : List SliceD:=[(0x55005500550055,6,[1,2,4,5],false),(0x22002200220022,4,[5,2,4],true),(0x5555000055550000,4,[1,2,3,5],true),(0x5555555500000000,4,[1,2,3,4],true),(0x303030303030303,8,[0,3,4,5],false),(0xc0c0c0c0c0c0c0c,6,[0,4,5,3],false),(0xc000c000c000c0,4,[4,5,0],true),(0x33003300330033,8,[4,5,2,0],false)]
def n28z3 : List SliceD:=[(0xcc00cc00cc00cc,8,[4,5,2,0],true),(0xcc00cc00cc00cc00,5,[0,4,5,2],false),(0xcccc0000cccc,4,[5,2,3,0],false),(0x3333000033330000,7,[3,2,5,0],false),(0xcccc0000cccc0000,6,[2,3,5,0],false),(0xcccccccc,4,[4,2,3,0],false),(0x3333333300000000,7,[3,2,4,0],false),(0xcccccccc00000000,6,[2,3,4,0],false)]
def n28z4 : List SliceD:=[(0xf000f000f000f,6,[4,5,0,1],false),(0x3000300030003000,4,[4,5,0],true),(0xf0f00000f0f0000,6,[1,5,3,0],false),(0xf0f0f0f00000000,6,[1,4,3,0],false),(0xff000000ff,4,[5,2,1,0],false),(0xff000000ff0000,6,[2,1,0,5],false),(0x3300000033000000,4,[5,2,0],false),(0xff00ff,4,[4,2,1,0],false)]
def n28z5 : List SliceD:=[(0xff00ff00000000,6,[2,1,0,4],false),(0x3300330000000000,4,[4,2,0],false),(0xffff0000,4,[3,2,1,0],false),(0xffff00000000,4,[3,2,1,0],false),(0x404040404040404,4,[4,5,3],false),(0x808080808080808,4,[4,5,3],false),(0x44004400440044,4,[4,5,2],false),(0x88008800880088,4,[5,2,4],true)]
def n28z6 : List SliceD:=[(0x505000005050000,3,[1,3,5],true),(0x505050500000000,3,[1,3,4],true),(0x55000000550000,3,[1,2,5],true),(0x55005500000000,3,[1,2,4],true),(0x3000300030003,4,[4,5,0],false),(0xc000c000c000c,4,[4,0,5],true),(0xc000c000c000c000,4,[4,5,0],true),(0x303000003030000,5,[3,5,0],false)]
def n28z7 : List SliceD:=[(0xc0c00000c0c0000,3,[3,5,0],true),(0x303030300000000,5,[3,4,0],false),(0xc0c0c0c00000000,3,[3,4,0],true),(0xcc000000cc,3,[5,2,0],false),(0x33000000330000,4,[0,2,5],false),(0xcc000000cc000000,4,[5,2,0],false),(0xcc00cc,3,[4,2,0],false),(0xcc00cc0000000000,4,[4,2,0],false)]
def n28z8 : List SliceD:=[(0xcccc0000,3,[3,2,0],true),(0xcccc00000000,3,[3,2,0],true),(0xf0000000f0000,3,[1,0,5],false),(0xf000f00000000,3,[1,0,4],false)]
def n28Z : List SliceD:=(((n28z0 ++ n28z1) ++ (n28z2 ++ n28z3)) ++ ((n28z4 ++ n28z5) ++ (n28z6 ++ (n28z7 ++ n28z8))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (zAppend (zAppend (zAppend (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0xb96420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x536901) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x97350b) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x97421b) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x97a024) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x530106) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x97025b) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x751903) n10B n10L (by decide +kernel)) (zNil))))))))) (show hh0 n28R n28T n28z1 from zCons (mkMap (m:=0x20847b) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x81473a) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x2847b) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x18473a) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x296510) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x536911) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x974020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x426001) n7B n7L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n28R n28T n28z2 from zCons (mkMap (m:=0x970420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x270401) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x816430) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x186430) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x974003) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x758013) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x530116) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x530709) n11B n11L (by decide +kernel)) (zNil))))))))) (show hh0 n28R n28T n28z3 from zCons (mkMap (m:=0x420719) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x751913) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x206419) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x612508) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x614318) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x26419) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x162508) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x164318) n18B n18L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n28R n28T n28z4 from zCons (mkMap (m:=0x530097) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x531106) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x416028) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x146028) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x200479) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x810356) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x211506) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x20479) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n28R n28T n28z5 from zCons (mkMap (m:=0x180356) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x121506) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x13479) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x103479) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x426010) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x426011) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x420610) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x270411) n6B n6L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n28R n28T n28z6 from zCons (mkMap (m:=0x614030) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x164030) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x610430) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x160430) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x420007) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x630015) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x531116) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x412006) n12B n12L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n28R n28T n28z7 from zCons (mkMap (m:=0x412017) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x142006) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x142017) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x200417) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x610502) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x211516) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x20417) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x121516) n6B n6L (by decide +kernel)) (zNil))))))))) (show hh0 n28R n28T n28z8 from zCons (mkMap (m:=0x12416) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x102416) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x610024) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x160024) n2B n2L (by decide +kernel)) (zNil)))))))))
def n28C:=(IC 928 (IC 464 (IC 224 (IC 112 (IC 48 (IC 16 (BC (JC 32 16 0x40cc7663f31b98ccc5662f313988cc1660f303980c91e48738)) (IC 16 (BC (JC 256 16 0xf08a11d88811c020106b196a196919681962196119431942194119)) (BC (JC 512 16 0x21aa6711d4408699162861a6188d9a1868e0d2c12200d80500800110848442d011)))) (IC 32 (IC 16 (BC (JC 1024 16 0x216808908a38a068899c02822aa041a2147088e8760d0cea88106f32a2041bc8b36306d8839d3aa6306f46a98c1b)) (BC (JC 512 16 0x22aa6711d0c50691c8444e04044d5c096e26ae0496d7021a6a810d30c64821370f4341088a09a0344029))) (IC 16 (BC (JC 512 16 0xa1680d41b406881a58502d01a8c00b44086889a045b07c2c19c02448e221c61d54706f06aa38379566c61b)) (BC (JC 512 16 0xd0aa600d9e2c10c3490b2400d582006aaa0c3513025a898125106c5a0e30362d24b21a66811e3b41088da62604970344d01b))))) (IC 48 (IC 16 (BC (JC 512 16 0x85211110c1869140306421a80210d6633ac10c379160c61bccaa830da6289a8355e801acaae830de9553006ecda83562d41a)) (IC 16 (BC (JC 512 16 0xa2ac4501d99088acc8845448a0247fca3fa5a2960846c4c96904c1d81086e960845a643061b218711114388a0ecc8436d301)) (BC (JC 512 16 0x8b618d6152c608f168a30479043061bac450141d41086c8a204510422247a4903051e635506421baca24501c0541086e22cc84470756421b)))) (IC 32 (IC 16 (BC (JC 512 16 0x6b21830db510c186c816242d1061b6821830da2c0d6c5930870ec9a039188a02458c0141b41086e01a084368b03165b45818b25e510c186fe10158421b)) (BC (JC 256 16 0xb3681ab0681a21aa6423aa8c1ab26a1ab06a1a442122818b5a818b4a6b831a6a831a688168831a81ad8b4bc3b2681b80681a))) (IC 16 (BC (JC 1024 16 0x8b8112990458b8112d9514024524515940221a18a06d9401b34106ac5041a81124851022818c12a06385a802ba281a)) (BC (JC 512 16 0x6b8a0d34c506b011f141a8c8a0d4780486b91c475b141a8e812d544706ab22835551c1a21ac4711d8b4069898288)))))) (IC 112 (IC 48 (IC 16 (BC (JC 512 16 0x458eab812610e559b389086ba2036d4421a69210d10d83406c86cda03716421a21b36a0d90d8b506e20843504ccc26a6cd74406b111c01)) (IC 16 (BC (JC 512 16 0x45ab8125a2c755c097114880512421a218a0d551088aa48445031c4a818c2d22c0c712e2086a99c4847551c1b69824681914531a8d16380443551c1b)) (BC (JC 512 16 0x47a58211cc22884351d57024b6bab812dc6218699c88051a861a408e0d339088bf0ccc312216711571088ab4844557024a)))) (IC 32 (IC 16 (BC (JC 512 16 0x8e430d20c70690e3834c2cd1245812522c0c716e30851c47184222238a0d4623d99089232cc844684d3028b618923d99088da50a048f664423)) (BC (JC 512 16 0x21af430d90d33508c86bd104742d41aaf430d553186ba1504222462111701510e11812cc0b596999098444ce22))) (IC 16 (BC (JC 32 16 0x68aa21db45490ed05a08764287aaa21d5490e9048755c81aac40d5621e886b9036435881b21ac43da010e88685ab68443a)) (BC (JC 512 16 0xb2210d599086ac48434430a2245ab812dc39084aae04b4d6861a68430d34541088ea9883482d01a6b21430dc034c0911524354c41b))))) (IC 64 (IC 32 (IC 16 (BC (JC 256 16 0x4471a8211a64a921882221c7b1682421caaf872421d2ac442421b0472321b2442321b0442321b3472321a58a2321b0401b21a2881bb0211a82211a)) (BC (JC 512 16 0xa968210d90d8b408c86cda04784d0421b8d45ab812610d93406d173eae0498c2d0421b21a2680de2341088d1732ae049842d01adc332a486284556421a))) (IC 16 (BC (JC 256 16 0x6a2122216a22a3681aae431aa8631a42c1ceaa821bccaa821bd1ac431ba2881ab3401aaa821a4521222145226b211aad68211b)) (BC (JC 256 16 0x85b321232285226bab814ba0681ad3ac401b21a768238dab814bb2681a21a56823cfab814b61681aa2681accab814bc5ac431b8d44aa43681a)))) (IC 32 (IC 16 (BC (JC 512 16 0x4422396a11604b4438164d01c68210d111c61ecc84475d448a03453090e15834072b9140443550e2322aa8711c39088a8a144548)) (BC (JC 512 16 0x228a1120b0628844504c872ac210d68228818443312398c5449030da0866515591240c4441cb4599088da2cc884715664223))) (IC 16 (BC (JC 512 16 0x4581b3692647a280a391404d043ea21d0a1680e30b24491606c1a498c2c91a21a46811e0b41086c8da034435888234581a98e2610d0b406e351604968b03571a4c)) (BC (JC 512 16 0x226a1110d43288eb6203591471a1bc1a88d0de458b186c8aa1944747121a22451110d93408c86c1a046d28b025b69458125c4c51030c870e99a03843e9))))))) (IC 224 (IC 112 (IC 48 (IC 16 (BC (JC 256 16 0x69d9b1b0681bb0b1681b8e814a44c921d1ac4424c5b0681b81a98c4bc1b0681bb2681243a2681bc168431b4341681b2042c269f98246c2)) (IC 16 (BC (JC 256 16 0xb06812b36b1aac891aa88d1a8f681a8d681a8b681a89681a69e18d815a81ab8d4b8d814ac2b1681bc1b1681ba1b1681b8d20c2)) (BC (JC 256 16 0x81b3694b68ad821b68a9821b81b0695b69d0a1681c8c40a28268a281b0694bd0a1681ba1b3681b8c814a8c815a81a98e4b818f4ab3b2681bb2b3681b)))) (IC 32 (IC 16 (BC (JC 512 16 0xa8610d34c096989a034d3024a42680d449030a06cda4b6d3a742d01ca6d3a1680e52e9d0b40728b4e85a03889b985d3a1681a3490d3b4091859a35a742d01b)) (BC (JC 512 16 0x898b2d44c5929ac43106a10c6226b62c974cd0226810c0c186a0e04350a11816b2540d8b592eb9043558821a))) (IC 16 (BC (JC 512 16 0x20553388a2e04355e8e22a56a11444086910430034404086a068628368e218a810d2288624930231)) (BC (JC 512 16 0xa1892d50c4929a6862497a342d01b2100c496606283550905722089a60435588822ac4711230859a22c919))))) (IC 48 (IC 16 (BC (JC 512 16 0x42810d204086b2acd9c2759125a806961564492acdacb595590a13caac8119d72388aa990459559021b6488b3466a21425510232)) (IC 16 (BC (JC 512 16 0x6947113323889911c4538ad47116759a186e9da04450a8671152b408acd0c6558c1b3430dd1d0c506ecd1c2557021a)) (BC (JC 256 16 0x85a5681389b3694b89b0694bc5688513856812898e4a89a98e4b81a1681b8d894a89ab8d4b8769da688132688512b36b4acab363336b4722)))) (IC 32 (IC 16 (BC (JC 512 16 0x81685144b244a259234d240c28168194a225a4b512d24a69892d34c492aa63094d353184ba4681168d62208e0685a06782d10233)) (BC (JC 512 16 0xb1610d562288aa19444ccd02265681158b492919a0448ad0226588b2c66a6ae34964362d24b81a66811d8d9b492e9e99a0475b124a))) (IC 16 (BC (JC 512 16 0x6788b3c671ec9a0478d62d023c5b16811e2593408f06b1103758881a47dc90d7c492e3d06554cd01aa5680d782ad9c455f021a)) (BC (JC 256 16 0x8331a18b5aa18b4aada18b4bad45a18b4c45a18b5b45a18b4b6969ae894a8368a2af895a68471aaf894a8e47728a6772ac471a)))))) (IC 112 (IC 48 (IC 16 (BC (JC 512 16 0x2214e559b388da4860c368a99ab21830dd410c186ea8860c364355061bb4554384a2c9360d64aae8b2d533508abd10459560c61b)) (IC 16 (BC (JC 128 16 0x67435d0669199d12233a2ccaa83675d172aaa0d96557439369833564826aae0cd54419a45ae8bb79560c88d162e522d745cb)) (BC (JC 128 16 0x218a83371443066e0c8628da2c745cb8b2183371043066e2e0cd44419a8a833507146a2ecd835dacaae8366d4ce89a59d154b3a2)))) (IC 32 (IC 16 (BC (JC 512 16 0xb3441158a208ac11c454b10224080d44288a1842430e12d121830dc38860ec484370a216b60b2c5089163a2cb68b1822)) (BC (JC 1024 16 0xaa8708a2ec1145b8bb04512dae102268445aa102268466102040740860c1b840862d145a8b4512a1da022c5b06808ecd1c22))) (IC 16 (BC (JC 512 16 0x8768b3210a45d9a296da21ecc84298f62d02385681143d99084e2ecd1497955f0e23d2ac4411e2d9b408ec910450754421b83a9210dd822089aa234b1422)) (BC (JC 512 16 0xa185112e0860da8371e831a8f418934b410c1872c48844d701a7811150a280a04428b165a6b87113543889aa3308d022))))) (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0xe145b2692640d2b408f8516b62c9840b968811141085aa861446d3430a2344621d34b450c28920f0695a038c28f3268a18511c010b506e01a4843700d2d0421c)) (BC (JC 512 16 0xb26a11583508a284316218bac452dc3d41084e2043828b165bc1458b25a0c45063343175e8a4c8a205d40d93408e24817504d022))) (IC 16 (BC (JC 1024 16 0xae8808acda822b16a08a18aa8e08a242183d1aa210728e24328e8a08a322822888c08a2eb1144baa8c08aba2822b36808ac1a022)) (BC (JC 512 16 0x68218709a2d93492c871ec9a0288b5b165b45ad8b25c6d2b408eb5162c9706d03287682109b5c5089851e94847989a56811b44508aaa3c4512d022)))) (IC 32 (IC 16 (BC (JC 128 16 0x65ad8b96435b172d9486b62e62290d6c5ccad8b95821da096622c5cbcc458bb7175e8b2e8b0ec5a1a58b4228d684564d08885a21c9c6a2c5cb)) (BC (JC 128 16 0xaaa1644742888983441b28e8b951b1729a21c95934cab261355b066aa60cd4555b3a38aac4547154ad08eb62ed33d6c5cb))) (IC 16 (BC (JC 128 16 0x888a351a063a32d23a2228a883522218d6a19ac3aa8c3753196a9620950c432a1883543192a86a9911d0b222)) (BC (JC 512 16 0xad410d60d54606da9e318498e2cb20879118596878b4366ba2025551812a58c2542b43ca15a1b4888e22)))))))) (IC 464 (IC 224 (IC 112 (IC 48 (IC 16 (BC (JC 256 16 0x81aa642321b26a1b21b06a1b8e455ad0aa64234771d3aa642321aa8c1b418c4a418e5a8264c2ae8a12b36812aa8c32a98e5aaf411a)) (IC 16 (BC (JC 256 16 0x2111414960c1a04764228a8c1a8f49458e5a458c4a21aa8c13c1458c4bc1458e5b82aa64238264ba23aa8c1b21ae8a1b)) (BC (JC 512 16 0xa145254122089817247101a81441147224088e303443181ac2b16411e8d13208e30843489022221880d34c46cd1845491222)))) (IC 32 (IC 16 (BC (JC 512 16 0xc4a98e11a2c616a391045588a4a8f4411582280a311045188a5a478c11224608a3042c871468c11224451492431012)) (BC (JC 512 16 0x418c19453208a299235a15c882321ad880de7592208f2a96384766d622a98e116452c708f4eb51047a35a8823b2450159b388b2e9a38474b1c22))) (IC 16 (BC (JC 512 16 0x6b2ca1c60c91d0287181a678a114622929922844cd1422468cc6562296d12aa38468d551c234688c432089120312c822)) (BC (JC 512 16 0xc18e210dd8b3888868a383764ce22866711423388a8628648b531c4b45850123404868638370a01a18e0d462384a310c64cc21))))) (IC 48 (IC 16 (BC (JC 512 16 0xb2430d56a006b228638371c8e228f471141d61086e091c44850147811110d2c504e9628254243141b45a98e2dc7b388a359c4560ce22)) (IC 16 (BC (JC 128 16 0x8e8d954f4ad08ecec5a0de55623a3cab368375154ce8ea2aa38dc5c51a47aa674715551c6e3a4c6c98a62c514698228d54c74a)) (BC (JC 256 16 0x8cae47238cad4723618a1aa08a1ac1ae8a1bae8a328662c2458e4aaa8e12b3683221c1b3681cc1b3681bb16812b1b3681bc5ac47238c8d4a)))) (IC 32 (IC 16 (BC (JC 512 16 0x82aa6711c1332ea06a99c4643551c1386428147d72388e091a05a35c8e238baa6711e9553388d06389483185a8a635155470cac104358b551c13)) (BC (JC 512 16 0x844711592388ac51c44d7114350c72096af0ce8e228e8a0d23b388a2a3835988b185b448a6351c4553388f05163897828b185b))) (IC 16 (BC (JC 512 16 0x81471110c5049ae839d648e23d3ae4711d3c508aaa144508d31aaa861153c488ac51445a15c8e23ccb14711c5a388a251c450c8e22)) (BC (JC 256 16 0x8a6722218e1a21ad8a1bc8a68e23caa68e23d3ad4723d1ad472321a28a1b21b3401ba68e22c7a98e23c9a58e23b364228c47228aac211362b9)))))) (IC 112 (IC 48 (IC 16 (BC (JC 256 16 0x8e414a41a98c4b68a14159588e47128e43326521438e324266c2af8a1aa28a1a8e454a886722896722418e32)) (IC 16 (BC (JC 256 16 0x8d415a8d414a8fa1681b8da1681bd2a1681b8ba1681b89a1681bb1a1681b898d20c3b3a1681b698d414ba2b1681ba1b0681bb0a1681bb2a1681ba4a56823)) (BC (JC 256 16 0xa68a2269415a69414a41b3694b41b2694bd169414b41b0694b8c414a8c415a41a98e4b418f4a8e20c2898e20c3a1b2681b69418f4ba2b2681b)))) (IC 32 (IC 16 (BC (JC 512 16 0xd0ac4411e8553388f1aaa38479d550823caae8411e9562388f22c19c46438566d01cc6b3681190d8b406f4eb110479955082361a0e7d54208c8706aa1039550822)) (BC (JC 512 16 0xc8ad8411e852b408c8702c5a0398962d02368ad8411b466d4c2091a2cda446d2d0228568893454c208e19a044d7550823caaf8411b4554208ec114959d608823))) (IC 16 (BC (JC 512 16 0x818511589084ac1a514b760d28a4b69b04525b44208ac114b50cd11269ccaa841230ca73aa610475f0822ad84116654c208eae1045530822)) (BC (JC 512 16 0x85b16811e459b388da2144508d312cea88511e5564288e391155458360d034cca8851190d3c084c868e14378762421b82851134ae61604450b4f0223))))) (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x6a851134c65a81243001aceab8511d7c288ac5944597590a23caaf8511d5c288b3ea21447a34cd023c5b26811c3b4c6a1da6250b64d023)) (BC (JC 256 16 0xc8ad8623d3a56823c6b26823b221128286226bb986a78123818622868122ceaa8623caae8623d1ac4723c6b06823ccaa8623a688226b8522))) (IC 16 (BC (JC 512 16 0xceaa8711e5574388f32aa1c47591446a3cfaa8711c511a89ae1844d50c226b8cb44308b2eba184766cc22ad86116654c308f3eaa1847530c22)) (BC (JC 256 16 0xab8722a98722c8ad8723d2a6682368ad872368cda9872468a98723b321126baa872368aa872368cab32114b3454aaa8e23a3ceb04723d2aa6423c5aa8e23)))) (IC 32 (IC 16 (BC (JC 512 16 0x836968210e229670695a0370f64d02387b16811d9b4a296ecda51496d3668a4b68871134599084ecd14b514c912cbae8711d7c388ab61c4599530e23)) (BC (JC 256 16 0x6968211b218a20bbc3a5681b238568a3c6a1681bc5a1681b68b1222368a781238ab322238ab122238aa7812389b3222389b1222389a7812383216a1b8369211b))) (IC 16 (BC (JC 512 16 0x23690d34d99108da6c4884642b969a78111a2e4d990931a31e8da438d1834ed21c89628947a1449a1a69e044846d2d01b6968b3221234b45891090848174d2d14f0224)) (BC (JC 256 16 0x8ea1454b8ea1455be145a98c4c828a2242b9818a228a8122a1455a236a1a6ab322236ab1222322b9216a1a6aa78123c7a3691bc1a7691b))))))) (IC 224 (IC 112 (IC 48 (IC 16 (BC (JC 256 16 0x8ca1454b8ca1455be145a98e4cc1458f4ba18faf454c8e20ba8f8e20bb8da1454be145ab8d4c8d20baa18caf454c81b1682381ac442381ac47238c20ba8d8c20bb)) (IC 16 (BC (JC 512 16 0xd2688111a2a0c49150635a2d1022369a1452db4d0a292e870e99a03943834ad01c69a1af452620a3c49051e35c28b60d24cc5d0a1680e35102ea05a0451e40ba)) (BC (JC 512 16 0x848a1110d0a386d80728949a4a58a11d6551086e2a30455558421bac452d6552c608f4aa19447a150ca23c8a58c11d82288aa08425435e8a4b)))) (IC 32 (IC 16 (BC (JC 64 16 0xaa80216f06a885ba48a899a3a2658e8a1e3a2848e8a3a121a1676e923a2d3a8658f46a1963b345891a2a2458a8a1e2a2)) (BC (JC 512 16 0xaa68ae210e57551086e223845151c22aaae210dd9b488aa884248919a88e11564508a85a06482314498c0551086eb5140443a1428e1c))) (IC 16 (BC (JC 64 16 0x41b368cd06cec9a3441b268cd06c5a3341b068cd05a328a688aa9a085b8e8aac47923a2a95a24e568b36991a23a2a368aeaa217239a22a3ae68aa217229a23a3)) (BC (JC 512 16 0x698d458c264746a292e3a3514b71b188a038ccba78d0222d4c612c8706c1a038438b60d0146821094558b408f49a2284643498ab26811c6a20e91e2315588e23))))) (IC 48 (IC 16 (BC (JC 128 16 0x8c698d45b9191a8b6f45a0849d0d834338caf459719588b2c8696c1a0a4634a2cb69458c971cd28b2e39a516d90d8341321b1b06829191a8b2e3516325e3562223)) (IC 16 (BC (JC 256 16 0xa1b16833a3b1683321c3b1681c21c7b1681445ab8d4b21a5b16814698d455b808168a3a521b16814698d454b8d45b0694c21b168138d455a8d454a8d458e4b8c698d454c)) (BC (JC 128 16 0x21a5b26828d28b1f6c874e85a0e34a2c7cb21b268268b1f69163e522c747db21b3b268288b1d1f2da5163a3e6525334238f21351a42691636d22c6ca)))) (IC 32 (IC 16 (BC (JC 128 16 0xa1b36866434b66d0529486cda0a34a2c74b8c6945b64366d04e35a51632e345533a38d458cb6438b66d051a69da11d0d934338faf45971fa35e8b328ec9a19c7d622cb)) (BC (JC 256 16 0xb0b268238468a269ac454ba0a1683321a5681369455a45b3694bd169454b45b0695b21d0a5681445b0694bb145b0694c82a1683369454ac5682113216812))) (IC 16 (BC (JC 512 16 0xb2b06811d9d8b408ec6c1a046d399510a24d3694525e834a292d15a4b48ad24aac694525d634a296da6bd14b70cd0a28f681145b4089a6bd14968f19)) (BC (JC 512 16 0xaf452d57a292acacda0476764d023b1b36811c6a3c49a716c9a0495e421aad210d564488aa234455886324588a2c668da0656162d023)))))) (IC 112 (IC 48 (IC 16 (BC (JC 128 16 0xb16bb59162c6cec50d935a22268444488d0891da113435a19b68ae4336d15a866da2b9111b4a19a624334c0866a99ad155b222)) (IC 16 (BC (JC 128 16 0xd2ac433762d72a0a85a0db4c98b433512866a090cd40219a43639564c66ec98cd3423a2aa6644d15c8e8e3d0cd52b5a2)) (BC (JC 256 16 0x43b1683343a1681b6843326847124368324220c24711aa6332af891ab1691ab3421aa0891a6b49ac4712c1ac431ba3a1681b)))) (IC 32 (IC 16 (BC (JC 256 16 0xc1684333696b5a8c694a8e694ac568471343a1683347b3681347b268136b8f5a6bf143b268336bd9d16843338d6b5ad168471369f1)) (BC (JC 512 16 0xcab0680db43506b4706b110494355184b81648940b246b0ac1a0375343184bc1ac4411c64792ac2c9a0371d1e4a8e8f2d59d93404ec6c1a026d031))) (IC 16 (BC (JC 512 16 0x4521a98c2611e0d8340d1918624c8c31ab2c5b0680a54553208ea69a3097838d60d01ca5a98c25e2e0d8340730ab11046d755181ba8aa8c0db4554606da9a034d2d01a)) (BC (JC 256 16 0xc5a98c4b82ac4423e1c5b068144201c521a98c4c81d1ac44244101e6c1b06834c1a98c4b8da98c4b22ac442346a98c4b23c1b0681c47018068a221a98c4b))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0xaa8c94d754c88da9a1165562223686a454d55192f1b0ac1a0e52d5464bc5c2b06838c545a2a9911e354c64be6c1b06839cb8360d0738716a632670e8d62224)) (BC (JC 128 16 0x8e8db4d15d106da2aa319c7c75a8c8e956566d04e9632d34d2c64bcba58c968f878b46b111246d2c64b22d1ac444960d0cb2b46b111268e1562224))) (IC 16 (BC (JC 256 16 0xb16832a5b06813698c4a8e695a8d8c5ab0c7b16814b1b06833b0b16833b0b16813698d8c4b62416968da8cab8d038d8c028d8c4a42d1)) (BC (JC 128 16 0x698db54b62d04da636534d5c6cba0a168371b66d32e36c1a65c6d98c698d9718d31b6e363a558d9b4138c8db51b1f6a363e546c747cb)))) (IC 32 (IC 16 (BC (JC 128 16 0xa98f94d3531f2f06c9a0d90d4c7cba18f95834cd08e9f0699a1261d8b41b21ab8d968a43571b308f0ec5a1a55c6cac7b16827531b2a9ec5a09c6b5ca)) (BC (JC 256 16 0x4521a98e4ca7b268136b8f4aa5b26813698f5ab2d3a56814b2d3a16834698f4a8fb3694b8f59b3b268336b6ada698e8f4b8c8f5a6a6bdab26832))) (IC 16 (BC (JC 512 16 0x85b36925d9b492acec9a49760d24ab1b06925d2b404a9ecda0274b66d013698e25463496a35a630b79566d01346dcb4574506da2aa383643531c4b)) (BC (JC 256 14 0xa76812b26b4a21b16b4b21ad8b20bcb3621aad821aa9821a696b4aa5a7681369b16b4b6959b3695a21b3694b87b3694b)))))))))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[],[4]],[5,7,13,15,17,18,19,21,23,29,31,33,34,35,37,39,45,47,50,52,54,56,58,60,62],[0,1,2,3,4,6,8,9,10,11,12,14,16,20,22,24,25,26,27,28,30,32,36,38,40,41,42,43,44,46,48,49,51,53,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 1854 25 39 n28X:=hh4 n28B n28tp (hh2 _ _) (by decide +kernel)
def n28w : Code:=K 129 0x1fb60f331a2b43476e2c9a59265e98d30 1024 409 [0x2f8bec346d28cbeaf640ad6baa9743e23b26f0a80a0bd2f976094422c092af27f6f5bded1b42de5710795c878989f0c00eb364e41911082ab428a2c16ac995a95869fb716d5a4fe56957bf2c68a9868a6e6]
def n28h : Code:=K 513 0x1f9bc327c8b23e649e8b25c8e6724a7f8364e4c67322f887b23b23c989ec8b91723de854b4b15b268ee943e91cc8f91c17b516c8f23e468d91da99875919d2964 2048 372 [0x2345e958ec85a66c10c6d27211815633bd25d68eca68a82fe29c2668421c6c81c34132a33865a3108013b31c5c1c02f15aa2c4143a4108c81661cc2c87e4b210868246a68e6d8a9b62bc5391400048a4a1e8a220ac0dc0539d738d19749f71e03443e05003efdc3603e56e206ba31f5dcb044021c4f4779b230067a8a41585f53e51c6983f5ee075c8afb46c884009e024a2b45489a12ac60cd93b0541995f1992520b4b189f13023841807466b3d8e22b29e3741b0e396ccc870af83202f81612a46ec58c4096484301cb13604816d2187a5ccb914f0694370d00aa17072c04d50d4076e6814825064cac82a270368b98d804961061e134c08877c4db6268068d8baf5920a1c3773e10e8c002c5d578068328bf2cf4f546aa804c8e03b2541a41f53e9d71fa3051a1975e09f85a0452fb001f9aea430868268c9376bfd000123e21b47d8534b0a19c534b66a5051227308c0bc55c25502f0da904b686ce57625c]
def n28j : Code:=K 2049 0x1ffa86991b8f264e4c9f9264e4c70fcb42b25e494f8637c99393279327264fc99393279327264f9327264f264e4c9ff93264e4c9e4c9c993e4c9c993932792a58f25c4da8e4d90fb1f9327264f264e49e4953724ab27e2ac9992e5c991b793272647f264e4c9e4c9c993e4c9c993c98c9f264e4c9e4c9c993fe4c9c993c932789939267c4747264fe4c64c63e4c8cec89fbe4c9c993c9939327e4c9c993c4c9e4c64f89c993931cdc993c993279549d1c993f88ee4c8bc9939327f264e4c9e4c9c993e4c9c4e4c9f2632724f0fa2593c8b47f2564dc993c4c9791d42f930e6c87b72647e4c9c993c9939327c99393279327263f264e4c9e4991f930f131e99388 4096 341 [0xab4aa82ff1f1a79a7724506d02e87a82f286046a7aab6aaf001aaca99a94a8d38a34b3351410ab045a6d02fa7f2f72817f47e87e57ca7c27be7bc7b60dd04b7b17af7ab7a87a279078e7827787697337166a26416305c359358658555b5505455424e84c84764724093fb3d93813633543143092f92e72d02af2a12912202011f61ef1e11d618c16c14b1230d80b10b009c08a08505474b74474374174064356a5084df4af4363bf29727f1d4126084a954253c33523433392ec25c1d93360daa6a04321705305a02875227208c055316ac0a9d4673d22eb23b17f0a70a8a6c04c745642a803411950ce0cb04004e46f4353cb3970e029d26818014413f13a10a0ff0db0caaa168466345c2b522c20a06e0e90c80b3073a7105903085583300a0d0025aadaa353439b3151b6a84a6315e14e12883283182381ea87a640262228188128007e37da7d77c77b00567ad7aa7a179d79379278f78d78b78878477577476e76d7647636946926916736676045e051e4f14e94c94c14bb4a443a40c3f93e63a237d36a35c35332e3102652491f01eb1ea1e91e81d21a919419214914813212b0e706205d00d00cab87547487467085fd5024323a339e3872a625716a1661641370eb0e80e4019aa2a9e3d139d39c34622f2e91f70f00d107c0501a306c01faaba8ba833f72b7081a6e02aaa5a9757431f2ee2c127a1dea98a90364087,0x1b10500888087786f86b31b004ab34b04183c202334c1df09b85985484c83c839838829828a69a62a7b82782481781581481381180e80d80b80a8097fa7f57f37f22247f07ea7e97e07dd7dc7d87d37cf7cd7cb7c97c67c47c37987806e26e06aa61f6145ff5ec5e85e659c5734b24964914784133fa3ad36534e33732c3062e329429323c2031a417815d0af0ac09007404703187381a8107b57b47a77a479c78578378177e77c77a77977177076b76275d75b7597587567516d266c5d35be59a56253e53b4ee4c24b94594233dc3923493242ef2ed2d529c29b25323a1a21851601241090c400e006abf6ef1a81871770f1058052ab5a93a8c3623403172f5a724900bf00523025910ea61033ab2a8f45d2bca6716774f42405f28928825d25b2041ca16111310d10009707f01600fab7ab0a9653d28da7322e231080076029abcabbaa9aa42a827d1d70fd21aa680370c18197c17bd7b9a7c1970b407d7b77b27a67a379a78c78a78777b77377276f76c76876776574266466265b65564c63d5265244bf4b54424383ed3b835b2f22df2922322141ba1b81a519e19c14611b1120ae08d07105e041aa673f5c44e73a828c28b18a0d508807705103da91a8e2f027e17d0d4069a74a82229abeaa7a9ca924003f32ea1bba7d0c9a762000d201225822804421874a7495b85094e045e4313071e21b71b41a018f0ec0ea03a,0x75f75e273a66242a8133d29f1b21470d302421c07e03f01d75c74e7476f86c567159d54853751d4da4684584494173b938f27521617aa9f3912fb2362211e01250ad0a909a09506631814da8aa6b02da89a882460868ad8a1aba25616303eaae2be19912903609f09808e0832cf31c04222b14f0e30bc2872330e10be2f819088887987485184e83783683483082e82b82a82282181f81c81680f80c8067ff7f77f17e77e67e47e27e17db7d07cc7c57c07bb7ae7ac7a079f79979779679579479177769969768d68c67e67d61859758c5684a249349248345242e42d4063f53de3d53c53c43b73ac3a438938837c31130b3022f32d42c92bd28e26426226025a2081e71d117c1711341300ba09908907807006a06304f03c03400b7a579e79b76a76676075775575074d74c6866666655d15ae58e4e44b445742c42b42641d3d43cf39939838337e3723042e82d72b029a2442392251db1ab0bd010003abdab9ab14b6332184172091aa0a8619b04da6f02c0273ff02b12a0c0a70188096254136a650e507ba9aa7e39624307a0117ba7b8234a852e62e429e21b7b37a978978623873e06503801501a77f77d76175a75371069058d54a5164ed48b4334273be3aa3903502b821d1dd17311c1030fc0a60a505caaa5b511f03902201743430102100700968005ba9b1aa13b03ba78a752370000323471510c505739a32b227,0x3000fb]
def n28g : Index (Nat × Nat):=PX 1024 96 1048576 102 [0xa1e873ecfb8be3886a1c8d273094268de5814c878bc5b19637374dd90a420d838098299ce340a82a21c8791a46350d400000200800280a952589622f8be542d0b4194361a4690943e0f82566d9b4ed3b16e2f16c3601c070dc3614d0e0d8658c6310e4391103e8e22f00401c5b161f87e966596c9b25354d21c6e2fcbf2f0bc16c23348d21b86e8be5821c539ce7308c5b0d837054150d836114450da3768da310040118461344d4390e86218bdef78de3717c5f8be2f0681a10842194658a62908421916450ac2b8be378a22816c5b8de2f86a1a8ce338ba2e094251f47d95a568721c8922414c5385e170902408c23]
def n28d3:=F Wd 757 (Y n28w 773 1024 [0x2048c1c555dcbdc22aada75bee0b54bfbe1804a])
def n28x3:=(B n28d3)
def n28d4:=F Wd 757 (Y n28w 773 1024 [0x10722df515649d1aeb54b808bd0856a46abd7772f2eefc4fb4ebb63dea0c48c52554bf17b81aac94626eaa0d42f6b4d519fdb18bb1898e7a7f6c623e871aaf6c61c6853aaf5975b0fed48cfed84169fb76fb8715564bac195559f0eb42d5e2f79608aaa5eceafcbe6078797cd1d67b77252e08f77b3ee06797ef796c357b7dc38a797df7c302d52fc5eef2f9a0acfbe1804a])
def n28x4:=(B n28d4)
def n28d5_0:=F Wd 757 (Y n28w 773 1024 [0x12fc51ef2d5649233d9c8c47d0f955d8ff6a1763fc7f52233f5223130e35564bfbce8e6c67b3b186da152aacec6152846aab01487b2912c1f556dda3f70e9f887d42f6a2d745ed45a2a1fda908b53fb63dc38aab01280caaac07c0afb4e056756ba87b3c5d67babec183d9d83f2a16ab25fb39b182daae6a4467f16c7bbfb52100a08aaac9275821aab77398acd9d5fb3981cace610297284e5c81d21ec9472b23742b39bf2e491d67bd8e9580fe5fb63ddece68033d9ef796c3578b5200faab0122bd73f97e2df77f6a461c69fa84c1bd6befcd48c1153d9df7c302d5649200baaf16a4015552e5e090f678bddece6fcb92461804a])
def n28d5_1:=F Wd 757 (Y n28w 773 1024 [0x3af6024e8d3deb9afe8a5fabfa22b2551514b942b8afcb97803a3cbf122e34fed45be9ece6d59aa2af63989ec978477f66bad4e853d921c91ec922d14f2e5e091d6af66b015b030af16a42ab556736c22755673115925b9599beb35ec048ac90814bf17e5c19a8f2fd9ad353f3516aa88d52fd9a888557b35d6a742a0d57b124426aaf625af602457ae7f2fc5b082d5580942075560d895bb9e27bd7d894bedc5af2e0e2297e24de3debc5a9080d54b8392100aa97ecd8cf2f9b1898e7aaf66a46292aac92467b3c5ee06ab39b189baabb812297ec4815f11c0ac92d750f65578307b2507e53cbf6401b0f52fd9b19ece460311f552fc49bc3deb9e297e2f796,0xbb81abe8a5facba22edfb25da])
def n28d5_2:=F Wd 757 (Y n28w 773 1024 [0x5ebbb9ccf60365d13ddc0943b4f7ae6cbad8])
def n28d5:=(n28d5_0 ++ (n28d5_1 ++ n28d5_2))
def n28x5:=(I 64 (B n28d5_0) (I 64 (B n28d5_1) (B n28d5_2)))
def n28d6_0:=F Wd 757 (Y n28w 773 1024 [0x167b6160f678bf66af12d0b55809243d92484e29ecea412d4f649225821aab01fd80f662bd8e6d2b0128e560237fdbb92fd9284ec903fec9087ecd715a85675174a87b2491d67b39b6341ece6d8267b3db1eef649200cf678a30ef67b344b3d82760e482be4896d7dec0520aca44b067586abbae8adf4acd4f5890f656fb00e5035556492021a05aaace6c7eb3d9cd8f0604aaac96a2d14f603988af5ce6d8797ecd48cf64b510da7b01c562b0124833d9cc5a56025fb242084cf678b7ddecb5098bda901bd6bef6736c61816ab39a91809aab249010d00d55678a30e02d559ecc4564bc121ec92461804aab25b08253d924de3ddec926f0564bf64a3de5802a,0x1674e10f64b60c1eca1b61acf])
def n28d6_1:=F Wd 757 (Y n28w 773 1024 [0x260f6490d0d67b3c504cf678a160f67b200cf7b76415def63908b61eaf8a30e49d559e28c392555ecdd84183d9f7b19d9ecd2b39a919ece6c62623eaacf124113556789174a7bd73d98a5d99d9e24dcaee06766b8a2fdeb9f042be2438159245aea1ecaae9060f678910da79767f6788a5d99d9e28f77b3c51cacf12beb07b24907e54b55955d225886aab39a8901f6aace6a461f2aace6a461b6aadde76efc49035d55bb92481aaaacfbd8e6c6152aace6a4611aaaccecf6a407d5564b5203baab3b1ee1c555962c912c1ad55bbceddf8921ef8923acfdbb520bda91a05ed48260deb5fab77249019d559e2d80caaac96c359ec944b06355603c4567bc36216,0xb3d8902b38c2d15923843d928])
def n28d6_2:=F Wd 757 (Y n28w 773 1024 [0x59cd8ee7d3d9ecd6b69ecf66b554f60d8923df66c75669ece6a225506abd8e6a21355365516a43ded9a91a87ab06c491ec073115eb9cda560251e1ec049060f64b50ace6b4d452f9a91189aacf16c20b55678b6103aabd8f16bd80fec0788a5d99d9e24dcaf5cfef5cf7e5f8b63deac07f603df97ed48402aac96c783f2aacf66a40f8aab3ef63a918f7aab3ef638918efaab3ef639b18ebaab39a918eaaabb812d87f66ec20c1ecfbd8cecf66959cd48cf67363131cf5567b31159e25b959e28e564bc10acf630150f7b124d07b39a9180d576ed1248286aacfbdb352315eacf17f609daab3ef63a91896aabd8f1159e2f02b3923515928468acf4e15b187])
def n28d6_3:=F Wd 757 (Y n28w 773 1024 [0x2caaf1857ef8843f764555f50a4b516ea2f16a6c20c2bd9a8b1542b3557b1cc5af60d8915921cb51ec96a2e94f603988af5ce6d8d0ab248bad27b5560e2fdf14695fb2519d7ec93fd4908c555928c292117aab012fd928d2bf64a33afcbf16a422d5564b52113aabd8e6a2255567dec56f8567dec715b5ecfbd8e6c77b3ef639aea53d9cd6b69ecfbd8e03959f7b19d9e2fd9f7b12fff79d1f77751f7b73ec07ef3adf7b19cb9f2fb74ec94ecd0759fb3918d7ece086a3d9cd469e9eccecf66959cd469a9e5cf97d8f97ecd487b39a895d46ab3d9a88855583638acf603c51defb363ba1506])
def n28d6_4:=F Wd 757 (Y n28w 773 1024 [0x167acba22bbae9dcadca5f6fd92f56bd8363fb773c456025e05678840aee04b63bd9e2d7469eddcf12bef603c502b05bb53bba68fb05c277ae7ddd74ef3bba28fb05a547f77451efd9eb0abf60243fecf57f5fb019d9b0aab8afd9eacebf6033b359d5614456ee4bc0ac942b8afd92f0072b3c516d1592f0102bd7243fe5edda3e5ee1d397e21cbf64aa5afcb83a8ead47b33b3c48b8d3df16c72b0717ec94a55fbd7ed4383d92d8e56025fb252957ef5cce5f8b516ba7b012fcbf16a2d14f64b5166a8ab06c7159ecfb01e28ef7d9b1dd0a7b3ec1b1fdedcfbd8f7ecf0dc91ecf6622b25e091d6ab2abec7830])
def n28d6_5:=F Wd 757 (Y n28w 773 1024 [0x59ec07602aac1b1fdbb9ecc4f6ee7896ef603d4752b3d9eb3a8a0567b31159e287ecf12dc1decf6622b3c4b7107bd7d8e6d8])
def n28d6:=((n28d6_0 ++ (n28d6_1 ++ n28d6_2)) ++ (n28d6_3 ++ (n28d6_4 ++ n28d6_5)))
def n28x6:=(I 192 (I 64 (B n28d6_0) (I 64 (B n28d6_1) (B n28d6_2))) (I 64 (B n28d6_3) (I 64 (B n28d6_4) (B n28d6_5))))
def n28d7_0:=F Wd 757 (Y n28w 773 1024 [0x59abec3d92d86b3d9d8583d928967b3b1afc2d5603c490f64b7dc29aab25a914384d5564fb3c5a9010d559ecda5678b639580cec078bf6786f3bd896a43d92d48d07b25a904cf67892259efb5235f7b27d9ed480ceb0d56796f9a5775d1c9d9c97eb521efb35206ba7b39a903553d9cd4807281aaab019d80f62b159ecc5a56033b01e2fdeb929d92f0d487b27d9ecd48cf7bec04fb3d9a9067b38ada567363959cd6b68ac9f678a760df7b1c9d9c10d42bcd4302b39a91899ec1d890579a84c577b01c48459ef8b5235f7b25a9019d3d92d48c302d567b3630e02d5580f62b15efb01e2487b3d9a906012aac96c7b8055564b50e1000d5592d48462800a])
def n28d7_1:=F Wd 757 (Y n28w 773 1024 [0x5372b3c5fb25578e5678bf64aaeaf95ebefbdb7dbb9e9d9e1bcecd7545fb2550d7ecf1787ec921b16fd9e289290ac921c21ec924183d9e2453e9ec921921acf67892099ec915928f77b251cac92be567890acf1242c25aace6c72b39aafc3d92489621aaafb01d207aaab391871e6aacf03a40ef5567b01e075aabec07fdbb9f6efd9a857d9a89087becd48830d7556ee735206aaab3d80f02a5559ecd48309555678bfb0225559248960d6aac1c5fbdb8b521ef8b52341ec92427b4f64a30a48cddef8b52099ec96c7bbd928c3bdf14eca1920ac92466f2cfed480deb5fab01e2fdec4b521ec96a4683d92d48267b3c4912c19d5592d80c6aac8dff678b6216,0x2c922eb4f67b311592])
def n28d7_2:=F Wd 757 (Y n28w 773 1024 [0x17ae7b52161564b520fcaab25a9b083eeaac96a450e7d5559e07483deaacf63a945678be90f7b1c4d07bec48a1decf241ef477d559ec072b3c5fd83aeaacf603959e2fec1cf556796f9a567b3639599defbd8f17ec1b19dedf7d80f4ecf167ecf653243dec7353400d560ecfdedd9b1cac1b767efb01ff7d821fbe2fcfd927d4fd91956a43d83b123acf7b66a683d83b1220c57abd8e6c72b06c712116ab2372827aaacf6a4133556781d2096aab3dfb23722b25572b3d94c57b1ecfd9c846b4ace3e94567187a87b39b060f64a1acf67b36099ec942c1efb20ace466e577b33b3d908b61eac97efb3630e49d559ecd8c39255567b01cacf17f61ecf640188fa,0x17ae67])
def n28d7_3:=F Wd 757 (Y n28w 773 1024 [0x5ec677bef63d9a8f7bef627d9ecd487bdf7b1cd4d08d5678b5210daab33bdf603d9b1dec07b298ac1b19dedf7dec7a767a90acd47b019d80f62b159e5be6959ecd8e56033b01e2487becd48566a0d56731695f66ba9457d80ffbe2fea43ded9a9a0fecd48452a87ab2486d8e56490d90fd9ad68b50a490da9b087b25a908cd35aaf63c5fb06c7351ec07158acf662d2b3c53b01cd8e56033b01e2fd80e537ece03fecf1087ef5c94ec9784ec97f521ef88fb066a4183d9cd44ea9ece6a159cd488c4d564b6103aab2372d7b249b94bb3eef1a33b3c5b1ef567b52100aab3c5b1cac067603c490b0])
def n28d7_4:=F Wd 757 (Y n28w 773 1024 [0x1775d3b9cd47b3cb7cd2b3d9b1cac067603d88907b39b1d85a7b2506d22eb4f678b5174a7b25a8b853d92d8e57c5a8707b25a8b653d93ecf16a1592d4382d74f678b5168a8abdf603d9b1dec07b298af7d83633bdbefbd8f66a3d80cec07b158ac0677bec078923ad5673169592d8e564a30afd9b228a765579df6086a17b3536106156550d6a42b1557b1c56d7bd8e6c77bd8e6ba94f7b1c072bd8cef63c5fbd897ff7b7df60d8e6a3d9cd4483d80e2b159ecc5a56033b01e2fdeb929d92f0d48d0ab25185242a35564a0fa48542aac067603c490a7d5592d48536aac96a42355564a34afdf16a42315564fb3c5a90f64b52118a45aaace6a46])
def n28d7_5:=F Wd 757 (Y n28w 773 1024 [0xb25902bd8f17ecf1787ecf17ff60d8cef6fbeddcf67ece48d5fb3d821b1decf603959e2feba94f6ee7b355f7b06d3b773fbdb80fb06c7dbb9efd80f0dc8ac067603c5e056ee676ee78b0ac1b19dbb9eca62b3c50fd9e2fd9e2ffef633b06fbd8f4ecf1427678b01cac07244a2b2486c81599d9e2fd9e2cfd9eca6102b01ec8028acf143f67ac4afdebec7ddbb47ddc0fbb4a8ceeddadf770df76951e9d9e21e775dd4ecd7353b27d9eae2a764fb3d58517ef5ccef5cf4ef625e1fbdf603d4757ef633b06fbd8f17ff67a6dad48])
def n28d7_6:=F Wd 757 (Y n28w 773 1024 [0x580fec07b313d8363fbdb80fb06c7b159ec07b25eaa67b3cb7c2b3d92e5159ec56077b398b20f66767b15841ef5cfef5cf662bd8f6622b3d4ed17caf6fbeddcf2df0af6e7b25ea2b3c5f562b3cb7c072b392f548d456796f82056796f90056bd80fec0788ac07b298acf603c78])
def n28d7:=((n28d7_0 ++ (n28d7_1 ++ n28d7_2)) ++ ((n28d7_3 ++ n28d7_4) ++ (n28d7_5 ++ n28d7_6)))
def n28x7:=(I 192 (I 64 (B n28d7_0) (I 64 (B n28d7_1) (B n28d7_2))) (I 128 (I 64 (B n28d7_3) (B n28d7_4)) (I 64 (B n28d7_5) (B n28d7_6))))
def n28d8_0:=F Wd 757 (Y n28w 773 1024 [0x752099ec92159248584b559c9d9c8beb521ece6a44b10d55673521ece6a4183d9cd48cddece6a466e57216aafb3520ae425559ecd4820eaace6a40f755673521ece6a450e3d5559c97ab4ace6c72b3990fd9c93eb50ace6a6c21efb3520ae3cd5593ecf64ecf6536a40f15564b52035aab398b4ac96c72b2506d7ef8a7650da8564b5175a87b25a90b053d92d4854a9ec96a466ef6492259ecea406f5afd593ecf16a40675564b6216ab398b4acf16a40535564b52025aab3c5a9186ab3d9a900d5559ec56d2b3d9b1cacf66b5b45678a760df7b13ec1507b1ecd487b3d9a9a0f64fb3d9a85677d9ecd48267becd482bbd9df67b35211605aaea0c07b352004a,0xb248a7d3d92486b3d9ec])
def n28d8_1:=F Wd 757 (Y n28w 773 1024 [0x5ec7b351ec9f67b15b4ac9f67b3639593ecf14ec04fb0541ec7b2767b29a767b043521ef7df66a4183d9cd48d026ab25b1ef564b63959e2d4858559ec48d03beaac9f7507b1ecd480355f66c72b0767ef6ec9d9c93ea767232ad42b39a89087becd48d07b39b1e3377becd48262bd593ecf66c72b019d80f67ef627dec7b350acefb3d9a89087b39a91a0f677d9ecd484ea9ece6a41322d5646e4904d555922b394c567b361ece6c359ece415f0f5673630e49d559cc4564bf67b3639592fd9ecd57cacf4ec8dcbf64aaffb3d94dfb258b7ef6a83773d93b3d91256a43d9cd483096])
def n28d8_2:=F Wd 757 (Y n28w 773 1024 [0x167b043f67227afd9c896bf64fb3d91257ecf64015a8f67363b0f4f64fb3d9a8907b39a8c2d3d92d45d69ec96a1c22ac04fba8301ecd48eb559c56d2b39b1cac94ece534ece49953b391856a418559cc5a56490da90ac555ec677b1ecd47b3d8ada567b363959ecd7528acf603fecf14ecf17e760df7b13ec1507b1ecd48d0ab3c5a90a7d559ecd484eaaace6a42435564b52118aabdf6027dd4180f66a441aace2b6959cd8e56735d7a2b253b3915d6a43df66a46850f5673169592d8e564b21fb35b514ec921a767250a9d9c93eb50ace2b6fece6c7fd92d4d843de6a4183de6a6c2158a7b25a90aa53d9cd4848a9ad57b1cd426])
def n28d8_3:=F Wd 757 (Y n28w 773 1024 [0x580fec07b159ecf66fd9b3ea76730dc8af633bd8f62b159ec97aa9b5ecf4ec8dcbf64aaffb01f7b19d837dec7b3f67b29bf67321fb398b6959cd7d2a3bd9cc5b55f7b01fd80f11580cec07b298accecf6039592fd9ca6c815eb9f7b19debefbd8f4ecf0de766c7a9d9b06a766baa9d9adaa766b1a2fd92a86bf678bc3f667678bffbdb9f60d8fb7733bdbefbdb837dedea0c1b6fb773d9fbdbd41ec7b29bf6724cafd9ec07fd9c926bf67276729a46afd9ec912bf6722bafd9c10d48])
def n28d8:=((n28d8_0 ++ n28d8_1) ++ (n28d8_2 ++ n28d8_3))
def n28x8:=(I 128 (I 64 (B n28d8_0) (B n28d8_1)) (I 64 (B n28d8_2) (B n28d8_3)))
def n28d9_0:=F Wd 757 (Y n28w 773 1024 [0xb394db1decf4ec8dcbf64aaffb01f7b19d837dec7b3f67b29bf6724bafd9c916bf67321fb398b6959cd7d291ece6a30f515673520c2ace2b6959cd8e56735d5a2b25a90ac55593ecf66a4685592d4853eaace6a427355673521ece6a42c1543d59c56d2b39b1cac94ece534ece64350ace6a6c21ece6a42c14f79a90ac53d9cd48cddad564fb3d9a90f673521ac4d564b5216156736395f66a43d9cd485829ece6a466e57ab27d9ecd487b39a905745aace6c61eace6c72b39aaf9592fd9ca6fd9ec9d9cc5b521ece6a435a5aace6a43d9cd482b9095567276729b521ece6a4359ece6a415c79aab25a91afd592d480a6aac9f67b352016])
def n28d9_1:=F Wd 757 (Y n28w 773 1024 [0xb3988acf62b159c97aa9b5ec97ecf66c78])
def n28d9:=(n28d9_0 ++ n28d9_1)
def n28x9:=(I 64 (B n28d9_0) (B n28d9_1))
def n28d10:=F Wd 757 (Y n28w 773 1024 [0xb38adaf67363bd92fd9ecfd9ca6d48ab39a90ac5559cd486b559cd482bd59cd4896])
def n28x10:=(B n28d10)
def n28d11:=F Wd 757 (Y n28w 773 1024 [0x59cd48])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 12:=by
  have f3:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 2) rfl rfl
  have q3 : L n28T 3 n28d3:=(f3 n28d3 (U 512 227 [0x1a5]) (by decide +kernel))
  have e3 : 4 = n28d3.length:=by decide +kernel
  have f4:=S n28cfg (nx:=n28x3) q3 e3 rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 2048 186 [0x1d05927406481039f840e83b83a0840e82694d2740080100d2840e7c1039f73fe7fcfb9f1a5e7c1039f1a4]) (by decide +kernel))
  have e4 : 35 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5 : L n28T 5 n28d5:=(A (f5 n28d5_0 (U 2048 186 [0x20320dcbd5ba96e0e9fd7770751ea9b806e8dddc637771ee31ba374670ceea60de64cc7992102760ce99268eaccc90814d0674c9347567254d89921018d840e85d358d840636c6d8db1b080c6c20559ab268fad55834668cd1d57aadd30d41a7e96698d2840080097a58f310e0dfa555a346694ddf46e93d23a4840e90100de1a43746e3af9bb34a693a39a4355d1cd29bc081d13a2f3ee8bd07a1d4eeb5d13a1f3ee8cc9454825e85d07a0755dc1d079f040080c93a073e04a1b8ddf3fe7c6ab9f840]) (by decide +kernel)) (A (f5 n28d5_1 (U 2048 186 [0x4bd4149208101d7c2032408010020534ec14d29a534a694d0672f85f176eed8dd1ba340de74be986ecdd9fb3766ec201bc209d5fabf5ee9fd7bab759ebc0dbaa845411d39490a9eb62a7a375c04bd37ac040e8bd002053fec1d53a9f59e9fd63a20251521bbab95b08a118ad1591dc11420752080c684ab1804bd718df4a64ec6fa1895e81d6d90326]) (by decide +kernel)) (f5 n28d5_2 (U 2048 186 [0xc93ae025]) (by decide +kernel))))
  have e5 : 132 = n28d5.length:=by decide +kernel
  have f6:=S n28cfg (nx:=n28x5) q5 e5 rfl
  have q6 : L n28T 6 n28d6:=(A (A (f6 n28d6_0 (U 2048 186 [0x143a8610f7f54ea9a08610c828431000acb80462de5b99a74ce7fd6999b25ba374c200ad5f0be17c2f84388717bdd2438bdd7b8405ef7450e21c350be317b4cee0d97b7a92526a5412a9952a0954a4f10dc59c221bbc253cd8b74a152673e01b2e93efa9e825ae9d17a3fa106c09554200c09836bcfa8c0b813d2fa4e91d13a4826e952dba0746b9dd194f840b8868ee1d7be886aa74f3f6646a012844eb659cb4840080504129680564f4231672cc58d97f3f04bd019732ce8209454fb7e7dcfd4fa9e04a2a57c29d53550443b1c32ec718eb166381b98b31c636c6d8e2bf638c8994abd6362ad8e3186380c98e08763865d8e3166381b98b32262cc7043b16,0x3f309f10e21c8a82521c66412887119fa7b2f6410e2584a8400800c84008c0dc2584488912a2004a03212624c49893124244190321002404788011e200d475b08859c129b29e221e7e4f3e8667278cfd0042544387e53a2a6c3332b0d616c3d85b0d615991aa355cffa974f384bdd7bd89665621992f75ee6997bd87b0cccac2d4ae9accba81c015a200569c2ea80ace096708dee8d91a89d070ba9a37eb4a1dad29d534a19a986e56fd5bac8dd1c28dd39025d85d57ac243460704b3825bb2be3aba31484704b388786a43a744e94e4d9487751ea5d4faa2f84868c0129bb0fbeb5b119caea6aa74b32eb1eca25c49665d5fd4f4e631d3fa2750e98cce9ef4d,0x21dd97f2f6410e21c4008010e21ccc19810e21c8710e06e0dccb826ec41b8790800a60dc37116]) (by decide +kernel)) (A (f6 n28d6_1 (Y n28h 1854 4096 [0x4dcdcdcdfe249ba6449a5dfef8927a4f349e039ae816682f2d039a14b191cefb2493f337a39ba4f0c8677d8934f99be66e68214b0454113045457f2e377c9dee7728dcdd76d354b10d5235488913728d4eb0b032488800ee75afef5aee93b8d6fbebafcf6ee55aee33366cd9b366edf331eafb6d66cc7b377092339747a2ed1307d1e8a7a3d1e8f453d14ab0cac32b04842155e5568b0a37373737355976d37373735497574d4e213737b0b037b27b9b8ccdd7125c697165c48dd8570e6166c2cf1571e7469712376166c2cedcc927b795e36ecf134452e46fb7d8d8d8d8d850c1417230b85c27a09d827a09d86a2d30dc9a6e97669d8e1e3e75036ecd1346a6,0x21cb02f62a72454a4b75ba1df3c2de780b743b60ec83ae0ea82bf837f1f8b743a20e7839a0e5b81c040940dd8099001f807e077d67806dd0ea95e36c7e5c90172078785bc35e3c4de044c14b3c1c26f037d063850e166e6e2850a141806030dc301824d20408049a188050240304fe13e84f6162cb243012687189a44d57dbbd5d659659658ef758ebf3d35efaf0358f057aa4cd96f8993dea4d499dd77f92f83198cf012493d20257b039bd1cd7808934d800e6839a61919329b949a5fe05cc9978cedf192cf7370611780983c60d193306971a93483d10aeba215f747a2efd307d1f8f47a249e93a3d1f01cde8e6990c6517458377e983e8857dd10ae983,0x1788862e178abe8bcc2f1018c83e3f1ad40ce17781aa17695ef0f0d8dc0448103c342b1782af04c4ea156bcf05560e88552]) (by decide +kernel)) (f6 n28d6_2 (Y n28h 1854 2048 [0x1f290f1fdfaaa177daa85542e8f46a9d54aaa1550aa8d542f2554faa7ca307acb2d22cd9f90983dc9fae5c9f93f27f21727e4fc9f93ddcaee40607ecee4ebbc9f93f27b793f275d5dec3784b9d495b053c2d1ff4b3db6cb7db7de168ffa5b659ef0b47fd2db2df6cf41149f7b7bfb91d65965965848496594d8ef8fbc755dee9b27c5c64d975c1a6cb24c9b2e8d8464cc3de5fd93bd32de32f19781a66d65a5b65bed9efa3e3d4a4a4e1e00596d963dd96db696b8b55e58af1b57a9312f16d89a5b27bfaf7e83581a40ceafc7e35a831818403e0237038038c7193587643ae2691338718dfc7e238fc25d784b61c638c9944c626112f95ef7f4c15eabd2606,0xa079034816cc2049044822be1287ef7be4054e7e76be1287ef7beae7334fb2b4da5279b4b0cdf7b3d25dd6f1d7a0bccc6cf9a8679bb37ce4a4a60de553ac1f98b379bf2916aba85e56f1703e5ea9711a9511cd4e6a73529d2690d0d526fbfdfc9da674faa55d02e95797bc94924fccda81693a3d1f3c9449a41d266f829ad279a4f11536421294a6a655324a5295314c1e49d4caa55d26f2b77f998dd1ebb768ba2c3d1e8f4e87d50aa85556f270faa9747a3d22]) (by decide +kernel)))) (A (f6 n28d6_3 (Y n28h 1854 2048 [0x3e6a5334da6ced6765db3959b9775dd77f8aefa8f1c712ca1dc77195478a58d1e296329185c97f4b2a5c5da69af7aaa64535af53307ad32d4bedaf7967d393c55edbe9e7bf5ef2cfa723dd9ed8f7967d391eecf7df7d7bf6cf7df785a3fe96d96fb67af7967d391eecf7df7d7bf6cf785a3fe96d96fb67b6596596dbd82f5159677cacf1959e8eb3d2dc2d1ff4b6cb7db3de1c2d2cb2cee74b364b369e8af4e0ffa5bdf47fbcde96db6f8dbd1ff455be8ef7d2df7c15ef7aadebf7bdd2f4f5a7a707fd25ed9659659612125967a1bbb5b73beded81ed8181ededcef3b8181edee2b71407b8adc56dee2bbc5d7aeef78fbdf3f3dfcfd37f4e72c79e904598a3,0x3e7985686b449adedeb85ea2f395dfa175e965d427cae579bbeecd3ea6]) (by decide +kernel)) (A (f6 n28d6_4 (U 2048 186 [0x14eaf79dd40843c35a7bd0a6576e46f32263f4ba55db6644d6c79db0674c821d53c224cd10e0042027e08a100d41c05eebdd83af704b2fd7baf704a158549bbf68bdc1299c42fd97c38462b4bdd0d21aec9e18ac99604b2e57baf732cc1fb5f91a693226b044468094d97aded53c4674c821d53f09649f649c91bcb810e004dd1b83726e0dd1be3746f4dc0ad15a2b456825ea8097d81bb3766ecdd9bb3766ecddf633762a0b30a82cc2a0da16636829c539bb1506e8db9b93706dcda1bbf5e7ecfb82504a6ecdddf8f63e74540a714e2a0545e0921892f05f5bc0697ad825ea6094ddd84ea560d8b7b137667195d82f58094dd87df5dec25ace7ec5e147a8ee,0x7bc355ef8137c0658db422fbb4102a4210a81542a4e016decdd9cd97b036659cd919c04be24ad84308641421880101ee81baab1526a13929a42e670ce2f76b4a74543246a61011b840f821b85435a150c91a996715059c129a81506a14e0a835059cd94e804a2a673825365ebbdc0a94ac8a3dc9a89dc094129b235059e7404404a110d41673646a25a967648095aa86e56fed93904404bb0bdacb59ce096ec895]) (by decide +kernel)) (f6 n28d6_5 (U 2048 186 [0x1ab756391d59ab756eadd59ab02284508a1141f04407c11020166080598129b42cc6d032865724e45c8b9204daac13391152cafd8f9765a2a7ad7c1f2cdb0549c04e5b07ac825d800975c56deb0094b39b2525aee74025d740975c6af9d0094b39b25255f7ab8252ce6cb8f967364096ba795]) (by decide +kernel)))))
  have e6 : 332 = n28d6.length:=by decide +kernel
  have f7:=S n28cfg (nx:=n28x6) q6 e6 rfl
  have q7 : L n28T 7 n28d7:=(A (A (f7 n28d7_0 (G 2657 n28g (Y n28j 1854 4096 [0xdbb4f5df47031fb80b28a890a2c145fb8eb917872b8ddaed76bb56eed76916ed10faed4b7b5d6c5c11f7d7452f77eacaa88b22d734ef24a3865c2a2316a562d3f8907adf3099b56cfc8b6dacf2b347eb0527d22ab396b7b7bae77ce91bb1863015006bd00201a8894f99b2b84c8ec1e4d16e9567acef6e89cfc8b35e322f3f1be3cfc6f4c8b0100a82aa92aaa7d2a7d0d74e81216b217e42424942746121213fd0b3fd635e322d0284ef6eb23969c567fb3801325f6bb525f492ec0ac0b8eace7ceabcc0ae7c6c0ac0aacc6aca6c0ac0aac86c0bca958cd58cfd46d6db25c4f25d225e396056058e688970288025e024b93a174c5eb48718a9666e93582d397b,0x22d6b85a0adbb9b43b6daf6fb60bdb3768076fddbf76c041991c42074ee7818c98ddd695305911601cebf6bb4e346e327daed077688ed4de6fdaed7d271389df5fe0fee7d982cac76a2b509ce2e6c7b4a982d159ff0f7a82912082ddaed76bb5daed02ddac58c9da6bd931288d7b7a82916f4adafc0a0fd05816058164105be82c0a61b8a20b02c1f87f931b528f73f7a82916f4adafc0a0fd05816058164105be82c0a61b8a2e126e127931b6074ee7c4b9b041aaa6063ed76bb5da9bda6073b13daed58da7d3f693ecc2ed0b7115fbcfeb031f69cbd6b4f2b115bae3b4e267da63dcbebcac35c3781b0f5a8bf3a11143bb447698f4fbaf4a50e510e519ba7,0x5d1c1d1c1934e6b269b269e9646b4bad2a7c3fe4fcab179b2598ec14b19eef97f96bde5ef97cdef96f91bb9a12a8a52a7ac10af2bc1c25306fd116459c0a90ca88c5a922a03a14a99eee7e45bcaf1374d1a8bd73be748dd8a1c50e9466287deef4c17ad6bc287de93a69387bd924d9951592149a349934283379ba0dbc317ea27cd0c5862b21eba509a501991260edd12af86d5bf4141997dabd1d89a28fb2770fa76dd027d5b3660f32fb60e3fb9f7adfbefe60c3fa2ddf1782f6f65ac81773d65ac8784b0942e855d0afd4fcaefb47ffd60c3d64272ffbacc9dedd646113fd078bf3aef96f91bb7495040907b081eb367959a392b2a9396b7b79ae6b85a2d,0x606b39a7bb1a9bad28ffe73d9d13deeb189bad2e95af9d0e118aa4be7457cc68650afee98ccc3a9d6f59339ce73910712cb398274c646ebae90a72e855d27e57697ebaa4aba6313b7bce606a2b0dd37d8ffbaabede1d59cfd52175d105bac9ce1fb4f032beb184ef3d24e1b19cd42b9f4f5c6f91bba60c77009dfd017ace2f89f4e7397cd6f6f65cccd25e0992d0947df6896685fa49f39c8531dfcd6703ccf529b31c559cffc42f64851549b0eb78752175d105bff4e90adeedee416416416416f75bee4164164167fe4171e7527272727905c77f7470debac6705d539abaa6baa7a5c774a7ca7ca7ca7ca7ca7d10aa7da5c89c9f95e554fb4d2c52c6961a,0x690d874b75939dce08102042ac558ab1562ac558ab15648ab15680f880f880f880f8a2080bf848ab1562ad012ac5592a24a892a24a8b8f09788ab2455906845a49fd8f7e2be77c3ab36584f23d29e46cb15fd7e0201692d8d3ce72cd87763d2e49f669f469f269f069ee69ec68ca69ea69cf7ca7a1e724076cdacbe9c4f13e0bfbe9465c5c8092dd713ccf34696584f23f05cc3b7c807eab4db6fd57d4b2077d4fd4fd4fd57d57d54b0d6d2c35b8ef1de3bc778ef1de3bc76d7d57d8ef1dd8c63befb6ad50b17c17d63090b8ef4ba59c76075630e963cd0563cd63cdc9ca7572d11c63285b18f589b17032616f316e341faa8753b6edef39b7b81a631381ab7b,0x2220621e621e6d04aaed38fa7a161bc3786f0de1bc3786f0de416200668ec520b10033476286f0dec50de1bc3786f0de324f440e1807ddd10386021bc3786f0deeb0df461bc37e3ff7c74b1d2abaae86e190dec5fbb112b17841be327df1c9ed0b486e8c36310f4690dd186f0d68d8ac562b158ac562b168d8ac562b158ac562b158ac562b158ac562bae8d8ac562b158ac56265765ecbd21b486d21b486f5f4358ac51bd62eaaeaaa58ac562b146f58baabaaa962b169013a404e3e932c658cb19632c658cb196c7c7c7c7d202404e932d432c658cb196c748204e20432c919648258102040802520135699648cb04088d56809466733cfe0850ca60758643,0x404e9013ced1e1b86ab4203b0760ec1d83b0760ec1d83b0760ec1d83b0760ec1dc639e3e38cf9e90120274e8f0d670c0ef8681d83b0760eeaeabb88900901213463e7441de9077a2968a5a7afb9c199bc026c4026c5608a1ee222879bd62cdecdecde8c83f2fe5ece5762d108cef8602cbd97cdecdea66f5965f97404d790ccde0c1113])) (by decide +kernel)) (A (f7 n28d7_1 (G 2657 n28g (Y n28j 1854 4096 [0xff2890795118b50b17f0d1d8fb0158be8f9d25fca6b17e8100b47d2f780b93e2161b4d85368336734e509f610ac6b1fcbf97c70ff2fe5f2ef1c3f443f86f2fe5fcbf97d1f2fa3e5f4786c7f2fe5f1d615c9c86b0f443c3f47cbfb174786f2f9779779761f8f8f8f8f9768d9768d977e5fcbf0dc3797d109e36b4274f86e773bf7fdf1d2fdff7abb4b696d2da5b4b696d2da592d2da580b1016202c4058926201a5ac5a5b4b696d2c10204088c4f2371f62d2c96964ac5c7fef62013e5f4f97013407012a5bcbf3abfc7c7d35fd5d5768a5a330ba39f39f39f39f39f365f3e6cbd3f773e6cbe9cf9b2c5658ba174b42e7cd7f5fd5d574688d0ebcf9d23426007,0xc36750f9b0f9b4c0f0f9d6f8df19d5c931c83e1b0d0f1623a0b11d0588d328ce33940f8130d813026750f2686930787c37881e1e97130610f0f86d81e30c3681e8d56a355ace1ab1ef0119399939df19ffed79d805a5bc69e0290b6d8bc7534052549578860af3b21351343d9d777808057c6f8e0d86efedbfb56e8702a2a140510468a75ba139393939711fedc61a6481f802bc578af5e15e2bc0347001a3800d15e2bc578068af56c75610b3852bd78578af15e2bd5f80d15d80d1c2bfde976f3857eb846705c23382e09ae099c2bfafebf42504270afd700ce0b806705bf35bf33857f5fef4b909409610efaff3cff07fe8c6e69cb1b1a734fe725658ae92,0x37c422ce6f8d10c9e6df108b31284a34234def03ff139ec67e6776606667c6050c07edc705a1fb7c94ff25494025d235d235d43e35e3abdd6fb7578eaf00437d78d3ef10c15e3a430578e90c15e3aeef10bbc92aeee9a99730ce1690ee8e1255e1c32e4cccae599c1d2d99d3164be98b8e497e3925f25f25f4c57e3f1f85fad69bf16c8df8fc854fca62c9799325f4ac97ad89e3925eb606b60725f82fc7e2a23f24bd7e595afcad79bf0bf5ad32fd7e4bf00c900c93240ad85d03554f45747092af1b95cf3383ad38e909fb54b6a117a82517aa8bd4bd4a8e6a8c6bd4bd545eaa3398e4b92e971124b9b51ae35ea4a8b71a26770101ca6ef8cdceae41f0d0f,0x3378d455e4dbc9a15a935b0cd05b0ccf1419ad647f5ac8fea0cde371b8c78cde37196b4e73f4eb56369f4f50a828140020151a94e9e3e8b62dfd8b6f0bc273dae0cc82d8893fa73e8a21fa6c63e33631bea5b455ae6bf56e7eabbf55c899bf99996ccb621f52dbc37433733a854003c6bbbbbbbbbbbbac3bf5777ed4fd5ddddddddfb57b57b5366c330e7bbbbbba86ec53533f54d4cfd24fa2a4a9a706e4e0e8dc0d761b718e7d15368a9bc6e371b8dc6a2af26de4d6be3a719af4e6b5e1805af0e6a0b69a6439e82014173039b8665178da68a9b454de357f5fa53529b453f535fa9adaa7376d539ba66b5e1805af0e6a4d92326941d2837c6f8d6eb75b2727,0x277dbf4680bbe02dffafd6141d45474b51bd5eaf57a330ccd2cccbd1997abd199bfb079333bbc7ff667945b04510753773a78c8a667c866039186f3fec1bcd45474b51bd5eaf57a330ccd2cccbd1997abd6feccc079333bbc7ff667945b0787a883a9bb9d3c645333e43301c8c379ff60de66499257e66496018716cc8581e43c8790f21e6c0f21e43cf92cf4def0392d9cc9ed0d86992050c01ef4390b9b8aece1c85cae8d16e35e5af4bcd8a43eaf2dd795ef2b91337f3332d9979243e9fe44dd79baf4412b5db4caefafedf5fda9e5fdcdafedf5fdbebfbf056bc35d33c0f0f8416184b39d61a430dfcb96333f97287e596d31f8df046d3be33621d15368a,0x6827d04fa09f413eca232aca232aca232aca23284fa232a944654040808101020205146f0063266575f43194651946509f4465194cae398e595b2b582886a822cc6aa7eecf68d9ed1b3da367b4520904824120904824121a290482412090486881a206881a2067be0f552cad1594b29652ca594b2b07070704cbfec1480411a4344f8fe1aa08b31aadbeb3da367b46cf68d9ed14824120904824120904868a4120904868ec3a3b0e8ec3a3b0e7be0e8aca594b29652cac1c1c1c132ffb0520104690d13e3f89da83db5541c9d3133274c48ea0fa5d2c349e1a4e90012003ad2e974a03a01a60c2d2d9facfc61e7b7ce8a0f6d5da807e03f211869cfdc779a1,0x3fd4aa8623428683a4df6f8e43427cb0f9da96ba58067c324966158ef6d477d5badc729c168d4fc8060a67766067907028601f8fc275f90b3f1f8fc479f85b67ff93ffe5b46fc7e42cfc7e3f11e2bb3ffcae8e16858c9324b70ef62cc80790f360790f21e567a6f781c96ce07686c34c9028600b6ce1c85cb68c3c879b03c8790f3e50e15d9c2e5747b3cda8bf4cdab6797e1ecf2fa336ad2e961a4f0d27cf786e7bc374a8484848485f90bf7ef184848485f90bf1846121213265d01f7a3b4d09f003e005c065b8661007c324966158ef116757970ebf7413e827d04fa09f01b2036406c80d94548089f6515945651594427d1528995ac10188a373e33d8b85,0x3d7ff5d7ff4d0ae4542fc85fb6f8c2e33fa42fc85facba3a17e75984cbbc652ec5e9a367932cf0d51eb44288ecf59166ca794fe1ad129e53ca7f5f4d19aaebe6abaf9aad1a5695fd4afe80394fd1a5695fd4afe29f007092372fbc3ab27a175dce4050d78550bdc3a142f9a1520ea0e1b01eb00843284ee6b27ad621215caba3e4f033600dfbed0db7febf790bf59fbd7c727e4f82dfb478086c357e6c8b3014fdc7af1503af38ebc015a56959f92db3628b68fc2a5695a5695a567e4aecd8a2ba3f0a95a56958ba2ec9e67670d869a79a6f781d39fe436c8bb4534d329e2bd781d78193c5ab95e540fc07ea1c0af2b369fa9f85506418d10fb3c2e4fbe3fcb7,0x150b86f67229981ec345b0d12fdff570bfd7f5a5b28a815164221ceca29a2b2efc2b2eb2eba41a5d7d6230d9518d7c2d04fa09f413e827c06030180c06030180d146f404c64cca328ca328ca13e88ca32a86a1a868e639b288cab288cab288cab288ca13e88caa51195b86e1b84731cc73364c14664d37e459b4de2669ed3da7b4fb3da367b47fafebfafebaffebaffe9a15c8a85f90bf4fd985fd71885f90bf58f4742fceb30b8c65de329762e71a367932cf0d51eb44288ecf59166ca794fe1ad129e53ca7f5f1987a3355d7cd575f355a34ad2bfa95fc53e00fa34ad2bfa95fd00729f007092372f364c55264d37e459b4de260100acf68d9ed1febfafebfa,0x24edf1276daa1a4f0d27ffc9d2749cfe403f900fe49d3f900fe68050fe77190481f84e93a4008693b9eefc00fe4fe40a3f28fca3f09d7e13bf007e5003f9a1fcbf2c47a90a81968b0342bc8b0a4de81baffebaffe8040286f6485ed4])) (by decide +kernel)) (f7 n28d7_2 (G 2657 n28g (Y n28j 1854 4096 [0x19b0b937a161705454553056cf1678b131e1787c78e9fe3a7f8f13699e26c4f0c4f0c4f0fa7e89e344d1242cf6513509b650a88c78f1a3b2aada25cd95a3412739b15b36505c9f813934c9189b0100ab7ab7ab7abd6f56f56f685de56f56f5e00c0300806f1780378bc01a3f8fef2b7b65131eb657826145326f0022b8572f0ae4d8c19e2c6baef7d401b650370d0eb4da44e5cc9cf99cbcbcb9999a854140a0bc7fde3fe84bf87e8b62dfd25bc2f09cf6ae35ef5abd16c449fd39f0f2c3a56187a1e87961586bfafd26c936a85426ee29bb8bee9fb16feb8bc25e12e71934fd73d354c5339f22a6a6a8540e1385ffaeff5de893907f20fd4c3829d4c57178b,0x7466c09be18041a308c3c78780f0bc2f0bc2c46231189c3197a0065ccb997150303aab469a2caf4595f8d10246132a04cfd1320a44ed88599ebeb5e84548aa082984c99178ec5c9a3b4e9b9d6bceb375e6ebcdd701af0f402f15ef3c00c915e00c82d7de35ed7d5c9bab9570430c42cc9bde49bde62e7bcd74c48ac9ba08841936f77a20e620c73acea208794410e6df9baf3796bf8f02ba2ba204741013a5bcdbccd934d83dbd3d62c995f7a7ac5931221541603a66367a410fae1eedd1faefd2bef4f42f675d30d683401905afa35ed7c69ae91a6b35cd930c69934da61eb7a8291244edb5e045af36984c7a0d00d517aeedcc095bbde04c94018d7c585c,0x9e85f8e82fc62fc69898709c2989898992107362ea6abbef2aba2e86abb361e9898ffbcbfef299ef2abb37ef2ffbcbfef337e09b785e19b4c96de17842ed30de5321dbf0ee1de9f4fa7bd57bd5eaf52976a2f596f57a7ef41c4667778a9eb2fb60f0f6db1bd5ea97ad3c760e86f3fee1db516637bd6feef57abd13509b4f361726c2e3907f1b90c0b9263900308030cd8c230a60c230c80610088c320c6b44c0132d483958c230e8ad07801eb5a2072ea678b3c59e132cbff5e6c618073ac307d18145a0f939ba002187bd3207e297f5f5ad3a9ebc5fcf394eae5f7c1fa21fa21fa21fa32018402230c80610088c21e308c21e00c230c839e893004dc300f87,0x114c39b729b72720fd10fe183c3e6d303e6dcb449b449b4786ab43c3e3e532414e759d457cdc931cb443c3f478618746cd11874428b40a2d028b44c15e271389c4e1846028b4d1c0385178615c3a0ae18ae1cd930249934d8241cde9149aa150502837bbd323f5dff0ff8afe1c9c9f8b6fc5b8bbaf00804f0bc3c5b5ed78c49fae404c36a2f08a08a9e7369ffa0dc1b89c199dde21a0d60ddb0787b6c6c1bd2b83706f5c1b8377bf3a037e18afc3152c4b0d78d75e2f8971be25a60de80dc1bd01baf112c3a97c318de37406e4d37614d9e8f47aae995c4e0ec2b0a6c345846b263d1e83cf47a3d574c48b4f37d3931e9f263d1eb1bae995c1bd01ba0af13d54b,0x49e46e3d605809e279605816001605821e585b5cd6187a1e879615868abc9b7935c547136b1a4dac697d419ad647f5c5f5078dc6e371b4cde365ccb5a1cce5e5e5ccccd14ff9aff9a4bf85accd05acccf1419ad647f497f5066f1b8dc6e31e3378dc64c3d05c264ca03a62963d39391339134eb3ab94dceb36e41ee5a3eb01ee5a2b02f547afa17133ed829630fdb336861fbf7ce4e5f4067aa3d47f9bd500c1713342c2e7801a97a3c00d47be8d11a2343adafb76bdafc9f7c727b907804c1e4c04ea1e1e04d87cd80e41f0d0f8687c343e1a1e3082e30803080308030803087b1000f00611843c61185e1785e17851b8f2791b8fa0793c4f503c530c014c3,0x1394728e5209ca69ed3ce57189957074ce9c91422d7e03a79232f2f8d78ff1d5325ba1c9736f2dd795ef2be5ccdfccce592e6497f0beaae10ff1d334af8d78323aa6cee8767b75e574ad1efaab83a670f43dc67e9167110e29b796e7eabbf55e1e5871d61879c4b0b8887157fd732c1c7fc6b3e22cfacfacfacfadd67d67cb55f7f67c465b2b990cac796cac767d96cb071ff1b4f88d3ed3ed3ed3eb769f69f5e5799d3e20c595cc86563316563d3e31cb69fe876535fabc3944326cb65b2d9b7365b28b45c6714896b64896b665ad969e1876408a7fbc76b73b9dfbe3a5fbe3a5fbd5dfbe90810204080bfefe00f007803c24c4676cec27849e1785e17851b8f,0xb00530dc51a854140a00100a8d6a74f02d221116628b3146b85bb6bb051d2a2c014c37146bfafd26c936a85426eda67376d33fba48844598496612d3cefbb6bb839bc9d31470537ce30d1b55d306b1e534f346e286d068daa4f26b73d339dde94d4c2b915374536e8037439f7401ba28053746e34d4d20c8a41400540dd166e801cf4d4d4a6c8a9d85406d403746e80195bb80efb83bb9e997ece99cf9153530080540d8a411f7401ba005fc3ee281f5dfeafe1b715dd034494975369759757ecfe805b4c909dd25fc7322853fabd6fc3775eb7d9b381afd99d16950a81c270d4c2fe1be71eb3bf18998febbd4c6b3baf4b69ba8cb8b37174c8b8ea9a0a09ca,0x17d3e83678db9a6cda68da70da68da6cc14d367b8d3463ddf4fa0da61eba61df573c864c3f18d78722dd7461c068c3cd01806af0f2c2d906b0c3c0a87b71611eefa7d06db1cebb639beae790ce2100e45bae717d711e3d6db83b6e11f2e36fb62020d96cb65b2d96cb65b3b5b2d9c7961dbf7d5b88841b1768186cd3eeaeeacb6cc36cb34c3b2b33eb4bf4bf4bf4bf4bf4bf4bf4bf4bf4bee443e6ca343eb9015726e21f3649d76c93f6c860ac203ddf4fa0ddb83916eb82b3a0aceabcd752d39ec78288dcb84361be35c28b75cd4a7420f1221108af30916eeb4425ba58f0511b8457f5fa5352b8516eb9b40e6eda073749108842445256ed35c418289cf51,0xa440a40a40b8240b4205205483f1dd24eb4ba205205a102ba4a719c6710f4ef34b4a9e1902d2678e148f68ee81c72e57959bcb1caf2bcb1cb02d42d5387e5852337df3522352dea20158bf955213da29a699d599ef2c72c1e80b88075c67d26a40774544b3b19128c09863cbb0ec0d120ec60ddc12978ea4e5ad526c78288dcb8516eb82b5086a83aed506475a4422080f7])) (by decide +kernel)))) (A (A (f7 n28d7_3 (G 2657 n28g (Y n28j 1854 4096 [0x1dae3ed63e44f4b6b56ed76bb548f3f6b3d494f50145b5a20949eaa4f54f54076bb501510d50ce7aa7aa93d544b89736a4b95c12fb5a03ed54b12fcec7c7484f0be13eb6988e909e25e25e25e25e25f1c897c737c56da12f8e5d636a60788fba2b1f8a0517397ec4bee144bc4be02040401a13549312f12f9a2897f11ea8b910f8f8a87d725c97221f21f3ad2e942b3a0ad447223ba0ad016b602d6e97efefa15909085aeb4ba527744fc6d2e95cb443ccb9c742fdf01fa7ee684c9a6326ce8e043b1814baeb003db6e9b509f4b82ea9a5a1c29d1c13a8573a694574aa726fee9a61d0aba4fcaed2941dd29c1b16ea9340686158c1c64aef8503750e06eadd64,0xd112e7907e28bc5178a2f1444b995e0cab83dc1ee0fe203e203e288f1cfc1e31c07c5178f1e2024bdc1d1ae0e8d707a2e77380fdff7fdc2040810202e9656cad95b2b656cad95b2b75152cad9592cad95bc01e00f007801189e46e3c0f0971e97ef95b2b656a656cad11a7ca848fc47a09f413e827d04f80c06030180c06030132808089f0102880a202880a20203454028b70dc370dc370dc195c730180c82030190406032080c06406550080c044f02396571cf5f436d54b6d680fb5da95c12fb5ed8daa5b5da89fb513cfaa393ea8e74aaf9d9b5028b6be36b45ce5c39f51ec1f51f578dac076bb5b36a02af1aae99f51f52ae19f5091fd47a8da92fb5c7,0x10f630fe48e297f40f3cb5a792d1743ac91c9a83fdbe7acb578bcd0c61e38529846130e9c91f98b2786f27eb317f8ae855d50aea3bf6d30e1b3b97f6d7315fec366ffda4d44b196478dbbad100511b8406c364b23e1af30cc24018408367194fb02620c92bf594d052c251a4e8414670c03ccfa02259a1793e963ec055d100a9cc2f19e36eeb4401446e3e8210e2226ee2488a2292031cf7fc5d380c2a7e66254d0e4956173b6ff8b5dc94d13daed5bbb5da100511b8476bb40607bbea2e9c135fbcedc787aec7cb4361bfa452948ae457f6c167ed3423d79d1930c145117d711c64b92efd66d692e4b9e51b5a7946d69e5192e4b92e4bf825fc12ed8f24fc78,0x70688843519edc1a21a84da80da80c869f369e38d5ebce415d9c00a207bc5d3629078dbbadaa4420860313273e648ab3330bfea901b7f82881ee1b8bada26da2678dbbadaa442086030b0e95848aab091444afce08ba78dbbad0eda8a5da202020706ae91e083c6ddd6d52210431132f06aa8f78bb5665b78eabe8e0cb990ad8febe585bfe302232731464cb402d00230670033a624fe8a7c00f803c1ec646436185af3118ce806e287e7312687c64a8da7632361cbc1a359b0c2d798be27da8addb4bc476daf71b67b6abb7b9b6512dec64d44d4824d55a09ab167935cc8edbb68c5f32315260eba289f7d82955c8e14ab0076276157f357e392ceb4beb875,0x1a6af3c1fb4f69f4f3da472726826e3672776a2b5314b570dee6d944b7b19411f697adf47da0e5e91aba88772f371937de4ca2cd2713a84ea0afd15ad04e271389dbd4832f875a90650455049de627151689586ce60b5704edeb2aec990e9118ae626f238c9bf945de8ff1d71fd3538f19beb599ba47fcc3ffaffd603fc6a23fa6a71e338bd6682a2a2bf682ac1a670c1a671cc54832f27eb1d9a419742aea85751de8c526cf9f78a5d23f31593fd86cd93fd20cbeff26c2a6ce895343a1518fe99da99da1a5e3b333b234bc75e6d8ec4ccaf097a88ebccec0d4b7a8f324b5125e5c52f138427d90ebccebcf643ae3fe3cbb7456a43207bc5d3c706b06a6e0d7d,0xbea7db59231c88bebdb008640f16080d4faba887803360a3eda22ed7d23aea7f5e3ab3174e03c6ddd6876df6f78b3442d4b344308ff44028ff441f64eb88451eb886aea22ca09a29578be47cb881b39e28a26930c3a1e20370ee596a56732a52725bae3af3297617ce5769aa577cf1c53553550e257657681f87e1f87e1f87e1f87e1f87e1f87e1f87e4e271389c4e271389c4e38271389c4e2707e4e271389cf87e1f87ef87e1f87f97287e1f87e1f9389c4e271389d2bb4d43fe74d52bb2bb2bb4d54d493d27a4f49e709c3e7bcf79ef3de783f2707fe7bcf1049ca518ff9bff193abec9cffa7945ca2f9ef3d28a7430ff27431f43fa180fedf4caef9e1ff3,0x10edb6b0e031d7361e6ea966c891ca94b8bf554bf738b2ba71c5d81aefa2b9295469d4ae359470e0e6836cb65ae470eb865b7086c37c6b8516ebbeb5c3ebae0832116ebc3d7104452054bb757510ec146014d45835cd70b45a2d6b85a1db6d7b7db05ed9bb403b7eedfbb5f50df44c4128f5c4015830831b7720ec75db3424d3d153d7fe4])) (by decide +kernel)) (f7 n28d7_4 (G 2657 n28g (Y n28j 1854 4096 [0x27ce68f669591e8d1e4e7e418a0c53e2d5168f88ee602e2b48dfbad37523a9a3a1a3999f0198f84e9aa6a7c272727738e7304f87c3e25999f0a8ee71ce1f09f67938315354d4f89626962747387cd9ee71310f67e949c9d015015354054d7a8e9acd405d2a02a02e0a12028b5690c12d7e42986687f65c13e3405405e8101419a6cbde965ee5ecc297b16a5e1ad22c69d2e8ff820805734bdcbdd25ee12a7a02e2025b9f984ee8f812b2f75475ad3b1f32072c697b2a3e9d356a3e3158feb87bd141cfa0dc899c5d352dac3a2e0e09613eb938a78e22f29668762cc79908ae587418253af6e0b8fd89446bc1db6d61ded82df53b16473c7b0eca5fb0046644b8,0x2d6f6f19264fcc01d89cc9843c21cda8c936a32771f98f98324c9325048d044d01ce0b0d2b325040c040f3f98f98f9840e340d3a5fe628019280a680a680a664808167048147a5e908dd4dd4134bd2c2696dd5fb4bfc907e96b586b567a5e94b92ed2d6a8e096a4d6a0dba9ba9ba8f80d95ad41b75241169cd69cd69cc3d25a6349b36d2e0bad28a9c26e9c13aa7e75fa9f9d7e4dc37f75fbce855d27e57695314dd26d98732f8685090ba8fbea8eea1c8dd5bac9a7d3cd458e57954584580f28b1a7d3a601a96f50c7d2f7a74463da29a69a5f19ea2c22c1e80b88097a6c301cc68f876372bcad8d7c5ae5795b1ac63e1f2c6464361847d346c347c33e83,0x43b6c51c5136fb62021abbb62e9c078dbbad0eda14781b3dbed88365b220d96c96d365b2d99ad95e335a3b65b2bbc7f7117607eaf11fd16b67e8b5784c561b33475de3eb85dd3c43c5d380f1b775a1db6d4be47dbedcdda202104c6aa56cb731b658f9a3d7c43b5c365b36e6cb658f96cb5b2d9a3648968e1c8e43f21d0790ff790f8b338cd7325104c93741325bb21eba27ccc87643c316b9da9c5f6a213146315c4e8968eade6adc7e63f61db6eb4beb106735b2f498c67e258b598bf59c67ef317ed11dd7da0afd742bf53f2bbed35beaf3992fecd1d98a32bca632447245b75926ea27a95d2420a241ebd464b6d8264b7e835327d300b47d9798f9398603,0xdea3b782e3783a86180e63e5664992810707a66499264b432064993b8f9192649925a465a2680e65a0084399343269758ab552e02029a0298059a704598688e7641d9cd44634b4e7ec685e8a8685e88e6633490e85e85e85e85e487243ee37b0487453383e342f090766ced1ba56121c90e1c68742a30e24ad77d854e9d34395c05cdc4adbbc6abbe62e426f8f78bafcb5f7d53aefefdc88df7d1c063bff9c39f4087e7021c10e0738016a043e9723f6316a08ced1ba56021c10fa5c8fd0d2e41681b2d96cb65b2d9681b38b4a2651cc864326aeb66bef4adb2d65abf0283f5a0681a0681a068105a0fad06f76a51e080f6dcf1010d5ddb174e03c66b41f5a0,0x1418853b744e592c97f0ccbc9a36a360ba8175057efea7e1515150b8e02e38662a47f8cfd63a348ff623375f45455d50553f2b8e29ad4cb99625399cb1be3cb1bd3998d3362731be6253a25f520fcc2ea05d46263840342fc85fa114e108d0896614209a105d09061721213fd09fe847ac89693e174611846121216b2165bfd894e67e1428433fb088708e6cc564bca6c86523fd88cc916dd6445134503bc2f042f42fbc113cd138ef044d3410f43d8761b2f0c822698769a96f5125bccd86f05c6f027084fb22269a269ec8ea1860398f95e9f4e1ec707c7a587a1de1780c2de12977abc2f0bc371b34f7a0f37abd5eaf0dfd8769a96f5125bcc0344269e3b7a,0x5470ce8f80b9a068b25a134dd6d1d8be140c9f9580574c81c2727e549f4c2d0a66a36709669e67495f334b7cc9600b2d36dd8280e977a7787e0e77977814bbdb93bc93d27a4f49ea05039672ce59cb396b2cf859672ce5a120c02e587f0e648c7e0e118df07057c07e8dae72ce5b6a68da9a36d964d165841346d1f93dabbce587e0e779cb59669ed3e8e5a11cdf0a1826d325be1379bb65b2d96cc229805b2f83e0d7365b21cd95238186c883676880ac36690887092788772b3158843380136f93158842363d10faba2af83e147c3ed05457ebe0f83e0f86f523fc9dd6a47fd1068f23c8836ef87d44f99f07c126ce895264bfb0926f86f5957648c548c87,0x300b9a09db17d8d52e803477d8d3cae943e43ed3caf2bcaf2bcaf2bca9f61dd14faccfa8cfa4cfa0cf9cee60c14cf94cf90f20e2a47caf2a2a6602e201f199f19e9723e233e133e033df37298ce1904c61f7746ce19f0e631618c18c49599e8e8e2b0600ab9d5a970558c548cc60c6054cec5c6cdc5f863160c998aa9ba81543e56a4e64ebad293c2919389f09f09f3256689f6944f84f89d0c1138084c20d093e5c13e313e13edc4ef84f9494e6326dcc5990b98b9851f3ba29f59b179f498060a6b4a6b4879071523b98b98153301710371b2e61a180aea068bcae6b17e958bd8bd47cc9f963950ac159d7f041b4763e73317b17d18be13ccf405c40d1a62f,0x9ad1f5cef96f9da6de6330fd2535fa86e387c373b3793a6283167ebc74515faefbc642469e4e260462cfd78e8a2bf5c55fd9b4d9410af983838565b4382065cd0ddd24b4738c738d0504c6d0e71a094128245e4d00e39a71455229336095c5d8c730c72ceff6827e441395048e49fc983b1e61d27c7489c9d489d4bffffc9dffc213940a18e4eb446b4264eb406feb3e65fc2a854fcffcbf2ffff49678d678d22727084efc544277e241e92351e961a4868b4])) (by decide +kernel))) (A (f7 n28d7_5 (G 2657 n28g (Y n28j 1854 4096 [0xe9b6d418d69414f4f5fd7f80b9ca821a72ba1742e85d0ba3895d1c4d218cd74101e6ae84601180e72e85d1e6281993b63e425d1a5cb4ad69e8f9744321fd54329e975235a5d697527d27d364fa4fa4f9900d900e8e9900e717538ba9c64fa4f9d42e9bc2c9f6972d2c7e7a47631d8f8e4f98b0c1c725be823a72ee18013b87961d2b0c3c0a87b7161afebf49b24daa150a38a8e29ba566125984b4f39cb690ce210879fa8583585fa715429f4916214c14a489b843253529b37714ddc42d229222926b85a1db7dbf6e6ed1087ad6db06b082dc4c7cb4916bb6a1d5f6e1e5874ac30f02a1edc586bfafd29a95c28b75ce2a38a6e92125984adda6e790ce210,0x23773593a8723dea5670b66854a4fae32071d4381e9ef9faa03afd86c385a3c05cd04ef2f7685d32f13869300b2d36d8106a7a48bc8beae22f22f4820446e8dd1ba3746e8dd1ba37491ba37488bc8bc0fdff708ceff746e8dd1ba3746e8dc022f22f90482c676ced1bd11ba3746e8dd2dc43f7122f22f4eb3ba29f59e5e596303c2f097e5654e605943feafeafea3dfea3d9bfd5b8a3252046c82301e1785fd5fd5b8c02ba82f13e5767f53413b0c8bf4917a761a759e94ea3c7afebfa3e1fbce5c5a5c49ce5ecbd97b2f65ee272f71348663cbc4079b979192d2023392301cecbd97a017341789c96dfbcbda5cb4a761917e9c7c051fbe765e8673faa86a3,0x187961d2b0c3d0f43cb0ac35fd7e955da40402a38beb8a848b47171a0294052d3ce72fbfbeb89090b4b943cb0e95861e87a1e58561afebf4a6a570a2dd73888714dc89bb8a6e92120f4adda6b91e3eb8b4d7eb9df2df2e9274bfc741043f181f5354d350d34cd348d344f18a9a0699e7fceb8204ce3a3e41ba3d747ae8f74a8c02301a5d2f99df24ed330dd7d424216a999a991a989a981a979a8d9a971a969ff06ec40a586e8f5d1ed21c4dd1ee9518046034ba530c3cd0df325aef9d3eb1c3b1a8a9a8a1a899a8919e09a889a881a879d7ea1c79cb7ca735f80a9c4fde2690da7420380b4fd4601180d3ce72f306ec9da869fdd28485a5cb7a659c2e1a14c63,0x465fe48a896b63abedb5f98722dd70f5508a854140a0715269cfaed7a71046bb461c8b75c3d5422a15050283894ff6cd39f5d760e204d8f6719225b2d9b86edc8921124225275b1ab731ad23541c38d4da0dfe3541b3df8ad144e7ca1f2358d635675235019d1ab3b71738039c41a30a03a1c18efcc4668dc8aa562ace8fa33a3db500a76a23cdfa3c011e18a3c011e500a23c011e008f002d0dcd8ce95c8280519f70670195b3d00479623c00c77e8107bf314adb90100a990b485e3bc19bc19a713c4b395c32cf35d23c011e00c2c787567fa07d65da5d616343aa041b1f2da8540e1387894fc8b730b1c3f99349b3900c06d717b5dc38f597ace06df6689,0x174c5c70f06c5a611273559d3161e79fe2ea1ff2dd640113cd014701ccc3f54d3314cfd005a136c6d64dac381f3f4e703e73bf40149b320d06864320d07358d042b109a007dad1be7331377600f9760030dc601b9510c7accb68cb246ada4327acb5a76bf3d3ad58da7d38080548d8a4309808054717d71509169e38cd84746c23a35e9c421fd16fefbf909085b9732bb473397979733320201532fa90c0778ffbc7fd389e2496577c334f174bb2745d93a2ec1c419fd16fefa4bd67f8b65ad4e6c78288dcb84361be35c28b75ce29b9078b531d76a6322ddd691088200a5244dc21a6f366f3684ba12c5b30d261a35c2d0edbedfb6d9da2196ff274399f858f,0x335c88aae453e9af5cf2188a102ac3daaba3ef8bc17b7b240a13ba477e128584a10c0ca3aa3a4fe89fd17e8fe8ebf26bf278a5428453844342eda195f635f635f7386673a15358e7a673bba15339ec8d53998a6998a6998b3b343b5921607ce703e7381f594d4cd06834322683432163410a990ac3d493d77b109ce8561856184d04268216b3141eb3bc219eb325f6377d68423eda9a3b9e980fa99cf916b216b535346a1ccc3a9adb007db0a9b10758623c85990b2e54439a4b109dd0ae53d1f3cd160186a3a661e90ce657d4b7592104c224e422aacc5a755822aac9ce978cc5869ce973cbafe7f1d2ea1bace5d6953fa3aa27ee93f752aa0fcdd7d8693,0xb399cce673399cce6700e700738ce73936e7240e7003873915ee06dcd9b6cacdb673553386c4f3437162e9e619b3680fae5a2e5a71c5b4c714e1e0fea9d730a2356dac0b0517251600a61b8a25765765765769364abef4adafc0d71da39b8ed1a0b9190c84557229226bd73c8622ae78f19ed57968bd22f0cc8d4fed06433fdd0c0591ed53d1f1676c0d4cceef19fdfc97db04af7abd5eaf4ee6a5e9e5e282b846ae11ab87e1ef4b82e0b865522c1db190edeaf4b86fec7ccd827ca895cffda3b4499ede9903f43ad7a1896b4c1b1e0a2372e10d86f8d70a2dd7461ce083c661af30be9af5cf21a611096b931e0a2372e12bb20aedf41f70a2dd734e9fb969d3,0x33619a73619a7438a1c5130e0f961f2c0cc336e2b6c7c00f9a34673399cce673399cce67519cce])) (by decide +kernel)) (f7 n28d7_6 (G 2657 n28g (Y n28j 1854 4096 [0x1262d098ad5c75e6c409e2cedae0b820ae006a667778cfefe4bed83c3ebae1f22e17abd5eaf5f875c2f4ee6a5e9e5e39570dfda9160ed8c876f57a72037937a9f35cae7fed1da24cf4dd3bd322b91d787f370c36d37359419f960d17bcbd2833a4dc5e9d364d369fc5c9a9d43d1c51b0ae88aa61c27e5715c5715c5715c5750ae2b8710cf5f4e0e3f0afe38fc70386699f4e054e13fe313f9b8bcd930e19934d9345d33898bf127a69ed3d05d6d3da7d0a1690f06b22c8b22c8b22c85715dfba9fe91d0a120e11cd0a48ff619beac9c603098301ed322258288ec1a8b00530dc51debb6edb676f7a56d7e06bd96a245f4c864986bcc29135eb9e434c29a36dcf,0xec1b06c1b06c138ec138e38ee8eee38409a75ef5ef4d6d4e338ce338ce3b05360d8360d835ece1af63bba47775ec774e1af7af78edd63b1dd1dde74e3a671d2a87543a0aa1d50ea87d8360d8360eddeddeddd834ec00a5fd10fc7a88c47d2a16a875783cd150b0fc7dc57d7a63e8eaec7b0ad1df8a64d38b62c6422ab9155ebfafd26a2b5166d516a8a91926ef4adafc0d76c039bb601811ebcdd35dae4c0245006b94219419bc86dc7b540187c3886387b33fda792a2d0c43cb0b92c30f43d0f2c2b095d95d95d95da4d92ae455722abbb7bd2b6bf035dc55dc537af377120b957d35dc2fa4575ad606da6fbd4f9ae573e4a3b44cfeef797b374ef4adafc0d7,0xe5e5e5ccccef5db76db3b730d7986bbb7bd7fd77fd74768ec97e6f8507adeb4c8e17d987ad852d1614b45673399cce673399ccea46b48d690a8546ace4193670a8af882f82f82f673399cce67339b46bb0d3b46bb0f8d87c33a150af163399cce6733b61f1b0f882fdc20be14cae0bcc77e6233bd6e7164aebd3b4ed3b4ed3b4ed3b4ed3b4a769da769ddeb3a3ebb3a3d0455069da769da769da74b4372f5674adeafbd5f7abf4ed3b4ed3b4ea3df6731dfa531efcc52b6e77a8291244edd3b5e9daeedef466b8cd74768ed9fcc32ce64a77ebf5eb457d7b1dd1dd4b5ec7775ef60d7b1ddd7b4a719c6719c6719c6719c6719c6719c6719c760d8360d81254d3,0x181a0675454b36cebb769d9d52150a749f9981a7eb1670340cb1674a215a2a2c51c2a14b1477c54fcae2b9d0aba853eb0a819628e068540cfac2a15c4bebc4c0d032c8b215c5700952cd07b75d00a8d7d57cebb77b768e93f3303a0508070a52fbfa38c636d2c9bd274d270f7b249b32a2b249a3429326866e83374146a46a44a4c1a25260d25cd1ab7bbdab88493ae8c5325ca46a4aa3d677495349438629908f4c180ebb5e2a2d7e30c8d6078b62c64986bcc35f7b6eb736af366f5e69926ef4adafc0d7262d2bb5c1d79b10475dae4c0330806b991adcf16c58c9bd76ddb6cedcc35e61aeedef4adafc0d74768ee30fe6a245d6f5ae17d987adcb9948e399,0x1853eafabeb0a81a149fbeb033eafa95c5715c5715c5715d4])) (by decide +kernel)))))
  have e7 : 412 = n28d7.length:=by decide +kernel
  have f8:=S n28cfg (nx:=n28x7) q7 e7 rfl
  have q8 : L n28T 8 n28d8:=(A (A (f8 n28d8_0 (G 2657 n28g (Y n28j 1854 4096 [0x768076b3edfacf976d65c9101083a38083daeb0c146c4edb58aec146abff3d6512b9fe7ed0a6d0e68140aaad640b441b429a05a1cfef56205a40b73f22c3ec8bcff588bd640b429b429eb539be2f05edeeff66d426b240b2b7bcfb1fc7f1ffdbc7f908784b09428171e361134087074b45b9fe7e45916d9844d844db6b356795ebf5bcad616d5df1782f73be12c250cd9bcde6b240b215fa6b359afed1fe424fd71d3d66ad2dcfc8bd677b7079df3f22cde0c8bcfc159fee11750a8281408140a05028115401d6daaa6d551ae40edd6226b6d10df1782f6d43c2584ed49db376e9dbadb6df4ed5ef1620ffdb9feb1bc19168101535bcfa5572ada9312e76e89,0x1fb2b078b4a9d7695322ddd6bac076d6933f6ed63db101010358f6c417aa7f5b1fd738a98f76933a2839c54df4eb01b8e630eed3499dafb5d588ed3ac02fb4e2a737b4789c54fb40b6f4160e05ab82c402d6b082e2a60b4d05ad61c44cbec16ed34b1c749873ac27d901b0df68872fed5705816b876daf6fb60bdb3768076f6b6fded36d1b8a1e4c6eee4c6d83e32529eec7dcb5d603ae196dc21b0df1ae145baeed67df6a698282d5c1622dd6b15da58d8f712396d5107c8b12db475c92a4782b0517585160d735c2d168b5ae16876db5edf6c17b66ed00eded6dfbdab587113da0b7e80584014c37145b35cdb585bacf2bd7eb795b6c4876ddfedf6cc76cd,0x45bfbefe42d616ef8bc17b9df096128527ebae73a642ab590b5926b5be9fb6dd51f74bffee7e814091681562b6562b671b3d66adace307ac811ff562eb7ade57ade538e1ab1450fad7bbac28771b3fae0b5f7f75bed5fb55c60feeb7d16ef8bc17b7a440a0527e9eb2d643c2584a175379bba4881a6b7d642bf513e6fb47ffd0555219828b789a8b0abb843005ae6c016cd77d16eb7dd6168b7d6f2bd6f29ae16b791edb58b13b5bc4f68832bb69b6af71deb03bb5cfb43368076bbedfaef976e38b9106e7310cff59c60c8b40c739aaa6adad10adf760bb73efeb2d67764eeca25cedd12de26c1448b13b595c7112d696363c1446e5c21b0df1ae145bae958,0x3eb40a050281bdd6fb40a07d7adbdde990beeb8b5c2aee17df5ef498898e76131e3084b9fa82e4e4836febfabde2fd7eb648164a7aec1447c8d45802986e28805ae6b9b005b7d168b4ff7f4ff62df5fafd7ebf5fafd7eb00fafefaf7bb6e7fe8b9e44227af6ef52622636d7098f18da5ced41dae5b62fb7ec5f1abd7b54fb5828b859a8b00530dc5100b5cd73600b6fa2d16b851fd70a316fafd7ebf5fafd7ebf5807d7f7d7bddb73f776b8810c437af7a931131b6b84c78c6d2e76a0ed72da036dfbb6dfd7b54fb73f22d824c8bcff3fcfc8b22e390d828df43049d97de8f2f08540a0502811ff885408075b343cacd0f2982ce7fd02c147f5824fe9e2305,0x688f23c8f23c96e21fb8d141e3844204104fde2e0964842ea479247bf74601180fdffffdedee069938e06adeedeedee06a06a418d93cdd6947ed938dd6958692fb4bd9d13e739ce739ce739ce739cd42942e739cbace7b79adede6b74ad7ceac6339ce72faf426c46c3a2bec85ce58d0eaf9fdd31998750753adf04e98c8dd75d75d2110081d272e997419cbace526736fa5d5b754697eba86e3759f916546645e7f9fe7e45917200654a61b05467eb090bdf617c8140a050281f0f2bc3ca1f938be40fdd6fbe05bbe2f05ee77c2584a149fb379d341a9028eedf4fd5ef17f74a9d27af3f22d294c8bcff3fcfc8b22e162162162162161b42c36f5fafd7eb858,0x105c1705c1705c1705c20408101750b305f1562ac558ab1562ac558a9428c17c540ba58ab1578a2f145e28bc51661c17f00b82e0b82e0b82e97808128b155162ac558ab1563a5035140c128aae855142825118c982e902e8c0bae20b82e0b82fc784bc4a0e692839a0d4a8b1c5173d2a2e78e28c9e38a306a2e75fd7e9764bb36eb6eb6eb6eb6efe0dbbf853869b77f0d2dba0ba40ba5ce6dd6ddb3f59f9d7dd2e909b774b963c1739ff4fd1e21cf4fed3fa244e238f4fed3f8a0fa49ecd314f4dbf3adbaa39cd30e835d21ae908111a8c350d524791e4791e4791e4791e491e4792676cec350d4008ceff74791e4791e4791e0241623c1a86b633b4693491e,0x15bb348204de9721282dd1a1de112e2825dfc5b732814125b634b92e4bf9fcfe7f3f9fcfe7f12fe7f1228140225c972410204fe7f3f9fcfe7f31ca050c7d29725da4204fe53f9fcfe7f12081e10d08c220c1040102eff12fe04464919209f9209625f924b8a1a4a09725c97140a15fd7ec3497ce92ab9d7f3f9fcfe7f3f9fcfe50e17f9fc9bfc0f483d2e77f3f823565f5b1b0ab0bfcd2e4ff38fa750fce4e5397420d2177f9ceaa34fdd30ec7cec7d330b22a6968a52327a2d0a968a4fbba365ecbd97b2f65ecbd97b2f75b2f65e460f1f1c668c6179c3347d7da297eea5a365fa16cbd97b2f65f1d2c74aaeab91971bad97bad97d18de4baabb792e773817,0x9431e0b1d208e10e90266290068fe78e023f1a3f181fb71fd20274b4e94f01e9c9d2676907df7c77c85a41e90ded0d6d8edbfb6f7fad9ddc34eee1a777bceee1a777486d0eee1a37cfcbe2fc483bf37bf2b6fc86f67e521a77670776fca3f28fc157e537bf2b6fc86f67e521a77743bb7e17e5f97f29a74430d422b0de2ab66946ff486f5e1447d78511d21b8347e521b30360afe7e60d1f94869a41d057f3f34a5da4a097085e3f3b06e0dc1b83706e0dc1b834414a020a9082a5c20a9082e0dc1b83441706e3940a18fa52e4bb4e0da60dc1b83706841050f105482808137a5dbd24b92c1a960d4841441520810221282148a092de9845bc3496f0d25bb3,0x24e4e129ffd3ffffd20f491a8c9d227489d22749d43affe933bfde1513c2a27fdc204c7c7c7c7cb3f13cb3f13c7798c7c77987980dd281431df8f318f3ae7506ebd15fc3749c21397ef30f305f84c7ab59c9d523f83284fb1e3e3a182c7c73f233f133f03cb3ef33ee3c7b0f20cf20ecfcd0fd824e963a542261ba4f82913e3a44fb3d2d9e1215048550a89c9c252153f21542a483f1ca05027275a235a13275a037f59f32fe90a9f90a8bf2fe152412ad6703d25ad3489d2d3a44e96cfd9f3c870a820408109f052ffc9fffc7c7c7c73184398c21f1f3ab1f1f3ab3a8a18e500dd1beceac79d5e6037690eff48727084e5f97f9d59d54cea1d82fd267122e23,0xc9525161e4a92b1e4a92b2e1432e1c32e1c32e1c32e639c31f2e1c32e495254959724ac7281431d6f9f428d4ec3aafdd49521725495254958e70cb93ae5c3863e3a1284163940e1d9d21281a89a1ed8e7075d7f5ca35c93c75c93382e41ae419c31ce18e70c7088a01163e3e0d084fbfb045bc22ec4e1405014050140501405014050140501405014051c0a50e054b81422e054b817b25db8152e050a0280a381428c7281431dfe422089fe49eb64e1436c050140501463a5c0b3af02a44e84a084a091a29f627ed8e4eb3278eb32692cc1acc1a44e913a44f8e91393a913a13ff09ffffe4e50286393ad11ad0993ad01bfacf997f4ffc9fff2fcbfffd26712,0x1ab51aad6712e42a1435c6ad2692b49f8482641208e5378f373ab907a41e94ea1f361f36981e1f02604c0981302604c098121f02604d5ace338ce338d0a955ace338ce4df4096719c67275c7c79d5c931c83c207c093881302604c09ab46bcead9d43c992260f0f4b881e1e971306b8c6b4c3c6b4d9c46ab51aad673f0787a5607fe4b4efd3bf1f484098e96f4b7bf8427a13d09cbf2fcbf2fcbf2fdfead2fcded237b48def79bda46f690437b48ded237b4b1f1f1f1f4bfe90810549c9e46a810dec3cded2c748263a412b6137bfa317f5697e11678cded678cdec24f21a4110ea90435637f10bc7afca0702863ba380fdf6758e70ecea4a92a4a92a4a92a4a,0x1f92ffc97edd5cb3fd7c8ad15c928d8f24c396bc920361b1922bf1643b9054e7f5f219e95a2bad69c96ef1306ef8e1114022c7c7ad943b1404a27ec11045d89c4a1284a1284a1284a1284a12bb0942563940a0d6e9088226b49eb75b271284a1284a1284ac7281431dfe422089fe49eb64e252ec094250942563b5b8f3ae3b5a68464ea58a1ea022fe694e7b1399f993d5a4e9702233e3281e89425094250947a25244e8d8e8c4e935bf89ecc7b09ff63e985698563e96719c6719c670204ec942928542a1412ad56c3ab49512a2544a89512a2544a95acead25556a44a89563e3e3e3e98542b4f6c55ace33810212aa12a2544a89563a5032503241388119c46,0x1318c625bdc95f7af81ff03e6365de4bc7be84bf977efefdfcb6b7e8a7d69f213bf2137be5503a81dfcbcb9698cfbd4c6677c8d0392f998a6ad5ae69298c4afd3b7f2e5cbbc978f7d09bddb97ed6fd14fad3f7be546d1b7c84efc84e5e5e81f7f19cf9cf9cf89482573e73eb739f39f5e57dfbfdefe4bbf2573e25237b9f3fbf91bc54590c11032f248424e212064361b471964c8af1fc7e4309decb46418efcc46439b963d2b211e8f47a3d1e8f47fc9dffc97fe498fc97fe4e57afc97fe4b3a3fe4b39686e5f674adfcb951e8fcbf25ff92fdef956395b3f9527f2b3becf9637e4c6fc9caef94c77e607df98a56dc8f77d3e836335cd72ce32cf420659eb9,0x3548cbaa7bd99baf375e88256bb6995fc14ee9dd3ba774ee94ee9db0cc3781ceb0cc330cc32fdf81cef832e553c98fe5cbe06aaf039d6184b30d4c06f933e4cfe58cd95b3f943dfcb4ee37c11be0a773c7cdb96e6d32bcdd738412b5db4caec330de073ac330cc330de0a774ee9dd3b38f053ba76bf6e769dd3ba76f989f3129e314d989f313e6273ac309661bc0d55e0a5237c99f267f2c66cad9fca1efe59e3e6dd3b8df046f829dcb699bc8de4526dac36fe430b5b0a104b56c2f8c26d7cbf5f2fd7cefaf97ebe72bd6be5faf97ebe5fcb9495fdfcb96af792e5af97ebe5fcb948bf972d32c6cf3c04af92919291bfbdfe5bc6677c8d0392f9be96ad736f7,0x4a60e06e43797964767b3d9ecf67b3d9ecf5deffaec17d7797d76475d9241a09239f5dcdebbb3767aeecc0b6e6cc465e5bebc119bd9ece6bd7647aefc5ee0b33bbfde396ce412fc10da6a442535b100ea766ecf64c8b667ebc6f5dc6f5dbe405d982c948dc65a01f7ef9f97bfcb298228dc86f2f2c8b3767b3d9a767b3d9ecb68dfb682b5b465b6821b451068da26b68b3765b4598898b7f6620c596629a62a18bb3d9a786d070da0c57bdaf8637fd07cb672097e086d3522129ad88b352ccfd78d6d11ada1f20ac8cc5e0225bcb2b133122d6623b36eec988c4b55ed7bfcb20c4620d86ecdd9a5988b3576d0da083111966205eff2c8f12d0d86ecc457c788,0xccc2ea33310a24795bbc88515151519931225a1b0dac7ca8b121635ddcbb920c665448519931dcb25a1b0dac487f1bbfb932fee1ef928a8f9697a5f94ca8cca8a8a8a8a8ac52b21474b519be5e4a2ee5dcd26666a96919689d52d0a34528e96a2b1517ede6de5f2cd3822cc356a56a314ac82d00b56a2d0cb87bf8c67c67c67c6e20dc67c67d6e33e33ebcafbe677bf9ba64dc67c6e23799f3f91bc87f5e2a2c860887fb38c9084714243fc361b99ecb4645bd7223f8fe3f96f09decb26465cc95a1cce582b2f72647bbe9f41b7ddf7f87e17dfff75fff645b9f7da4312c40b28c3b69599fb6ce33b7a09a210fc73441f3dffb6dee7af78b10d6da494797bfcb,0xee06f4cbfed44ddb81c1c0b51dcdcb0c438c6cb854416a337cbcbcbcb4bd2ccc5133017e5b9b9e532b15151aa5a465a2754b407514a20b5156a56a31a5fca970596719671a89669c11661a8a8e96a3e5e5b87d2d63a5e97e5e5b8b1dcdc58ee4cee5846e6e5863b9b937734bdc58ee1641d9b8665ec199b9b9e4b3c2d4cb1cc96cea2d9474b513df23d7cb2597cf7a1c85cdc58c658a7b90e439330bc2ea3331621ee210198cc98c41c8d2e6664369591e5e5e5e5e5e5e4ee665dc95aee4c5dc90ee6883477335dcac7c9dcf94ccca89095be9474b51f2f21577270ee54567a8f0c4cf41cc496433d086d3522129ad8858d162fd78d7731aee5f2107ccc61c,0x1add6d2144851214485121dab690ed5badd6eb61ce0d6d6576595dacfd67eb3f59f98bfddbf1851d121bf690fdda8bed6d461c76d477d5badd6eb690012002400480090ec076480167ec1b3f60d9fb06cc1c1c1edfb0704c28e98290485df243f24306524fb21010d6c0fd8edbc0df5b0039c1dbba7603af5954376595d80a2fb7ec1c1c1c162d8bc1c1c1c1487e487e62d8b62e8bed45fe2ca3319931883905a660b99883cc86d2b23cbcbcbcbcbcbcbc8cc9933016661899841985906825a66664d33163e466796e4cee11b863b937734bdcf2f22c83b0ccd1a3337167a899d99de2624bdc67b086d3522129ad88075358f979191562fd78d33234cc7c83de,0x25fa65fc65fa76355badd6eb79ef4cf7a67bd33de99efdab79efdb070707058bc1c12f63fc5ec7838383838383821ce0e7bfecf7fc7a1cfedc0390e778c1bc6092332e132e137d8181fc607de01f7807dedefbc03ef48320fbc07ec1c1c1dffb06cfd838382fbdf9f7bf4a419f108084f9203760f63e500a1f3b01403af2de3ebcb78e806e37fec1c125fd8367ec1c1c12dd3fc5ba7f896af71bf71f8decd42f6bec14496cfb6cdbf3d65deda8c38eda9e16b75b])) (by decide +kernel)) (f8 n28d8_1 (G 2657 n28g (Y n28j 1854 4096 [0x70b4350a828140ff87fc7d00de7bf79efb5c2d2211120811089645319117a4bbebc209378c1bc60a1619d1c68577d378c127867c436213e340dd83d8f94153e76b2d7696bb4b5ddf6bb4b5db2990b5da75e572743e75e57262b83824bfb0706cfd8383567a4bb8fc7a4b836bbfad77070707077fec1b3f60e0efdc7ec1b5dfd6bbf896acde8f5a115fda3366d77dacae38dacf5811466c108a63b9516465946c14497787db66d77ad15d4547c8f0fa5ac74bd2fcb7373cb7163b9b8b3c2d4cb1cc96cefb651d2d44f7c8f5f2c965f2d93872172d8358ee4cee5846e6e5863b9b937734bdc58ee7cefee7dd8df7373ca1c99870b18f70b14e175185e66dc2c43,0x1155f90a2c0e9ef6022fe42759ac1985a17d01846ae76ecba296cba84c9264fbe393f42e8021a2102538c540df4de03df521bda1bda1bda1bdbf7e1fb5a80d6a035a80d6a03afd6adbb1503afa75fad5400b94e8050b94c0c1c1c1c162fb317fbb7ec1c1c1c1d6afdad5fb070707058becc5feed838383825ca7f8b94ff51745d17bc60de304921f6add6eb7bdffb6f92e3ec87b21ed5b2feb66786fe53e853e853f794fa14fed5b29fdbaf9aadbbed4edd7f6ebe6aab728c74a99d9d2a3052bbe95add2b5ba56b7fa95b3b7ea54ce8e853c604a7d2b29674a99d9d2a907a577d2b5ba56b74ad6ff52b676fd4a99d1d0a7fdf14fa578ae2b8ae7643c68779aeef,0x4884441dae5b49776f19ebdc62d545caa4caa8caa4c52e8554749533a1549d3efbafa1a86a1a86e85a1a86c1c1c1c1dfbfd8383677afa1a86c1c1c1c1bafec1c1dc2ceee0caf63364c55a64d3616c73616a64d50a82814117a753a3b178ed3852c0317b32ccb32cc2cd9859b30036635f66110894edb17e32ccdeed26db73e6f6d95c8844b22c8c884441dae5b49776f19ebdc62d545dfe086042fe6baff85c14929bb52176a42ed5216306f18378c14585ed90b40daec171fd21feadffadffd5bf5ffd52dfaffea96ee453613b78da722dbbb52121421810b7a158a17f90ac845fc84f0a77c61685d8d1846be76ffd4a5ff4845e8684850920e85bd0acbc3fe,0x3d3fc789b4cf136f0f4fe9fe3a7a391c8ed129e344d134496a3d944d426d942abc7c78d1d95415d95a348bb8bba68824e7362b66ca0b93f117698b4533835a2c6d50d4350d4353b53b53b53b75e6547d7e428b214590a2c85118d75ff0b4350d4356e8a9da8b214590a2c85164288c78f707c3ee1b86e1b86e1b856e8a9da8995ec9b2051985218519ca59c05219c4aa99c05199c0c0f5f4350d4350dd0b4350d8383838377dfb0707afb3bd7e0e0e0e0dd7f60e0d9ddc2ceee0caf63364c16e64d3616c73616a64c93d27a4f49ea05045e9d4e8ec5e3b4e94b00c5eccb32ccb30b366166cc00d98d7d98442253b6c5ecce337bb49b6dcf9bdb65722112c8b73,0xbac0675af78b6bf8cb76bdaf6be6df8cdbf13c030f00c3c13032588cdb8ae2b7e26dc5715c571596d1e06dc56fc5b7e2dcdc5b8b69916e2dbf16df8b715c56f9b715cb39ad133e4cb563f0ec5b8b7a2b563f375ad17e3a6dafd9b6f9b715ec62b8ea99e2cf16784cb3c1e0d0f16231d0619aa9f73ac330c1f46fd1683e4e6e8fbf19b7e337170fc66ef23c8994ce29110b322fc5308bc870cb49cdd26c08f45e3b19b3cfa1e7cdd26d7ee90479ba74fa74fa74fe9f37d3e6d1dd3e9d3e91da6c6351d371a8e473f19b7e3379b4fc682a2a982ba2689a2689a22391da2689a2689a2689a26891c5a689a2689678b3c5898f0bc3e344d1344a689a274ff1d3de1,0x1a2c251745d17fbabd87abd8145d16051745d16171ea82e0f16498dea9eaa5b4e6f82e05c7d13966322f5444b68885c22f90645f48c8f4f7aae9f2be7d3c2e74f8e2a32e3758e8a51ec4124c128c124d08e709c2709c32746ff87f355fb7fc3f9abf9ade27fc3f16df8b6fc5b7e2dbf16df8b71d3798ebc2f0bc2f0bc2f0c6ad56b1ab58eec56b1dd8a61e9f8932600c1a619d3d3add64ceb2675badd736eb9b75cddd7a2eb9bbaf45d72c66a3117a753a9d170fc62f4ea753808e9c5a74762f4e8ec5e3b17a753878aeb8bd39460f5f5f8a67db0b8b16fed9dc58b7f5d7f5d7f62f4e423d38065183d4af1a8c00cfc533369f8f801a940bc00d4581019d6eb,0xcb5f7b73efd6b1f2da4d96cde6cb523ef47f90ca95c8359acd72dd6232f2e6664361b7f915d4ea7214cb6140fe904b3d25b267206593fd912de4a0455021c1d2d40d0e37c5e0bdcef84b094334566b240b2a0a9acd66b38a3fc8cff3f22c8b6c2adb58559bcd9bce82a47d5243bfd7773c3d6a4b596b3bb2b707b3f22f5bdb77ae6dd5cb949d763e5a1b0da4ae6832432ae6b3590ee4256dc86c363243ee4bf4a5030cf97db3d67644bdaff6432c91e33cee77ef8e97ef8e97ef577efa4204081020457b015ec057b015ec04e5357b4e634bf7ea2a49ca6af7fbabda4ced5ef716c03601b00dbb25d99db3b08d92fdd5ec3d5ec0a36a36a36a3646e3e8ba2f8f,0x6b83dc583db6bc3d9eddec9273bde910a40e820ea4da06dfc852f42a5e1ca5f452fa297ef52f214be883452f9a1d041c2a2a43fbe85668aa979c297d37bfc6a24d6c90c14da1140dd744b381a259c0c8152219a846f65cedcd8d0f3b64fec92410f77d3e836a5f5d4bc8b710d592e087353afbdfd7a890790c13248faf310f47df1782f6fe128584a19bcd9bcd7764eec924d7435d1c04d7f8d24398f1996b809cf1722d6fbad4d4c18bfc6bfc618ee970f972fed7ddf6b801eb3ba5c4b5cfad4cee922a93be2f05ee77c2584a19a2b35924b2a1acd740e0e96a4d0e0819c8a9a985456199de8fc798f2feb7dd6fb94815219b8dde8cb59dd94b5cf4ceef47d6,0x5b08f1f0223a76f36f223a6a6575fcb2bb566df9b3851af36a33796ba57c619ae59c867ae6dd5cf5623ecb5a24ebc508b3fc80d86d2572fbe632432af1fc7e43b9063bf4a37e62cfbf6719677d0c90ca20f2d6432c8666c9a6c1ede9eb164cae2f66d7b5ed79adaf6bdaf6bdaf6bdaf6bdaf359acd66b359acd66b359c1acd66b359ac08ed79acd66b359acd7bd3d62c98911c1c20b5ed7b5ed79af8c35b01d331b3d36410fae1e82daba24e22e6b35c69ae34d66b35d5387ebbe7156bcd931099934da61eb7a8291244edb5ed7b5ed7b5ed7b5e715daf6bdaf6bc1e0781e078d60f1ac1e4107938ad783c0f03cd7a78b5c1ee326d3098f41a01aa2eedbb689,0x2ca0742b4c693295d038c567acf31b598d14c0731603ac54563d0731e83b38733acf4ac1e4c1e4ed756d662b3dceee92e777491549e6a66131083703c38cd66cd4638cd159acd2692cd0744723a9632f9e44934b086773d339ddd25cf473d1df228f31e5f41f373a0f9c394d0e4b6e796c71a0e2e7cb910ab9f2f2f8cfbfc2412df7b73ef2dcb823ef5ba522c32438c4d96bef1cd96a47dcf8aff2195bd7223f8fe3f96eb1197320f2672c97324bf85f4ff21914c4b593fd93fc3e0c488c5745778115d15d15df3be74484fcee714577cef9df3a4c6226310ae8aef9d12038b862ae98915937418e88318831c77cea391de74420c9b7a7ade88398aeb69d675,0x6a135a2cef0e515c1cabcdfcedfd955c64859244885924ded14643451ef237ba1dd0e46f23791be2f05edf917dd6683368237ea6bf535dd2593bb249223bba4c7f791fde3409b419a4b411b411903247dcb823eb409d11dcf4c07699cfc250b0942ef4cee92cfe6cfe6eecae5e5ef16d797c66722cd23123196ca864b25dae6ad5ae698c636598c633299deeca4742b51d6b472d18cb56be6a661366038b96365d37f979740ecb31b2ed79745301f2d80f66b5d9ba0f97d07258712ef7cbcb503a81dfcbbdf2ed695af16d6634b592cc4b191891831654347dae6d2d73567acf59eb3cc567acf59eb3d94cd67b291d0ad475ad1c56acf59e623179d65131083,0x149494949a091d2525facf88eee7a1f3d0fdca7ee34da77a98497febbfd77adab94fda7be2f05ee77c2584a10d00d4ee81a3ba49ac1e779bce9aeedb5a78bd2b5432efebce087f5ddb69def8afc570337d88ec9df6a4c8c2624f49e4c93c99052276e9d4ea753a3b172b88bc762f4ea753a3f8fe3f8fe3f8fe3f8fe3f8fe3f7188fe3f8fe3f8fe2e1af8fe3f8fe3f8fe3f12233d7d6bd44748927a4f41a753a3fe323f4c3d00d264c8bc762e7a14538bc769d373ad79d66eb95cc0a2f572ae55cab9572ae4dd79baefe9126f7f6492a085fa4336f26de4d7d06ce521394569cabc39578e87aee8720e53459a0b4799ca9ad1c704d1c6fb2602c2390aa888efa,0x406201a5e2fe2f03f01f9d7dd2bc2f179df717f17a9b1d5c5079a9a9ba4305a5245e3e75bdff4b0e270e06ebb3a02248e23cdd7674034c3a49fbdfbcebfde74cadf4bab6ea8d2941dd65ccb679cce582b2f72647bbe9f41b4c3d74c3916e2211114bed884c81876dedaf6d9c676c2966883fb1cd10b7ae20a47ae21adb5f77dfe1f85f77ddf3f6bfdcf4ce777a53530ae4544949494949497ec3a3ba49e8a63d0f9e8739e87cf451fa1e87cf43819bbbe927a125fa6a6b1fc8ac7e8fd1dd25f49a3e7a2c3d0ff3539cddce98dd8e99c0f487298b18dce6ea6e71c68da89512a36a3bbeef9634f4469e8ca176eecefa4965ddcf4ce0874ce7c8a9a9aa150384e1,0x44f8e6398e6398e6398e639ba8011c73678b3c59e2cf027e61fc191ecf11c98d473f0b1cc731cc731cf8b3c59e2cf16788deb0c64fc09f1cc731cc7263c71cc029c731ca32e2e53ab955c07e887e887e887e899732e65ccb99732e65ccbe899732ec46231188c46231188c4ebed16231188c46231188f90665d88c46231188c4907e008fe907e008fe0fc10f0304cbddf197fc65ccb99732e65d881046c4a103d126009b8602e8fa33604df0c020dc1656caf463463463462eba31a3a302a07a31d54c4d16223311716231188c4e3c3c0276a0fc7d507274c4cc9d3123a83e974a976744effa6ff86913f17f17f17f17f17b17c5ec5e91dff8f8bd8b75c5ec4,0xbba4898342030e1920676b38cb3874b59d116bb97bf3f070b87f5910321ca2a21c1dcf6a3cf764de7b6873db3dbecf6fb3de57ab3dbecf795eacf7cf7972e5cbcf7979ef2b3dbecf6fb1ea2406c37cf67073dbecf6cf6fe5ca71a7972e542a3ca8546fa149a149e5cb1bf7565f0eb8437c6b8516e7b652f3dcdb23b3dbecf6fdb9c90eba7d90a2f90f90e4875c8dffcfbf237e4392f90fa38216cd8f9686c3668722170cd0f5dc84dc84c86eb36eb3217a45665adb66c78f77d45d380f1b775a201db7db0c9a21ca59a208f10952fddacf976d65c9106da3100511b8406c364b23e92eba9d4e41ac0185ea9eb31b86caa010e008e49cc4f99f313fb604f8033,0xd8ce95c8241633d88f47c83ccb3cc02f7682c5a1dac499dd9d807323d1f1366cf6339eb3fee8de623799fbbbc80c77f87dbf314adb9928383e5bec3e11acbe7238a9466b9ae59c659f54aaa519679a33e601e600c3476a5ae4f1182fdb31140faa1632c347e477a2bd166a0cf60e90f647793f5d739d24ae6268c65115969aa34bbe2298a3c659f7ece33ac59bac59a1c3240c90335cea9758a33597eb2fb941eb149a867ae0649a99f6bfb465ae1ca0cd4a1879a73793f7d0eca575379bba65419206520cd3cd477d8131197273df8cb3874b46554b5f3ef60430eff72637f90c9bd4f6d8921bd0eba181b799ed26a367faf90ced71f3d67ebeb5a725b219,0x522489db725c941ac8cd735cb38cb3f5c571967ae6b2325f6d79eb5dfaf5a2b295078b25399914ea7aeedbb759e2eb292b98ce319aecb1d5f16e06b3bd410a13dea44edef43f2b43fae1ff021fd8821fb403facb92e4b92e4b92e486565c9726c725c90d63dafed73db5fdafed7f687e1fed7c3f0feb2fd651bcbf7656cfe50f7f2c743fcb63f1d0fdc98dacc6d65c9c7653207c1e2d8b1937a8291244edef4adafc0d70fcd4a1fa0f91dc9725c972506b25c5acfe8b9efd77f6f9ef3d59f9c7d4f161f433229d4fb5db76e2f5e2d4e2f59e2eb38eae63bf311983e6e60fb0f92bc3e47a3d1e8f0c47f99bff300f30c7cc03cc90643cc03cc6747f98ce5a1b9,0x65adea6c7b1edb476265b7086c37c6b8516eba2b6c0c569b88b3a1f9d0fdb9bd0eba181b1ebdc7565bcce5adce72d31df98d677adce2c95d7acb92e4b92e4d8e4b928f47a3d1e8f47a3eb2cf590d636e5eae792b7abef57deafd65c97251e8f46deaf5fb9eaf56cf57abe1ef57abee4c6d6636b2e4b991e8f8cf3677ab39eb3e39eaf98efd114f7e6295b73bd41])) (by decide +kernel))) (A (f8 n28d8_2 (G 2657 n28g (Y n28j 1854 4096 [0x20aaa0aaa0a0565619583ec32b038e3053e8d8291bb1af895a358d52b256d9eb5b3d6b713e256b1a06cdb9b19188d184ff4fc804a18958f895aad2b4816affd795a01180dfd17cd6b955ab2c6b235016bb13809592b2564ad3ca6958f89596ac5ab367ecfb256ac9dfb0212426f97c2124273f619fb060c095214cea896ae81c97ceaefef9bf9a908642484a1e1efdd0dfa332efc978dfe84efd0909dfccb0617c617c21242484909600dd8599fe7f7befef7cb958febb2e51ef450765ca471ae18ad6b8acfc567e2b111581715ac9b159a115a743f3a1f9d0fce87e743f3a1f9d195eb3a1f9d195eb3a22b2181e58dc7565f42f3cb972e21f2e21df443a21df,0x6ab6617c60e7582d39d46dd046f2b0053e0a0d930d9346df9b0dc37fce3f9583f94140a60fb07c364df601b268da368da36754c0eab2d8d07c147be5ef6640c667016b40e4be7fa355ad2b44a6312815e40dc72d6b2d68f97bd8dbc978f7d09b37e06fec902d58d62d586318d3f677b9f2f75a3b033b03b084efc84e5e5e96a2a3374e9baa29bb64d4dd6826ed3dbf4f6fd3de57ad3dbf4f795eb4f69bafee3fb8fee3fb89bbb8fa6ee5a7b7e9ef7144851dc0d86d3748d3a6ebf4f74f6fa141fcfb8fe5fcfdc38d37f2e5cb972a6ee54dd7e9ee9ef2e538b3dccb1bf72332d8cfbd5f7aed7e6b0b5b0f5d616bf5d7ff3ff3df05028140a0555055505028140a,0x2288f074b2ef2ed22e0308ad76b67422343d3bdc8d0392f9be96ad736d6633031985ef615a8c7d18f98d96b5976bdf97bc978f7d09b5d09b1af76e6d76bb5ad5ad6ad77b98de0bdd4f109df9091753bdd0f0cc631a97bb0bdd690ecd0eced797972de333be406f986f1be96ad736f7318c64223bdd084df7aa31f463e6365cb7f2dfde1b87bfce65bddfdfbfbf7f2dadfa29f5a7d1bbdd1b25bdc94eab7e7547b7b9298c633ea07503bf979664b11b3191bbddcf3f5c37cc378dc26cb456b646dd046c94c625cb96f5cb7abe8def0dc3dfe71ebbf7f7ef57abeb4f55a7aad3d51b46d1b46cc6318eab7e7559796c1858c8da377c46d691b73cfd50df30de3,0x1144181fc603e587cb0f84b56187c00f8d06700ce019dbd9c033a419067008286020a1ee27c00f9becdeff61f003e007c25abdf57206758ce027eccf920fa29f24046c3e4f299f28050f9203d25aba00ce673399d4037bfad37303a7f9188d184d6ac6011e0c5ab26f964dff02ff816642c9b271c5ac716b7a301ef45f3dc4f964ad58d62d59632565a4acb497ef646a059364d9364d2c93e59290787a58e6391ab731abfcc6a83871abfcbfc6a8367bfaeaaea8d6baaba896ba896358d6ffd91a817fe35bfe05755750458f61163d81f80fcfb15d48e271479f93583851d0c12c1d60e7ac78f64e109fb13ad591a818f1aad762701e0ef073d733d7389c33d73,0x199dc53a9c867d1c0bd53910a47b8523dd79af35e6bce98d74c6ba6150a8d6ffa0c9dffc798f31e63cc798f31e63c4703bff8f2ff80288b9e3cd87c6c3e215e2150a8578f165ffaf35e761f1b0f8c7990c798f31e63c9fd3c840db0c0d90c86c3cafc78fe3fc51bf8a37f1fe3fc7b46a96c29643b6c3b26c905f05f05f05f1a0705f9082fd920bf976150a9b2de9b2de7211a3728a3b9263930cc330cc30608b9b9dbff5e6bcd79af35e4616ffd79af25b4e76bcd79af207e03f4de0a660c83f0047f30df98661986bfed557fe7f0d68980265a9072bc1d15a0f003d6b440d8c5715c5e99b761b71d36ff8ff146fe28dfc7f8ff1e5d4cde306f1824a4fe8bf45,0x179f1e0bb3aa8cab1d6aa01eaec1f2f7f9707db0783e6e60fb60f9797b07ecf67b3d99aeca5edfa5ec1297b2d2f6094bc76c7826094d2f6094bd66eca5eb311fdbfb32d60e5e091fc47f59bf767b39aa5e2297bf5eeb4a5b7fea32d9d60e4bc1ecb493bb1a4b5d9fe4cf6cdd9ec9ed9925a464bc8c9792c125647fbf8ad72ee59589fe600b61bfcb05d5b376585f1806ecdd922cd7cbe3cec1e7e07b2e6398c2ae5d560c186ff2c16e6398c2f8c2f87b66ecd2cc459bb2c3b4768e05cc6196e602ae10df1ae1458d8bf4d8a78b519d76a3322ddd691088947f6c42080c3b6fb6dba7344328f3443b6b4bc42513eedd2f4a2e7e0d3a9706841b70f6818990ae648,0x71ec7bb3d946d68ceeff78e5d66ba9dc2709b360fae1eb4dabe3d1af3c6bcf8f1ed9bb3d93db305d9b848caf1d72d00ee10619b0aec0308ebf02d8ad6d5d830afc0a5d95a9775d2ed825d916c976448a5dbcf8f63d8f63d8f4d3cf8f63c471ec7aaa979d4a952a54a5da5da94bb4bb79eabce8db033b5f78b0acd753a96cc03eb87b06d5e3a976715ce184752ef1e8d79e35e7c782eceaa32ac75aa807aa7046c2bb00c23ae0b6c5682ebb0615c171d456c75578ea611d445b47511231d4f3e3d8f63d8f63d34f3e3d8f11c7b1eaaa5e752a54a9531d4a63aaabcf8f63c8db033b5f78b0acd753a96cc03eb87b06d5ce00cdfcce2b9c30380337f3c7a35e78d,0x18d276577ca628f1967dfb38cd0545466833419ae412b419273e4e7c549c330586324ea0abf47fe8ad7341915271c138e030e9065e4fd72e34832e855d32a0cd06520cd3cd477a18efdcb8f7e6295b732666e64638772e3384e119ae6b9671967ae49cf939fad0547ae59dc16c17ebed477fed61e0b4eb9ad15a0632b442542b0e9c236492b907844131b2495ca9d4ff4f5933a4197259e6f3a6ad5572ebda78bd2ee0cc6232e5c7bf196797537d93a0cfa96a8fca819abefa8ea89a8818764ff726364ff48324323a73cbdfe59d31d7e05b96d5f2f2ebbcf8f63d8f63c74a78f63dd9ecf67b3d9ecf65e7b33cfc0b85bf79ebb84e165b84e136709b38445e7,0x2d8848432709c2709c2705d4c9c7d846fbdc6fbdbe46b5546558eb54975716367e2c6cf8423c58ec4fd89c9fb6cfd9fd89d354d5354d5354d5354d5354d7b26a9af86b7c35be367ecf6b7c76adf8274d5354d5354d53523f88fe5ac1d9f824ffbb26a9afe4d5354d535cd7f66bfa784d690b9f1a15a841383f3c83e0a565aab49d2e6cf9f9277326a9aa6a9af409ac219a6a7a9aa4b48de11bc24d6c2afdfc56b97767afcfe31df988ccddb97912ba23d1e8f47a3d1e8f276fc9cf938c49cf93b2bd49cf9399d1e4e672d0dcbece95e59be5ca8f47a3f29389c347273e4e7ef77dce4d9dce0d9d1eb17d9d4d9dcdcd9d1ed9fca93f942ed9d1e8f37967cb1a4e,0x68be8be8be8bc39a2f0e611ce118e8bc397545e835241a96968be8becfd67e75a5fb63545e8545f45e2d9de34d9374860b4b08478b0eb7bfe96104e100dd7e75fa24ce240dd7e75fbf79d32e81a6109a61234c5be9756dd51a54c53759f916e78645e7e0acff708b6b9ae50281028140a0502cde7466f3a35c810edbedd297dbd6221110221bd2622636a1098f18da935bd7ebd62e769eb2d69bb74ed75e40ad55be9dabde2c41ffb73f439fa18282233fcfc82709c2709c2709c2709c2709c2709c2709cf7b43ef687def3ff7b23dee69b4d7bdcdf7b2709c273dec9caa4e2952a54a9524e1384e138a7deeafbdd535dcfc37909d5216484ac4d4b660910930,0xf41376bfb1fd108a33fa21247ae2116675c40432c964bf8665e48b1668b166873fc87f90ff7de134c58aff53e0953e096ee3162f21dff09e6ffe43fdabf5e4fd16fa1feb38cfd0c3fda3afb379bcdfeba48fbd1fff590afd44f9bed35be82aa90cc145b84d45855dc21802d74d00cd6bbe8b497f4962d16a9f04a9f04b5c2d0edb6bdbedfb60bdb3768076b676fd6c9ac3721ed682160da01042f3db0747895da8607b4303042204c022092211447f76bbe5db8e2e440432dfedda733f0874b5ff4956bc747f438cb7618c839875644f7b744b709b0aaa3ed9ac5742f344ab6f9be33e1fcdde280d95c76cf36ac5836ad9e5f87b3cbe8cdab4ba5489d227a2f,0x8288dcb84361be35c28b75d187fb1873c54ea753a9e6a9fea9c8844857320414f38061db5d4bedb93b5d734422cce688291c06108b43fa216ea7dbebdb2d7cf63c1446e5c21b0df1ae145bae25fd20f1986bcc245bbad22112158fdb109bf30edb289edca97db7f839a211467344193ee0a5ae2116875c40432e6760f3397979733332567f079d8d83ec2c6c4259c251beefbfc3f0c269d257e19aff92d8264b6095e43da3beff7f7dfd318c95fa84ff16d21e90ff560ef45face33f6004dd7dd312c7a7eba48fbc521bffeb2b7d3f6dbaa3ee9d6fb2d393363c1446e5c21b0df1ae145bae717d711e245572288b775a44224299fb62137c61db728fedf297db,0x5a03586e43e4ab40d942f39bd30e83e383d35a3cd1d0c0d28e43741cddb0a67376a295b3b6158feb65b9cebeaec2b9eaeed96b709b1ec790c062e10d86f8d70a2dd7364e8ed99ac95682bb4045b8d62ba179b1e49583b321b7ce5afcb65b2d96e5cc9d39cce5e5e5ccccef5db76db3b6a753a9d4e82a77ddf7f87e184f3aff0beea77fd770abb85c95ae2d53a479e2c8b4664726bbad04c918c68264b753d75ef16a753a47de344dff5d97aebb0510c3351600a61b8a3bd76ddb6cedef4adafc0d7b2df6cb20fd53a9d4ea753a9d4ea74153fd53910890b0773dcb39653ed1dc3deed0d73b9ee4ed75a08845d1a088538422f8feed8bc3529f6faf6cb4e08d8f,0x68bc5178f10aa2857885785294a5294a52bc5178a2879450f21e43c8793827e206a281bc78a2fe3e3c4d19f2bf1cad1b95ae3caf95f2be57dbc2544978f145b21c1ce0e7073839c1f64383ba885517853333e13fcf847ba7e13fcbff847b67329d49d5e12752751b93a8dde1784a55bf856295e1295e127527563d8441163df85facfc7b469d58f78f67b07058f67ae78f64e109fb13f85fbc2fd8fe163dfe27fcf073d633d63783b5a963de5de5de5de3da47a6611076db58731fd7018eb87bd141cdd2735ba4e6be8372ec61cd96eb3b5b6588ed985236ce5c10d96e1305b65ba4e6b66631ba4db2d06f5a00e681b90da06e43682bb4043406b082dd26d04d,0x17debf77cf97ee7fee7fcb2ac7cb73cb2acfd2291a992d9df6da7501ef1ef18c390e4cc2f0bbeee20f7c8f5f5aad5f22d38721722a30582c1732620b7d63e5374e0b9ab1512163e442c5100f81fb9ffb9ff2d382e6771fdcd3e9c1732620b0582c17a705e9cf563e545890b1f205e9ed3da7319905e9d454773cbcac315131b085151d2d466a8ac7ca17cf4b58beb1d2f4bfb9ffb9ff25151cbe533e4fa8a8a896919689a0219687f4b51d2d4697a5fcbc95a95a8c4f69758d2f4bf95162a34bbe80668066f9669c11661c291ee148f6a5294a5294a5294a5294a5295a7c2d3e1698542bc2528f38d4a8790f21e43c8790f21e43c3cd352a1e294d8f30e1e78,0xbd61dae1f07c0a8a887b9d7d2d45474bafa5bb7a7bd28deabdeb81bd5a8d2ef50c076a2f5f7637c6f8df1be37b51f7637c6f5c5fbb1be37dc7f732ee65dc7f71fdcbd5eb71fbd5ebeef9fee0e235133aa3bc5454fb959cadb4b0f510fd2db28c76f470a271a78edeb1bc6fdd1bf763783bb81bcfbfedf877730f8c664c7e0f87df079999f83e1f61f2570ba787de5e5e5e56a3caf099bc2cbc0c6f0b2f044c3b2184ef0b2f058f95e1e53333a76818d863a7b34f669d62787f2f244c3b2f08603bc34eb3f4ea5a67d41892f4eced0ed32c6969d285e3eda73d58f9791eac52b11af046bc12d3ba8318726617d3f2bd3e9f4eb1999905be9590fe9df9be5b8b1,0x1a3aa3c8f23a48fbd1ff46541544f98e29ad4cb9972c399cb0565ee4cb5cd728140fbbeff0fc2fbc319805fef851f0a35cfb910890d470ce7b497b402ff7df6884369b589edf9c3b6b248fba51edb248fbb93b4f5912d23fd4ea725f41344220cf4883af3eef9effdab556fa76af78b10d6db96ff72c399f865dcf08f47fc311c329ed8683fb0d2607586c3f43b2196ec3643291fe0e4411b227bdba25114cc664c5110ebf033332eda575feec6f8df1be37b518df1bf97979797979797dcb1c6f3333a77abd4c5ea635deba77ae9d10cfeec6f8dfcbc8388f4e676677898a9ebd65eaf56c821f5c3d05b57c6f1bf746fdd8dcf563e5e47ab183a621bd32ffb,0x17504ef2e93b0b13b1005a3349194c9d41a4e2a07ff9a41fff67ffffffecad95ffffffee8c02333bdc64164809d2778fa4013f727ffe607ffb3ffffffffffffb3719033b4780e3e2778f89d245e3eec4fd89c9fb13a4ef62785a1685a1685a1685a16ed0b42d90b32166409d276c27add6c9e1685a1685a1685a65cc9d0d5e424f0e270759f9ec4e60a64f5693a5c27720e4e7b0b42d0b42d0b1ec2c913a3641189d26806ed81bad0276c27437616ad93c2dfb10b42d0b42ca346d0ba3b411eb1d413bff93f2b0ddcb2592fe19979346d46d47fd1ff47fbef0c8747fbe147c282af83fe198dfef87dab4ab415157de8ff157c0e1f038f43a47fb38cfd72c348ff,0x1a673e454d4d2686cbe61c566e3384e1494949498667a3a4a4c797e3cbf72a1f0d277a4c44c73b098f18427ac9dfd7ebfa5cbba4779bce9aebc92b55a78bd21c1d2d7c87febbc28191f526e543d99032e742e7430504464440e2388e2388e2388e2388e2388e2388e238a09428250a0973a097d04c3dbecbc6825f412388e238a091c4d75ce8074239a68592187209b4d4884a6b6205d8c711c4711c471bfd8e3963504c6a09cb0438a1cae77dce43e18fcd1c4711c47187b7d04c3c1a097d9df83ae7777e1d209dc72778f9227489fff2749d27ffffffffffffffffffff0cfffffd840d840d849d2759dc8321fbfffffffffffffffc810d8840a0e3b27e40,0x3f74af7eaf74a07eeb7daaebcff25dd6dbac2d4c4cf7271ee4e131321dc3b8770ee5b8770ee1dc3b8770ee1dc3b8772dcb72dcb72dcb72dcb72d864b72dcb72dcb70478772dcb72dcb72dcb6984d36994287362ea6abb074c51d55745d0d575303e6d31b4d9bcaae8e41aae8631aae85daaecb72dc6cb71b2dcb72de5313e44c4986287736627cc4f98a1dc3b8770ee1dc3b96c71ce5b9bf04db9e99ceef37a6a679322a24a4a4a4a4a4a4c79a68f2fc7973c797e3ce57ac797e3cbba4c7977e6a73e0c5320c53381df8729a0eb9e3ab9c717f2a4fe56cf9bcbba4a485dbbe58d8f31b1e72e5a6a665f37f2e44cdc6fe5ca929293963cbf1e72b3bee7a666e3,0x4827b674793db39686e6c674adf4d09a8f06b36777b2ff6ce8f47d9427bb09ee863bf31192cb30edf9599efc38b2cc8312ca33122f7b03963610da6a442535b108f47a3d1e8f47a3d1e8f47a3b67478686733dbf33c1c678c4cf1067ac41c819e9b1a679faf1a679f20cf33a3ccf33968dbbfdacfb4c76cddb66dacb39eb3e3ac3d6747a3da067ac33db4c77e5947bf314adb91eefa7d06cad0d8f883cb5e4ed0d86c66b9ae59c659c66b9476320d467ab99e22dcbdaebd22b967db66dacb2c732ad15f3f22dc3cc8bcff3fcfc8b22ea150502837c5e0bdcef84b09426b079028149a06806ad69bce9a8140a05034897340a076eb3869d1c34e83f271846bdb7,0xde105995c2b95cbc9a23b476cfe6196719679bce9b2f661c335cbef990335cd08196719671967ae6268e264c64819a75fa75fad11866bdd2bdd35cc6718cd767faffd19f5e775aa198983ad116a6568797bfcb2b33381b99b37232e6f9645eec0ceeff78e5b3904b52d9824424c1b11d9ecf67b3d9ecf67b3d9a9766ecaf1b34ddefe6ec173779737644ddcd369a9bb9b1b376fb08d9bb7c89bbb37666eecd554d994a952a54a32a9591d58eb54ac4eaf67b2a66eeacddd531df988ccddb99b3720c66e6245ef6b322b3a0f1b3a3d63421b4d4884a6b6211e8f47a3d1e8f47a3d1f52d9d1ebc59c9ef7e4f65693d9893d904f7620e409ee6c693dbf5e349edf,0x263bf4203df98a56dcd42a0709c256861d7841a69f29f35cc41c8])) (by decide +kernel)) (f8 n28d8_3 (G 2657 n28g (Y n28j 1854 4096 [0x123e17ddf7476f9e43fc1aa7f75e7f645b97b6e4575e90bd21f723c7d25b2f5b253f5a568797bfcb3a130582db905df32f2ef97bb03a03df9cf9e5b382c96e654bb345dd9bb2d98257c49836be767b34b3767b3d9ecf669d9ed1bfed00bed197da381ed1415ed17c8ded0fb08ded0ff03da2cdd9ed16605b99bfb3307332dccbe3997c73031cd81591b9818c7965626e6767b34f1da0e3b439863bf3119a3722a95d2f7a00a1b38099b3a3d634a96cf176ce8f6d44a8951b0ab3a3d1f46747a3d1e8f89b3a33a3df47d3bbfa75fa74c69d7e9da3f4a75f8da772c6d3b969da751f19e6cf4ed3ace5a1b9b19d2bb1fa3f4479659dddf0bb47a3df47d1fa76ca75f,0x72c6d8ccb6321785e17b190bc141654acc0efe5ca861c430bc2f0bc2f96c63f631f30398cc9892619c133321ba2574216782cceccef1312590cf95b4d4884a6b623cbcbcbcbcbcbcbcbcaa5ac7c978ac570995c1f5c0c5707d7024d37c984d707e3570cb1ab8655c163e4b8794ccc82f298be6243fa77e6c3933074c6177e1d23cbc8934df5c22d8d707f4fa71558cccc82dfca62f98be43fa77e6acfd2291a992d9df6da7a3625032503318721c9985e177e3346623cbc9ff224f3589271bef55c0934f2c621beb83eb57d6aff965f28708b4e1722a358bfe5972e64928e672f2f2e66647bbe9f41b303b1e5312d671923a09b2d89539b2d7ddf7f87e189d3,0xe9ee074f50574f52374f3e0b8dd3cfe9f4f2c7cb4f794ccc82ec4af4f4d3d34f0e4c963198c2e0b4413d3f9790ae9e38d3da7cb997cf99cbcbcb9999a854140a0303875e1069a7ca7cbee53045e105995c2b8fbb38cd11da3b25f9be1f87a03c74c4b1e9fb365f0c39f73863b5bee7c521f77cf05bef423e1f8684f7f87e17d439afbc521c4f1befb5ff30d261a3589c629af6dfee95efd5ee97ffe1dfe73e344dff5dfff6afd25baf6b12ebefb7ebfc5a630b98a182820c4ac329742cee6859d8cc7f542cefc1d318ea62b17f2a4fe56cfc2f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2f0bb3a9c2f0bc2ece870bd8c436310d8c31b18fd8ccaf5b18fc6d8c,0x15ee9f2cff967ee54649a48330cbff5dfedca8b8373bbeb1451d33beb3bde091ef28ef15e71ac60cd0d06c9c08c5adb4eed477e148dceeecb59dd937e9d324eb4be9891d9111d2e1de2b8e354da8f0ce7b02747df1782f6f73d31b59d339f84a16128722d6dbad4d4d26a66e27a66e99b38736b3ec38061f4c02ee928eddc1a9252525269ef1506eebdd2bdd390b32165ca8c8349acb2c732b36bbed778a63b9516e65007ac32f8b6b69de972a31cc6499cf586593bb27febbfdada64ef14e6cae39ffa60731993138630582e66641744ae8b3c1674073273e6624b05b382ea5ac62ed63e4d816969d205b6d3ac7ca9e5458f97979797953cb4f4ce9e05e9e31,0xbee77749df1782f6f3d64ee81daee929126992784a16128658a192c50c9bba9bba6ff3774b877a5f15dd93bb27764dfa6ee9316272c577c73f8e7d13444d1bf8e58a8d4ef1ae6ee8d4dfe6dfe6ff51dfdaef0d470d27b760465bf4dbf4dde29cdbf8e2e4f9a9ce6ee7b4dd8e99c0f639e99ceee58c7b61ca63753738e3649b19b89d31b89d30052b1b58958dacdbe36b3739b59b9c02929292928eddd24343ba4a4a4a4a4c581c549bba4d94d4d646d8fd91b63ed0c89a0d0c8341252526cdb4db6b361ebbe39dcf5decdae7db66db36bba4d892d0dad0dbbe2f05edee7a628a3a673f0942c250e45adf75a9a9aa1a66e99b50384e1496da77494949495ee9,0x149b24da6ee29bb8a6ee29bb888b6711149c44524452445244524454d253445244511488914e252a54a952a5c4a5c4a48aaa4555d21d8e41c99e3e905f383b1f1c8d23df4d141d8efac70da44369a94d6c44bd1c5d6d93b5873ef19c07267d74dc8717d9be1d5c443ea9cdd312c7a668762cc7990822884ab9155d222beec20c651d7b73df9e98c63afa43b6daf6fb60bdbca52086881387f321a6edd3b7eedfbb5fbcf4ed8ba3b9fcd4e72903a628f3a6703bee7a673bb9281b9e1ca60c63738e2fd29a9a893f972b67e991512525f494949494949f2d4de59f8df2d9637cb65f2ce7f2cff96caf5f2cff967749f2ceefd3536567cb913f972a4a4e5f2cff96,0x7f72ee39907fd1ac4497e88bf445114451155df9c83ff694baab25da87d283556aadca844b924bb9534f3e554b556f5097273caff0247ca5db45aac69a69713954190641906419064190641906d28320c8320d80741906418461060faad55920f4b92e095769088c1e11183c220c8320c8320c836a1eab556d43f392e4ba168f4f2a1395b395fda6cd3fb9541bc69064190641aae0f720f4822aacff35582208822aad559d6974bd9d13c431c429bae73ac7c775fcfe3ace5d2729ca729ca729ca729cc559c551a729ccd4e539649cb275ba4e5976f35bdbcd6e96dbb775a6db756dba4e539152842c421c251bafb11a6e82e13962e38bb3d38fa4e4cd26c936,0x86a11183edf48446d28c1e904abb4848ba2e8ba2e8ba2eb31ec15f36806b606ba67e7c27501ab15672bd3e12517785173df45d1745d1755c1ee41e9639a71cd2110a4852c7497e528f9c712e639112410204c731cd2111e4ac9b26c9b26c9b26c9b24954d2b26c94ac9b25208131cc712464822324102040964d9364d9364d9362d58b564e398e2d2331a40ba48ca78e20d4ac48204b26964d9364d929040f098e69c739cb4874a15afa3e95f9c14a354a35098e258e46a8f251f38e59297123588a2288a2288a2288a2288a2288a22c03c4511444231116988a220f483d20fc731c49183c22307a412aed2122288a2288a228888fec7fcb5838e60ff15a5013,0x19a4a6098269298260482040d43549192b748223248c904081024c1304c1304c13063fec7fda7f06b3031123c13fdc7a47807f92c14b0660fd304c1304c013f07a5f835d21ae99021b108144e7623c03a80d7974358baced5bad86a1ab140bf652f30d78f01648fb314c5314c5314c5314c54d58c53147ac5314c51eb147ac5766298ad840d840d84350d404602decfdd1ac4603f7d87b01db61018a6298a6298a62809059200d435d36769f903b01d80adb156314c5314c559b8d9b886b8fce0d74f390e943a6228f4a3c904f092f08206a906be12fca51f21acc09713c28ba2e8ba2e8ba2e8ba2e8ba2e8ba2ec03c5d1745c23117698ba2e0f483d20f4835,0xc1a9f3beb91fcbe250e12cdff0f486d0834b96f8bc17b7b9e997c8e99cfc250b0943916b7dd6a6a692c36013d2eb4ba51a6003ad84d889438843497eb37e2bbb27764eec92525262c4e2b8d2467bbdb7a6dbd24ec027602fa1c659a4af99af99e228caf91af91d988a07d98c64afd845775ed38bc30d53f8f4a7f186aa0061aa7f9a7f1e982c7d2ff576900b63362aed204451c449e9afebf4bb15f764aaeeda5314eb76b76b76b76b768badda2e915875bb459ac1e9283e9adde3c0e3c0b6edf9d6de9b6f4f3ab76b740fc07e75fbceb4bafba175bba5c835d21ae90885242963a48f251f21aa5c0d62e098e102040d435abbf2fcfe98260982609826098260,0x521008122044092464822304094aa952538a412334d29c42080402010080418e4088163d897e4827e4b4d2aa55a5ff4d208104141008040204820784e6a73b019d33011d3381ec73d339dddd439e1ca6e5d738e363009d3533009a567603f7ed63001e44c0069292fd876249ebba49ebb9ebba4a4862493ba627602313bfdd189dfee4edce4ec027720c813b009dbba493b779053532f99b419c090644be47209058ef624a4c809dd84ec07fa54c6661d41d470df4a881692054a98c8d090242eba7075d434aa95672eb3920440b9d5fe3e9fe63e9afeaeab9d4431c429ba1008106b48804020100804020a05d100834882dbd36de90f483d2e74661f384020,0x5b0e831a675edd70a73e348daf076db5edf6c17b654a410d14471406434dda01daffdbf76ff14e7ed8be3b9fbc60de3053e8b489c3a3f8c14b2965096afb5057b519d467519dbd9d46720b1d2340d9d467519d4b08d84495fc8d82a44977025decac95058e8ce8bd36753790f1ef21e3a5f297cbe3fdf32e5ab7dfc8bf969972b0a30a3984b56c2f8c2f979e4b57be356b3c25abb7eaedfabbdf576fd5de57ad5dbf576fe5abb7eaedfabbcae63ee612b99bdcc7dcc7dcc25abab215325de4a44c64b96aedfabb730fa0e9532419026473204c8c6952a2054a8411f34ab68a4092e52a64534821022058e13f8904a554aaae1008040206443484020100804020,0x8abf93c1d0545455ae216b946b946b946b9bdae51ae5055ae5112d705513444b5ca13b9c17d15ab415ab427637ffa2a2ac920ab5c386b94decb9d93b1a1e76c9fcf5241542a0709c21c1dedbe793dfecb68453ed2274c8fa4e264e26d728d7284d864e068926f344c6a1a25513681d76b5c7d8a73fa909b0e2fcce7dfc9cf7cf5028140a0a12e8f092e9e08b6f0469e261a4c34986930d2619a6d3530b6987352330f852a54a952a497554a9986acc354e7875fc90f9f7f273c1673ce7875fcdfc9126e63dce18e8a0e9fb7d3e786e6e4369b379ad8893b30e7f9c31dac3970e43fdf3faea10f2684f7f041ec1e314a713e7343b1663cc844c2452bcc35e8457,0xdc0a549b7554a952a5186d83599b71d6adfecdb8adee36e2b6aa7bae0b837b249cef7a44292904c7274ec2bd855fd8e0d3f429fd13fa27f44ff7a7f44fd8ace91b269fd18a8e098a8c12bf857f4321b111bfb111e91c5611cd8ace89fc609a7f47f4891fe09888d0bfb28264937bf9eb248860a4b4d8e4d0b1c9a16393385e801c0baeb0ba5876383dec707bd8e0e870b50a50b40bb15671546b221592dd64b7592dd64deb25b95d4b72ba96e9fb159dbc6c1a7f6ec54704c547ea5155e7d15e70c670c46c446fec447aa55528ffc42c589c571c269d255ff8f86a2b0e118d884edd648c03592df7b249cef7a442929042a2a2aff415822793a0ad515ab4ab4,0x4dba966dcf0db5e26dbdd705c1705c1704d5c17046bdd7046dc17039db82e052a4dbaaa54a9528c36c1accdb8eb56ff66dc56f71b715bdcd54f7134dd85367a3d1eaba657c6ec2b0ac2b0ac2b0ac2b0ac2b0ac2b0ac2b0ac21383b08ced85bc66c345846b3d36263d07931eaa5d85c31610961d84bc6c2c6f1bc6f1bc6f1bc6f1bc6c740f1bc6f1bc6f1b6e28bf1e378de378de378dc6e378de371b8de378d9e8f55d3122d3fb9d3d8561585611eaa933e4d549b1b1cf3c6e6ebcdd75015ada6f5e6e6f375e4f4d8135726616579994b6601f5c3d836af15c5715c5715c5715c57e036ea59b73c36d789b6f75c1705c1705c135705c11af75c11b705c0e76e0,0x24c93d27a4f49ea0506f4f58b26577ebbfe3ef87e2e0dff15fc20b93920c5e9d4e8ec5e3a7117e7178ed3b6faf7c5f17c5f12d7e25afc4431f12f78ce309757a4babd25d423b5ff17c5f13f55fab1775e8beda77c5c64d8679cd86799c5f0e2f97c4cbe1c3026b099834266732a59b71766dbdc6db6601f7c0f60daf915c56706dc5715c5715c5e99c1b715bfe036e793c9e4f2793c9e4f278713c9e4f2791b3c9e4f236793c9e4f1cecf2793c9e3ee63ee64f1cc9b731f731f73031ccdb0c7336cb26d8631cd9b61766dc5715be6dc573c6aa9e4dd79bafee5b15adbdcd79bf73375e4f8d8135726616579994b6601f5c3d836af15c5715c5715c5715c57e0,0x1682792e4b92e6371c5cc69725c9725c972198e2e4b9b0b92e72ed7c798f6bf597f2ed7c790f6bfb5fda9e76be9e71cfe3a6d30834d3e53e69d364c41864d3641664c7a2b9172b9174c477174767a49e93dc905c90527a4f384e197f3dec5e9d5c1e2b8af17a71c578bd3a9d4e8c030722fe65ea257a89f379bcc0e799af44f9863351212bb62e0e1b4e1b0f69a97ec5c9fd8bc5f9a278c9b498898de881f80e3c87c0710384c1378c57103881fd7b7d7c07e038cf19ee482e48233c678cf0c19e192fc63cc6fda7178b838bd11c790e78a9e62e4d3c8cf8bc32e57b8e5ee38b92e4b919f8eee2e3b7b8b564c8fd77f6c2c1dcfc732b364c0ce64d36090737a45,0x5cbe01dcbb9772e230e5f89c4e271389c4e271389c4e23eee8f1389c4e2713888dc491c3d1e27111b888dc4e271388fa262b87c4e271389c4e24dd9ceb3a8af9b92639688787e8f0dfb46cd1fda2e5c605cbb9772ee5f89007e21089cd80a1c5c04ce2e4207179b269b44d4b8bf0c1345dc5c83ce2e707aa07d1b503e8da870994388bd3a9c706b8b9c45e9d4ea753a304ce22f4ef379a3513e68df379bcde638f379bccd7f9bcde620e33d7d1a39c3e71568fd2a9c553820c34cfb43838a45e9c714e44f18891ee37f0636a0c3e3da6f881f80e207c741dda1bcfc757c7b0df0c0c0c0c0f7f2e56cf86060606589e6c4f363f1d4f3963a9e6c4f3627968279,0x6759d5ca6e759b720f72d1abe0f72d18bb3a753a9d4ea753a9d1d8bc762f182718074e8ec5dd636a717aa2a8aa2a8aa2a846b6ea846b6ea88d130b1a2344688d16d8f15afaa2a8aa0674cf5f4b7933ed9e47fdf6c8bc3fdf6ae1c9cbec5e52e9d4eb6f8cb6f4e3e9720f00983c9809d43c3c09b0f9b01c83d20f483d20f483ff02ff8f89f13e27c4f89f13e27c6683cf89f10f3e27c49e2789e2791b8f8de19132791b8f462789efdd4b8f2789e279f48c530c9e2789e03f01f80fc07e0f62001e06087e09f1fc7c4f89f13e3c78c71f1f36e536e4e41fa21fc30787cda607cdb96893689368f0d568787c7ca639772ee5dcbb9772ee5dcbb9772fa2e5dcbb97,0x5ce3d86f5005a6a60c0f7abd5f7abed9ea00b91061725cc6e38b98d2e4b92e4b9b0b92e5252524f5dd24f5dd25252525271cef8e7abf4d4c93e6f57ad65f7abf9124f1bd5f7abef57f1c5c9729293bd2622637b9e99278e99ce13087c610e45ebfbeba6a619e33dc905c904678cf19e1833c317b8e5ee38b92e467e39dd2593bb24949498d738d534949c73bef716ac991eb5dffbc956bd72b1d364c47c64d36090737a4526a854140a0f8be2f8be25afc4b5f88863e2de9eb164caefd77fc7df0fc639bfe2bf841727241e309778c8bd3a9d1d8bc7691a87178ed3908ff135ff7d79f709f70b8cf8b8c8bbaf45fed3930f45bc4c994074c52c7a7272267226,0x6db5813b6dd636a6faca1e0681a50e8f70a8523de42d4be27ff211967e368f00476dd51543ae73a7d6369f57d5f57d79dce2789e2789e2789efdf1d2fdf1d2fdeaefdeae8dee3c644f8f0810204fdde3d2e3d205d2581605816058160581607d63e3d60e3fa8a92c0b024b02c007803c01e00f0647e3ece3d26233b67613c24b05160581605839dce2789e2789e09032503258e90485250a4aae8dee3c644f8f46e3d712789e0810204e3d38cf8f4817491522a4548a91522a4548a9388f8f455c7f51524e134e13491522ad87c6c3e361f1b0f8323f1f613c4f13c931020409e1245544548a91522a1ee373e0c5320c530f69bd5cf4ce7c741d7386f53475,0x3bd924e77bd12c90a49bc10a8abc8ff444f9bcde6f379bcde6073cde64ae3824ae382c31586634ad37f4ad3790e148d344f9bccfe9123fc12569a17f6504c926f7f476c91db243040e6f50838877a0e20838820e57de0e6faf37af4419ba0d2ba27cde6f379bcde6f379bcde6f3039e6f36f60b7b5479551ac70ca75dfebf5c57bdd6fb8d738d5384f34881c07105234d13e6f342a150340c8f70342a15407854294b40d035515455154235b754235b75473a06d3033ac7d30ac7853a4b4f66beecea334e330d2d3d9d46833038d0fabeafabeafabeafabeafabeafabeafabebb23ebb23eb1b271b06fabebb23eb345])) (by decide +kernel))))
  have e8 : 252 = n28d8.length:=by decide +kernel
  have f9:=S n28cfg (nx:=n28x8) q8 e8 rfl
  have q9 : L n28T 9 n28d9:=(A (f9 n28d9_0 (G 2657 n28g (Y n28j 1854 4096 [0x153aca7d757d7555f57062aa0c5553e85583b563ad553daaa99aaaa4f759491aa7bacafb7531bebf92afaeaa9534e5381f61f605e1f74e5394e5394e07d87d87daee90d0048683ec02bba05e0102fa7002bbabbad802bbabbad80307c6435ac4341f7ade7c05fac05f4e6b72a65481554d5902bba01d68fb5ddd6f5d39eba73d74e7ae9cf5fae9ca73d7eba729cf5c35538bbbeb00fae1aa9cb13ebd621a21ada1f6435b40bc0bf6d3805fb6f45029542abab3e8ab65e4300768076eb6dfbad0d54e7adcbfd7b55e05e876a10fbdfb7d002fdfb77d38876e6ee6ef567d1d00057776aee807a0dacb5aaf6d7f83facb595f6f0d54e2f7d7c5a7dfaedf6e35597ed,0x14aad4aaddf56a556adc9a490b56a55697e5f97f5697e7bb8f8fe5f943fe51d82762ffc14bf2fcbf2fd6e4d2ab6f76ad4a43cf1d0a4871ebed2e2ab66946feb6865fb7d97f6e92355a8d56dba444214f1250a588522969c7d3bba9764bb25d92edf87e1f87e1f87e1f87e135f87e00ba40ba40ba40ba40ba861a5fa0174817fc3f0fc017fc08fec7fc47f69fdd88f622976fdf87efc3f0fc3f022902e4417fd22078e87f21c723fb54ba77fedfa48fea2c8a4cd5f811fc3e55b914918175c4882e47f073dbf5381f74e4354d369a6d34da69b11d623ac47588eb116dac448eb7ae9cf5d39eba73d74e7ae69b4d7adb7af3523ebd621aaaa54817d552a54a9d6,0x48de4064db586dfc8ababababababab53cfa9e7d4f6f53cfa9ecaf553cfa9e25ab53c4b972ef7f7bfe5cb96aeaf2a9e7d4f3e97cfe52987f291cb47f2cddfcb57563f64af92d5e5f029ef029ecbbdff38afe54a1fca448e50c7f2863f9495f25ca8c53c8c53d95fdfcf496adfdfe2fb7d26dae6bfbf92d5d5d5ef25ababababf05afc056f837f837f828834f04df012d5f8096cb5dad68977bfcd5aa4dabab15f01c78169fe9bdfe9bc96adfe9bdfe9bc97792bfd3ba76fef7f7f7f7fa6f785b5a1210dae843ba9bfb4da1149bd884709684b4ae8ef023bc142370feeea6fca37e3ef9ffca1c152ec90fff6dfdb7bfd6cbf2fcbf2fcbf2fcbf2fcf3cbf2fead,0xccd334cd4dea7798a9bdfdfcefad684c486d743155d37f69b431526f6314cf3750dd6e2b5d1d332391d499a8623dede62aba3fccfdf33e6ef23c8ff4abababababababf03fe07fc1bfc0ff80944df2553f03fe025abf012be45f224afe45f9bbf4abab25137fc190be07e3f8d8690be84a63bedf371123da84aa6f92a9d3b3e4a3f64b6efc6f8237c16efee37bfccfdf33e82a2aff4ca45fca45f23bdfdefe448e5cb47f2d1fababababababab7eac4b3e259f12dbc4b3e25b2bd44b3fe012c4a26fe5cbe7fc025b289625ab12c4b97292bfbf97292d5d5bf5757944b3e259f8fd37d0be85fca6ecbd9fcb47f2ee370fe2884af92e55a8965a896cbb8dc6f7f,0xd8fe416edf5bb25ab5bb25aaa54a9df554a9524b575496ad4addd55bbab0ccc10be85858f9b94b66163f3760d9f3d25abab3d25a3e595bb2caddd1fdc6fab655536555356a77d55365553655524b54955efa94616b1ba154b58d492d5ee37ee2aef4737a38a0504ddfdb3b9dcee773b9dcee99a9335266df3352669a6d353336998dcee998dd554a9526e52a5dcee53335599aac7c1d55286aa92553daaa99aaaa4dd54dcafb7531b337c95666527bca5fdfea177d26dae6bfbf9b9dcee776f373b9dcee774cd6b998ad99b7ccdbe66a20d2669b331b9dd331b8898ad662de62de6e9a62a189dceea78998e266313fd37bfd379b9dcff4defedb79bb79b9fe66,0x14736efdb675f10d62c290c01da01dac926c2b2486f276f66485d99b47e47e50ed821f9da8e239bf6bfa39b714aff2767eed5abc437296020ecf62d528521ba0009ac1ed358300f41b596c2b257db9b49dbaf7d7b8b1bef5eb7dac926f4737a38a0504def9be6fbdb4391b04362160d037296cc2cbe4dd8366d57575757575756235344b57567a4b567a4af751eea3ddbdeea3dd636c83dcd8b2f7518165ee157b896adee2552a496aa952a54d59e92ee2a9ed5d5d525ab52f7557baad9554d9554a953beaa9536555365553b8dfb8aa4b5494ad8ec53704131bdd55ee524b57bd1cde8e4d369a6d7c7f6d57575757575630b344b56b76faddbeb77bd6edf5bb,0x12c85dec46076a18042e631da9dab0ebe0a300c15b1d7eddf5fb77d7eddf5fb77d7eddeddf6c75fb770f07f9dabf0c2fe183f742b42fe3857ddfdb77b77d7cdf75ffa1f8ff17a1fe11afc907fd7596afc70b75fc29462947b836c6e1f8f5cc43c643e643c7b0aa05028140ff87fc3fe1ff0fe6b34ff8bcf7ef3dfbcf7ef3dfbcf9a7e6af3dfbcf22f91bcf7d4a952a54a93d7329bcfab79f554a952a54a98d5a964f5490a9d52153aa7ae67f824710bf9aebfe1704d071f9423f28402d074737a39bc0337683b600cdda0ed8029122448912243d6490f592448216d076492cc43665bd99beccb72cd994b72cd994b7b30de4edda0f66006cc6492cc643f3b50ed,0x375badd6eb75badd6224e3bb1d88ec47763b1d8ec4b0f758eec6228c8a8c1191a22fc48dd48dd48c7762a35b1e9ea31d3fe8fd3df8f4f5bee9f75badd7a7dd637e48ed9d0f98eec42dcc2e0c2dce42fdcb6f72dbdcb6f72db63b1d8ec763b19be9a8eec4b2592c964b2592c964b334592c964b2598e964b2592ca952a54a9531dd8d58eec4b3674b3248755480daaa412b554e05554cd555335554ad6ac76ce966ce9642ef6255a655c655a637ca05028141b1d8ec763b1d8b6c4d47762592c964b2592c964b2599a2c964b2592cc74b2592c9654a952a54a98eec6ac7763674b2592c964b3244755480daaa6098eaa9c0aaa99aaaa66aaa95ad58ed9d2cd9d,0x142feffcee0906839085b421c83446fd58de44dc8a4d9bcda109122448912244970b3f69122448901e420f0703dbc1e20d60f52b9ac1ea100f39e9a0a0d03d341e64901e641d04c7bf91bb0472a655b7d387ec3be906906a6a448e7a76e0f1ec03d6efeff05047ac9274135068841a9bd010ca7ed95bd75e83cbd07adc87d93ac385f108a51c394290fefe9290535fdfd92448937b2489122435a13595a6bde6bde6ba20d0d734d6c921ad905b820b6feff34566a4482a6b3835d37bff3bdefefec923fd37bfd37b2dec9fcd66b359ae9bdfe9bdfe9bcd75ff0bc2d0efed3684526f621415951952ba38d68e35d08222a468d0a9185e16877bf15187e33b175,0x697f9e97a5e97a5e97a5e97a5e97f3a87ced9e74c7ced9e75228ec4893f3b679da5e97a5fced2e848a1822246c4ac8d846c234bd2f4bd2e9147679ddc3f9db3f522474ad2b798ef31d2acec242737b26e9127dac3da5e97a5e97a5cf697a588ef3a8ef3b4b1220e082d98a182310b616e97a5e970c31487348734873310c4863a5fe7a5df31b7911d3b7911d37ecaa62fd8f98d523bdfde625b0d7d4abedf1767bcc7bedfa59cef7b29bc13c8ff44891224489121ad09ae86bde6ba1ad9c8e8c8866ba1ad92435b20b70416f561ff561e43852246723a1ad7ecd7435d7fc2e0bb51910e8c8874ed46570acade91a6b8d35dbd2ab61fbee8fec61c5ab47f82d58,0x18feddfe0bd042fec8f59411eb23d49bd9ecd9ecd9ecf7b3d1b257b2df572ae5bef8bedf50b1465a1cb0b71405b823fd38a32f2cff4ff5fd7f5fd7f5fd7f50aff5fd7f5fd7f5fd7f5fd7f58b8862e6098b99717304c5c4023c128027170ff4e2e7ebfafeb173f52245098909142b462cb31113111317ebfafebfae6b1708c5c3152e448c50b5bcc5bf2c898bb119b98a6e47b188f7f5fd7f5fd7f53dfd6de99aa3a2e2391c462e50c597213105bcb43059616c2dfebfafeadb2cff8cff8cff8f2db1fe9fea15feb0f7963fb3fc31fd9fe1c3de09aa6222b4472ea9894ef3126c11a2d6f23bf2d4d0c5a518a1310b7a505b821213d292b1213a5e97a5e97a5e97,0x91ed5badb17d0ac5b42b16c5b16c5b16a5076313f618964771f643d90f6ad8297b6fedbfb56c39adb998b62d8b62eeac5f662cf58bf956f5b46622e3d9895ba2eb70366e06cdfc2c0df7271ee4e3dca61c47763b1d8e051dd8ec763b1472391c8e472391c8e471e7a391c8e472387623a8e472391c8e476e1c889119181a9844e3dcfb938d8ec51d6751d246736034e006cdafd9c2f1d8cd4d9e79c1e7cdcd1c45de051d4723a351d1a8e4723aacde429c291e6ea9c1aebfda1c2da10b685c62d0ee3168771848912243d6577cc8f592448923f431fdbc7f6f1fdbc7ecf876f6878fede3f64923f6416e082dae1fcfb7eef61c62d0f68771848919f0ede3ff85,0x66d64747cef87ac8cc5db5871c1d75e8a052a85526d4c0be08ae34fa0540aa68cf5f6858c8e8f9eb230359f9e288a22b0c381ef4a0b822ae3538d11d04d054402a9bd010c8642f887fd37be64336f5d7b595ed66dc8cdd981045459160c9b6b9afa0dd8cf6b67219ec67b26b3b419dcf3ee79f73cfb9e7dcf657ab9e7dcf657ab9e67cb97e7cb972e5cacf959f2b9e7dcf3f4f73932e539128cba5650c7f2863f951f96c7d1f96b2e7ab2e79fcb9660f9736b4aca18fe50c7f292b3e5b1f2567ca8c73c8c73d94c4bf950bf978f94d4f8f8f0f5badd6eb6c5b16c5b16c5b16c5b17d98b62d896312c6258c4b189dab6c4ecc462d8b62d88c5d846c23611b08f6,0xd8f92e17e5460bda305edfcb962f8ce4ca85ff410e5cb554863f9431fcb4ba2b1e5b1fa5d158f2dbca2a9dbca2a9bf972ef7f7bf05955efe51d0fe5f9d28f9c741c818940669419f3861c8ce9433e94cff3b382a0c6714b054cf597eb2fd65facbf591d0f82aacbf591d0fc6d5659df4a1f391ff9dfd29f0c7c319ec7d9c743f5994bacbf307a7b9c886e7e35a5760c054f82a0cecf9eb3f7dbeffc761eb3dbbf1b598dacdbbf9ba9b4ffce1c9411a5251f382fe7f9c39284a080543dce4a2838153eb4a0d82a2032682a9a18444d9870c9c96b195c39033a502c67760867190da84567190553467ef8150cd677b590eacd7ac90e4bf5dc97c8ac8e84105559,0x1aafa98a2aa9df5548655533555492d095246a92d0957bea519e71d0abe72aa953143042fa160723f554b66134fcd306cffea776645f22c3f53bb387b7c7f677463fb3ba387b7ea857540bea817d59a6d34d88fae91f5d22dbd74891f5dfcf7ff3dffcf9a7e6bf3dffcf22f91fcff5d52a54a9f5d53ebaa7f3eafe7d552a54a9f5d53ebaa7f3eafe7a952b02f9c69bed9f0c7ce30dfb0e30df38b338b37eaabeac6c3a8cabf3a51f3e9418181818181818196617d985f6617d985ed0c2f686178bdbe2f6f8bdbe2f6f8bde57a8bdbe2f795ea2f785e9429caa7e753954bf55fab85f85f55fc2fc2fca2f6f8bda9539b5a565defabf7e5ca18fe50c7f292e17e5,0x1abab1fb257c96aeae8fcf2793c9e51fdefec228b5b08a2d6725aed77cb5b0616b392f7b5def6bbdd85ee0b17cbde38a0b17ba36fa36fa36fa36fa373077c1611b7d1b983be04746ef77f2c50c37b0dec2ab00cb582c30058b5863025bde0eac22e2d64b7be5462368c46f2e56195805714300adf58160fb07d85eec1fbde60efa369c546dfdefd56196ab039128ca9430a7b9c99628581608726c0161f058608726f98c97cfc729b03182b7d1b46d1b46c2b7d0a5094300ac2b7d8250c2289a6d34daf8c1836234248d095aa12c284916d424891a13e71ff38ff9c7fce3fe7269f9af38ff9c22f91f394254a94a2aa95215d552a54d09a12a684d0953e72af9c,0x36f66e37bfccfdf33c3030303031fc332917f2917eac8ef7f7bf9123972863f9431fabababababababab56d76fb5dbed77bdaedf6bbcaf56bb7d18d76af7f2a31f4635de56bb25ab6bb257eabf577a97f52fd57ea92d5d5d5ababcad76fb5dd58e737d0be85fca6e53d9fcb377f2b9aaeaeaf71b87f7355b9aaeac51095f253d25cab522335a9119e5dc6f7f4737a385d57c3a13be5f1fef907560d04a18342ab0ababab0c6165f0ba98597cabab47096aeaeaeacb68ba896adfab9e3f3c7e79be78fcf2c7f213c7d193cca8c9e659e12d5cf095f60fb0df66f7fb183ec1f615756fe4b5756fd5d8fcf2c9e3f1ca6c2c7ce84d858f91b1851858fcdd851f3d25,0xc751811d0bd50a2d1c6d3d61d2247b0029e0f53c0017b3d5d08d4646a31d03d25abab3d258eaff8140dc0a069e01878061e019810644e1b9d0c2373b035cee04e74f00c73b5c53c1cea31d0741d0741d03c118e83a1234e83a0fd57eae04a7027d4bf55faac3557d86462bd191d269c501af80d0d7394b7e1d533418783e78064d3f1d36f215f84ad91d36dd08d4646a31d08eb813fbf28df9442b1c1f41f3e41e50ff9455d5d5d59e1577fecbff65ffdf7fecbfe8dc76411effd97fc96aeff92d846c23bc8ef7f2246c2361125185abab46e3b2ffd716ffd91d071c5436215838a5d86e2247b7e1cf1586a52e2f6b1cd5757147252da253d25b7b11bf8a37f1,0x2728615bcefa26f3d5983c5067528de2158e8392aa9ed34730730730731da68f6cc9b11b1a477ce33db35b8571af3c6bcf6e15a9464511d42b53143005b0390160b6d340bbe3060d8176623665ab330b3116d662246ccf3f02f382de760f3f02f3cd369a79db3cf9a9179ecca54a50a54a952a54d994d994bcf55e7aa722952a42baaa54cd555335554f65491abd939430ad4e3c84779eabcf554a98a182105a1607202eaa96cc26af934c1b36fd6cc45688b0fd6cd0f6c07f6f38fede787be054a952a77d50aeaef8dddf1ba780029e000a783f802a31d0741d0740f0741d0ababababababab4612a31ea45ea47791defe448bd4015ea00a8b668c741d0abab,0x7b072fba1cfe0e4390e4390e73541a4506fe8d33ec87f21adfe4b8edbff6fadfe62eb67a1cdd439fc1c8721cb98390e7e55bf6f08c83571ec837b7efc3b7e828282829a6d34db2ecbb2ecbb2ecbb2ecbb2ecbb2ecbb2ecb9ded0bbda177b87b77b87b77b9a6d34ef6d9def2ecbb2e77bcb90d5cbaaa952a54a9cbb2ecbb2ecbb2e52ef755deea9ee5d8319720c553dcba78b554efaaa7b5553355549bce5d9765d9765c177972bedd4c6bbdfc955ded4feaa6280ad280ace48a0e49a4a26a289a0ae68e4b3251668a2cc15d98e626acddc5398b33ce15bce15bce15bce15bce7286159cc3cf34f39ca1856fa46f3d98e4aa94558a14856a66aacd55b3552366,0x2a42b0e07844500f02b05856158703c07846828f707ba283b415f51406f41486d374166b622274c39fe0f76b7fdec10ff8a016ffec390f25f78d78af274166bfcf8ba0aff53ef54e1ca7aea7214ea70aeba9d4e1590a7c6a41d0553cd53e35056c4753bfc3b6daf6fb60bdae34455b2f21b88f5b5bc5c23cdda01daffdbf5ff8d415a9cae14fb74ad2a324c38e48a1b8a40e81d0e3443afa0d059ba0bb5117415f7ce6f41b5258d3fca176c101c021911feb27fabedf1aabaf54fc5d11d4f6fb61aacbf6e2c26c9e2c65c56eb75bad8721c8721c8721c8721cf60e43941ad6a0d6b506b5a835ad41bdab6837b20d0e4390e50687247f11fc47f11fddab7fbb11,0x4a89a874a82a08950542952a54e04a54a97bb52f77561d2a0a88cc3aaa406d5528c5335554cd5552f76f76a48d57bb7bb57c3b561d83aa77e51bf288583f83fc1c48f943fe50ee773b9dd34ee52add4ab752b7a956ea51e81dbb6d2956ea51b9dca51b88fe23f8891dffb791de47f11fc6efcee7766aa51152bf46599143f909123f894891ec448feeb823dbf1e9b9dcee3d377cab7cd51b95ae2479591fc7bdbff0560f02bc6a9a6d34da69b4d36224b224b224b224b22d89644892d4e15a9c2b53856a70ad4f34da694ed94f9a915392d4a952a54a925a925a953d553d53953527286a6ebd94a9952cd2952e6aa4b5294722a4f496afb7531aa7f92aa9eaa9,0x4f5625b19b100a6fc53d58dbfcf1bf746fdd6ff3c1df9d083cf434a8774adf1bbbe374ef4db1de9b63bd37f6d0e95054150541de9950543b9dcee773b9dcee874dd0e917088b84448ef70b791ded9c26ce111874a82a1dcee8ce32285c242448b848c2247b3622e11de9b6ece11de1c3a461d8d877e42a0a83d373b9dc7a6e83bbdc2c0a06e0503669b4d369a6d34d88bbc9177922ef245de48b67792245de61d2a0a82a0a89a874a82a08950542952a54e04a54a977977952ef2ef30ed5876334eaa901b554a314cd555335554c742e4d491ab1d0b9357c3b561d83aa70281b8140d9a6d34da69b4d3622f7645eec8bdd917bb22d9eec8917bb874a82a0a8,0x1c2e0aaa1803343550c3ddbe37ea5c6eddfdfd974c3197cc31fdff71b8dc6e371b8dc6e371b8dc6e371b896df96df96f7cb7be5bb77d974e5b7e5bdc6e3712dee37f3bdeff1e07bcf7710777c75dc1eee1fd974f7bff6de6f3b8dc6e371b80bbdc3fc6cb71b2ddbef7c8be477bfee1fdf0c7c3371b8dc6e371b8b77e5b523cb6fef25dfa57ce0f3e707bd281ec1e03cb51a57cff3da807b5883c58e94b1f9d6247d6a162fd8647cb1fbbe7fbbe7fbbe7fbbe7fb90dcfe723efbbe7fb90dcfe77ee3fb96286e60f01e03de6d695f3e95f3e956a08f88fad42c6615facd6286e7f3fdcfda7f77ce72a7a519d079bc7e7aa0f63a3c6b4aed6a08f88f88f88fbb5a8,0x1a46cf2de93c25ab9e12d846c224afe45e4b29565925dc6f0bbabab144ab4153a4f212b3ca6f4737a381079a2b339a083a39bd1cdf35747245436212b33c52d86e53da6820f6041c20fdacabababababababababa964b56bc495eeb1eeb1eedef758f715b1d81077bac8d7badec8d7badec7b896adee25b2ad954954ef53655b2aa3094f4963aef3d25abab2b63b1ee04abdd550efc2f7c141416ac3f8e81e1785e1785e1785e1785e1785e1785e1785e17859ee166770bde3bcf70b6505d90c133c1a182a9785e1785e1785af1c2f1b438da1c6f7e376f8dc3ddbb3c1e376f8de1785e178de171b8ddba18dc6e0a0a0b561ff560740d9e0d9e0c740f0bc2f0b,0x2ee771c21cd1b9dcee7755777ddd3eee9f77bfeee9f7670a743843fbba46fddabc8dbf88d231bf779afdd9b9ddf766e23548d5235779ba9566f54de4dc7bd556aee7755773bb35fbb23f77577ccfdf33c900c92cc930c92ce67bf925981d48a1f0848e6a4a448f6239a920191ede1dcee773b9dcee773b9dd52cdcee5e26e8cd6f19ade336f8cd6f198904edc900e335bc6c665791b7f11a46363366b198dcee8cc6ecd7352247791de6ecd7353d3741dde7a6e874dcee7766b1988c66f1bd1cde8e4dde4791fe90e27443621a47b9d86ea54b258bb25abed42eaa17553b52aead1c25abababab8a397512d58fdd5cf293ca4f37cf293c4153a1754f291b3cb7,0x4c4a6d4c0be08bd59f4711eb6b78b84719e5e4bc8cf77585323bbe6eb2b8eaa3e39957f8299e85fcd75ff0b82b0397ca12f94243160799fbe67ef2189bd81fb10c4dec0fd8860be4be60a08be7eccf99efeff33fef7d85f3e1b0473efc7d723d91df807323571e3ef404f864f67f49ecc9ecfa0fa9122448912243d647aca51328e90f5924489361527c487e2b7f8b7fc56eb5f89fb75afc4fdbfc44c676f607f8add7a4baaf26b3b7b75eea22f4976dfefc4c927c4c8be60beccf7ffafe85d5faf991eafd218fb607fac9224d85489098cedfe22a3fc5f77ccfdf33e6ef23c8ff486a3a21f08699a92d2a59ba2ecdceeed4cd4e10e9dbc1b9dc70c6ee99e6e,0x1de89b7f352dfcd4b744b951db85d44dbf99222559799950d4150d3ea18f16af39f1d91d94bfc57ef35057f5050da845554d5854a4a57de35e28381742e838c92651d23951dba260b0d136fbd9542075081d579896559503a074c481d65595decaa103bbd95f40c4b2acab2b57ab4353e803a0740e97932f03a65e074679792f3d00cf2f25e7a019e5e4c4b2a6259519e5e4bc860cf2f25e4306793dccbddccbc0ebba8598d3277b23d29593befd98977312cabbedf4e1d2454a4a5492f233ddf114bcbbe3995c732abdc75bb2abdc75bb2b8e6571cca972fb2a5cbecae3b375952f38e6571d9baca8c6639dccbccbc0e81d32f32f9811d008a624c4b2aca989,0x5f58df54ead1c8f4ab2475057f505790e1649251123951d112d4744d37bf830075061f579896540eb2b9bb0759542fc757fd031265e1807430bc86767cbcbfd830c48632a1865eee075ddf62c3d77723be7aee625dd95772f218ee1472f2ef8e7f1cfc6e3addf8dc75bbf8e7f1cfe3b375f2f38e7f1d9baf8d1f1cee65ef81d7ccbccbd368743e625f655f312625f0c7c31dec7ddf375fc74169e39f7f7f48912247f8250542fe920a0922449bdfcf592443041768690d0d210702e85de801c0ba177a00702ea82ef505de0e4dc2ed01c9b85da0391447434c9224493f692ef94159244892e167ed224489122475285d64911285136ebd44dbdbaf5136f6e89,0x29234d1d1b8fb74b8f4de34a0d4f8f4b8fa2e8ba2f8fa2ecc7b08d9a6c23d98bed5b2297623da8b385a2e8ba2e8b4de34b8fea3f1e96fca37e510b47dab75badef7fedbe17cfb21ec87b56cbfad99e1bff15c5715c5715c5715c5715c576e2b8ae2b8a3de2b8ae28f78ae235bc46b789bf88d6f13b56f89d91b89f2bb5bf646ec8dc4adf138ae2b8ae27151887a87d43c719e50ff9456eb75b23dad4bdab7c556c715c5715c52c89b5bc4066e235a6bbbc050d90099b249cef7b2a96cb0b43176c924de0a81769da81769d9e47fa50d324892e152282b2489122482530bac922250a2691a89b7a46a26de889de89a225ca8e8175134f324c4ab2f332a1a82a1a,0xec763b1d8d52cc756ab55aad56ab55aad56b7896ab55aad6356b676cead56b1ab58d5aad56ab551a8ead56ab55aad56afd57eabf55faafd57eac74de63bb1abb1d8ad6cead5fe0b2842fe6baff85c142d9d02a1a054340b3ff946fca37e515f760bd8c16074e06cfb35c2448912244890f591eb28253752a43d64eb496da1b6ededbdf6ddba35b76f6e8d6ddbdbc686203b75a3c68b7b6d924b6d9502c1502e50ff940a5fdf118fb0a3e22913e29e1f7776072e19085a448bae76f6daa25b76fa71f4ec0ed1d2438e8529123c73c496fd3bd2f23d5dd92ec9764bb11fc12a2e8ba2e8ba2e8ba2e8b96a5d8a2e8bbc545d17c7a5c7a5c7a5c7a48dc7fca4de3b7,0x10673068306732a3fb938f7271ee4e3dc9c4339bf9a80d7f35c857f35c09fcd669fcd6f13f9aec763b1])) (by decide +kernel)) (f9 n28d9_1 (G 2657 n28g (Y n28j 1854 4096 [0x17f35bc4fe6b6756b6756bb1d8ec763b1d8ec54696b1d5a912cc75ff0ff87fc3fe1ff0ff8b3ab5b3ab58e9bcc77624763b12de19d32de54485d319d319d392b3bdd2de2de066d8ec763b1ba8011c7519715c5715c4bed19715c4b0f1d5c5715c631cc88ce991ae2912de23fb047a8e463b37db1d8a359d46c0b0201a0360680dc0b020183c0b0233a03406badd6035d6035d6eb75e04ebc09d6eb75cd3add6eb9a75c519dd545eea806c5fe1606c5e06e05175fb3d88ec5da8f05871d8bbadd71754475c5f8be2f8be2f8be2e357bc5c6f17c5bad7bc5f173b1c5f1775403406dd540dc0b0281b29630355cbe0b4ea8f54ae1d6eb75bae2f2165478baf55ebd,0xa3dca1d1ed68eb8ae2b8ae30bc7da50fd9217b23df64632a346d9364d9364d9364d936431e346d911aea0047b24641ca1e50f1c8704747b47b6dabc3a32e2b8f6fd106a7db64ed8d9364d93647f828dd42fe0306fe67609d6eb42eb42eb75baf7baf7badd6ebeceb75bafb3af8be2f8be2e357bc5c6f17c5baf8be2d2244891224487ac8f59625512a90f592448917ac97a91870491871baff1bb1b4f872362468e3184588eeb75badd691a6bde2f8b48908f8c8fcc8f8f510e1384e13856ab55aad56ab55aad56b7896ab55aad61a0dfcd406bf9ae5f3f9ae04fe6b75])) (by decide +kernel)))
  have e9 : 69 = n28d9.length:=by decide +kernel
  have f10:=S n28cfg (nx:=n28x9) q9 e9 rfl
  have q10 : L n28T 10 n28d10:=(f10 n28d10 (G 2657 n28g (Y n28j 1854 4096 [0x55eaf8d4646a315eaf57abd5f836fc1b797de0cab079e16cf3f067f3cf3d73399ccaf3d73399cce6475ba3add1dbd1d6e8e6793b7558475ba38f5cc8e3dddd0b616ff460cff831e7aac2ac1e7b99cccf276e8eb05475bc22eff402dfa1bcf167d9eb9aebbd5615615637dd4f3cf55e7aafdf1a8e8d472bedec6b7d02f3e2bedf65f7a11c1f9473ab4b54d0fccd4b54d23934e673399cce67347dcb51eb98b21f2590f92c87c9643e4b21f3d4596a2ccd164f5cc593d1d8aa3f355f455472acd559aaa7ae65547ae60f90f92cb97966a86d48d7a157d01f95beab50ad595f555e8e597d5bacd4b55596a9abad53d5547a6a15e1f21f31a59f913ecb2afaa7ae6,0x20f735834d2be6a70e6e07b3760c6e579b860f346e1fb1839ba1d57c3aaf8755f0eabe1d01c3578c1e1d9a874070d5f1b10e9bb46aa83dd5f2fc195f555f832be6aacd553755226e01c357c3b97d0ed57d850bf42afa00f6c3554078fcbf06bacd0c1ea8c1e6aeb54f4dd65f5736089e9b8d42bc070d5f1b0efc990b0eabeaabd5f555f832bf06ff93c0e43c30657abcf00e2929c84b8312abc97fe4f025bddff925462bd18af462bd18af4600f1abffe518af4600f1abfd61184a10a721c910aafc195eaf57f97e0c787fcffc9e04afa1bec94078d5e8c485462bf42c7ffd0393d0390f75c14070fcbf06ba9e1ff3ff3ff3ff3753c0f496810aaabe9ff3d25,0x67770657e0caf75ceeceedd5d73bb3bb7575edf16eb22ddf41917de0ccb0657b23c460a7ac9a1730e7aca775d6c861677592f55ebd57af55ebd57c6af55eaf8d5eabd5ebd020357ceeaf55ebd020357ac2af5916efa1e816ee0caf57e0c7bbe0b579cf8f869dd8d8692f9d73bb3baeb65d58b6190101abd7b30abd57ccf2f999e5b0cd5788be6f13355e299f78a6fa42fd023e817c8a591a052a95e455f33daf88dd6f13351166a66aba9173399cce673399ccaa9ccb5dde5aeef2d77796bbbcb5ddebc4cd4b5bc51ab5351bbcafdde8df62c6ad55e456a7ae65a9eefd912f922df6466791bc4459a889eb99ccaa9cce6ddedde5abeead48abf0657e0c3079a,0x6375230e375616eb75badd6eb75badd637e4f93e4f92ebf27c8e673399cce67339a34f634c69230d230defbd62376376362eb75badd4ef0e37e4f91cce681b755036616eb75badd6eb75badd67ee3b7551db058ec0d8edd6eb1dfddbac7637e4f93e4f92eb1bf27c9627e4f93e16eaaeabc6921606c0dcbebadd6eb758eb97beec7634d446e5140b940c2885d02d02bdf9f2aca328e8573399cce6bab991be5237ca46f948df291be57ca11a46f948c7ae6463dbbea05a0571abddca3281fbafb655d7d17c7b1f6e6737caf948dfba8df295eaff43d0c1bd057abd5eaf57fa1e87a13ba5bbe816efa0eb])) (by decide +kernel))
  have e10 : 9 = n28d10.length:=by decide +kernel
  have f11:=S n28cfg (nx:=n28x10) q10 e10 rfl
  have q11 : L n28T 11 n28d11:=(f11 n28d11 (U 2048 186 [0x71522dc57436fa06e4581b6fa06dc501be9006a4581ae7e069c501a6fa06c0d7446fa068000190000640001900006400019036df40001b0000640cf4600006ba4c8b917d2ba038a715d040db7d6fa06c0d73ee840680c819001d1400019]) (by decide +kernel))
  exact hh6 n28B q11 (by decide +kernel)

def raw : Nat:=12298028010561429343
def wit : Circuit:=⟨[⟨.or,[5,4]⟩,⟨.or,[1,0]⟩,⟨.and,[5,4]⟩,⟨.and,[7,6]⟩,⟨.or,[3,2]⟩,⟨.or,[10,9]⟩,⟨.and,[2,0]⟩,⟨.or,[12,8]⟩,⟨.not,[13]⟩,⟨.and,[8,0]⟩,⟨.not,[11]⟩,⟨.or,[16,15]⟩,⟨.and,[14,10]⟩,⟨.or,[18,17]⟩],19⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 14 :=
  ⟨wit,legal,by decide,hh69 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 14 ≤ t:=by
  by_contra! hlt
  exact hh37 (T:=raw) (Tp:=n28T) (V:=14) (p0:=0) (p1:=17) (p2:=25) (p3:=29)
    (by decide +kernel) (by decide +kernel) n28B n28L h hlt
end PEqualNP.Outside.V_meta_127673__k14

theorem PEqualNP.Outside.V_meta_127673__k14 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298028010561429343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298028010561429343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127673__k14.upper, PEqualNP.Outside.V_meta_127673__k14.lower⟩
