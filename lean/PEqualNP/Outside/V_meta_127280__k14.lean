import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127280__k14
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
def Wd : Index Nat:=WX 484 18446744073709551616 32 [0x33ff000022aa0000322200003222000022aa000022aa000000aa0000ccee00000000ffffcccc00000000ffffcc0000000000ffffaaaa00000000ffff4c4c00000000ffff00cc00000000ffccffcc00000000eeeeeeee00000000ecececec00000000eca0eca000000000cccccccc00000000aaaaaaaa00000000a0eca0ec00000000a0a0ffec00000000a0a0ecec00000000a0a0a0a00000000088aa88aa000000005f5f4c4c0000000033ff22aa0000000022aa22aa0000000000aaccee000000000000ffcc000000000000ecec000000000000cccc000000000000cc44000000000000aaaa00000000000088aa0000000000004c4c00000000000022aa,0xa000a000a000a0000ffff0000ff000000ffff0000ecec0000ffff0000ccee0000ffff0000cccc0000ffff0000cc000000ffff0000aaaa0000ffff00005f4c0000ffff00004c4c0000ffff000033000000ffff000000cc0000ffff000000000000ffcc0000ffcc0000ffa00000ffa00000ff000000ff000000f0f00000f0f00000eeee0000eeee0000eeaa0000cc000000ecec0000ecec0000eca00000eca00000cccc0000cccc0000baba0000baba0000aaee000000cc0000aaaa0000aaaa0000a8fc0000a8fc0000a0ec0000a0ec0000a0a00000ffec0000a0a00000ecec0000a0a00000a0a0000088aa000088aa000073500000735000005f5f00004c4c,0xa0aaaaa0a0a0a8a0a0a0a0a0a0a0a0a00ff00ff00ffdd2200ff00ff00ff5fa000ff00ff00ff00a000ff00ff00ff008800ff00ff00ff002200ff00ff00ff000000ff00cc00ff00cc00ff000000ff000000fc00fc00fc00fc00fa00fa00fa00fa00f800f800f800f800f200f200f200f200f000f000f000f000f0000000f0000000ee00ee00ee00ee00cca0ec00cca0ec00cc00cca0eca0ec00cc00cc00cc00cc00c000f000c000f000ba00ba00ba00ba00aaccee00aaccee00aa00aacceeccee00aa00aa00aaccee00aa00aa00aa00aa00a000a000a000a00055000000550000005000500050005000330000003300000030003000300030000e000e000e000e,0x32323232323232323222322232223222313031303130313030f030f030f030f0303030303030303030203020302030202ff22ff22ff22ff22a2a2a2a2a2a2a2a23dc23dc23dc23dc233223322332233222f222f222f222f222aa22aa22aa22aa2232223222322232223022302230223022222222222222222030203020302030111100001111000011101110111011100ff00ff00ff00ff00f0f0a0a0f0f0a0a0f0f00000f0f00000f0c5f4c0f0c5f4c0f0c0f0c5f4c5f4c0f0c0f0c0f0c0f0c0f00ff000f00ff000f005f000f005f000f000f005f005f000f000f000f000f000c0c4c4c0c0c4c4c0c0c0c0c4c4c4c4c0c0c0c0c0c0c0c0c0ace0ace0ace0ace,0x5f4c5f4c5f4c5f4c5f005f005f005f0055ff55ff55ff44cc55ff55ff44cc44cc55ff44cc55ff44cc55dd55dd55dd00cc555555555555000055555500555555005555444455554444555500005555000055505550555055505544554455445544550055005500550050505050505050504c4c4c4c4c4c4c4c45004500450045004454445444544454444444444444444433ff33ff33ff22aa33ff33ff33ff20a033f300f033f300f033cc33cc33cc33cc333c333c333c333c333333333333202033333333333300223333330033333300333322223333222233330000333300003332333233323332333033303330333033223322332233223300330033003300,0xa0a0a0a0a0a0ececa0a0a0a0a0a0a0a0a0a00000a0a080a0a000a000b300b3008ff88ff88ff88ff888f888f888f888f888aa88aa88aa88aa888e888e888e888e888c888c888c888c888a888a888a888a8888888888888888808080808080808077747774777477747770777077707770735073507350735066766676667666765f5f5f5f5f5f5f005f5f5f5f5f5f4c4c5f5f5f5f5f5f4c005f5f5f5f5f5f004c5f5f5f5f5f005f005f5f5f5f4c4c4c4c5f5f5f5f4c004c005f5f5f5f004c004c5f5f5f5f00005f4c5f5f5f5f00005f005f5f5f5f00004c4c5f5f5f005f5f5f005f5f4c4c5f5f4c4c5f5f4c005f5f4c005f5f004c5f5f004c5f5f00005f5f4c4c,0xaaaaaaaaaaaa0000aaaaaaaa88888888aaaaaaaa00aa00aaaaaa8888aaaa8888aaaa00aaaaaa00aaaaaa0000aaaa88aaaaaa0000aaaa22aaaaa2aaa2aaa2aaa2aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa22aa22aa22aa22aa00aa00aa00aa00a8fca8fca8fca8fca8a8a8a8a8a8a8a8a0ffa0ffa0ff80cca0ffa0ff80cc80cca0ff80cca0ff80cca0f0a0f0a0f0a0f0a0eca0eca0eca0eca0a0ffffa0a0ffa0a0a0ffffa0a0ececa0a0ffffa0a0a0eca0a0ffeca0a0ffeca0a0ffa0a0a0ffa0a0a0ececa0a0ececa0a0a0a0ffffececa0a0a0a0ffecffeca0a0a0a0ffa0ffa0a0a0a0a0ececececa0a0a0a0a0a0ffeca0a0a0a0a0a0ffa0a0a0a0a0a0a0f0f0,0xcccccccccccc8080cccccccccccc0088cccccccccccc0000cc4ccc4ccc4ccc4ccc00eca0cc00eca0cc00cc00eca0eca0cc00cc00cc00cccccc00cc00cc00cc4ccc00cc00cc00cc00c0c0f0f0c0c0f0f0c0c0d0d0c0c0d0d0c0c0c0f0c0c0c0f0c0c0c0c0c0c0c0c0bbbbaaaabbbbaaaabbbabbbabbbabbbabbb0bbb0bbb0bbb0bbaabbaabbaabbaababababababababab0b0b0b0b0b0b0b0b0a0b0a0b0a0b0a0affaaffaaffaaffaaaffaaff88cc88ccaaffaaaaaaffaaaaaaff88ccaaff88ccaafeaafeaafeaafeaafaaafaaafaaafaaaf0aaf0aaf0aaf0aaeeaaeeaaee00ccaaaeaaaeaaaeaaaeaaaaaaaaaaaaaaaaaaaaaaaaaaaa8800aaaaaaaaaaaa0088,0xecfcecfcecfcecfcececececececececececececec00ec00ecececec00ec00ecececec00ececec00ecec00ececec00ececa0eca0eca0eca0eaeaeaeaeaeaeaeae0e0f0f0e0e0f0f0e0e0e0e0e0e0e0e0dddddddddddddd00dddddddddd00dd00dddddd00dddddd00ddddccccddddccccdddcdddcdddcdddcddccddccddccddccdd55dd55dd55cc00dcdcdcdcdcdcdcdccffccffccffccffccdcccdcccdcccdcccd00cd00cd00cd00ccffccffccff88aaccffccffccff80a0ccffccccccffccccccfcccfcccfcccfcccf0ccf0ccf0ccf0cceecceecceecceeccdcccdcccdcccdcccceccceccceccceccccccccccccdfcccccccccccccccccccccccccccccc80cc,0xf0fcf0fca0eca0ecf0fca0ecf0fca0ecf0faf0faf0faf0faf0f0fffcf0f0fffcf0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f0f0f0e0a0e0a0f0f0f0f0a0e0a0e0f0f0f0f0a0a0a0a0f0f0e0a0f0f0e0a0f0f0a0e0f0f0a0e0f0f0a0a0f0f0a0a0f0f01010f0f01010f0f00000f0f0c0f0f0f00000f0f0a0a0f0f00000f0f080a0f0f00000f0f00000f0c0f0f0f0c0f0f0f0a0f0a0f0a0f0a0f000ff00f000ff00f000f000f000f000effeeffeeffeeffeeefeeefeeefeeefeeefaeefaeefaeefaeeeeeeeeeeeeeeeeeeeeeeeeee00ee00eeeeeeee00ee00eeeeeeee00eeeeee00eeee00eeeeee00eeeeee0000eeee0000eee0eee0eee0eee0eeaaeeaaeeaacc00,0xff33ff33ff33ff00ff33ff00ff33ff00ff20ff20ff20ff20ff11ff00ff11ff00ff0f0000ff0f0000ff0cff0cff0cff0cff03aa02ff03aa02ff00ffeeff00ffeeff00ff00ff00ff4cff00ff00ff00ff00ff00f000ff00f000ff000f00ff000f00ff000000ff000000fefefefefefefefefcfcfcfcfcfcfcfcfcfcfcfcececececfcfcececfcfcececfcf0fcf0eca0eca0fcf0eca0fcf0eca0fbfafbfafbfafbfafafafafafafafafafaf0faf0faf0faf0fac8fac8fac8fac8faaafaaafaaafaaaf8f8f8f8f8f8f8f8f5f0f5f0f5f0f5f0f4f4f4f4f4f4f4f4f3f0f3f0f3f0f3f0f3a2f3a2f3a2f3a2f2f2f2f2f2f2f2f2f0fef0fef0fef0fef0fcf0fcf0fcf0fc,0xffff0000ffffff00ffff0000ffffececffff0000ffffdd00ffff0000ffffccccffff0000ffffcc44ffff0000ffffaaaaffff0000ffffa0a0ffff0000ffff88aaffff0000ffff5f00ffff0000ffff4c4cffff0000ffff22aaffff0000ffff0000fffcfffcfffcfffcfffcf0f0fffcf0f0fffafffafffafffafff8fff8fff8fff8fff2fff2fff2fff2fff0fff0fff0fff0fff0fff0ffa0ffa0fff0ffa0fff0ffa0ffeeffeeffeeffeeffeeaaaaffeeaaaaffccffccffccffccffcc0000ffcc0000ffc0fff0ffc0fff0ffbaffbaffbaffbaffaaffaaffaaffaaffa0ffa0ffa0ffa0ff88ff88ff88ff88ff5fff5fff4cff4cff55ff00ff55ff00ff33ff33ff33ff20,0xffffaaeeffffaaeeffffaaaaffffaaaaffffa8fcffffa8fcffffa0ecffffa0ecffffa0a0ffffececffffa0a0ffffa0a0ffff8888ffff8888ffff7350ffff7350ffff6676ffff6676ffff5f5fffff5f00ffff5f5fffff4c4cffff5f5fffff4c00ffff5f5fffff004cffff5f4cffff5f4cffff5f00ffff5f00ffff55ffffff44ccffff5500ffff5500ffff5444ffff5444ffff4c4cffff4c4cffff4500ffff4500ffff4454ffff4454ffff4444ffff4444ffff3300ffff3300ffff3222ffff3222ffff2332ffff2332ffff2232ffff2232ffff2230ffff2230ffff2222ffff2222ffff00ffcccc00ccffff00ccffff00ccffff00aaffff00aaffff0000ffffffcc,0xffffffff5f5f004cffffffff5f4c5f4cffffffff5f005f00ffffffff55ff44ccffffffff4c4c4c4cffffffff44444444ffffffff33003300ffffffff00cc00ccffffffff00aa00aaffffffff0000ffccffffffff0000ff00ffffffff0000ececffffffff0000ccccffffffff0000aaaaffffffff0000aa22ffffffff000022aaffffffff00000000ffffffccffffffccffffff00ffffff00fffff0f0fffff0f0ffffeefeffffeefeffffeeeeffffeeeeffffeeaaffffeeaaffffeca0ffffeca0ffffddddffffdd00ffffddccffffddccffffdd55ffffcc00ffffccdcffffccdcffffccccffffccccffffccccff00cc00ffffcccc00ff00ccffffcc00ffffcc00,0xffffffffffffccccffffffffffffcc00ffffffffffffaaaaffffffffffffa0ecffffffffffffa0a0ffffffffffff8888ffffffffffff5f4cffffffffffff5f00ffffffffffff4c4cffffffffffff3300ffffffffffff2222ffffffffffff00ccffffffffffff00aaffffffffffff0000ffffffffffa0ffa0ffffffffff4cff4cffffffffff00ff00ffffffffeeaaeeaaffffffffeca0eca0ffffffffdddddd00ffffffffccccccccffffffffcc00cc00ffffffffaaeeaaeeffffffffaaaaaaaaffffffffaa00aa00ffffffffa0eca0ecffffffffa0a0ececffffffffa0a0a0a0ffffffff88888888ffffffff5f5f5f00ffffffff5f5f4c4cffffffff5f5f4c00,0xffffffffffffff00ffffffffffffececffffffffffffeca0ffffffffffffccee]
def n0T:=0x1818181818181818
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 2 6 n0X:=hh4 n0B n0tp (hh2 _ _) (by decide +kernel)
def n0w : Code:=K 41 0x1cb9327c4c8 512 455 [0x101f238a851e76b497c923f9ecf071f2c9d6a5efa79a973b]
def n0d2:=F Wd 484 (Y n0w 500 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n0x2:=(B n0d2)
def n0d3:=F Wd 484 (Y n0w 500 512 [0x11122deb3dc59e999e82cf5e67ba])
def n0x3:=(B n0d3)
def n0d4:=F Wd 484 ((U 512 56 [0x4ee02e2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 5:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n0d3.length:=by decide +kernel
  have f4:=S n0cfg (nx:=n0x3) q3 e3 rfl
  have q4 : L n0T 4 n0d4:=(f4 n0d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh6 n0B q4 (by decide +kernel)
def n1T:=0x1a801a801a801a8
def n1R : List Nat:=[0,1,2,3]
def n1E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1z0 : List SliceD:=[(0x3333,5,[0,2,3],false)]
def n1Z : List SliceD:=n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  (show hh0 n1R n1T n1z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n1C:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 13 4 12 n1X:=hh4 n1B n1tp (hh2 _ _) (by decide +kernel)
def n1d5:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 6:=by
  have f5:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 4) rfl rfl
  have q5 : L n1T 5 n1d5:=(f5 n1d5 (U 16 128 [0xcba90000000000000876543210000]) (by decide +kernel))
  exact hh6 n1B q5 (by decide +kernel)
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
def n2d2:=F Wd 484 ((U 512 56 [0x4ee02e2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 3:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact hh6 n2B q2 (by decide +kernel)
def n3T:=0x24e024e024e024e
def n3R : List Nat:=[0,1,2,3]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n3Z : List SliceD:=n3z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  (show hh0 n3R n3T n3z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x624) n2B n2L (by decide +kernel)) (zNil)))
def n3C:=(BC (JC 16 2 0x80))
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 2 5 11 n3X:=hh4 n3B n3tp (hh2 _ _) (by decide +kernel)
def n3d3:=F Wd 484 ((U 512 56 [0x9dc05c44c]).take 4)
def n3x3:=(B n3d3)
def n3d4:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 5:=by
  have f3:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n3d3.length:=by decide +kernel
  have f4:=S n3cfg (nx:=n3x3) q3 e3 rfl
  have q4 : L n3T 4 n3d4:=(f4 n3d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh6 n3B q4 (by decide +kernel)
def n4T:=0x2ee02ee02ee02ee
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 7 9 n4X:=hh4 n4B n4tp (hh2 _ _) (by decide +kernel)
def n4d3:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n4B q3 (by decide +kernel)
def n5T:=0x7e007e007e007e
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0xff,5,[1,2,0],true)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 13 0x2312212112014614714514414214314114010))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,4,5,6],[0,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 13 6 10 n5X:=hh4 n5B n5tp (hh2 _ _) (by decide +kernel)
def n5d5:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 6:=by
  have f5:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 4) rfl rfl
  have q5 : L n5T 5 n5d5:=(f5 n5d5 (U 16 128 [0xcba900000087654321]) (by decide +kernel))
  exact hh6 n5B q5 (by decide +kernel)
def n6T:=0x3ea03ea03ea03ea
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n2B n2L (by decide +kernel)) (zNil))))
def n6C:=(BC (JC 32 8 0x470a2850c2821210c100))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 8 7 9 n6X:=hh4 n6B n6tp (hh2 _ _) (by decide +kernel)
def n6d5:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 6:=by
  have f5:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 4) rfl rfl
  have q5 : L n6T 5 n6d5:=(f5 n6d5 (U 8 170 [0x3aca9851640000402201]) (by decide +kernel))
  exact hh6 n6B q5 (by decide +kernel)
def n7T:=0x7e0ee0007e0ee
def n7R : List Nat:=[0,1,2,3,4]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,0,16)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0x55555555,5,[2,4,3,1],false),(0xaaaaaaaa,4,[3,2,1,4],false),(0x33333333,5,[2,4,3,0],false),(0xcccccccc,4,[3,2,0,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xff00ff,6,[2,0,1,4],true),(0x22222222,3,[3,2,4],false),(0x44444444,3,[3,2,4],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x56390) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x83461) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x56309) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x83416) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x90264) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n2B n2L (by decide +kernel)) (zNil)))))))))
def n7C:=(IC 16 (BC (JC 64 16 0xc3845a58200478516144850e1428506123848a121860)) (BC (JC 64 8 0x6ba6150e265a506706150a281468a8)))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0]],[1,2,3,5,6,7,13,14,15,16,17,18],[0,4,8,9,10,11,12,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 24 12 20 n7X:=hh4 n7B n7tp (hh2 _ _) (by decide +kernel)
def n7w : Code:=K 29 0x1c9b2724 512 455 [0x5d2ad3b80b8bcde5cf49e4512420bfc9f4]
def n7d5:=F Wd 484 (Y n7w 500 512 [0xf758aeef0e8ee9c4])
def n7x5:=(B n7d5)
def n7d6:=F Wd 484 (Y n7w 500 512 [0xcbbbaee88e8ee9d4])
def n7x6:=(B n7d6)
def n7d7:=F Wd 484 ((U 512 56 [0x174ab4ee02e2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 8:=by
  have f5:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 4) rfl rfl
  have q5 : L n7T 5 n7d5:=(f5 n7d5 (U 32 102 [0x16b4e51]) (by decide +kernel))
  have e5 : 3 = n7d5.length:=by decide +kernel
  have f6:=S n7cfg (nx:=n7x5) q5 e5 rfl
  have q6 : L n7T 6 n7d6:=(f6 n7d6 (U 32 102 [0x2cb585604010042316b7accb5a975a908b7842bc2f306b6000840c7b5a10ac4b735a10ac6b5a98b4a68c631cc3b217bc0094810c5398bead8c]) (by decide +kernel))
  have e6 : 3 = n7d6.length:=by decide +kernel
  have f7:=S n7cfg (nx:=n7x6) q6 e6 rfl
  have q7 : L n7T 7 n7d7:=(f7 n7d7 (U 32 102 [0x210840000000000000c53b48421000000dab4a8421000000a2b2a]) (by decide +kernel))
  exact hh6 n7B q7 (by decide +kernel)
def n8T:=0x606060606060606
def n8R : List Nat:=[0,1,2]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 2 6 n8X:=hh4 n8B n8tp (hh2 _ _) (by decide +kernel)
def n8d1:=F Wd 484 ((U 512 56 [0x151a5f90c25e]).take 5)
def n8x1:=(B n8d1)
def n8d2:=F Wd 484 ((U 512 56 [0x54676e2f24ee025e]).take 7)
def n8x2:=(B n8d2)
def n8d3:=F Wd 484 ((U 512 56 [0x4ee02e2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f1:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 0) rfl rfl
  have q1 : L n8T 1 n8d1:=(f1 n8d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n8d1.length:=by decide +kernel
  have f2:=S n8cfg (nx:=n8x1) q1 e1 rfl
  have q2 : L n8T 2 n8d2:=(f2 n8d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n8d2.length:=by decide +kernel
  have f3:=S n8cfg (nx:=n8x2) q2 e2 rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh6 n8B q3 (by decide +kernel)
def n9T:=0x1a1a1a1a1a1a1a1a
def n9R : List Nat:=[0,1,2]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 3 5 n9X:=hh4 n9B n9tp (hh2 _ _) (by decide +kernel)
def n9w : Code:=K 23 0x7c9868 512 455 [0x8c405e6ed471efe93bf27964ee2]
def n9d1:=F Wd 484 ((U 512 56 [0x13b8c791dae2]).take 5)
def n9x1:=(B n9d1)
def n9d2:=F Wd 484 (Y n9w 500 512 [0xa54dcc9bc8b])
def n9x2:=(B n9d2)
def n9d3:=F Wd 484 ((U 512 56 [0x4ee02e2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f1:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 0) rfl rfl
  have q1 : L n9T 1 n9d1:=(f1 n9d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n9d1.length:=by decide +kernel
  have f2:=S n9cfg (nx:=n9x1) q1 e1 rfl
  have q2 : L n9T 2 n9d2:=(f2 n9d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n9d2.length:=by decide +kernel
  have f3:=S n9cfg (nx:=n9x2) q2 e2 rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh6 n9B q3 (by decide +kernel)
def n10T:=0x1a001a001a001a
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6402) n8B n8L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 5 0x4614514214110))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 5 3 13 n10X:=hh4 n10B n10tp (hh2 _ _) (by decide +kernel)
def n10d4:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact hh6 n10B q4 (by decide +kernel)
def n11T:=0x2fe02fe02fe02fe
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil))
def n11C:=(BC (JC 16 1 0x0))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 1 8 8 n11X:=hh4 n11B n11tp (hh2 _ _) (by decide +kernel)
def n11d3:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n11B q3 (by decide +kernel)
def n12T:=0x3ae03ae03ae03ae
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x4620) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n9B n9L (by decide +kernel)) (zNil))))
def n12C:=(BC (JC 32 4 0x810c500))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 4 7 9 n12X:=hh4 n12B n12tp (hh2 _ _) (by decide +kernel)
def n12w : Code:=K 21 0x1e8e44 512 455 [0x793e9699dd95de803438aad01]
def n12d3:=F Wd 484 ((U 512 56 [0x1569dc05dfe4ab405c468]).take 9)
def n12x3:=(B n12d3)
def n12d4:=F Wd 484 (Y n12w 500 512 [0x7b33cf30fcc35])
def n12x4:=(B n12d4)
def n12d5:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 6:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 8 170 [0x128c5]) (by decide +kernel))
  have e4 : 3 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (U 8 170 [0x6db8696cb640180000201]) (by decide +kernel))
  exact hh6 n12B q5 (by decide +kernel)
def n13T:=0x2e002e002e002e
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 0 4 12 n13X:=hh4 n13B n13tp (hh2 _ _) (by decide +kernel)
def n13d3:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 4:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n13B q3 (by decide +kernel)
def n14T:=0x3ce03ce03ce03ce
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil)))
def n14C:=(BC (JC 16 4 0x23121108))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 4 7 9 n14X:=hh4 n14B n14tp (hh2 _ _) (by decide +kernel)
def n14d4:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh6 n14B q4 (by decide +kernel)
def n15T:=0x3aace0003aace
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x55555555,5,[1,2,4,3],false),(0xaaaaaaaa,4,[2,1,3,4],false),(0x33333333,5,[3,4,2,0],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,4,[1,3,0,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff,4,[1,3,2,0],true),(0x22222222,3,[2,3,4],false)]
def n15z1 : List SliceD:=[(0x5050505,4,[1,4,3],false),(0x550055,4,[1,2,4],false),(0xaa00aa,3,[2,1,4],false),(0x3030303,3,[0,4,3],false),(0xf000f,4,[4,0,1],true),(0xf0f0,3,[1,3,0],false)]
def n15Z : List SliceD:=(n15z0 ++ n15z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (zAppend (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x68420) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86341) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x53609) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x84127) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x4738) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n15R n15T n15z1 from zCons (mkMap (m:=0x46020) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x60341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x20074) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4127) n2B n2L (by decide +kernel)) (zNil))))))))
def n15C:=(IC 16 (BC (JC 128 16 0xa042a4430516082070c265940b1016102460484080)) (IC 16 (BC (JC 128 16 0x30c4a4864b39169024385144b4b082456134c28a6b445b0aa4702c2a6440)) (BC (JC 128 16 0x6b32d405a4cb4b282c0ce662d94d329946328ad269a514d209141828a651d4a2a9))))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[1,2,3,6,7,9,11,13,15,16,17],[0,4,5,8,10,12,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 48 11 21 n15X:=hh4 n15B n15tp (hh2 _ _) (by decide +kernel)
def n15w : Code:=K 83 0x75f24c631f61ca26b9324 512 455 [0x2e93b36158842ff4579084cf4ebadde7b4f92ada3147d2d1ad2b9546772acdce02e2cf5467927843c9d2e74b21bcbe6]
def n15j : Code:=K 99 0x7db9320e7e4930d51e3e245d0 128 585 [0x5855eb5529509929a200180a125cb0e04b13a43864c23aa801a25caca882434d94427cf043a30381261888f]
def n15g : Index (Nat × Nat):=PX 16 1 256 256 [0xbb]
def n15d3:=F Wd 484 (Y n15w 500 512 [0xf1634bcda88b9f639766cb86318690e3156])
def n15x3:=(B n15d3)
def n15d4:=F Wd 484 (Y n15w 500 512 [0x1ce6d2b9f4d15d9f6334f1b57736c63e60f2da61df431f348fa7921da783e99d92f340fb65d9739a8e1f3687dc9365cd37186ea3988734076d956])
def n15x4:=(B n15d4)
def n15d5:=F Wd 484 (Y n15w 500 512 [0xa30e60fee8c3e6d20ee680efa1e3f67cccd87374944bcdd1022fd365a6b9cd47345f35e6e8bb2f344d9739b535fa6cae6bf4d8737455979ba239af340fb9bade,0x73e9b5ce8cc67348713fb3879f4dd2f37448bcdd622f3698fb87f4d21df43193fbe87f4f1b877])
def n15x5:=(B n15d5)
def n15d6:=F Wd 484 (Y n15w 500 512 [0xe7374bf4dc746439a0389fc4f3d9fd361cdb2512f374508bcdd169af3744f35e6c94d79bade])
def n15x6:=(B n15d6)
def n15d7:=F Wd 484 ((U 512 56 [0x174ab4ee02e2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 8:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  have e3 : 7 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 64 85 [0xcb4c7463075d298cd9d3677428ad73cb1c32c70]) (by decide +kernel))
  have e4 : 23 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 128 73 [0x80e4c6a972e82001a5500a6a810374028eb8402108a408050a08103920e1c9120e1c9070e1dd831ec19340e2d1bd62cc50816340153a74a952a70e95041c095,0x31e2c58a2a54aab2a44aac2ab10151080a9510850202a54aa114852150ef9f9d18543a57e45f1508eca8b16ec18f264ca140e3c6951e3c3870e3c98d284c40f,0xd65051a14109bb6409101d8c80e870ee9f0a14285352a54ab17c81f87408452040dd00a4080ec5401c58b0e2583c4d08c992244c4430e608b7255e0b128e043,0x60da4324649440e4878f2f189120a1478f2454a923454912020438770543950f14a87365621566308150e5a28f1e1c7870e0000d1a48912241c3805c0090d]) (by decide +kernel))
  have e5 : 37 = n15d5.length:=by decide +kernel
  have f6:=S n15cfg (nx:=n15x5) q5 e5 rfl
  have q6 : L n15T 6 n15d6:=(f6 n15d6 (G 85 n15g (Y n15j 48 128 [0xbd64ee4d35b1394a75e9d7a529622a6ce55fabf54aa54d8d9f6fdbd8dec6d51b2a411a420d10891a3cf409a23560c8d20d5083479e2c589a9877777777777777,0x200cc9b17c1bede6ec091dddaf57676777008123bb3bbfd83fd6f3468c61daaf12844d76da24445f27cffdf789a4ee4d39b1394be52f5e28289289f94bbef142,0x45acecec1d06ee1f6fb96de663dba0119a40919d9dddddcececececece4cdbf65f80e7fc7c9ec4709fba576db1db7e56fe164956b65392d6a27b6767fc0a429,0x1c8b64b6d996c94db93dbd8c5f149ce33c4e271ee27138297cbe5f77dd2c57f178e3f70b25fe036be0b6767423ea8bfa91c3fbf7ff77ddcbe1b222851b1db465b,0x9592564c92b31c92a5294114d46148521496947e90a429f0f87e58aca7946d61b10909f447eb5294a08df4d86f0dfedffdffde1bc378e60bcfbbeee5bbec47e,0xbbb8399c4ea2dce98b3183c8449c60fa6c5d19a14a0c9cd9ca8e7b7183e52631ab68e438cfe592cad2c9])) (by decide +kernel))
  have e6 : 14 = n15d6.length:=by decide +kernel
  have f7:=S n15cfg (nx:=n15x6) q6 e6 rfl
  have q7 : L n15T 7 n15d7:=(f7 n15d7 (U 64 85 [0xc8be4b7d07d02df43b7cbcc9e092f127cd8b7d027a7c9d3003ddc02c0440400400240d40]) (by decide +kernel))
  exact hh6 n15B q7 (by decide +kernel)
def n16T:=0x2ae02ae02ae02ae
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil))
def n16C:=(BC (JC 16 1 0x0))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 1 6 10 n16X:=hh4 n16B n16tp (hh2 _ _) (by decide +kernel)
def n16d4:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n16B q4 (by decide +kernel)
def n17T:=0x8e8e8e8e8e8e8e8e
def n17R : List Nat:=[0,1,2]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 4 4 n17X:=hh4 n17B n17tp (hh2 _ _) (by decide +kernel)
def n17d3:=F Wd 484 ((U 512 56 [0x4ee02e2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n17B q3 (by decide +kernel)
def n18T:=0x8ee08ee08ee08ee
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6042) n17B n17L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 1 0x0))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 1 7 9 n18X:=hh4 n18B n18tp (hh2 _ _) (by decide +kernel)
def n18d4:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n18B q4 (by decide +kernel)
def n19T:=0x8fe08fe08fe08fe
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6042) n17B n17L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 1 0x0))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[],[0]],[1,2,3,4,5,6,7,11],[0,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 1 8 8 n19X:=hh4 n19B n19tp (hh2 _ _) (by decide +kernel)
def n19w : Code:=K 43 0x7b0b9327c90 512 455 [0x1c4b5fa79a7701b2d12853d88415aad45ca00e246f2c9fc956]
def n19d3:=F Wd 484 (Y n19w 500 512 [0x478d868d864e52709be876143bf219b7])
def n19x3:=(B n19d3)
def n19d4:=F Wd 484 (Y n19w 500 512 [0x7919c66be877c143bfba1df790efdc877ce])
def n19x4:=(B n19d4)
def n19d5:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 6:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide +kernel))
  have e3 : 8 = n19d3.length:=by decide +kernel
  have f4:=S n19cfg (nx:=n19x3) q3 e3 rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 32 102 [0x84061400501167]) (by decide +kernel))
  have e4 : 7 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (U 16 128 [0x38ec000000a1750000009264]) (by decide +kernel))
  exact hh6 n19B q5 (by decide +kernel)
def n20T:=0x2eeefe002eeefe
def n20R : List Nat:=[0,1,2,3,4]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,4,20)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,5,[3,4,2,0],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,5,[1,2,0,4],true),(0xffff0000,4,[0,1,2,3],false),(0x550055,3,[1,2,4],false),(0x30303030,4,[3,4,0],true),(0xff0000,3,[0,1,2],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x86420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x53709) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x85162) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x90436) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x42106) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n2B n2L (by decide +kernel)) (zNil)))))))))
def n20C:=(IC 16 (BC (JC 64 16 0x63458512145041250c941678a206302118145040)) (BC (JC 32 7 0x33c5932cb1228a3a51530ac72)))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,14,15,17,18,19,21],[0,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 23 17 15 n20X:=hh4 n20B n20tp (hh2 _ _) (by decide +kernel)
def n20w : Code:=K 119 0x75e2564af93272639327f264e23944 512 455 [0xba7912c2fb4a10e3e62b7d355a3b555a4f61ac4ce08f2732612e94459bca04421e7ad768b3d7ab95b9745e25077abd10c852792c8441f4f9e44e2f4145edadb2f96033b]
def n20j : Code:=K 53 0x1bb64277c92298 128 585 [0x5e50c2a4c8900a0c3800c3868b0258a121e0840a1326404]
def n20g : Index (Nat × Nat):=PX 8 3 64 341 [0x6e4]
def n20d3:=F Wd 484 (Y n20w 500 512 [0xfa1a5ec0cdd91d55fb37d7ec9f5fb23d766a73])
def n20x3:=(B n20d3)
def n20d4:=F Wd 484 (Y n20w 500 512 [0x1a8bd97c5ec3e6bf63346fd13bd7e895eba24717b3553becc4c3bf4e2c5ecd32f5f8997991a0c68fc270dabecc497991f8cd4f5fb187afd13dd7ecb4dd744d373,0x1ec33b90d137e89febe03a0be0ceef111fb7192f64065fb355fa1b1fc111fb031fa030bd9])
def n20x4:=(B n20d4)
def n20d5:=F Wd 484 (Y n20w 500 512 [0xd130bb3eb8a118bd109c3bf661741b3bd99debf48fd8b162f637997b1a997b09978d0dabf633451bf44c2f4469ebf446c8dfb19a48dfa23775fb19a6ebf44c73,0x1ece892fc3d761ebfc7ae43447e81d1fa3fa17b2a2f44d8b5fa234c6fd118637e899e77e88dd1bf446debf4465ebf4497a263f654d4ee57a213bf44c2f446a8df,0xf6744dca5c835c23fafc3d7154497a2474b])
def n20x5:=(B n20d5)
def n20d6:=F Wd 484 (Y n20w 500 512 [0x3e899729740d708febb3eb8aa23f44c6bf446f3bf446a77e884efd11a1dfb19a])
def n20x6:=(B n20d6)
def n20d7:=F Wd 484 ((U 512 56 [0x174ab4ee02e2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 8:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 2 512 []) (by decide +kernel))
  have e3 : 7 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 32 102 [0x62fbc77bcd673ade098e1097]) (by decide +kernel))
  have e4 : 35 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 64 85 [0x11275c84dc7bed1209190e40c07a025c26228a24208b11829f1076c70a11226a97872820442a10827a01c77c810455471d0036c34ca8d9b84604117274cc40c0,0x6799090c310410910410001d2680e70e70c70c79800c40001c0db941a1380c0ddac124b14ac0f7a2a127ac40221179830d9e31125104000b00025]) (by decide +kernel))
  have e5 : 49 = n20d5.length:=by decide +kernel
  have f6:=S n20cfg (nx:=n20x5) q5 e5 rfl
  have q6 : L n20T 6 n20d6:=(f6 n20d6 (G 72 n20g (Y n20j 23 128 [0x321110689999999def7bdef57bd3d27fab6aaa55d29d46af99eea4b6533d289be84ff5346ca1e552991b2459a8d2693490664fa5cc9baa3d84918d27231ad1e6,0x8cf7b0b4b859f73be4e6ff94461e40c2f5ae313110c2c40815151ef5165bbdd6bf64def792c859566eb51e438ce5c63ab0f24cef397385f8445e159b8c5472bb,0xd33d795be3c2bb8de57748ee14397b329b63c39daee91ddf6aa65af2f0f77b431333f73ed566e0443422d4acae34c5fe391f5819bfba54f3d0f613332aff51a9,0x2af146c41113e88b72fc5e0e23bc3c488c7cccc8fe05cc1ef77577748ee36a])) (by decide +kernel))
  have e6 : 12 = n20d6.length:=by decide +kernel
  have f7:=S n20cfg (nx:=n20x6) q6 e6 rfl
  have q7 : L n20T 7 n20d7:=(f7 n20d7 (U 64 85 [0x60584510c10c11730c1056838031437831031036c07c01407403001000d9022700]) (by decide +kernel))
  exact hh6 n20B q7 (by decide +kernel)
def n21T:=0xe777e000e777e
def n21R : List Nat:=[0,1,2,3,4]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xf0f0f0f,6,[4,0,1,3],true)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x29064) n6B n6L (by decide +kernel)) (zNil))
def n21C:=(IC 16 (BC (JC 16 16 0x6a16916812212312112016716616516414714614514410)) (BC (JC 16 9 0x6216316116014214314114016b1)))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,4,5,6,8,9,10,12,13,14,17,18,19],[0,7,11,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 25 15 17 n21X:=hh4 n21B n21tp (hh2 _ _) (by decide +kernel)
def n21d6:=F Wd 484 ((U 512 56 [0x174ab4ee02e2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7:=by
  have f6:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 5) rfl rfl
  have q6 : L n21T 6 n21d6:=(f6 n21d6 (U 32 102 [0x18bdaa0000000000000000a4e5183dcd0000062d4941cc50000020c41]) (by decide +kernel))
  exact hh6 n21B q6 (by decide +kernel)
def n22T:=0x77e077e077e077e
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,4,[3,1,2],true),(0xaaaa,4,[2,3,1],true),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,3,0],true),(0xf0f,5,[1,3,0],true),(0xff,5,[1,2,0],true)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x2740) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zNil)))))))
def n22C:=(IC 16 (BC (JC 64 16 0x4385069418502946051414140a9050222305021a10020608)) (IC 16 (BC (JC 64 16 0x614689a88a26147891e94585121454489851824785169234515143a5990a2654389950ea)) (BC (JC 64 2 0x2385a88e2))))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[],[2],[0],[0,2]],[1,2,3,4,5,6,8,9,10],[0,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 34 9 7 n22X:=hh4 n22B n22tp (hh2 _ _) (by decide +kernel)
def n22w : Code:=K 109 0x1cdc8e2e4c9be4c9c993c9325e48 512 455 [0x55a76e22a1c48c3ff2da64fe75afd3d170b7d8eb549a2c068742a04f6431181bc1c6d85c2dd6c9547224c2602994ae351a3d05aeb2f2208d04f2079a976e]
def n22h : Code:=K 69 0x1ff931281bc6c9c990 64 682 [0x1245038c25b3cd28b2040810031d65c68607de75c699615513162]
def n22d2:=F Wd 484 ((U 512 56 [0x55a76b8f22d4d054]).take 7)
def n22x2:=(B n22d2)
def n22d3:=F Wd 484 (Y n22w 500 512 [0x3d138ced9053bd0a9df5789cb8976b8eb3b8989d9515])
def n22x3:=(B n22d3)
def n22d4:=F Wd 484 (Y n22w 500 512 [0x1e9f029ff49e89d1ded62f786b60779aa52ef4281deca9cf21943b6633bda0a7ba7ad677b5ca72f697bd1eb3bdb653bda653b8d89c05e2a0bdb5677b4c4ef2515,0xf3f132876b450ee68a1829a16121])
def n22x4:=(B n22d4)
def n22d5:=F Wd 484 (Y n22w 500 512 [0x69074f3c84fc49ef49e74e80ed9db03bdb0a76c979274077b6303bdbe2077b5acef6f59dedb1390f17927b4bde8a2f7b7caac0ef695])
def n22x5:=(B n22d5)
def n22d6:=F Wd 484 (Y n22w 500 512 [0x10e9e43a3b676cef6c677b5acef6d5])
def n22x6:=(B n22d6)
def n22d7:=F Wd 484 ((U 512 56 [0xab4ee02e2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 8:=by
  have f2:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 1) rfl rfl
  have q2 : L n22T 2 n22d2:=(f2 n22d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n22d2.length:=by decide +kernel
  have f3:=S n22cfg (nx:=n22x2) q2 e2 rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 64 85 [0x8e38a28e3]) (by decide +kernel))
  have e3 : 8 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 64 85 [0x57ddd830c2443029480799de0c81025f488c0a03a000471c39250250411c70008e91c76008c1022db7]) (by decide +kernel))
  have e4 : 28 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (Y n22h 34 256 [0x17980e85fbdb9ac670369a74542a522becef6deaadaa930d57230d476db5549ca295cfa159d7e286f3be4a4a657320dba7c89073bc0e7df91ccd11193fba6a0ec,0x176cdbabb4eb66f6f781a73b66431fa4626837b8b8a563115fc7cb81f4985550855db6db672c2373f7d2c5adbfaafac8efbdf6f53de4b82d31c988e8756354b43,0x1cd328fe988b4dc2a09f876f71784501c85a958d9e7a35af7e7516bd889c380affbf6d746b5b6e]) (by decide +kernel))
  have e5 : 19 = n22d5.length:=by decide +kernel
  have f6:=S n22cfg (nx:=n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6:=(f6 n22d6 (Y n22h 34 128 [0x172b6b46a5b68a6d9f6cc8db2adb055fa92fdca1b6ddd1b6dce739aab64db8836ddb6c46dab9b2689a2222691894689576764c3920e7655f6cc0db3f3cf6db6,0x5e78a45e2b1540a92eeeee5d4b198e9aaaf5dddd4c2aaaaaeaab484ff3f5e1faa715255d0abadb6db6b555555555a35dff52b3537bdf8dedef5837bb651ced48,0x5ddc9dc9dddddddaa1f207687d408889dddda06442d0cb82222777]) (by decide +kernel))
  have e6 : 6 = n22d6.length:=by decide +kernel
  have f7:=S n22cfg (nx:=n22x6) q6 e6 rfl
  have q7 : L n22T 7 n22d7:=(f7 n22d7 (U 64 85 [0x1429c216ee050b4c82162b050a8982be3964]) (by decide +kernel))
  exact hh6 n22B q7 (by decide +kernel)
def n23T:=0xf988e000f988e
def n23R : List Nat:=[0,1,2,3,4]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x55555555,6,[2,1,4,3],false),(0x33333333,6,[2,0,4,3],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,5,[1,3,0,4],false),(0xff00ff,6,[0,1,4,2],false),(0xff00ff00,5,[1,2,0,4],false),(0xffff,8,[2,3,0,1],true),(0x11111111,5,[2,3,4],false)]
def n23z1 : List SliceD:=[(0x5555,5,[2,3,1],false),(0x3333,5,[2,3,0],false),(0xf000f000,4,[0,1,4],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[1,3,0],false),(0xff,4,[0,1,2],false),(0xff00,4,[1,2,0],false)]
def n23Z : List SliceD:=(n23z0 ++ n23z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (zAppend (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x68340) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68304) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x85127) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x60842) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x81527) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x5386) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n23R n23T n23z1 from zCons (mkMap (m:=0x4260) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61143) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x5127) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x642) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x1527) n9B n9L (by decide +kernel)) (zNil)))))))))
def n23C:=(IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x11018c0b1016102c0059c0b3016502c80488091812102400514080)) (BC (JC 128 16 0x207343010b190c2c5820456241058b8d0a0c58))) (IC 16 (BC (JC 128 16 0x60124505a48a142b1022272430485c9010c22021744241098184110903a616004424088848091041)) (BC (JC 64 16 0x202169cda484833212069cc8616920c881a72214484969c48d162258496061298580a2084811)))) (IC 32 (IC 16 (BC (JC 128 16 0x21928ac2291585805c491228922248ac029144b491322269644446b624899c2b10a6921655f1642cc85a5934c790b3)) (BC (JC 128 16 0x692274ca258489147a0b38345551e82c885491f1213246a5948f06313068a68890a2b10a))) (IC 16 (BC (JC 128 16 0x6442ce858a35199b3898167450ac6488c4c590b24122648aa5170a299456264c645891592319)) (IC 16 (BC (JC 64 16 0x64448d9214662cd18858b3604588851b34662c9891b262c63c8728b216886258b3674596181674a258b2)) (BC (JC 128 16 0x22634b12c40ebe24899d4c2b10b892264c286a63c8599010b221206440c48624819d7c4903389206442c4c9888592361))))))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[2],[0],[0,2]],[1,2,3,7,11,12,15,16,17,18,19],[0,4,5,6,8,9,10,13,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 144 11 21 n23X:=hh4 n23B n23tp (hh2 _ _) (by decide +kernel)
def n23w : Code:=K 129 0x1ea33f131d11fe4c9c993c49c15d32724 512 455 [0x101fa79e5774b73885598f469b0d074aad4f797c7fa746eef262f1169a24aa1cf077bb1a6b140a00f46e2a1284f9ec53c709298839a4fe6ab4efca71b2d2e230d591fcfc73369452682]
def n23h : Code:=K 289 0x1f9b1e49546b30ff9264e44e86e48f33d1322f0b1de8179f9327264f24c9e264f93271390 256 512 [0x130c23201c21825a3c3758492e2d33796f900f166e30804f62106563523a8583746c675f5d51270264392b2576662a340e32261b0935731d460524193688818d6b55534c3122140b8f2f1f56380d8b6a1e608603180a290011542c7f7c7a787269615957504e4d4a47433f3e3b1a178e7d75683d0804018c8a89847e7b716d5e5c5b484542402807877770444115064b12]
def n23j : Code:=K 315 0x7ce56a29ab27a8a3db261ceb2168d2cee4c9e4c991f7c9327264f92644f60b52c5f13897c98c9c8 512 455 [0x10c00e45625010d910813b0d2fe2abd0383a6619098363504a34d646029cc481105864aa53260c51e2f0fdecac3806888fe7c3d1e0d581be18116860c0782c0a149505803391a4c2592b9409c4d2511c863f1f0ec3417471f4ea68c1df87a08020070a8c45225087e3d9c4da5e2e16c9045211005007439dce04420856fa130612c0c821008c1e1210870b43cc10dc6658481245a2e370c1004fc3610c4143c9bcca63290e90a833a1b0ce5f2e9444e64]
def n23g : Index (Nat × Nat):=PX 32 13 1024 204 [0x21eec63d85a945afbd7be52f7a108c400]
def n23d2:=F Wd 484 ((U 512 56 [0x69adc2a]).take 3)
def n23x2:=(B n23d2)
def n23d3:=F Wd 484 ((U 512 56 [0x65ead3b94f93478ff369ae96e777932f569db9bc9a3c779b4788b7797096e86f970f6e80b8bc974b74a96be4d355a77e5ba5ba21e5c7dba03e5d1db9262a]).take 55)
def n23x3:=(B n23d3)
def n23d4:=F Wd 484 (Y n23w 500 512 [0x7475002dcf7e24bd5e016e7bda2e5eaf48bdf53cdc5cf53bdc5efa9dae35ca36601ff29b30f541780cedf587ab19a016a7687bf03f22dca7c49515dc2f7d43d7,0xdcb521ef612325f33e92ffe9f57739520e541d189bbd5f43f9e9b0b7d867bbef517beabbb8bd505322f475a405a83a1a8d96171ae])
def n23x4:=(B n23d4)
def n23d5:=F Wd 484 (Y n23w 500 512 [0x15e917bea5e4f0b50718e54f56017b3d4e5717a3facc353651f7e02d4d033d1fd63c2f56f587bea661efaf0a017be2561cf13021cf5485fdc2d4f5770b53d4437,0xc496a2b785a83a1e8eb4350736322de5ea8b43d1fd64064b516bc2d458ba2b9e6bb5433d1d6335340cf52f8ce41afeb0d4559de1a8b2c8017bebc02f56819ef6,0x2d4ec246729b3072f39dba97cb50d3b4733d928bfc3d1fcba1e8ff3e86a432e6c65d4f130d532fe67be3eef43df75de0e54f6ca2dcd4f])
def n23x5:=(B n23d5)
def n23d6:=F Wd 484 (Y n23w 500 512 [0xa9ea5e4f0b53d4eb716a799a9ed95805a9b267a3fac352f54f59e02d4edea70b8b52f54f586a7a808f0bdf5a0173d600786729eb0d458cc35ea20402d4f12bee,0xfaa0ee2d4bd51633d1fccd4f2e586a7aac8017aa76a42efea202d4f5e016a7a9f6e2d4ec67b7e9ded84ed51af3b47ef587abd5661efac087abd4043df5cf748b,0x5a97aa7cfa1ea9dd9aea78986a78fbbd0d4f73de1a83bdb43d9ee5ba8bd1fd5af716a7ab785a9eabab8bd50cd41d686a6c99e8fea645a97aa7ac80b53d6bc2d4,0xbda45cd3b5434e5073350719e8eb7c352f54f2e8])
def n23x6:=(B n23d6)
def n23d7:=F Wd 484 (Y n23w 500 512 [0xc5a1ea93b507f5322d4bd53d400b4f2d184f51016bd4f9717aa777e52ec14f586a7ac086a7ae7ba45ea93b507f5e02d4f50f0b4613b516f586a7a9986a7af020,0xbdb09dd92f3ce79771ba9daa95e76a9579daa45e76a8f79da3f4ed50af3b53dbc33d1ccf549da83adf0d4f130d4f6ca2f54f56bdc5a])
def n23x7:=(B n23d7)
def n23d8:=F Wd 484 (Y n23w 500 512 [0x2f54ed1843350733516f516a7aafae2d4f5322d4f5e916a7af016a7a900b53d48d7])
def n23x8:=(B n23d8)
def n23d9:=F Wd 484 ((U 512 56 [0x174ab4ee02e2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 10:=by
  have f2:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 1) rfl rfl
  have q2 : L n23T 2 n23d2:=(f2 n23d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n23d2.length:=by decide +kernel
  have f3:=S n23cfg (nx:=n23x2) q2 e2 rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 256 64 [0x9090909090]) (by decide +kernel))
  have e3 : 13 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 256 64 [0x9a93b99a92c18e8eabb4b597b294949c9924b22497b7c1c29a957599b3965296949293909192]) (by decide +kernel))
  have e4 : 33 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (U 512 56 [0x81a822f64e8a53c6a659bcd413099a8d4af149a8b2ab000b020ab4612d50103ab8c3c986db90001e082543ca74aa95ce1e530412c970f27026106ea452400,0x1329046251289046a2148a8542a0a0514800520784a2957000524f2793c02015083c3c2311800e67e1a02c16244f948a424500783c2412241521e0f0783c10,0x7188c4a252688c46230807866710f0cdfc134020100801198134a740200c0606cb9c3c642faadb42b490ad2221108b45a2c16a8c5821142544224130844e23,0x1a8d4af359a9eeb04a44c964b168b4582d6d8b0582c2592cbeac463bd185f2fa30be5f5744496284b12c48262589c4626]) (by decide +kernel))
  have e5 : 52 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6 : L n23T 6 n23d6:=(f6 n23d6 (G 378 n23g (Y n23j 144 512 [0x3ebe3e3d7a614afebe3e637f138b57162c55dc62ae670635735789c62f71138a162c4b295f162f98dfaf8f23c8f57c7abd7c7b1eb59b2b4e3929125249396a6f,0x309586f8c0629e7dad7f7eef6b5fdfbbdad7ec4ac4bc4b479d2d40de3c9d1e9938e5b43b0e169a5bdfb2f4e25df5ebd5771eab99c18c982631abf4e3d7be89,0xb4d48e3436a597973a5e5dbb4d3510e1c3c72b1281cacbd1c7d864f5373f119e8e439747daab0ee88fb04eeab48fdd1fb9ff77dcfdd7d73c5db4e2999180c4c4,0xededd3d3eae97ccff5d3d2051eb58a3499b3787842f09a8850a14285851e10a193d0a143f2142850a16777256331385b320350b4dc6a5e5d16d34d4ad34be90b,0xcfd6c464da1e0576717a4e22f757d9e9f8fcd02e791b3675dc33ae670ae33dc387fcdefc9d994cdbabe637d9b3af39d79cd5d5ebaba59ce7360c9cd3b1fffbef,0xf7b586aece3938f5ea22750c110e9388f8a418a41b09abcf58b161412363af5111aaf008c5c51022792222d2d9fd55d676cc936ced13a85e545a278d868cd5f3,0x205d553abace04051eb19c080baabbd7abfabe7cc1d76205d7af502028f50202ebd7a880202eac0ebd5fd5e0003023e73cb90a1abbf7b58621a223e73cf2e3f7,0x11d9787475f2f4bcfb6ecfdbcefcbfeedeefeefdd79cf73c5db4dbf8c7eaaaaa0961569ea7872f8355853cab4f595556d20900ecdb2aaab0e41540baf58f3aa7,0x181c5447f77a2d168238e964dad2622f23538d573f019151c9d4f3d87c57fd8cbc8f3ddb147b28f67bb6398c7bb6d9b59a71afa5a8f2d479b48e51438765e38e,0xa422fe3d46f55f5767fddefb17fb7fdfe6f78c5fddfbafae78bb69b7f18fe2f77cd8bdd3cef73ddb6ff7155cfaa2364351c8a8acbc8f32e42086829338eef279,0x1bb92d0c22e168241350b979769a58c45b4f6a16d2b63436a597973a5e5d16d34d4e1fd0e555f27f5e1c3bfe6f77d5f7ea9e757cafd5b15d3f2f47ec55923488f,0xc43c611846318fa1d5f15d3dffbff7e54ac7dc589632d5c55e23ac5d5c46c43a758a03b8893a27e4fc7493061e1e10bc2142b29188850bc2193d0d174285098,0x28b684da69ac5c5aeb387575a4ca848c6047ffce7f931cdba95ef7fef9831e6e0ce1ee1c3fe6f7e4eccaf3f357cc6fd61c3d61c3e23070f6af56d5c4b196ae2,0x7e395caef949e95e8bac27462e2e2f47473d8bd1d1e99f8b6c5c54e492ce8e886cc5e7b14062cbc8f3df9ecb52da686d4bcb9d2ed09bda96d0da965e5ce9797,0x1faee2a538e75028258a823150282712364a4b59d71b15043a46790738c4738c65b49d9042de3d712d731b3d6b9e2e2e1c2fc385ff6fc96c16a6dd336ef7b0e1,0x2d2c622da8abcf5795e7eebeb9e2eda7f6fe2af0e639b3ccf46301915e457fd9e538e787c8cf64264ed0f68687eebce7b9e2eaecf4ff3cff8b446318cf3c7f1,0x2492ddbbc1e079f736ee9f77b82fae0f27a33ae0f41a517572159457216e682978dde27a82f4c4689cadf27101e27f795104db901a684fef44209b72022d168b,0x1136ab0e1eb0e1fd18387977ab2efa5f4977d443c7e23f118c63e8789488cf7feffdf952b183e95f5e97d25df55fa3af5d5f46f43a75ebe077e093a27e4ffd049,0x80c8094c072839a01950601330181f900032a2871ca0c0d18216d1cd00cb4f944da])) (by decide +kernel))
  have e6 : 62 = n23d6.length:=by decide +kernel
  have f7:=S n23cfg (nx:=n23x6) q6 e6 rfl
  have q7 : L n23T 7 n23d7:=(f7 n23d7 (Y n23h 144 512 [0x41f05e3be9693fe63dbdf3e7c9d8ff275f8f7df957df7ccdf7d26f1efbffbe0f99beff47dfbafbefebe63fcc7cade77bf3e53ae77ced3efa49f07c140eff949f,0x13b742e86ee9ddaba7525c7c329696972b1f2b2afc7befbefa49e55f37e3dffdf07ccdf7fa3efcabefbfaa5c7a5c52d64bdee565572f2a97b49f7e6aefa5a49f,0xbe66675f3af99b4cdb24eeee36f1b53e6de4fddda2cfbb76e99dda0ff00fcceece874ceed174ebef9dda2e9d9595957d24f2afeb75362e9aeddba94dd0ba0ca7,0x17fc787d28e0f803fcfc7cebe75f3000f000124304fa801b0009eb86c13e015827cdbc6d393ef743fe1b67fc73e9d9f67d3e369b7922fd3a71cfafcfb1eff3e6d,0xc7cf94e3b7be75f3aff381f2ff961d7f9db0ed6d7ac964e159658cd65996faf596fd6058d68b19ac965dcb2595d59658000274e902402f8f1e3c140003a4e2f8,0x9fe7aad5baad5be5f5ab5bdc0b7be538edef932d36cdb318c68ad4dba69e2a2a2a318c4d8c62538c598eb631a13d05e2a2a48a8a6dfc620118d6718c9189a31,0x10b5ffe166166f37cb0b3fcc545544f962bbaaef7dbdefb69aaed2797553deccc56299e659ef9ce5a5cfe2b55ffffc541c8e02bfef7be2a8aa4ab3f80076dcb15,0x4003bf7a1e8ee5dea50585a91f2c2d303f97de5f5303f9cf393cb81e6e5c9985c53bccb3def2f2d54e9cbdf77e167b1ffff858585c02ff5f57dee482c2ec8e9,0xeff266abfb6e26400e043fcdb7e4c80077fbdef9a82652d41bfde372e61c3e42a8743c97fa9df6f9e8e7a12ff782f9cf39ffbd9d8feeefdde8018071f1b6ffbd,0x4fcf379fe79a95e43291f2d0aa1d0e59a631a7599cc99de5ebaffacd0a1aff33925759b11eb33aaf1ef74e7e870f8f90aa5d0f6eabdbedef7bdf6d3554b9e729,0x7bbb7060c14a488eb47ffe7bdeeabbdef7bd9a535549fed9b7fbdef66667f9d67bdef759d670b0d0f9f4ff3d0999a13f3cdf3d166a8df66cd9aa27cb3552e84d,0xc8254b973d2e52e79cf9731ca60b94a5c995cf73dcf73ccbfab5c383bf6fbee0a72a6fcc91393f35a53985859d3ba397252f7490649064296798e6394a4ca53e,0x96436486b85c000146f24852abde4357dc242f22ceb273294f669a6800036070b9b2495c51bc914bbb1de3ce7f161616245f95cf38a982e7a60a7a0f741f320c,0x9b6d459b9606801a2b0d90d2db4d6db6972c032c564158bb9a659b98d32db6db6db69976680006f2f66c926c56488c9874b3b21d60e8d0b0a508059248b17085,0x1008c6b38c648c4d8c629696b878652f54bd7a5e052df4b70ebdc3b70ed6d7ac964b2cba770ac6b6bd6fd6058d68b19ac965dcb25938565960f00585858138b6d,0x14a53aa5294a5294a5292d524924924a5aad5baad5a96fad5b0ce06194b5c3c32966ad3766ecd34d362b62a2a318c6315db9b138ad8addd6cf15152454536fe31,0x13af9d9abbe0010b0a508f964c0c8be708529a44980d2258a8a92318804631923131c4b14b122d8231008c6b918c9189b134631d75d75d75d75683a49d76eba7,0xc14b94a5c999878033333af82b033409d40a04e9800a60fb8ccd028140a04cd53001013e669f5c67b3a9f74f3b29d80fb3a6817d031efd300f803e66ff1bf197,0xae9dc2b18a050666675d66c47accd30450982982982706b826628140a05067fd4dc120e0c37fe00fb829caaf66a0a53129c9a5c8a12e6c8e97294b9337359b9,0x1318d1899912f797399191918c631a69b15db9b1bb7592f67ddd6e9fdbb67ddbb74d85d60ff00fce4333bbdc9ee6133bac27f6eed876b2cc27f6ea614e170b856,0x1396bc8be7acf99afc71874e3b25d70fab2191ab219176eb219167d9f67dd64bd9f74cd1b069874bb9a44c864992dbf30001bfaccd24319990b375939b66d9b66,0x10e0e90b243920490e492409244914a5294bc01c99b926e492248a924924924924924924942c33acee64cd2af5f1aa150a8541ac5e49d3d67d497e33542a150a8,0x1364d9aa6786c86fe5294bfffddfc9de292292379248698c6f777485921c90249fc9249d24892296094b07a0f414cdc193705320c905245492492492492492492,0xc2c90e48124fe492164e924496f7b2ef7bdef7bdef7bdef7bdef7bda48a924924924924924925ffffff21648736684937216492493f924fca694a6fe6f1b6d9b,0xa49249247ffe6667ef7719cfd2cbbffccccfbfe366bf771a580d71999fac27e9fa7ff77eac7edf776f8fb8ccfd58fdd7adffeb77eb19999adc6b30acc2b77774,0x183d07a0c4c90641294ec529db8edc768990ed0ed04ec93b7fffffc85921c90249fc90b24fe49d24fe24bf294a5fffeefd33724dc4c9244c49152492492492492,0x524f496a924924913d2492521648700002049249249214a5294ab479b926e000049214b1296312c4088464644d1347bbba42c90e48124fe4924e9249214b04a5,0x7fef88f8f1100513d05106c1257e8f1ec4d13443c019999f0019a53aa4d20093ee3496a924924924925aebaebaebaead1749bb31d96e9493f5493d24f493d24f,0x4f40f403c000000289ea0407be3b8f7838f40f400f6b030ffbe3c78f1ff40f4f41d8e00000a87e3de3de]) (by decide +kernel))
  have e7 : 37 = n23d7.length:=by decide +kernel
  have f8:=S n23cfg (nx:=n23x7) q7 e7 rfl
  have q8 : L n23T 8 n23d8:=(f8 n23d8 (Y n23h 144 512 [0xa45f53ac3c27582beb0aeb3dd7583bdebd82aeb052bd6803c078ed7bc7007784a754f86c00d93dc9496a9364924924924b5496a923584ab492a9d25b49252492,0x1496d249259d524964faa493649341d255a4956e924a4920f006759f84cdb57d585667e1f0f87c26d801b567cdd7e33f0f87c3e136c00dab3e49bf1b69d20e927,0x1dece509944a0d30e94cba4ebacf694ef53ace50759b6aeb368bd759ef7bb58aeb55d66a67ad1ebaebaebaebaad5d20e9674aba53bd53b4ed3b4ed3b496a92492,0x522ea2750bef7bd77bdef7bdef7b496a924924924928df696a92d524d924d2749569256ba4b69248e512833333aeb34dbd66728dca2abb4bbed34fbaf7baeb,0x1467a5252525256f7bded251bed23d7533333aceb334a7549a52949d759a4b54924924ab4924b5496a9285bb649259bb51d24ab4b6924a4925aebaebaebaeab67,0x376bb1ffddf9f71d66b95cfc8dbee95753ba85f533ccfd7533ccfd56ee927543a9df54a5267a5296c94a5aae96c9ad294ac1d35a529d99e9da769da769da4929,0x14ebee2c1e6d35c959690a91aa84bae55d75d75a55a494947ffe666675ff59aa5db57da9d67763acdb57fd7599ddaed76bb1ffddf9f71d67be7c3f6cceed76,0x157abd5e5753ba5d458bc4a47853b605a383672bd71b2f2b703a59d50ea27ea471759482d226a56d128fcb178dba161624df9b2f39245a42691482af9fb929e7,0x3ac57955f35282bfc2bc0b5d6115e557c2b66d1b4ac152edabe2abd5eaf579540e9f7dc7dbcdbb9d80ed81fce0d936f5c91bcacaaf]) (by decide +kernel))
  have e8 : 10 = n23d8.length:=by decide +kernel
  have f9:=S n23cfg (nx:=n23x8) q8 e8 rfl
  have q9 : L n23T 9 n23d9:=(f9 n23d9 (U 256 64 [0x19191919191919199b9199971919191919199da4b6b393aeaca9191919191919b190a29fa79a9895a6929694]) (by decide +kernel))
  exact hh6 n23B q9 (by decide +kernel)
def n24T:=0x3f7efc003f7efc
def n24R : List Nat:=[0,1,2,3,4]
def n24E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x55555555,6,[3,1,2,4],true),(0xaaaaaaaa,8,[1,2,3,4],false),(0x550055,5,[2,4,1],true),(0xff00ff00,6,[0,1,2,4],false),(0xffff,6,[1,0,3,2],true),(0xaa00aa,5,[2,4,1],true)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x92640) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x40270) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x7835) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40271) n0B n0L (by decide +kernel)) (zNil)))))))
def n24C:=(BC (JC 64 14 0x6625949622584923248892124809408a20600))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[2,3,4,5,6,7,9,10,11,12,13,14,16,17,18,19,20,21],[0,1,8,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 14 18 14 n24X:=hh4 n24B n24tp (hh2 _ _) (by decide +kernel)
def n24d8:=F Wd 484 ((U 512 56 [0x174ab4ee02e2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 9:=by
  have f8:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 7) rfl rfl
  have q8 : L n24T 8 n24d8:=(f8 n24d8 (U 16 128 [0x15122dc251152ba25115987624043045014030303030]) (by decide +kernel))
  exact hh6 n24B q8 (by decide +kernel)
def n25T:=0x12fe022012fe022
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,9,13),(3,1,9),(4,0,16)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x55555555,6,[4,1,3,2],false),(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,6,[3,2,4,0],false),(0x44444444,5,[2,3,4],false),(0xf0f0f0f,5,[4,0,1,3],false),(0xf0f0f0f0,5,[1,3,0,4],false),(0xff00ff00,6,[2,0,1,4],false),(0xffff,5,[1,3,0,2],false)]
def n25z1 : List SliceD:=[(0xffff0000,5,[2,0,1,3],false),(0xa0a0a0a0,3,[1,3,4],false),(0x55005500,5,[1,2,4],false),(0xaaaa,3,[1,3,2],true),(0x33003300,5,[0,2,4],false),(0xf0f0,3,[0,1,3],true)]
def n25Z : List SliceD:=(n25z0 ++ n25z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (zAppend (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x27850) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68531) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x73409) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x28064) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x84137) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4937) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n25R n25T n25z1 from zCons (mkMap (m:=0x18364) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x64131) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x61420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4621) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n2B n2L (by decide +kernel)) (zNil))))))))
def n25C:=(IC 48 (IC 16 (BC (JC 64 16 0xc10210814305041400588163058416005a816b05a4168040)) (IC 16 (BC (JC 128 16 0x45128a458515922c147128985184a2a14412c08ac9108e04562a2020)) (BC (JC 128 16 0xb08ac6c91f09847228e8c29158d899b131824746248c8f89191c5484562648d85188a2e1)))) (IC 16 (BC (JC 128 16 0x437286651e8a1a11a4647a486a508ca35145a282651a0a25140328c85198d0)) (IC 16 (BC (JC 128 16 0x64413510c2099900d45300262624667411116712c6c5818b0b1704064808b209)) (BC (JC 64 13 0x11994245ac9446501168259a94647498d8826263c91e091936362ca09192)))))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[1,5,13,14,15,16,17,18,19,21,24],[0,2,3,4,6,7,8,9,10,11,12,20,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 93 11 21 n25X:=hh4 n25B n25tp (hh2 _ _) (by decide +kernel)
def n25w : Code:=K 47 0x749e68763264 512 455 [0xab791c57480f98d630fa5564f3b38cb0cf54a9cacc831f2eb25fe7]
def n25d5:=F Wd 484 ((U 512 56 [0x55aa901711afc95693c07cd56809c4d630]).take 15)
def n25x5:=(B n25d5)
def n25d6:=F Wd 484 (Y n25w 500 512 [0x517af5ea063779605e6011f45ebd6c2768bd7af503cbbd18e2f509e2f478ebbd135977c09c97d1370977a31c5e8f31c9bb6])
def n25x6:=(B n25d6)
def n25d7:=F Wd 484 (Y n25w 500 512 [0x6f46368bc17e8bd7a87af4a13bbd1e5de89baef44e4bbd1312ef44f6])
def n25x7:=(B n25d7)
def n25d8:=F Wd 484 ((U 512 56 [0x174ab4ee02e2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 9:=by
  have f5:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 4) rfl rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 128 73 [0x2990a549da693464d154a93a950a13a44c612a54861e2754a142876c9d32]) (by decide +kernel))
  have e5 : 3 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6 : L n25T 6 n25d6:=(f6 n25d6 (U 128 73 [0xebad593264e50870e1c3990e1993862c590564390a11c0038700f13d14ea942a50aaea8bca9412a34522748493a854a945f214e9902154810ab512a5a848810,0x45162a3452114202963962c1c0068d011880f1ed0d112314810971a33d5a3c7c423188902240811ad16f1c3060c1932851870e7cc22264cc17306468d32390a1,0x243e70d8d1a6c70e56ad62b483a3462040811211883d5b1480f1f1093d7f75ab26ac9d3d7cacd880ac9eb162e83351cad58e00204008abc8108a426c59931a1a,0x353c38f0e3c39b1e0c003000c18f8664c9ab268c843268c58b20ec99952a38a8e58c8a8e0a142800a00b855abef1c3070c245a6cd9b366cdab5c2041730b4993,0x11204084b20125828b428491cb070d0034038443c79197108918c4083741197a48d1858a8b1920389180ac1cb070d003403d5ac83b16ac5bb56ed443564d592c,0x1e3a183183070c1a306cc1a264cc19305cb972e34b8d2e54b151c547050a4620c97104c422448a489181c4033e22c1cb074e9c3400d00dd011963224b132c85f,0xc1926709a03880e1b3860e181a7c69f3e7cf9f3c38f0e]) (by decide +kernel))
  have e6 : 17 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7 : L n25T 7 n25d7:=(f7 n25d7 (U 128 73 [0x11ba448102040810212e59022848a172865a12084821321cc87321cc87321cc8733783df321c89021a880f963e59020408101c848105840721001c6991a64007,0x602244891223c78f1e46d91b63ed8fb772ddcb7685da17685da17685da176980b296858f1e3c7911e408912248890223ad9122b088eb60058db436d00172c8cb,0xf1e3c7901f2644a903e40f9042424911c247091c247091c247091d804291c2439245211924920f203c78f1e3a41248b090e900020d8e36380083c78f1e3c88f,0x6420bd59156f95c656415a4566c41b106c41b106c41b106f188ca6c41020434121f187c62490891223959248b090e560040d3634d80103c78f1e49210498480f,0xd800008d80000c06004a4002c5831618ef67ccc18b1603870e1cb070e1c3870e1c3870000000000000000000000d0002360231a1afba4481022448102492346,0xd2e00297cc176170a3c78f1f9081020408101e3c78f1e3e190204089020407901e3c78f85061411f047c1210484120407415840741800600180060018006001,0x576024a5713148c55e408102044810c2422c52040910218880f8a3e29020408105e5489566562952054815204071558407152e14b852e14b852e14b851a5c005,0x1f0c3c7911e3c78f1e3c78f223e1af23a48af1e3c78f24bc849252482f5f608d81f607d886bc758590c758b3624d8ae26b89ae26b891b5c0091b5c009ae26b89,0x101f108911f1359188448c4d244892224489020448104912210584471e224471e227889e6c7a21e207921e1a7c0061a7c0063e18f863e18f863e18f863f9c36d,0x13284ca65bfb7614264ca0d1a3468d1a3468d1a3468d1a3870e1c3870e263870e1c387000000810]) (by decide +kernel))
  have e7 : 10 = n25d7.length:=by decide +kernel
  have f8:=S n25cfg (nx:=n25x7) q7 e7 rfl
  have q8 : L n25T 8 n25d8:=(f8 n25d8 (U 128 73 [0x7de1f9305dcb8ef8f1f8960e583960e1e3960e58386801a006801a006801a006e10198680]) (by decide +kernel))
  exact hh6 n25B q8 (by decide +kernel)
def n26T:=0x31f5115531f57fec
def n26R : List Nat:=[0,1,2,3,4,5]
def n26E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16),(5,0,32)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x505050505050505,6,[3,4,5,1],true),(0xaaaaaaaaaaaaaaaa,8,[1,3,4,5,2],false),(0x3333333333333333,8,[2,5,3,4,0],true),(0xcccccccccccccccc,8,[5,4,2,0,3],true),(0xf0f0f0f0f0f0f0f,7,[1,3,4,5,0],false),(0xf0f0f0f0f0f0f0f0,10,[0,5,1,3,4],true),(0xff00ff00ff00ff,8,[2,5,1,4,0],true),(0xff00ff00ff00ff00,8,[5,4,2,0,1],true)]
def n26z1 : List SliceD:=[(0xffff0000ffff,9,[2,1,3,0,5],false),(0xffffffff,9,[2,0,1,4,3],true),(0x2222222222222222,4,[5,4,3,2],false),(0x8888888888888888,5,[2,4,3,5],false),(0x5050505050505050,6,[3,4,5,1],true),(0xaa00aa00aa00aa,4,[5,4,1,2],false),(0xaa00aa00aa00aa00,5,[2,4,1,5],false),(0x50500000505,5,[3,5,1],true)]
def n26z2 : List SliceD:=[(0xaaaa0000aaaa,6,[1,2,3,5],false),(0x5050505,5,[3,4,1],true),(0xaaaaaaaa,6,[4,1,3,2],true),(0x303030303030303,4,[3,4,5,0],false),(0x3030303030303030,5,[5,3,0,4],true),(0xc0c0c0c0c0c0c0c0,6,[0,5,4,3],true),(0x33003300330033,6,[2,5,4,0],true),(0xcc00cc00cc00cc,4,[5,4,2,0],true)]
def n26z3 : List SliceD:=[(0x3300330033003300,4,[5,4,2,0],true),(0x333300003333,5,[2,5,3,0],true),(0xcccc0000cccc,5,[0,3,2,5],true),(0x33333333,5,[0,4,2,3],true),(0xcccccccc,5,[4,2,0,3],true),(0xf000f000f000f,4,[1,4,5,0],false),(0xf000f000f000f0,5,[5,1,0,4],true),(0xf000f000f000f000,6,[0,5,4,1],true)]
def n26z4 : List SliceD:=[(0xf0f00000f0f,6,[0,1,3,5],true),(0xf0f00000f0f0,8,[1,3,0,5],false),(0xf0f0f0f,6,[0,1,3,4],true),(0xf0f0f0f0,6,[3,0,4,1],true),(0xff000000ff,5,[2,5,1,0],true),(0xff000000ff00,5,[0,1,2,5],true),(0xff00ff,5,[0,4,2,1],true),(0xff00ff00,5,[4,2,0,1],true)]
def n26z5 : List SliceD:=[(0xffff,6,[1,0,2,3],true),(0x88008800880088,3,[5,4,2],true),(0x2200220022002200,3,[5,4,2],true),(0x88888888,3,[4,2,3],true),(0x505000005050,5,[3,5,1],true),(0x50505050,5,[3,4,1],true),(0xaa00aa00,3,[4,2,1],true),(0xaaaa,5,[2,3,1],true)]
def n26z6 : List SliceD:=[(0x30003000300030,4,[0,5,4],true),(0x30300000303,3,[3,5,0],false),(0x303000003030,4,[5,3,0],true),(0xc0c00000c0c0,4,[3,5,0],true),(0x3030303,3,[3,4,0],false),(0x3300000033,4,[5,2,0],false),(0x330033,3,[4,0,2],false),(0xf0000000f,3,[1,5,0],false)]
def n26z7 : List SliceD:=[(0xf0000000f0,4,[5,1,0],true),(0xf0000000f000,4,[1,5,0],true),(0xf000f,3,[1,4,0],false),(0xf0f0,5,[1,3,0],true)]
def n26Z : List SliceD:=(((n26z0 ++ n26z1) ++ (n26z2 ++ n26z3)) ++ ((n26z4 ++ n26z5) ++ (n26z6 ++ n26z7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (zAppend (zAppend (zAppend (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x642090) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x865b31) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x48630b) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x24b619) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86402a) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x4a9172) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x48036b) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x2416b9) n20B n20L (by decide +kernel)) (zNil))))))))) (show hh0 n26R n26T n26z1 from zCons (mkMap (m:=0xa06248) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x9a375) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x347901) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x856211) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642190) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x340971) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x851261) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x402070) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n26R n26T n26z2 from zCons (mkMap (m:=0x806421) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x42070) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x27851) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x642008) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x284107) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x469112) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x460309) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x240619) n13B n13L (by decide +kernel)) (zNil))))))))) (show hh0 n26R n26T n26z3 from zCons (mkMap (m:=0x241609) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x406309) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x904712) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x58602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x29417) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x640028) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x280147) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x461192) n19B n19L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n26R n26T n26z4 from zCons (mkMap (m:=0x906042) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x804126) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x96042) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x62194) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x400369) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x901742) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x50682) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x21497) n16B n16L (by decide +kernel)) (zNil))))))))) (show hh0 n26R n26T n26z5 from zCons (mkMap (m:=0x8735) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x240611) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x241601) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x27411) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x402170) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42170) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x21471) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n26R n26T n26z6 from zCons (mkMap (m:=0x460103) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x402006) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x204107) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x402117) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x42006) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x200506) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x400026) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n26R n26T n26z7 from zCons (mkMap (m:=0x200147) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x401127) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x40026) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4127) n0B n0L (by decide +kernel)) (zNil))))))))
def n26C:=(IC 640 (IC 320 (IC 160 (IC 80 (IC 32 (IC 16 (BC (JC 128 16 0x44831f063a0c6c18c82d505ae0b4c16882cd059e0b2c16483018e0b041)) (BC (JC 512 16 0x1442030080845906288312418820c390618830a418420a390518828a41))) (IC 16 (BC (JC 256 16 0x41018964422179f82058c86080784029b000483830)) (IC 16 (BC (JC 512 16 0x442422d90844291a44a1e082616510b4140cd12426022b259e2484c91242)) (BC (JC 512 16 0x6500b4a05b1590c4220a0d7c310a9234848a61b3672156429091402c281b16421453210b61a8))))) (IC 32 (IC 16 (BC (JC 512 16 0x4558de1a442ca59b3682122a26cda885511a429c32985044350b16821482ba2485591242)) (BC (JC 512 16 0xccb14621d53310abd1085588842a668215723109090356c842e44008402c0b1606421323010a0062d039))) (IC 16 (BC (JC 512 16 0xc0109868070c6b16821e8d33410eae1485a754cc43a589216458b310f4eb110878d66d0434590d7c290b3ac5188762ca42)) (IC 16 (BC (JC 512 16 0xb06821593410b2abe14879f510a43c7b26821e2d93410f3aae148799570a436930ae11922d20198462211839)) (BC (JC 512 16 0x8410c3b410a15a084c941453cb542909ae32cb016b852134c208b40c2a145410134c0515a404ca71)))))) (IC 80 (IC 32 (IC 16 (BC (JC 512 16 0x470090c60e885128b818145015c235140518423a2344e458b210d9422ca31211c91a45a214850cd042)) (BC (JC 256 16 0x504221a069426701419169801245218011a065424129a866116631223946b14761))) (IC 16 (BC (JC 512 16 0x6b10b2c00499a02c70c426086215621a81a486c4216240b5807a0e045800944d03290d8e2484c11242)) (IC 16 (BC (JC 512 16 0xac472152b410ab5108550ca426908a0c2595528b0e1289b36521c3846cd9484cb1e12698f09478473100cc12)) (BC (JC 512 16 0xb26521583290aae18854912426589212284625948552ca424348d5b390a95ac8556cc42ad462155b290b715e8e42))))) (IC 32 (IC 16 (BC (JC 512 16 0x46695934c290984430ed642856b21468c58853606284b4c310a19a4848689b34421534510aba2884d481)) (BC (JC 512 16 0x6730b2ac51d130a31ab8d2156c49099a8362d6426b30b4ac5a21884d70c42473cc23590a19ac8468))) (IC 16 (BC (JC 512 16 0xd3ac4721e559b390f1ec5a8878b62d443af89216758a210f32c510874ad442e0572210aa99c848081606b2135b0109a032cb0a32)) (IC 16 (BC (JC 512 16 0xd3ab6521e4d9b290f1eba24878b5d1243ccb14721d6c310b4eb91c868681ae472134c651d630e218e0cb48c74ea99c87a354ce43)) (BC (JC 256 16 0x698722218e1a6545324531b06742b26742cbb26743c9b26743c7af8943c5af8943cea48943c4ac89434491d1a56b43d3a56b43aa8642))))))) (IC 160 (IC 80 (IC 32 (IC 16 (BC (JC 256 16 0x4489c7b16b43b165322119456b02b26b42ac8b42cbad8643c9ad8643c4b26b43c6b26b43ccaa8643ceaa86434791af453265af4533)) (BC (JC 512 16 0x85a26a21b1c29098214848d09a26a2132a471689a8868629220cc72280aa594651c421ac8b1672191d051af38d62d643))) (IC 16 (BC (JC 512 16 0x600090085d098a46021210a625988560d442b26a21622a990854cd4424284da2c5988590)) (IC 16 (BC (JC 512 16 0x44a66021d4a23010d12a58086cc91a6602154c004aa69980874ac0426948d4b0109025280d123109108512228901)) (BC (JC 512 16 0x403ca2a651295808702d01a4788a23851a2362d03a85680d52a23010d1e9580868d014780c4b032a258244c0c9))))) (IC 32 (IC 16 (BC (JC 512 16 0x4268b34469d8084ccc04265602110a05a088348ae946a96021a2b0009a48044c12144aa602190b40eac5a03442d01a)) (BC (JC 512 16 0x608f2121348899d140502894245670134a1089a0843508c0428660213057c310d82b6188760c042b360213188582be1486c162ca43))) (IC 16 (BC (JC 512 16 0x60af4421b056a210ead808550c0426390d5d33010d1352d2c4226588a18851dc28a44024540a0de632958086c701)) (IC 16 (BC (JC 512 16 0x479cb2c00c98042c1570c4360a48921a14c6258084d4c04269602155301088442c156cc4360ad4621a14a519808488c042)) (BC (JC 512 16 0x68221d40330ca89a4458ac11e4380b36519e3b04790e3e99808766d2228fa56021d3b04790e91823c868941806509224e582cd1086c14d1443)))))) (IC 80 (IC 32 (IC 16 (BC (JC 512 16 0x80b36509c6533010d9514048ac0b28244a122b2809a50444434ed01b65458009d3b40690cf394c08c4346aa6021912060812c029)) (BC (JC 512 16 0x45602122b1809a488448b016300a008509b2d2c222a3681d34c00c98d930ec04285602164b2c004d0ef282d222))) (IC 16 (BC (JC 512 16 0x45446021909008981151086888b0245448130a451d8084c0884260465963304790f11823c8742d2226410b388582ae1486c14b1243)) (IC 16 (BC (JC 512 16 0x4588b080581148514cf02866b8158b010a3d118086ca8141404122a224b15a088368a89124445892222b010e95a034c2c002)) (BC (JC 512 16 0x866a8944b34499222cf018044a147b010a35808564c04281681d47b02310e95a074c08c4285630142a120a3d1580868a91))))) (IC 32 (IC 16 (BC (JC 512 16 0x2169201190349088d15858006d242402360610110108898d2240d222a98d2085b4c49042d811404d7118f44a13440619ae2512cf12)) (BC (JC 512 16 0x6147bd54c2b180d8d14048f792269113490c298514048b7921691122b0809a48444d2410a44bcb4909042d811584068a897a))) (IC 16 (BC (JC 512 16 0x46b1602190be5984312c6024140a2d8b010e85a03442a944b16021a022480934e42d01b8c602134c24869da076d2450a)) (IC 16 (BC (JC 128 16 0x20695546d06881a5a15b059224360b0448640d0a91acd821a2d9b04344b3608640a6ce95821d8d2b043856875674cc10ec699821d0b43a)) (BC (JC 256 16 0x65438a6346424189634542698b2265808f136145600341408a808f12634544434041828b21634442206a2a60b2464360ab8443)))))))) (IC 320 (IC 160 (IC 80 (IC 32 (IC 16 (BC (JC 512 16 0x6044a1441012982b910864009208825589002a2482144109413ca0a01ea021c24888a926200c78858238851cc042)) (BC (JC 512 16 0x20898825a0209e915818406d240422323882546904298ecd1086c1550c4360b14421c5b010982cd1c86c1510a4363b14421c6223010ec1a44488c142))) (IC 16 (BC (JC 512 16 0x606144a1e832c004d11858286d158421b80b06509c4104492d81118686c08ab240414530b02250d11811486888b7a60444521b1a22290e222480971310404b)) (IC 16 (BC (JC 256 16 0x44608643476086436344864385446043864460438a446043894460434689604368853a68811a6389444347a66043a64460438069124660b2d3658013)) (BC (JC 128 16 0x448c60868f18c10d1a31821c032b244608586c0890b0d1d82161b1a242c3448560868acb004da085d4032a2938b20948912c10d8225121c02292))))) (IC 32 (IC 16 (BC (JC 512 16 0x8a60213059a290d829e2486c74b1243892025104492982bd1486c152ca4380a96509a2304790d1d823c868cc11e4360448f21d5c69042d811230870160ca33)) (BC (JC 512 16 0x866a8132a19eaa6006444f989228522b04790d81163c86c08b1843458c6021c622b010d118684c2894260a98621b052c510d8ecd148710c042))) (IC 16 (BC (JC 512 16 0x63472145302310e25811886c7128c4360472164b02310c82289488c54265458019b456108ed8912848b00328a202531d5c310d82c51886c7628c43)) (IC 16 (BC (JC 512 16 0x6246bd54c2b100f2596006718c08c43208b252231d098d1e18870ac08e434244b023c310d82291886c7148c43468a6021a2453010e19811c868479)) (BC (JC 512 16 0x2048b3400499d238b62c0432248b055c390d82962c86c7570a4360aa8421b1d34510d82a61086c7491243608f4621b0462310e15ae04cc847a)))))) (IC 80 (IC 32 (IC 16 (BC (JC 512 16 0x61463d32a15e9a888f4d4477a61473d32a1de91510f482817a443ce258b010d823085d82324913406b1ac58086c891)) (BC (JC 512 16 0xa08d09222290915108442410acdb14421d9a390aa214851221608cd8a210a3422c901233ce5d8b010da88cf4d4457a))) (IC 16 (BC (JC 512 16 0x46892144a21099482154f1a1245448e21c6a2a210d8580c5188a88438e454421b030c688d42411e430b44a58921a259a290e01a5648ac08843)) (IC 16 (BC (JC 512 16 0x2184a3c710918c28d1c42448e2123006351084c0618c4421472210a82346592c088438a442145302210e2581108642a1)) (BC (JC 512 16 0xd1ab6621c658a310e3ac51886c719b1462146914291638851a8a426130c62290a391484c3198f218559a290aa618854b1442))))) (IC 32 (IC 16 (BC (JC 512 16 0x8f4421418e60472c3098d4621319863118851c8c422378b14651e188446c50a44862142a390a191c844509)) (BC (JC 512 16 0x60a0a2d9328ceb8843564ca32b2650947a31091634851e8a42458d4421d0b386a3d1510874b1e32448d2123c69091a34854b1e12))) (IC 16 (BC (JC 512 16 0x2120ed33d61086e3ec19427a0cb1e1389882547b2849158580c642ce1a6160a13030d09ad15648ad6b2670cb03098a3c62d6b1)) (IC 16 (BC (JC 512 16 0xcfb14421907663ec194668f1842468c2167d92210f42b51087104945603132c78c915963c268b1e1261456031b022b098e3ecd9427a6cb1e13)) (BC (JC 512 16 0x458f1934c78ca158cc4c28a6221ecc49251584c4c34121671d64b2c784e3ea59426c08a62478f21234790b32c91087a55c8843))))))) (IC 160 (IC 80 (IC 32 (IC 16 (BC (JC 512 16 0x69450122c7909123c8445d9458c21224610b25963c679f628c4367ac211db1a298a28928ac66263a0b38e595163c66c541)) (BC (JC 512 16 0x698d1123d04690d1a823487411a4244a08d21c688502d30a118e453146a29899c84348ad6626b453135a2809a514c48ad262))) (IC 16 (BC (JC 512 16 0x45448d21b2d7c284e159424cb0a128e444521c6a22290d99431e888a4344458d21b0a23050e2482209700cab2a0850910b4b40ad12351486c2f1)) (IC 16 (BC (JC 256 16 0xc8a08d43caa08d43c4a08d43c6a08d4345a08d4321692a454762454702a08532cba08d43c9a08d43c7a08d43c5a08d4321682a65a1af8512)) (BC (JC 256 16 0x44ae8243668165ad87138967b244834593458e4443ad871222292129873985398e474266f18f47428d4742216a2a))))) (IC 32 (IC 16 (BC (JC 256 16 0x63196968222b2269682b873167b1698f228b4968222a22682aa08e42ae824246ae824389636283459245ae824347b36043)) (BC (JC 256 16 0x8c474263396a222a62a145873222a56a2b698732226a2a69222a22692a65873269871221631a6587128c44454344458e43))) (IC 16 (BC (JC 128 16 0xa8868564890a2d12143a24285448564d28ac5a5156c44ab16525608909ad12134a242c0ad4486ce8909951213429)) (IC 16 (BC (JC 512 16 0xac210d22a24610ec194244043da68a76915a3b2622be249640430a88892534b40a90c02d4016b40b1a0695a055491442)) (BC (JC 512 16 0x45650932a284995a05510d24a4790c322109a6209489124221c8b2cc62234951b104a44458f21a2a24790ecd9424888b1843)))))) (IC 80 (IC 32 (IC 16 (BC (JC 512 16 0xc4a98c21a3c2908818614890a428a854421d3224490e1a25108714890a43aa448521d4a24290d12162486cad985894421a244c290ea59425130a8843)) (BC (JC 128 16 0xa58f8589531f0f46b9121e553c6c3c7a88d878d571b0e9e36165d246c3cdb244875a8a4ac19596552c643a98c85914b190f2e9a321d2c642))) (IC 16 (BC (JC 128 16 0xa78985530b0ac51615622c269536242eac484d5147c247a28f868d451f0d128a3e1e552c7c3af8b85531f0b22963e1e5d347c3)) (IC 16 (BC (JC 128 16 0xab84855a8f09ad1e134a3c2664784c88f09a91a1342342c0ad4686ce8d09951a157a3426a528b451f0e9da5557c4ca)) (BC (JC 256 16 0xcdb147436801896202b147426881a56a2aa68942b34642b246428a4642884642874642854642ad8a4a856202d1ad4643))))) (IC 32 (IC 16 (BC (JC 512 16 0xd2ad4621e856a310eaa3085974b1843c9a58c21e4534610f1aaa308647d96b471533114291a28848914428b6a2511c262518848b60ca33)) (BC (JC 512 16 0xc4a88d21e3d5c690f16ae34870cc742cfb24721e6d92390eb084754ed222a56911114870ac51c8740d2226a68b2a11eaa6c994675360ca33))) (IC 16 (BC (JC 512 16 0xaa842154c210a0432cb096924e6592310f4ab91887551e42cba58f21e4d2c790f229a3c878d551e43b0472168d72390ec91c8595491a43)) (IC 16 (BC (JC 128 16 0x8121750d130a3e4c542c221a78177550b0a1626145c2c22181750f130a2616122a9ab87854b1709aa4c6c9)) (BC (JC 512 14 0x29a2c85530e42418c90c18ea0c8474434b063b4714c54310996bd142685198b862159108ea261885091242)))))))))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[],[2,1,2]],[2,3,5,6,7,8,9,10,11,12,13,14,16,18,20,21,22,23,24,28,29,32,34,36,38,40,44,48,50,52,53,54,55,56,60,61],[0,1,4,15,17,19,25,26,27,30,31,33,35,37,39,41,42,43,45,46,47,49,51,57,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 1278 36 28 n26X:=hh4 n26B n26tp (hh2 _ _) (by decide +kernel)
def n26w : Code:=K 129 0x1f1f526a66233e6364e4c27f48b8c5c84 512 455 [0x1e49dfd39e80c047bb7ebe20a13fd3e5cd2f9796ff99efd280b8bbda0d1debc79aeb64aff3a87a791a35198af3de95f797a846c126499e7b4c67bfad11cc795eae45937137f46bead74]
def n26j : Code:=K 2049 0x1ff1f9327264f264e4c9f264e4c9e4993f264e2724cea2754d91b26743eb21f8991c6d1933e4c63ac9372647fe4c9c993c9939327c4c9c993c929b683d93927514db27125f0e472e897263d3b262ee4c87de4c9c993e4c9c993c9939327e4993932793193e49931f1585e4c9c4fe2a9394e1d3e4c9c93931e4c3b295936a592e4c9ff0a76c8c8bc8fc99393279327264f9327264f264e4c9ff264e4c9e4c64f264e4c9f264e4c9e4c9c4f898c6e17268fb89c99299ab894fb9322f264e4c8fe4c9c9939327898a9ef12d1f9327138ab254f64e27b9323e4c9c993c9939323fc993927264f264e4c9f264e4c9e4c993e4c64e2d1fc1d9323e498c7cb4589e4b644 4096 341 [0x80525601b7f51800083c51a70c706436832428f0be05536a27380b7f71dd0a384c84782980434314c0fb0bb83282e82c07c7f97f809503a0a50832f107066956b5565507fb25c09004e54f53d5395375315305285247f41fb51e51a51951651551451351250e50d5085075014ee4e54850274603e33bb38835333f3373072411ea1e81ab1a91a218d06c4383712fb24d2492041fd1bd15b04329723b21a0f20610107f324381227502320d19080a03202f7f601a4fc33a20f2a62862692672081eb1ac1a809204b84884583c83582f80917835603865364a6496350521d418e07717284b84682a3dd2180f837520b19601863162f6245f35e55e45df5db20e5c45c15b15ae5a259e59959659258c58657b57553e4f04c746445144c4493eb3ea3e13af3ad39a30e2fd2e32e12d92d80262c22a32942572442031f218813212a0d90725b55a558557e57056855f55e55c54a54553b52752552051c50950647541c41240b3de3c43b93ab3a739138c38537230c3012d028d28b2792581ef1c41c31b217d17a1771261130db0ab0634f13a63572a728e2121f117e0dd0b783944d36d3622401e50f415a03c0970535e384f82b22480c1710663362f82f523c1d18272de1b91af05e1160e501600b28416d0f30a216f0bf03304d17c1420091925e25b721305c11509181e16c05f80f80d0ac0a41fc06b5b65a658e5830aa16607f,0x55955855254854451f46345e45a4524473b73952fe2f02bf2a029324f2371f515e14013112010b07a05b05a0515385365225034a948943b3f33cd38034d33b2f92a827c2221c61bc19c19b48841b34b34728720919d15105637b1561000c80a981a80108618428812819400c0fd09956039b00000237c34e33c2b91f418312707302d01983182381f8188171d200f0040175054ff05d0447ff24c01483b33d23d10300d06903f7fe04144e3fc3cc3822df22a2071e41a61a00c30b337a36735827d23a10f1010cb83d44a3c33962531b700380007d0c41a321601583633e03b18a22320c0200131740110064b13ca21f3ae1cc17602103584384283a8338258203db1d819e01d8022200b50ed1c118f00163262360360284083f83782136905402920a0ec0790481705f25f15e95da5d95d65d55d25d15d05cf5c65c35c25c05b95b45b35b25ab59b59559358857c57956754d54c53f51d4e44c349245443f4013f93f73ef3e93da3d43d23d03cf3b23ac39f39936f36c35d3553543513503382f32e52cb2c128a24b24723f2392191e11cd1b319f19918c18617914913012910c1050fe0fa0e609308f5a75a355d54753553353252952352151751050b5045004e94ac48c3f83d837435a34f3352e02822762742011d01cb1b016916115f15911a11710e10a0e90d70d50c90c20a10054fd38936e2281e38248220d60d2012,0x25b58258157156456356256155454954654354254154053a52e52d52c52b52a52651b51150f50a48e4864374193f13ce3873613393252e72db2d62962952902381de1bf1aa1971821550df0ba06d04a45b4583e038a35e3493062cf27b1a51a11980f60f10e70b983e81034a2ab1a414b0e235b3592100c60400b00306258158131fe0d116e0e18384a604f34225518b16411406781d81b0d40650840391044db3988143b80af21d29e27e2782681750362000e384a38b2a429a1c90f70dc0571c08110bc17b0075ca5c784e8308284613fb7f27f13ba39038137837036581c81680e02c1f31ce5b85a859458f82d3a836b57d57a57857456c56956555b80855a55755555355154e54b53c52f50c4b54a242041f4133d73d63bd3933602cd2592111e91b519317f16316213b12410d1060cc5184e14223cb39d3663633443402ee2912811d31be07e46c1080bd0b435c0c580309b1e238f02204601f6268507fa04521784984484137335f24e23516b3dc3973940d05345021c509424619a16011137f3482e42a524517338319502e3c00984fe0f00cf7fc13321415d08200e0cd0ca8071ec0ea6225e184d8263790811091070b10870600371ff03e02a02b21e83481980628c7fd01c0280242485e05d85d75ce5cb5c85bf5be1890850ce5bd5b05ac5aa5a459159058d58b58a58758458057f57757657256f56e56d56a566,0x1e0b8]
def n26g : Index (Nat × Nat):=PX 1024 96 1048576 102 [0x82208214855b96e02c0b1383e62589088222dcb70a82ae3f8f85e17090245bc230901b09c1c56d5b0f83f1a42710c430a5607edfb450271f45e08d6f06018751d4174664210890e434cd331745d1a4690a0235bd6fd0b423443608c2b08c3e0f8237fdff120480f8270ac23d8b6209c3e11426f73dcd3b4e7cdf386a1a344d108c285c17015c5732ccb8922401806010045c571310c4cdb36daf6b45114cf73d12045701c01785e5e1785ed7b198660300c00c03114480d83609c230401009c45204810340d0a42905014044110240900802054150e83a03c0f1142708c27114451f47d000000ac2b0f83e08c2309c27]
def n26d4:=F Wd 484 ((U 512 56 [0x1d2c93dd7c99f2749eee25f0e3c9d27bb895e2df2749eee25f097c9d27bb898423]).take 29)
def n26x4:=(B n26d4)
def n26d5_0:=F Wd 484 ((U 512 56 [0xe9559eee257797a55680b895be5e955a02e256797a5568cc07cdd2b4bdd7c99f2f4a02e26093047e4e95a676e24687fc9afba3ddc4be07f93a4f7712f84607,0xab405c4aff2f4aacf75f2645be4e955a02be4c8b3c9d2ab4057c9913793a55680f9f5f747bb897c25f274aace25f20049e4e955a02e261797a55687c057de5,0x80b857c3af274aad01f3ebee8f7712f871e4e9559c4be400dfc9d2ab405c1e6ea55a02df5f0d7c9d2b4cedc48d18793a556904057c2ef278fa4f7712fbcbd2,0x80b88bfe4e95d2770171177c9d2f4ebee901712f8b9e4e97a75f748179fa57780b897c5bf274afb3b80b88b3e4e964602be4c933c9d2ab4edfce21e793a556,0xb23ddc4aef26bee8f7712f94fe4e8ebee8f77128fc9d2c955a03e6e955a02fb5f797a5747baf93e99f274bd3afba5a5c4be467935f79b4b897c8af2753a556,0xf378fa5017df9ba5e8e96bf25e7e97a35f9ac079fb3d2f474b7de8ecebee9e7e965a02f771797a5747bb898be5e95d1eee2612fbc9d6e955a02e25ef93a574,0x3a56998bddc5e4e26bee8f771327c9d2ba593cfd2d2d5a1f01f2f4b29e8e964ead01]).take 366)
def n26d5_1:=F Wd 484 ((U 512 56 [0x3add2ab4c202e2]).take 6)
def n26d5:=(n26d5_0 ++ n26d5_1)
def n26x5:=(I 64 (B n26d5_0) (B n26d5_1))
def n26d6_0:=F Wd 484 (Y n26w 500 512 [0x1588416b196c68ff4b97bc81316a1db40b58e33f38f853ea84e3f5699183fce3e40faa2e7f9c9a4fee6bc70b5884e6c6f85aff39ab1163fce3f5c8ea297f9c7c81eb38fe6743f271fae170ff1c7eb81c3fd1fb59dcf2c3613b8b5884ee7977d5bf9cd58899fe84d58895fe735621422c6f6247f9ce76a84e6aafdc3f36fe39af1dc31c9e96b109cd557384ee9af1cd2e37c139b1be3ec77cde63f54271fab4c87dfe826cb509a56c82d6213796b5b0b3fd09aaa470a3fce6ac464e127fa135620f7fa11637b073fcc16b109bcb5ad84e6ac71c077f9cd588c9c271637bc7015fe623d50ee047fff47ea932037f9c7ea8d9c04ff3b2116288700bfce3f5474e007,0x9cd588508b1bd8ddfe71faae070ff47ea86c3fd639ab1267fb339daa1d9b8b])
def n26d6_1:=F Wd 484 (Y n26w 500 512 [0x2ac570989aac278fcc334d509e55e6bc6216b1573fcec84d58ab5fe76426ac558ff426ab21c279579af24e031885ac554ff313562a97f989ab1543fd09ab153bff6f82e9e8ba136b4199edb4216a1fb40b58a8dffb684d5513ff6d09aaa17f9a4d02d632dfcde463c6bc78c4e76d662e78c336975989acd7884c4d8cb77df426ab31d22ff3173d699f9d909ab1463fd04d96a6a7fa04c5a9a5fe711daa1db435590e1349ac8b8c695b32c8dd87349ef5d3d874356b31aac47acc6ab05e2143562a67098d8b337c7dfbb39ab11ebfc5b38fd51e3fce4de5a84d9a6bc70b5884e6ac5991dbfce3f55c2e1f9b1cd588e9fe773cb51cbfd09ab11c3ffaee73562377,0x13135e40b])
def n26d6_2:=F Wd 484 ((U 512 56 [0xf2f7ba5e9ef6bee95680b87cbd4e95d2ad0170797a5a0f4753d3b8ba55a03e6e97a75f74b4bddbfe5e95d2ad0171347cbd2ba55a02e2687975f747bb8992be,0xab405f7e6edf4bd3dbd7dd2acf8f36fbd3b6d7fa35f92f46bf0174f3ebef3e8edf4bd3d2e27a7b7afba5a7cfe3e97a7a5cfba47bcfc2d7fa75f96ba405eee2,0xe971bd3dee27a7a5bef4f87d5d9f5703d5bfd7fa75f94f4ebf2774ab79fa57fab47bcfd2ba55a1301f376fa5e9edebee9568079bc5d2f4f8b5f74ab3ffcdd2,0xf3f6fa5e9e9713d3dbd7e83d1d2cafa3a5e9e96bf25e8f1f4bd3d2e7e37d1d2f4ebf3580f474afde8edf4aede8ef76fd3e1f5773d5d9e97a7a5cdf4f6f95e9,0x1d2ba55a1f01f2f6fa5e9edebee960f3f6fa5e9edebee957]).take 245)
def n26d6_3:=F Wd 484 ((U 512 56 [0x98c05eee2f275ba5569dc05c4daf277ba5569dc05c4d9f26bee95680b8995e4e26bee95680b8993e4e9682ad01f374ae9697bb8981e4e97a75f74ab48202be,0x98f9b5f79f476fa5e9e9713d3dbd7dd2ad19f374b4b569dc3e03e5f074ae9569dbfbcbd2c079fa57ab4cefcdd2ba5a675e6e95d2d337f36bee96998f9ba556,0x74b61a0f474fa57bf475ba578f477ba5e9e972bd3ded7dd7d1ded85d2ad3bf374b41569d79ba5a0ab4dfcdd2d055a6de6eb74aad32f374ad356]).take 163)
def n26d6:=((n26d6_0 ++ n26d6_1) ++ (n26d6_2 ++ n26d6_3))
def n26x6:=(I 128 (I 64 (B n26d6_0) (B n26d6_1)) (I 64 (B n26d6_2) (B n26d6_3)))
def n26d7_0:=F Wd 484 (Y n26w 500 512 [0x1ad0b9e5a865fe84d58861fe84d588547ead6c2eff4226f6b34a0c8796a13b2d9135e40b5884e3f5e41e5ad6c2cff3b24e135e4216b10a135623170a3fd09ab109bfcc334d5885089b5acecb64458dec284d588c9c271eb7bad849fe6f29fe11fb598b9e5a86984d790b8b588447ea932141e5ae32117fa13562107fa135620e7fa139daa142e2d620d7f9ee5c47ea831fe84d5882dfe1c847ea829fe61d6f9423f5412ff423f5410ff349a0f2d42626ac4271fab5b03bfcec84d58819fe619a6ac42622c6f6138fd51f384e3d6f75b09cd58e380aff16cc47ea811fe6f29feb5308fdacec85cf2d406ffd64c47ea809ff7676bb426ac402fff93b7ca11faa007,0xa135621a7fd308fd])
def n26d7_1:=F Wd 484 (Y n26w 500 512 [0x138fd53e1cbfd09ab11bbfffac71faa1426ac499fecdd06139daf0b860cc9d99a5ad626ab35e21135632d87666ac6b1ab1664f868ff4b98f79084db5f320f2d43b684d7902d638cfcd2693f684d79085ac45aff426ac458ff426ac556e142132d7b68458ded19ffcdbf8d261c93a64ff28fdacd26ae7bc72693fb7e96a13ba3f6b38fd2c36147e49dd35e42e18e696b109dd1fb59c7e977c138fd0dd67356359c7edf1f56fe84d58899fe84d58891fe84e76a859c693ba6bc85c31cd2d62139b1be09cd589f63be84d58881fe9e447ea87dfe7634f29f9423f543aff423f5438ff419a6bc842d621b7])
def n26d7_2:=F Wd 484 (Y n26w 500 512 [0x140b58cb7f311faa9d7f988fd54e3fcc47eaa69fe6f31fb598b9e5a84c5d1e3107bdacc4d2e37df393b1fd89ab10989b1be48bfcc47ead33f4226f54d4ff42136a9a5ff7676bb426ac4b6ffed3988fd52d3ffaae623f54b2ff426ac49cff426ac49aff3964635cc7bc620b2f1884cf2111daa13135580e1debdb6ae92b22e952c8192369bb3b1eddaed09ab59d909a1bad0d5643d686ab11e213b1a1ab16642626c6f82826f54cce1409b54cae7df311faa487f988fd523bfcf1b8fd5bf7ce4d2b02f1fb59c796a138fd56a384d2b6528334d79085ac4284d58b32138fd5bf0edfff3638fd50a135623a7fa3f24ee8fdad0b9ef1c7e96a397])
def n26d7_3:=F Wd 484 (Y n26w 500 512 [0xa123aef21238ef21236ef21234ef1d8d09cedaeeced7684d7fbd684d7dbd684d7d3d7f6b721e349db6d256c8b9efb4949c0641987b78e4d27f69db49c9fb5b2063b1a0cc3246d376763dbb5da134b509d90ba6d676426961b0a1355a0e1426ab3dc2763426ab35c284d565b8509aac970fda13558ee1426ab19c284d562b84ec9384d561b84c4d55fbc7e626ac55cff3b24eb2cab84a16279af210b588509ab15e3aa9fe84d58aa5fe84d58aa1fe84d58a95ffb680c8334d50fd9df05d09af210b58a8dfe84d58a89fe84d58a85fe84d58a81fe763426ac65b])
def n26d7_4:=F Wd 484 ((U 512 56 [0xf4ebf25e9ebfaf9fafc6fa75f83f4f135f82f4ebf01e9d7dfae9e8d7de7d3dbe97aba5c4f576f5f74b4d5bcfe3e97aba5cff56d75fead7dfee9568f405c4be,0xe6fabbdcaf571bd5c5f5707d5bef575fd7d0ddfab6deada6bfd3afd47a77bafd1fa75fa2f4ebf43e9ef7af89afd07a75f9cf4ebf37e9e57af71afcd7a75f95,0x71303c9d2f4f4b5fa0f46bf419af474bd3d2d7e37d1d2f4ebf357cf477bd5e2edfabafeaea74bd3d2e57a795c4f4f4b77e9e96e3d3def578bb7eaebfaba9ea,0x1d4e95d2ad3b80b89c1e4e9683d3d4f56e2e9569dc07cdd2f56bee9699dbddc4dff27135f74ab405c4c7f274ae969ab407cdd2ba55a02f7]).take 217)
def n26d7_5:=F Wd 484 (Y n26w 500 512 [0xf75cd27cc93d4bbc8c73d8c7278d8de0716cd3cc7b6f1d2569dd3b074f2959074ec5d1f934cb94872bab818d73747d662e82cd61c849cbd74c849c3d69e528fc06317479094e779093f726ad3c89367ad1f849abd61d6a6423c84a6bbc849f3a6eb3190ba23ab3b211f207af6d256c89ceacc47c55eb311f147acc47f335988f853e845b311fafe709cb38c6393cd8c72ce4ed9d0ca7b0f775cd27cc9d93a4a5c8b9f5a17135685c9bacd731ef1882cbc9380c85b5c631099efb40642d8e9b79088ed2c276423f5c8ebff93b7ca11faae17])
def n26d7:=((n26d7_0 ++ (n26d7_1 ++ n26d7_2)) ++ (n26d7_3 ++ (n26d7_4 ++ n26d7_5)))
def n26x7:=(I 192 (I 64 (B n26d7_0) (I 64 (B n26d7_1) (B n26d7_2))) (I 64 (B n26d7_3) (I 64 (B n26d7_4) (B n26d7_5))))
def n26d8_0:=F Wd 484 (Y n26w 500 512 [0x53c88fd50ebfd08f2d4284d588508fd5bf06dfe847ea869fe85d1fb5a11fa5a8508fd53e0cbfd08fd50bbfcec83223f6b41e5a8509ab10a11fab5b0b3ffec47ea855fe84d58851fe7276581711ef21136f2125afaa13b24eb2d909419a6ac427641911eb5a11637b0988fd5bf04e3f56b423d6f75b093fe9ac9e6c8fc1262e8fdad0b9ef24e09311fa5a850ba6bc84d2d621311fab5a135627c1423f57190a11eb7b46422ff42e9af2134b588509ab13e06bff72e847ea831fe1c847ea825fe763423f540eff393b1fdd8e508fd50989ab109d8d08f5bd84c47eadf8271fab5b02bfcced0ba3f6b33b423f4b5099da11faa7c037])
def n26d8_1:=F Wd 484 (Y n26w 500 512 [0x508fd524bfd08fd5243fd9c763cddb66eacb1b11fab7ef9c7ed684796a1423f55a8e1426ac42847eadf876ff423f5474ff34a1747ed6847e96a1423f54f872ff423f5499f89167dac5cf2d4226ab39c3b291741841ef5e134b58844d58a45c226ac4f868ffe6423f6b41e5a8509ab1c67e6949d1faa2f7fa135622d7feddd08f79084cf2125afaa1fb3bdb4128334d58879908f5ad08b1bda33f671a4f36947e4871dd32093b1aba3f6b42e7bdf6824ec6a3f4b509c7e86c26942e9af2134b5884e3f6f8276351fab5a135627d5bf9a50ba6bc84d2d621426ac4fb1df589711faa227])
def n26d8_2:=F Wd 484 (Y n26w 500 512 [0x1db5b94a794e6d6ca5635d28fc958d818ec677b6acb645d1e3b19dfdab24e09419a0f6f2139db5a11f8f5a173df6929380c8330c7633bdb565b22696a134a134361426ab35c284d563b8509aac378fce4ec7f623f556aff426ac554ff426ac546ff426ac65bfa11faa9c7fa11faa9b7f98ba3f6b311fa5a84c4d8df7cec677f6ac938250669ab148bfd09b13a3fd089bd531bfd084daa627fed5d254b206eeb9d8f9adb27564b911ef21099e4226f542676847ea86c27633bdb565b226ac4286ac5990988fd5be3e])
def n26d8_3:=F Wd 484 (Y n26w 500 512 [0x736b02e953d81bbae763e6b6c9d592e45d1f59882cd6695b9032174790950726af3680c85d1e4253dd375a111d5a11f267ad08f92bd6847c91eb423e46f59a7ed252709167ad08f8a3d6847c4df42623df2e1fb5b90f1a4edcc928322e7d672693fb49c9a4f324e4fda0c81bbae763e6b6c9d592e447bc842679089bd2c2847eba9c2847eba1d7e67685d1fb599da11fa5a86fe69cda4adc88f2123efaace7f989aac07fa15d779236333ad76693cda4f6d37760eb6eded4d6d9ba4fdadc89ab1])
def n26d8_4:=F Wd 484 ((U 512 56 [0xf5753d7c9dc7ab6daff4f1fd7b7d7e8fd3afd17a75fa1f4f7bd7c8d7fab5fa9d07a795ebdc6bf3de9e7ebf33e9d7e0fd3d4f5f235fead7e7f0574ab4ee02e2,0xc57a3a57cf474af5e8f1f7fd5def576bd5d4f574fa5e9f1f4b97e9e972bd3d2e1fa7a5b8f4f4b6fe9f1f7fd5def576bd5d4f574fd5def5f53a5eaef7af9dca,0x74ae95ff3f4bd3d2d7e83d1d2]).take 123)
def n26d8:=((n26d8_0 ++ n26d8_1) ++ (n26d8_2 ++ (n26d8_3 ++ n26d8_4)))
def n26x8:=(I 128 (I 64 (B n26d8_0) (B n26d8_1)) (I 64 (B n26d8_2) (I 64 (B n26d8_3) (B n26d8_4))))
def n26d9_0:=F Wd 484 (Y n26w 500 512 [0x149c23f551cff423f54e8ff311faa587f9d8cef995906447ea8509ab13ef9d8cef36acb7223f54284d58dfbe84d58915fe847ea8edfe847ea8e5fe2e8f7847c9df6b11fa5a844d588447eaad5c223f551ce111faa7c111fab7e1a3fd08fd5c67e847ea8bdfff677cc8250b2bc7ea8509ab10a11eb7b0a11fab7e467e69349cda0942e8fdad08fd2d4284d588508fd53eadfd09ab1c77d08fd50dbfd08fd50cbfd08fd50b3fd08fd50abfcec93ac832128595e3f54284d588508f5bd8508fd5bf0508fd5ad849fe765b90942e8fdad08fd2d4284d588508fd53e0a11faa8c845fe84d58835fe763423f540aff3b211faa037])
def n26d9_1:=F Wd 484 (Y n26w 500 512 [0x59c760eb70dedba7b535b6ef6d9bdb64e93f677ccb7294f29cda0ca5665d2b14e947e4ac0ba563694b9031d8cef99590645d1f5a109ab4226eb3b7dab24e11f277ad09167d0988fd7eb850b9f5fda4a4e031d8cef995906447e96bf3b211faa1bfa11faade7fa11faadd7fa11faadc7fa11faadb7fa11faad67fa13559cff349db376db495b94ad903217479083ded684d2d63f423f5572ff3b19dfdab24e11faa1426ac56aff426ac568ff311fab7df426ac522ff3b7da11faa8e7])
def n26d9_2:=F Wd 484 ((U 512 56 [0x77fd5dde97a7a5cbf4f4b9174ab4ee02e2]).take 15)
def n26d9:=(n26d9_0 ++ (n26d9_1 ++ n26d9_2))
def n26x9:=(I 64 (B n26d9_0) (I 64 (B n26d9_1) (B n26d9_2)))
def n26d10:=F Wd 484 (Y n26w 500 512 [0x1349db376e6495b94a0c8190ba3eb423e4efa1423f4b5fa13563f423f556aff423f551cff423f54fbe847eadfbe23f5468ff423f5519fa11fab5bfa11faa127fa11faa117])
def n26x10:=(B n26d10)
def n26d11:=F Wd 484 ((U 512 56 [0x35f74ab4ee02e2]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 12:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 2 2048 []) (by decide +kernel))
  have e4 : 5 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5:=(A (f5 n26d5_0 (U 2048 186 [0x9006523c4788fd1f8ca31c8591ea3c47a8f11e241508115270452cc832812862cc599061661a282cf618a54ca98f60ca36a34468d01a033fe7fcfe19411587505a048dd1b5023d81fc228aa49c7b03f9eca0268e8084549d4028023646f3fc22cff9fc1151ba3708a93822a4f46e8d9212421a23467f4ff]) (by decide +kernel)) (f5 n26d5_1 (U 1024 204 [0xca1170e]) (by decide +kernel)))
  have e5 : 65 = n26d5.length:=by decide +kernel
  have f6:=S n26cfg (nx:=n26x5) q5 e5 rfl
  have q6 : L n26T 6 n26d6:=(A (A (f6 n26d6_0 (G 2033 n26g (Y n26j 1278 4096 [0x1f73dcae28f6cfefd97967d710b22ec955affd637713ea5595531614c4356495324a98d5802b6a91196f9001b64df21284c9426ced16d12c5a350e168b45a355a16384d067c3e8fa3d568b45a28743a1d0caa6655330492c50e86380e03091a1e1c323439ab9624687430b50df8e1de0247ddac9b279efbc1277824eafabb26d0380e1675b3aeaf8e9baeafab47e040910794b369d72b19d0e8743a1954ccaa6675e58a1d0d3fa72c0c30e19ab9628743a1d0e8616bebfeafabb26c9e7bef3afde75fabeaec9b24ebf3dd9d6ceb1d374dfabeafabeaf8d9d53fa630eeae68cae45da00da4e7ed22ee302dfcb24722efdb5dc6d2be7434f6ce49df804e44654b5,0x10ad8cbbd969d0bea190c362c0fc53aa99d4ceb5d6b1a0d2c7fb10ec66761342e5f8844a896a2543c898363c79abd829b5b6b6d6dadb58d6359cf4d5ece9399aa4aa4e6799ee239c9f33ccf33ccb2e22585813d4fd7ccf7100aa92a916d96db99f5f33dc4020e073dcf706b1aec0e866a97ccfad7470777b83bd6023a09fafc1deb1bf37c31bf7c271d4573c5617d257358625176e5fcdb2c90c9d86a9abdebeb35ffa356186c5a5915e5b51a1bad66e186f334fc6912cb7f0c9d86afd66bff46ac30d9abdeb377a9a879b9cbaf2b982cb9a6d7ced739f76b739e9fd3ae2ae2860d5f33dc50c1126c3fd9fec47d38677f33360449b0ff67fb11f4e19dfcccd8,0xe996a5d8bb02c2c7e66162df5b1d885ea6bfa64a65f5141be7264dadb58814ca4c929dd5f2f9db1b634eb9e2df49d3e5f3722df781f781f74e78d1f47d1e69342159c08103dcf72693444600c26934e8fa3e8e69d1c08088a2288c0ef44669348088cd30a223822238747d1e950044c84c881932640100899099103264c84c84c8dc990040201402a29bf920008f926227ae466934800201847f6264675ccaee657f170c325d82b2e215fe4ff0c330c3354326f9761859e1e32ef4321863f7a761c30c8e2b0e321b1997155b05708581602b])) (by decide +kernel)) (f6 n26d6_1 (G 2033 n26g (Y n26j 1278 4096 [0x1161cd757e2c4791778563eb112c174132f5ae8ba33b00bd7606c90694872643739a0f221c990dcc691144694d0a5351529a535150e8fa39a4d1a986852944511a5342a2a535150e8fa39a4d1a9234294b64417b2314628c4bbf0c86430341f8c48293bd97b23218d98c0f7865c803801d727b2186cb116236e65c2678ab3edcbb636c1824f3d5e3029b973e12a1283903930c9ccb0ea9d9df1da5288056f66515dd8854689b93e549cdb519e68cd3574659e1d5ab0aefedaaf164cf0d0d436ad5ab51644fbf0e17c963cf55ceac2ef66e288cce09ded2f4ffa7fab509d750b7d2742258581f74fd635ae809004cbcd89b009004cbabb19925d8dc48ed2a62,0x86fc5d928e01bf1c356ae1f47d1f2fe4750e0380e1cfb1c247a3f5f8bb25eea8c812ad7f86554c496e24aa2c96bfae4778794b5e534354f7cec96ed66868bbc2982577ae4774b5e50a4b76a6bf4bab5f6ed84c79bedd8c750b13f89fc4fe27f13fb76b7677843822288c0d5fe7b94ecca76702014e4ca72688c0ef44686eed349a1dacd28701119a611c2ed44013ca879e41ed0801004a4a65f02df217c2083e520b02c0f74db883b0eead83b6321616d5263a91b4d63ebfd9fb17401652586520d5faf57f61fb3d6ba2e8022b099214fd7de560ec8dfb])) (by decide +kernel))) (A (f6 n26d6_2 (G 2033 n26g (Y n26j 1278 4096 [0xc635fe11fb77cb09e5349a1da87b4d004d202230204d269349a22303be692323870c8c8cd5c8cb1220246346918dc39624658f76e7df7cd269d1f47349a1bb50a8a8351a9346a351a94a6867da9d1f4743c26c99bd7defb0440e7461ca1e1cff47d180c21e507d79f2ef0cbb641cbbc3ab0f7ef0bbda7532496c423fb17fd74ffbc4f64f7d3fcb9325b05ed3ebe0a5b0dadb5d3dd3db6b6d6b616c17b4fafc2a150a857ecfd9fb3f67ecfd855f3ebe5593ebeba733ccfecfd855f32ae9956cdf6733ccbec7d855b3effd9fb3f67ecfd9fb0ab27d7f3f9fcfe7ea2ebf9fcfe7f3f9fcfea4ba911445118102003ce19a4d20222888fed1144627e888fd911c334,0xc1c8833bf38fed97deb99ddcc1f9cd7feb5715722ec956e27d4aa6c5a554c50a6f8076b37c08f206bf42ddf41083d8bbcd5c59a7c81db711775c59879e62d2323356f99194b94bfa4e90a9de94efbb778b48c09d93b3e88c8e45afec48f63cfb2328929449ed997665b32515cea3705aa6b5177ce6a9ef8eaaeceed349752571a92ea4b0a46874955db3c8693c86928d251aaf21abb51a7cb95f2e59bee4c466621330f9917cc8be66593cb32d99964c8be7910754efcca6665134655df2f286541d5eb641a1bad66e186c586912c8c664633a1bb82b3ccc66661323198077c88203a33324f2e8f3cb50e1ab5747d1f47d18e1a8074784061c3870c6c386346,0x58cbfe8be37e4645e3b737642d29b1d729391c46132309d877997cccba64613a3de45d322e9e72660567995cccaa645d34e4])) (by decide +kernel)) (f6 n26d6_3 (G 2033 n26g (Y n26j 1278 4096 [0xa3f64f9242c921c46b47fc9b0793dfe48d62270c6b47d1fe1f3d8c26af9efc921c3f259711386b19b0de4b19b19ef68e1a06cd6235aa5c3558ac73ded0b1f588960ba4d89b1349a00a05840f59f34f99e656dbdc800258fac44b05d26c4d89a4d00502c207acf9a7ccf32b6dee40012c562de4b19a2c563349a351a8d46a351a9c3a0d4cfb51a9515a177e08f644b89712e19050c863792efc3225c4b8c8641462084e1972d3f69fdcdec86318d225a07ccf61ecad66eb59b40e9b1d6b37c3374542768aebf8237d88af9e3abe5f2207cc07ce71fdfb0be93a20dbb163eb1ac6b5d00502c20733cccd89b0b6dee50d432795fd0dd3fef0d0692bcba1a866b1ac,0x97bbb8b1c92b2768a954e19b4c29f622c11bec6b612745f437d106dd9093a2fa1be8836ec849d7d106dd9f0ef872644d31a61544c69a634d31a698b34c59f7a62cd3167dff0eef5f0e4c49fc3be1c8ff0cdf0cdd1528a9bbf75fc671bc38c865ec0f7e4bffb5cffdae577d0426bbf0c6f25df863f457988de6237c9682330f70f731f63b1312879a3c614597de78f4a228788c288b1bfb325dfc74df578d7e0eef1ad1f])) (by decide +kernel))))
  have e6 : 224 = n26d6.length:=by decide +kernel
  have f7:=S n26cfg (nx:=n26x6) q6 e6 rfl
  have q7 : L n26T 7 n26d7:=(A (A (f7 n26d7_0 (G 2033 n26g (Y n26j 1278 4096 [0x1ef2476bb93babf1c243a9a1d4f6e05b7f5deef0be5feddef7bd82f65787f1587e9d2b95a74ad872b849b6356a236b511306775db29e9edb5a894f74f760eb93cad44a7b8a95cac1b45a88a21c74eebc2a150a85583a0c2a150a512150a5506140da151ee8d4441111aa35e651ae7eeeb9c6ceeb8d6ba0d7cca357d8fb33dceb8dff5d45e1abecb030ec13495cae692bcf73af2b54b1ad1aa358f78f746a8d4e36775f3f9fcfe7ea23ae37f3f0d73e69cfb7cfb533f9f6a41a88ebd44a979fc32baa6d30a695f3b00ea7fdff33b665d996cc990cc2c2d6b66cf735ba99bed0293fe07982bb208585e92cf530c71bed02913fa7046d2d497e78e82f12d6b1ad8d,0x5ddddca3b13a537d40ea93df3df806daf9191ec48c8ffec39c5408c8fbc8c2f091c8a3ddddd1e3b1c94d9e87549ef9efd0f1af9191ec61e514e716680cfb39bf33be6373f6babfbe615330a9dd5fdfe76fdf3099f7abca75cc6113c3ade9a4a1bbbbd0e8616ac593a1d0e7270d224d35c4f599a6b8a3b8fbd77a354d5a7634d2a61a66d628d333b627a4d3d27db22a82782fcbe46927634f19b506031bcc725c9076efbabdf7567075dce4b937541d968b42626da46f15d5f57d5f57c6ceb190c864673b43230d58cef5966af7a8cef5debbd659abde855e1e18bbf0c2519c3076467d1aa6aa46ac30da75debbd2affbd432e53aef5debccbbd432e41f6b6b2b,0x79ee3a8e88593e4902164eaf8e8847560f27bfc9b24eb9d7b27579194751d1d7e7b1851973df92408792dd30f31babc86afb00c2c16490b010b079242c042c11d593abcca964c751d593654efb26c9b2a77d93654d5f64f9242c9b27c92164eaf21649d73af64d9275cebd9275f579d73aedd374ddba6e9bf1d5fc48593c6ab0eeef870d0e8746543a1903881dc6ab02c8ac2153bff5f0bbd558a19db221c2a6d48ec19f9714d4df543493d0cddc85a9552e62987d5f56465d5f560f078bdf7f1bdfc683c1fc68bde020c6f1e67df3f60b7be85ef7c112386fb98fd756927eacdfd71493d9d4dffc47870e71409d93b0d53548c8fbd77aef230bc27542380e5,0x774808d2ec9ee9412d08094ea364275e1c91b368d35fdd3624647ff61964a04647de461784588c8c8e82547bbbba3c763929b3d0ea93df3dfa1e35f2323d898f0b63b1312878f16f22fd8e4eb7a3edf42df06de516f9a4d3a3e8e693426e9d0a8a82c5a8d46a4d1a8d46a529a19f6a746d40e071a8d497acd1a81c8c01a8d4bb85a8d4834a6852926d9e7da8d46a47db8c7d92b666c9db554af993b70c8c8e58cd475230bcc948c8d2a3f33be65fb0b2abe7549eff847992d7202d8405b1bec6425af6371cc7e7602d92d629f6cfb0d8d43aa1d5bd0e7bbc8de2a1d50eb153ec25f312e9ea0e96969d0444b66259398895ccc7ede48fb19523ab26ca9df64eaf,0xe1fc561fa74ae569d2b61cae126daba89468d14f45b5a89468d83ae4f7288a2454ae560da2d628d4441111aa35e651ae7ecded08e66f635ae835f328d5f63eccf73aecbc3586a37fd6cbc3586b51786ab1166c0c3b04d2572b9a4af3dcebcad52c6b1051a34436150a8542a150a85241b0a8542a141b0a012150a852c5f62c562fb387c32859ac73f9fcfd4568cfe7f3f9fcfe7fd79f0e67d621c58e7d639fb454568a8b3f9f6a67f3ed453c40205115d4f4ea228914859342c98368bb075c9d0b279fbcfde7ef1ad9202015939ef9ef8d71ae351111af1c6b9fb52a008310c74a9a549abd2a13206288f43ba1c88f43b1ae35e87210cec934b0cd28d805dd0,0xa130e177204ec9d957eaf91918dc4c6e27de462c46461784588c8cea8472295caeeeee51d89d298df549ef9b6be4647b191a101bf6aac8bbc8b95e2068f0203c5095f2342868fa3df68f428409177b4ef2341e3478122ef228f7881a3e5b47a0968404b2bdc9e11ae4f19e8249e878d7f47d88bb229773340842cfb39bf33be6fdffdf95e6133fdffdf84a75cc6113c3349348eeef2be579e7e787ef9854cc2a63c5fbf2bff7cc267deaf29d734d24d21844f0cd24d26b7a69245dddc2d58b6743a1cafef3d23dd4176812306460b92e483b778f1778f14e0ebb9c9784af95eb45a1313362da48aeafab47e120d4d06a73d7d77bbd798b05fbcddef7bd82f6e,0x6d0dd37e2b158f0e3afbdda1f9587777c386874315fd0e8640e20732956242ac2153bc5958563f5f08b2b0ac3bd558914a76c8870a9b523b067e5c5353775357216bd07b990f1977b80122e12ad7ccaaa76896057e75ed11ad1aa36ab446d51b55a2d168b45a0125a258b4468d1ad1aad0380e16896070e321c350e1a870000002d923231802bd64405a23008d23aa4562b1e1f47180723a47a3eafab632eafab0783c5efbd94f7b2907bf4864380c591019163ccfbe7ec16f7d0bdef822470df731eea6beb8a7e26e3a632049abde3bc78ead1abf9efbc127782478ef1ed0090125a357da07034699a34c703459bc778e68b38e9ba6f1d3c778fc4d3c4d284,0x61a8b2b16eb1e1b500fc0fda968cf7b44154b65e1a9191cb19a8ea46179929191a547e677ccbf616557cea93dff129191a5442885df313fcd109794f3e4acc9510a21164438544ad6c2c887c4f10f3403aaaecfcfcfcf27f9cfa7d83dc9d3ab0ac3f3bbf61e1f0e5d841c390a15158563f5f0a5561584a76c8870a9b527643213a3b067e5c53534da35c63ab26ca9df64eafe7b8ea3a2164f92408593abe3a211d583c9eff26c93ae75ec9d5ec651d47475f9ec602bfe7bf24810f263a8e9ba61eaf8ea3acc6eafe31d71efe360b248580871f278d838d82d168b45a23ab46af01683469da2d12ed681c2d1f7bfbdda2d068b3d5f1d5a23ae7befb45a2d1f7b,0x46c0d82999c068b3251b0361294c4c586c75b0b0d8f13c43cd00ea88a251a29c3544012c1c1a9e0a88a22a01208365111aa3558ac51aa35e19a64d7458a3558ac73ded037fd62cc35])) (by decide +kernel)) (A (f7 n26d7_1 (G 2033 n26g (Y n26j 1278 4096 [0x20080200802008022c0b02c1294d2004014ea128cd77e190c8649903ed98c518a316783f18a32196651801c3397861b2c4588ddc803801d72d98c518a316783f1896d0075c803ae42c2e5f7abbc2daf9185fd60bd48f77774796b858bf9bbed53e05e11324b5c8e9ba4fbbe899f47d00703fd177d1f45d023771bcbef6df7897fb7b10bf0fd0d6686936e9d2b95a74ad0ca6863395871657a6e93ee37b791b7de5dd9edc9e5fe1785b25a9d8cf6eb1bc78fa3e78f0a54d0ebde4cfb23e9f614898a3cf5074b4b4e8a34cdecf40a2cc512663f6f20a1ce4734091cd23994eaa75962094eaa75cd98afa79b3668100af6700af2798aee65773cd9ad3be6cd9b340,0x6554c53c84a934c57298ae5315cc62624c498bbe554c4d1b47182c95c5190c1f2effd55df863bdaefc334ca2bcc46f311be3792ffed73ff6b9ef8af92f8de4bffb5cffdae7be2be4bbdef70e071defa30e747d1870383cd3a151500e071a81c6a35294d0efcfb5162d4e8da81c6a4600d46a5dc2d46a41a534294f7e7da9ee7b8bbeaed0c5f79c3218ef6bbf0c8c86399467d5860fa18a6434ad66eb5f750cad66e0a25c4b89712e25b4fee5a7f72ac90c69fdce58d225c144b89712e25c4b69fdcb4fee565e70c69fdce58d22595b5795e5795e2ea4996992994600200802008020080200802008020080264fd274e9d39294c014801f401004010040100401,0x113af6af66cb1162362855ecd9622c46c1f07c1f07fb2588d96236d90502ac2c014320f83e0fa7ba7b83f180a6cc600761cb828d9622c46ef7cb1162bdf1907d6d5b4b11b2c46e2e2c1561600a0860f8ca0a8c99e8c832262e2c4c2fec26f81ead414920baf5d48cdab35342a2bac9a8566fa0e6a2a2ae6b9e2bed0d5e8ad0b3515a03354e7ab2c15f1292293c4ae6a2b68568252323f32ff88c8e4611d408c8f2c8feb1185b5f239147bbbba3cc7e6f5658a8cf43aa4f7cf7e878948c8d298eac8f09c2de18943cb7bc275bd1f6fcd6f836f28b7c314c4a335dfae25df8cd0b190c8c865712fbcd2312a9b954dcaa6e3255332ae24c57298ae5315cc6262ef,0x282e223e1f4671b6119603eb0fab6161b6a0ab07f8af311bcc46f315efe62bdff35f358adfe2bcc46f311b1eaf7bdc381cdb58f70e47bdd0e072e93bcc381ccf872a2017b99fcfe7d6d96db3febcffaf3e1ccffaf3febcf80aa2015441c0e7b99ff73dcdb76db0056da82ac2336d8cfab603e05178d2b59bad66e59ad66c68341a0d2b5defd6bbdf20c418685e34ad66eb59b966b59bf015b120f0789b088701c0f607673b0b0d7605584bdc56fe93fa4ff0c9df0c8ff3534ff7c4ffc34f53d5802b5d81560267a127673b09be0788702a120d0be05f4997f4902814b295b21d04cbe59c4335345e2fc5c5f1515ed5ed5ed0fc1f07c1f07c1f9c8b8b0f28b57b,0xb1947bf5661f1eedfab707732e0ee64125d27dc61f278d6ba0d7ebe67d7ccd85ef8f7ef8f704875f88d6ba2c563ebe67d7c563ccf47d18243aecbccde26ea8c3d537db6ea9db4e71ed954139d67acb5cf82cf823b69edb4a9ea0b2d7e476b3f9417ca5ede270bb6b75461ea9bce0f11d2cded954f596b9f96cfcb65a0b6d8cd269d1fe596f9417ca5e120f078957b064cc46f311be2a043b8a8af66edc5457b3e28af311bcc46e2b8ae2b8af311bcc46e2b8acad3d4f4af6af66edc5457b133d090872bd9bad75acd8322bdea58d068341a0d06834ad66eb59b8f239c9d6b36341a0d0695acdd6b365b27f9d1a3446711c4711c47114f74f7c475ec4711c4711,0x314675ef99d7bf746a2b391654f26727a4d99a9a3643716dac3ca2db5d06cf6ce7b6526ccd4d2b9b8b6d716dadb341a1f8ba8ec45c708e7a8f3f33af7ccebdfba27d5973a7a9a9adaf9796cbcb6db1ea9a9ad46f4743e2cfb078b673050647933af7ccebdfba35159c88f06727c5c5cd4d506cf6133d848b0d579a9a5737ba43f74fa2b2b468d14f45b5b6ba0d9f473e8a4ae9d5db5b6b87db91975661edfab707732e0ee64e8e75487473aa43af749f7187c9fd5f711d14ce8a7dc5aedebe67d66edccfaea93d7549ccd85efb0bccf7f33b6bcc80a4fee293c05dc4197d7ccfaf8f33ebaa4f5d52585e6799e66c2f320262a771315005dc42cb2ecb8882237,0x12e27193f7193f7193f7193f7193f9664ffbdc1717b861987dffb0c330c325835d3701b1ad9856159b1ad9a59638962596383fe5eb9fafffec387fe8661ff9dcd53b2760565c415971380364fdc64ffbdc42ffb0c2ffa198617fdf42debfc34356177c34238a389d7faa38b56a8e28e28e2a030b3c34284712718fde9d43557da86177b4ef86847153ee388c735fea4e31f2d3bda1abd4ea0a14314214e157ab2c4ecf40a7f0f70f743c4a63a5d480f059860e1838c98c85ff3ac56b403907aeae3248be5f2a15429e02e7b080b2ed4638473d479fcc98675ef99d7bf744fab2e76552829a9ad5f9b9eb6be5c165c12505353420dcf505b5d0fba7d6730506479,0x4551bba6e8b1dfd553253253237a64e1f0e6ac41c37f7fa64a64a64a64cede9930b96e702e05c0bbe40bc8cdf03dda6f81e6b7bfa7c93e37d02f23358e805e6b3b4140766bc6402f35cda3402d2a29503152a062a5452a7780ba1c02017bb009117360100ba1d254736011f44c0402b2404020139b009bae86973611017fc5cd8f9e6eed06030c19d4c70a58a58a58a58a58a5c6cd1b30a58a58a5c614b14b0167b80b3dc52c52c52c52c051a34601663ae88bbb222fe47f23f91fc9991180889514c618630094761001cba1c7891803c47881cc2ba009a4600dc986681499d40df852618661863b9861985d7f0cb5f8565c415942e20acb882b2e20acb882b,0x3275c2b1cd68d56858ae8b129f9cd16253f3e8d62710e21c438985dfbecef8542c049fbbfde07de07dfc9139cacfb31de378f3d38e23c68fa3e8e9cf06398f0201dacdf01c18ee3eac01f404bef03ee9404bee56d38c731de34e78cbca0273c7979663e8fa3e8fe73c79c9cf137c04a2a2a96cd45680cd539eacb057ee949149f72eb9b9a8a8ab9a8abbe615cf15cc2a2bba6e9ea37d1546cdf003da6f81414140ef4187be812d0502533515a0b352d6a168317fbc1500a9f7a0c34121a090c87d90fa2a2b37c081016d1515cfcf15702a2ae00381cbc0fba7fbbc62a2af18aa377415dd3ce46f9cf58573c546a46a70e149fbbb3edcbf7fbbc6f1d0407ac8d,0x157551717ab3e2d5e295e2ee1116a7e0ea95eed5767dd16d91045abc52b8828367e7ddaeab84082e8b83dd83c5c1d5e2a2d3a5753d4fb957ba2d5ee36aea79b5792a4abb57cc94eeef9b33e5f2207cc95ab4eb9e9510e69285a4a929f3b5236dfae76c36342f0fd6d368d393e5f398ed4f93ae28281c401f4dff566f8076b37c04bee97def7bde81e3a078c6141412190f9d21f3a824294c74aa14314214e7aa2b2c4e29ffde07de1ee043dfdcc72f231dca9d993b3276598fa3e8febc7ba3a73c070381c0e07038f11e23c4789df6b573521c0e07039ebc3ebe180ad5e7bdab0166f73dcf70ed7dcf703da6a669df6c334cc88c04456d8601c93a8724eb22b1,0x16c8281561600a198b4144829b2261b5823b2c3961c8ec92c148ec9d1dbb318a317675ed782c2dbcbfe0bcdff05ea1fdea0b0b0b0b1f9985a523cc162c1617a91eeeee8f1fa9e85e1c86f377daa7cd8ec42c2c2f535fcaaa575517159fab3f545dc22ecaa9e20321881d906ae37f41abca2e0f0fdd0fb59ce832ba9ed4b3578b])) (by decide +kernel)) (f7 n26d7_2 (G 2033 n26g (Y n26j 1278 4096 [0x3ab2f6e66a2ee66ddc236e65c69ec6abb55db7b6edcca552a66adaf97979bfd570811745ec5dd88bd899b6699973ab56ab9d576deab8d88d420dea689a2cdfea689cae5cd9b56a68b509d75251b199a216689a2d433f99fad7bf2221d0bc3b5b789e21ead4749fe7468d14152d7905b575e4f05520b07b2278db0136171d61c8ecb0e476b03a9b0b04df82ac1fc1e923b248ecfefe5649fd27fe4be4b2b0c3861c9bf8f718747bdd1870c3ae9f84d741877ad74048021661afac6fb2e37c6fae8dfd6696a01f81fb50040900504593a41be2cedbb6d802937e0ab013b6893a9b04765872c391dae3828bf6e04914cb23b4b2923b16e25c4b4ba72c5f2ccb25b,0x9a745f45c25a612d3fa6fa9bea8c51e315ed4d1abcee61d587d935461cc7672af1cc76731d9ce139d51816602eaea16dbf0bd417842c8ea304bc3eae1d2f0f87561d5c3aa1013784e4e4deab90bd586e42c2ffe81ff05e197dea68da31805a5802dc3b905e10ea2185e13adbfc3ab5421c2ef84d180ec077b26ac076ad580ec07603b5164cf0ead45953d5ab51644fbcaee798af2657932bc9d1c2ef69df0be4b1e7ab555d7559a9d63c9e1d5851fc0f81e1d70ea69393934c771d898ee8177b1c85e32e328588ba3b6ec38eeee3634da44fe627f3fa6fa9beacaedcca54c99332f565eadbb845d95824fe9c156ff6b96fe2f610fb90fdae23ea8236e652a7a,0x1354d5b05819966452a6875ef267da2f1fe3153ec29131479ea2e50bdc8a34cdecf40a2cc512663f6f20a1ced227f313f9f03e064087d580989ac0ccb322599a06e47ee9df262332432423ba5641bf16ecccafded6034a764c4a744c49a6731942f1942db8dab7b997e213ae774e61d7ca91ed875f2a1cc76731da8e47262754ee65ff6295aa3785502a92492491dd1a34587468d1a21ff32eb3b0fc8acfb787510b1ed8759eb577ed885d5de2144eddc204eda374d87aaeefbb6f6ddb10b8758210ba91b6630f64d570811775addd6bd6ac3d4c310b43d0feed5f57bbf77d6adf537d4139309c988510a7269349cc771d8934d021353390bc65c650bb9877604,0x2fbfd7fc1b3c27b1b09ecbea65f53bc73b97d4cbea78708adfed27e93f89f8a8e14c55ddeb7923b8ae1157746923b745fd9be70e1dd073e68d7ca35e1f28d9146be51af583938407deb4627ad9e2b4304a1a91a91df8d4d0f0e149fbbb3edcbf49d504046d1b2a2bfba1f791fec34c4e7b636c189ccc4e60ab0b005499189cc39014b483244d31941494263318b616c460b05a932d498b05d53b059f8280105272002920a93d67ade964f59eb6e835235293f77c385c99f6e555d01515b2f4dd05457d1f32322e56fd555741e0f0abf57eafd5f6659914a9a1d7bc99f68bc7f8c54fb0a44c51e7a8b942f7228d337b3d028b3144998fdbc8287307dd03354d5,0x1cf77c2eeeffe4779617f63523523bf3fd8d4d11a9c385eb24fdeb0ae78abd6a2f5a8b3edca67533a9151dccea675ebabe4ceaf933ae1c32c3e4c167bfb3049e7981ce44c0e6f93029b9454577415153450a143d3d2f67a7a7a597a79dba79ce05455c2ae85be87836443f4f43bba50ddddccc44d3cfe1097e6cf93cc6f5ccfc235f8a1bbd912fce0f329041a368bbd18244d3b2a3068c1db0b49b636c2d22d20d275febfd7c89a6320fad26d8db1b638407cc4a7c2709b633d5e5b0b609eab63afc6193afbd7d99273febefbfd7cdad85b06c9ef84e109ed6916936c6d85a45a41a4ebfd7fafd92d20d8360d836425b0b604816c75ff4c9d7debecc939ff5f,0x55fc94b49ccf255fc957f27b2d91006c6284a0d8c420e1f0c401b1610ce38082440d9121b08345ee1cdf03cbe20eea6834746c828741d2310e82a2b37c08100676c03e3a27bbf11901b319358e83a4d605e05c8a8adcc0303ba9a0d1d1b20a1d0748c43a0a8acdf0204019db00f8e89eefc46406cc64d63a0e93581781722a2b7300c0eea6af65ec84a0dbd8025ecbd97b3d2f67a7a7a1a2850a1e88293bd97b3d013dd8decbd9b10f7a077d3d0e9eca1e0d9e06d2fe2e2e97f4bf9be040800fd2fe3152fd3ddf8131716249ad2fe97e4d5e1d000ca077535722a2b73451ac3935fda37bcb0e1dd37401ba5146d178d4ee67522a11508a8454c3867f6ee5f93,0x268a0abc2abed55aafd90c87d4b414094cd7d15766aabc25ad92d578bf905402a794140ab7c9a283fecd1415723daab2d90c84b66ba0a09acffe7e8ab3fe9aae44ff66c96ab7a9f3b7b7c234991a4fb1aee4673cf33399994c8ca635469c991a4e3a8ee4673cf2329aa39a6e614f3b05414d3b9b6053cc81150a9cc54a6dc54577415153450735f4b2f4f774f528a8aa5b35f45599adbdeacb3d3c4a48a4f12fa7a251515dd0d14057d2cbd09c67ba1384d28a8aa53be8ab3b6f72f4f129229221fa7a1d0de1bd506f8bba9cf8b98a7cc8bf24845ccf255fc9b07939fe4c5b644117314f98204b69e7e7f5d52da7e49010792262fc95713175fb0deae1bd5fc9,0x4d8ebcc2b0ac75a6158eacc2b0aead82b6359fd0d432cfd67f4350cb3f59fd80291941561194350d182c0b0b3f59feefd67f9482c16acec0b5260a5322d398edcf3932918fe794800cefc012929979fda0502814b297bd4ac265e96f90beba8ee669f20766d982799df32d7b4762f5d477330f3cd97e799df32d7baa7c07666c553ca4004766756c00d80023dd3363b330ec3b0eead83b8c5d8bb2305816081a640d35df9034f290581db98281594840b300475e7603ad30ec3b1d59b197edb024f22fdb605600a08382ac20502436985b23ecd0fa717a4be57e5fad2f47c981d6cd91ee77285ee51ea68f33e2523c4c388eaa68ef3fa2828156ee68a0375,0x4bc9c4a0889868cdd48c8281482a0a82a6d4e7d83a6cce2a0b1536269af34d698b44ee50bdca6acc3be68ff34d498354cf22694130689c200401db2f817d40b77f884be1217e5605d8bb140b0fcbd517bd513a05972b814acbdb978be5eb10ba8d63585d42ebe0e0baa29cdca960e541afd6ba6bb05d7d61750baae88cbe0ef5aa5fad973a43a40ca749eb1648582e8c35d231d345d3be56ba4ac04e54010dff5bf1754e3252e52e30582ea99754c58b02d49d816acec2c11941561a645d334f6006c0012e69bf910cdfdfd27f4892a6fe841dc9c64ec9d9182c5afc7727603b93160581dc9d802ac076e760c7f300476a6008ebcec076676000d5b0023633,0x10f61c1118839efd111c286a1c111a101111c2a2bb51223515da8a846a8a35da8870a523852944694a234a6846a531a85290002a2e8e3008c3c6e8e69180755234d294c60118050cfad99fbab6080412acaa21442cab2a828140a052bd81ee7fb508e9c505108a11b3b38181193b942f721c4117308a9e4011332f271282226022609808510a982600a052bd81ee7fb508e9c505108a11b3b38181193b942f721c4117308a9e401133])) (by decide +kernel)))) (A (f7 n26d7_3 (G 2033 n26g (Y n26j 1278 4096 [0x75fafd7ebee9a2ee147a3e589611f9eee62e4c19128bbccef9b562e1debc98a78720fee6d269f74fb9bcb929f74fb2b49e6cd993920f4fba7d98fb759bcc7cd4754ecccd532b39959cf366b4ef9b327471664e31e91c9c63b953b351d53bdccb433f5298e95428b270a8b277853f87bf13b30a8abbe6c4711155ba8a8ad1d457dccb413f528a8a8b0ad0254e1615f1292293c15cc46472c66233219919191cb0479a8ea462c46461798588c8d2a3f33be632098b7c3cea93dff08f3486826f811079be027b0358ae2be4be4ba077a0c3df4119435a99c60b50507a3a828694cd45682cd4b5a85a0c5cdc1500a86e830c84f7f77b63006d5233da1ebd7d4ae8e,0x2bb1304c07e263f130bc3de16d7c8c2feb0b0585cf205fdd52b95ddddca5ae162e6f77daa4d85e1bbaaf7ee5777772fdd7e18f4ba82e57ccbaa57bbea78ae4d1cbbbdfcafd5ab53c68fa3ea1f99bc68fa9895a9ded3bea7ce8f4756a47c85e1eeba38fccde1afe8ff592ea59f9a595e4053406f08d4e2995e26d1a78d48dbbabe5f30a856e839f346b5fdd3eb257cad51292ecd1b215f23c2714ca8d9b4691af90b0b62b9ea0bffbbc2daf9185fd6160b0b0bd4951eeeee8f2d69c532e2fe6efb54f81787062629930cc98664c332619e92895a4e157da41f5fafd7ebe1693861693907f405ce5f62fb2f64d128bec5f6c186ea737e1c337cdf13fdbacdf13f,0x382c2188c8e4607d6230b6be948e448c588e45de451ebf67ab2c557cea93dff08f49e7d91e62390f41e464791cf991fad2190b5f4a575914abe446c849766bf695f215566d1a90c879f7219190a1108c5b3813b27655fabff588c2dafa5f322386118b11b95ddddcbebd5967a6faa4f7cd8dc4c6e27988f2c8f311c8d08122ef22e596155ff88d8b2702764ec354d5fac4616d7d2f9911c308c5bbd395ddddca66937ab2c23fa81d527be7bf00d918522afc8fbd11f7aa191e623cb23cc47a485bb95075d8bb2559542ee219905a620b4c416d070bc3de16d7c8c2feb0b2620b9e40b6472572bbbbb94b59164c2f1737bbfbbf711aa7ebbc2f0fc3e0ee5722ec,0x3ed0d437a64befbef99259d3ebfafbebe5052536b1ac310c40c6f5f285d6d6358d613d9413db588d47ad1a2be4dd080a6975514a746dbf5cedbe17a4da3547743a8d3a2a2ae5cdee6a3ea515154a747c019db78b7a78949149e0ad1a3a8a8abd5152d68d159be02727080f83f1900deb189759056182a2c2b66a2b4066a9cf56582a6d292290df1d455cd631175cdcd6310abbe615cf15cc2a8da36519428c67b01483dd4978ebe88d0b0bc3a9291e10b160b4a1616970bbe147a531d9a112f9bbed53e0598e4c2c2d8f2617842c7ec17842e82830e16e477c3ef2ff0fa9682805856805942d025f20a8054f28131d4140ef4186807ed4186830d0d585df0d0,0x9f92e5b1dcbbc72ee5ce199dc9208c1e483cc987832889c0a0df687e4b9ac73c23cf41a22f59bac1cf683e717b145a407f62837da5c963652ce7f1929729718649cfce7e64f5fd7d8d21674c693affefc693af910cdfe2b2e69ca59b94b3640e06b159744c1a93d83527b207779cfce7feca5ca5fa649cfce7e64f5fd7d8d21674c693afbefc693aff69734fb7cedf3b7b7b49efb49efb7b6867dfa1a867df7dfa1a867df7dfebfd7ff7e349d7e3286a1a30c9325f7df7fb91f7faf99259d3ebfafbebe7f62f1a1494e86a1a86a1a8637431b8c69574e8637d3fef0d0b467deef77bbdde27bef13df4ff2df7df7e86a19f7df7e86a19f7df7faff5f7df8d275f,0xe177771df0eda614c2dd59f22bdfe49f215c4dde0b3850d43411859f24132c4cb166aec80e2d79b550ad679e57534798530ac661463e5d98530a6176dc2eeee3be130a6155ebaa58d3ff20f3ccae26ef4350d9630a3cf3826509962cde101c5893e7a95acf3dca7b30c3cd5f702c2ecf176f12fb3cdf6cf7838937e7060c99c45df38871203364ce21c4c2eeee3be1f2480a16024fddf393bc343886e01b806e25f923959f663a759e9cf0683d37e702ee80c8ce0335cddc3c506cc7d1cc7d1cc7a1425ea68a1e768fe73831dc325d0f4a062189e7503108b9ec22e45c8b9db79dec750b79d28b7e8ee5ce199dc0c3ffef31a3b3465bd4a2cc39fdb2fbc6fb4,0x7f667fd6fb3d6fb23dc39f53ae223505ead41126924134e8fdc3dfe712db77b51a9d18705ea1ce8e483a38dd180bbd1e1e8fa3e8ddd95f63841d4380e1a95f7abd79ff5e7f3f9fd5a962b158b5162d4113a3e8fa31c35152746b19a0bd56276bd1870381c6a0738ca5f7348d3401766986681c0e223060222f1204bee00733e1c0e67c390207b9ee7b8d4f73dc9a4d11180309a1a1e0bb1f23c73d70bbdd77c3a3ea6fb4af9146ead5ab473cf15e4789bc7c95f6afb1a2bed0061e785deebbe1afb57d8616784560408082c1819a718f9a9f7de9c63e8e63e8e63e177baef8592e87a50f0c4a1e5bde2de9c68b7d0b7d03b6f3a516f7295d4c63f9c0c2c1185,0x9164c8ae704c75979bc2768e63e8e63fba3fa94c74ac9618a10dbfd1eacb2de53ff0c487ba10f7e5bc8ba5b7a528b798fa3e8e4d93d1c9ae694c74ac96e56ff472b794ffc3121ee843df96f22e76de74a2dee52ba9e177baef876d30a614c29853c6164644ae26ef55304ca332b7997215b4cad679f2750e0730d1950ddcc3430e070381c0e070ebe6fae6788f11e27d5e23c4773eb43465f5becf5fefdf60736d4381c0e073d787d76002fae7bfd40598449a061e69ee3bdfb9ee7b9ee441c2d6699c5866999118088adb0c0381c588724eab10e070381cc31844017444c20308afc44a1bb82261a18703875e0fd609d7cdf5ccf13eaee7d6efecf5e7fd6fbf,0xbc404e2d1d7ec968404ac970ade75109d6b61a1a783af07472a6f08d809c5ba2fd92be68a5f7d157ebe5f2746c1deb61a1a469d469d1cf9a34c7f5cbabd4a63a564b16b79d1f1de5ca7fe43df89c18938cd46ee69c2a2bebbd1f528a8a8b7a2ad2bbbb9de5ce8f9293c8a4f054cd4543150151c298abc274640347462535fa7431385939428628429cf5456589d3bfef0d06853f3700dc3dc087b369cd8e5644e8969d12dca9d993b32765a73c4650cf68cf60261fdd49601c506e1eede58d4eac73c116cc8b679a6a8459322b9e5993ccc9a645b382b313])) (by decide +kernel)) (A (f7 n26d7_4 (G 2033 n26g (Y n26j 1278 4096 [0x3cb98ccc7ceeee3434ee7689d3189f7c1e6a306b753a2cac2b1faf852ab0ac3bd645589156245dd109db61536a70e119f8ec2e29a9a46455eaf9911a1a960ec89d5616be6854ef1623230bc2948c8cea9a491c891bbc8c8a3f49c236d31d98329a448e460754f87bfe1191c891b5f23d891ec48c8f9f6474141e748643e738a0a07143d0d0c9668a12f53450edf3b7c55aac3dd56ab3aab3bdaab90c870d0f0d0dde8786861872219f783525a98072100e0e87860e483b496a721c20308077a384f0bd48867da55bc2ef86006fd6bbbd87c301aa8159b65a9dccb0ab785df0c0f5fad777b0f86073d70bbe1a0ee5d9772c59d9e17ce172be5cb8684df2c1d,0xf5b75b25eb64a3e31798064d734a3612f5b39730d0d663b44e98b4e01364f366d5f52fef41e6cf683f479397d20270a471d3f27b028fa2a2b405456cd680cd5eaa74b0568d14a4f2293cc4711cc2ae6ae6b9e2bf588c2daf9191c891bbc8c8a3deafb2cf6460754f87bfe6623e7d91ea719ece18cbdb52578cb7cb8a2e352546e7b5f230bfac16173c9a485ea0b7747bba3cc6e65ae098bea0b1e69b12b77ee26eff8d53e77f816942d28585f785fb2c6d53da0a0f473a3a800500a99ad059aa852d7418bcdf03aa937c082a78054f2812d025a0a0efa0f73693abea1debcbbccef9aea8ee5d8f34f35549db22192a67e36c36c36c946d928db25fd74a6353,0x9185a50b4a1616ef870a3d3892cca970eaddff1aa7cc2163f60bcc47a82d285a50b4a1616ee8f7747e853bc39dcda49374d9aa7bbf71377fc6a9f23bf02f6216d7c2c2f2c2c048511c976a89643af5469d909d95e764274bbd51872ef50d0d48763216bf21908090a5cd9b505fc31f2bc03bea95f32eac2ac7eba5fd74bfaffae36c97f5d296ecd2feba5c38651cef846868eea7709d2dc9f7e1230b4a16942c2ddf0e147a71259952e1d5bbfe354f816942d28fd82fd819ede98f4138312858429cf5456589c53ff21efccc9d969d87361cc3ef32ec7da7a146c3443b1ad9ad9ad92b5b252709fd53159f2e9510a56b61a1acc7601d3149e7e85443250eceb6,0x47e2796169510c19285a4a0d92aed5f3252592a4a4aeeee36db53fae76d060e851b1c3f5b17bcfeab6214240b62153534c2495775b9520b946c95a75cfcc3635344d134533f19fad7bf2395cba1510f0ed6d9b3250434354f5f01ea773d8ec10f209d72c8c8ffed270acc4fb4373b3bee26623d4161616ee8f7747e853bc39dcda4b174febbbf71377fc6a9f23bf02f6216d7c2c2f2c2f32217cc952549436db53fae76ceeefa146c70fd6d9b351a29511a1aa3e51a3464a2839da2774eb9f41e3525cf64af09872029caf406f09c48d995e0686b53c659e12e6cda9a263cb5046ea4b452a354811a4bb390af91389e26546d1a234350a853e51bc7546d146e1,0xc3d6e4d1d73056f57326884eb964647dbfd2749c3354ed0dcecef8eee218e4f311b7925502f490b7772bbb9742dcf0f739b33184febbbf71377cdb549b8ecdaec5d92acaa17b10b6be1616989316585e644376b5e5253664a1b6da9fd73b67777d0a36387eb6cd98c367f549b3353555436b629ec9eab629edb3256552e4deb736652569d73d28d882d10b344c6d166ff534495a26892a3d1f33f19fad7bf24183a1510f0ed6d4350d35359668a08bd9eeb72987b9786884eb9705c9e0eea1e4782f647bc4178cfa8ebc1d20609e32cf0948e0858b05fc3e0de5a82d28585a57772bbb960c1d0b73c3dcb753eabb1766ef9b6a93698260161617b10b6be3f13,0x1cd7128768ea1e6a1cb19ae266fae6c5c7c26f86349d0f350feb9977e1db7107651b883b363db30ecd8f6cc3b6e20edb883b6e20edb89c0bedc0bef174b8bb84b8bb817db817de2e2fb702fbcb70dc4f8f60c2d2616939bebee93a4d0eea9a4c183a4e6fae92c673faaec5d81db71076dc5f4e00c2fb702fb16cb70954ca6914aa68ca1988ccd2323995e5348abca6822994dade91cd23f5cd184ccc932bc4c6e4498de6266649a864d224d9a308cc11e6b92391b9230b52367d991e62391237bde5e591e922ca68094ec17223d2604123eea40ce2ae63a46772f2c8f30d8cdf96fda28268a67e33f5af7e472b9742a21e1dadb3664a0a6a6851c6e86a1a09a2,0x499264c9326499324c07fd07fe0166a4ba5d2e97f60c2ffbda1effc02e77e787090783c49357873c389ac0a5fcde90f39be0463a6f8115bc3a6a6b92de1d41734173e6b7bb18194f40640653d019019408118e9be0099e8493526a064064f54032804d521e70297f0068065353512c0c93ae53ae4836ecf60b37d7dcd04e5b0ee5e5dcbe082cdf5cdcbe6f0397350f97ddf97f78bfb93bc5e6fbc5e6f317f78bdca5fde2fcd049d9874ecd729d02e539ca9d37a7664e809c41b2f2fc1ec1859a14166fafb991e8f8272d8772c183059beb9a86a18bfbc5fdefa82d20824e2704e4e88365f9de72769041724e3a8f4e829d9f31d4e3a56f2f2d3bdd2737d7d,0x9b25550f2272b06caf83c227b27b2f9e8bfebbddeee4ef77b52cbee37b66fb11bdb3787fb6ab6d3b6e569d2bdb6fb7166dc6fc1b36b06c9813d112a7b6ca41e40d9b583606d4f74f64f5a7ba7b05458366d60d81b45aa95c5a89160d81b2584f4485429b30a06c0da150a120854295e140d81b03606d0a550614a24286bfa91ac6bfa9fa9e67ea51427a2227cf44f58d635facddbea799fa9fa97d8fb3f7efb1f61d27ac59e2a97ccaa5b2ea9642c0358d6c31ac6b9a0d72b9a4aec9d12c986a35fd4fd48d635fd4fd4a27cf44cfe7c6bcffd4fd4e7f3efbfcfe7ce933e2cb2ea96a962caa5aa58b200d39fcfb0f3f9f6a67f3ed4835168951435cf90c4cb3,0x176436d9a7b])) (by decide +kernel)) (f7 n26d7_5 (G 2033 n26g (Y n26j 1278 4096 [0x131ee474805fd3f1a40241b764d40372ccd394d4a620e107083841da3e177baef8481107083b47781e84571377782b59a03901c798e41d20ed1e41d20e72b3ef47907483b0bbdd77c245d92e83924fddede51e49e485140f61ec2c7319ec204f61ec3d96f3d96f22e409ec3d9428145cd1408bfa40fbb13d87b3628213a0748b9dbd942de81f33d87b0c431103a6c66245c583e0fa64cf444bf9cfb074be9c5578bb768bd6c5a5ecd2f26977357b5ca17b94ba9a3ed1c26973307c1fe13840e49838cdf5c1be71716954aa5fce7d83a5f4e2c5c5c54bd9a5e4d2ee6af63a361d4ba9a3ed1c2697331b039260e337d706f9d6fcdc16afc51c25411d8f20a9ea254,0x16a746d4f73dcf73dc1badd6a5dc2d4b466d568788f11e23c4babc54694e6a14a7d79ff5e7d9ed9ed9ed9efd79ff5e7fdcef5b6cffb9ee7b9ee00978aa2ba02a88b7b6b1c4b2c731c4bdb78620a8b88386276d12518fbdec22060ff8737c0f5d8818f6e1245840cd77bba639a638066f82806018970098f020a018060405c99cdf00c78c8105196b40300ae3a018135e3240b931ee474805fd3f1a40241b764d40372ccd4de7a0180755804c73d0522f9baf9918060131f190f5ac3a3e4836ec3c5e63e8e63eab6fd1cc7917cdd7cc891764ba0e5e8f928b79450638066f82806018970098f020a018060404c6cdf00c78c8105196b40300ce3a018135e3240b9,0x195ae898df5cd23dc6f9f6cc040295c950fb27607d93f5e7c6bcfface93d637d743ec980b3f0d46f8b237c591be37dbae8698f78f705f82fc0fda807ed4048020141386995a9d20b237c59cfe7d740480265e1ac351bfeb1661ac35a8bac61ae7e1aac562dd62b1e1cd5a054f86815340a9c15881fb500fca2eb16a43503fcf7b45a20f0d0266ba0b2a962cc35cfc3558ac73ded07cb358fad31a227ad627cb391bb22b1f5fbb2d923eb58b53a36a7ada9346a3feeeb52ec8b52d191aad002c88002bafc54694e450a53ebcffaf3febcffaf3febcffaf3ed45b6cfe7fdc6a009f8aa2ba02a899ed9ed9ed9ed9ed9ed632edc3bb8562cf6cf6cf6cf6cf6cf6b1,0x5ba6e919a62151ae75c4699a2b4ff8bca9975fe2fe27260bc5c17ae6dedadf57b76e9ba6e9ba6e9ba6e9ba6e9ba6e9ba61b0c6b180d6dd374dd37535bb74dd374dd5935c34d92dd374dd4d6e9baefae77d7186c31ac441106b6e9ba6e9ba180c251ddf5c9b2b91d474dd30f57c751d66378eaf8eb8c7435a3e35a3e8fc751d71b27c99bc6c99bc46b47fc98ea3a01e4f7f9235a3e35a3e8fc751d70f9ec60af5e7bf266f0fc9f5c354dffac6fac46fb75d2c044b005f82ffbfd72b5d17267eb9a1214c6f841c044bf0100ae014ae4a84bfb025fface91741ad741beba12fc042cc35cf8df65c6fac46fa6ffd637c591be2c8df16444b06eba5802fc17fdfeb,0x22713cc2e50bdc89bce7c26d373b5edaf6e0bc1446e626b3b361349b197e212f3b19ea3b07613d6c0bb117ae6ce2a424d20e690534819dca17b90ef9a404d1fe68fd3db2fb648140a05ef5c425e254fa12d4389e0f2e793ca9a738fb2694d346715e57962a684c0eb66c99f3b942f73756c1e5794156099d331fa66cc1266f2bca9993795e5795e579532e7e3f4ca9c8514f9cad732629d34679a354dba6e919a62151ae75c4699b13cd22a7fc51ec36b975dbfe2c43fc4e4c178b82e26b8276d18a705e0bf8b6d10a8d734679a354dba6e919a68d33ae65d72eb4aa57f16dff147b79532eb975cbae21fe27260b89ae09db8b574629c1782fe2db519e68d53,0x43dc3df6342f607baac3dd56ab3aab3a6841099a28145cd143b7cedf15682330f70f79e868343aa9ea3b075338a236fbf7b7addb4749e7d91ce68e53b942f728fb4719a384d1be73d4796d8d36c69deef4637bddeb1f85b6c41199cf47553d4760ea67167a8a8e93cfb239cd1ca675ac3a8fb4719a384d1be651b651b6d60635acb1f85b6c41199917782c6bc56391ef1ec184f1ed0f5e00582f0d6359abcd5e271634bc9e138c722e8f4e4b0459392d04a9d0538a1ac31207903c0ad9f0592492447d890ce0ea27538b4ae0b17c7e27331389e617285ee44de73e1369b9d249249c178288dcc4d6766c26932075edaf647d890ce0ea27538b4ae0b17c7e2733,0x97e62f1a4339f841b767b992bea0b99054979bfa4bcc65dc54e8a9d497997a4bcc6730cbbe61a4979f988e229eefc661b0d1256892b44d14cfc67eb5efc8e563783af0758de342a21e1dadb3318d0d3c09d5a268b32219292c94964a9286db6a7f5ced835dd1a751a77428d8e1fadb306d1a234350a852374eb2549463fba3fa94c74ac9618a1091778b7a7396df9adef57d2596fcd6f29ff86243dd087bf2de5045c5457ddd3d4a2a2a96cd7d15666ae6be9e8ef9bd0d141eadbe59e99bd1293c8a4f3d2cbd3d231478cd8ec7629d6c53a4ea31478c6369c250e38b1c9d275e9b41699bfafafad8dca0acee763b1d8ec7ebe83dc3dc71cfc1efebf3f7bb1,0x23434275689f21af9492a906b64349766fcbe40d7ca34ea34ea7131cca1b901af97c8d0d42a15a7592bd8105ec0300ce3a0a01c88066bc649ae01d56014e3a9c76014e9ac749ae01c88046868836ecf6051f4741d1f23a0e9358179ac747c8a9d153b35c03358e9903a51a23435888e89eefc3f0178ce36c2326b02e05e6b803a725817a0b9a0b99bf1926f8098d9be03fca5c5605e6a6bcd6f731cb7472d9acc79ad92cfda67eb322ef16f4ed56df916f3f49fa35adbf22de50bad75dbc5454b7742d9ac54566b3fe9fa2acffe6e6be9e8f97cfa1a281fa4eded6be991e965e597965e9ee682f604ba93822fcc5e86737950ce65ee52f4e3a9c750ce6328673,0x1b8bc80e33e25037ce8d147d890ce0ea2753a5705c8c81399f8fc4e2798169d2d3a26f39f09b4dcec8c811b989acecd84d27c178297ea12d50da7d358dbce42eecd5ec0f73fda8474c4104a9eb3823660c08c9969d2d3a11730e208a9e402144297902267c4a0889d1a2333e4a09a4fcd2a95b0706a7b94451214a22a0d011448fd86c110081383651214a2009d80b64b58bd8c80b66c6ee38ac278de1897e84fdc3aedfb92c71cfdc960703f0e0ff87c3a8b88386fc0f97b58f3534fcfcfc05e338db08c9ac0b8179ae00e9c9605e82e682e66fc649be02e4ce6f80ff297158179a9af35bdf218f52504931c11014de080d8f5563783af075388366563c863,0x13df99efcdbc0a565fb65fa97f45f02822fdb85f417fd086b32f4349e1fe597cae04ba932f4e0a50ca65e86339597d8fe05717c0a2e02de2c880f57540fe20f47c1f7c5de0fe3728fdcf1578a5707f16e0f6e0f6e8fb747e44cc6aba3edf8b7e20fe37860fe26d1f37c55e295f862f63077a8bdf161f1b027b4c9da95c67cdf5130e1d1bc4a79cc4d8270c908cc908c2a8154e29f136f3e6f71095ce10ae417215c26664999992492451c5426ccb5d6f6a076eb993f8cdcc1219c1d62c1d62c1d60eb8e08fcfd411e9cc985a74b4e88ece7c239373b232046e616d66c2333f36e0b703dcff6b17f6b17f6bfb5b381e260c0769969d2d3b7403aceb20e93ca885,0x97c59d25e26502b8bee84aa0587f965f2b812e38bd390e6687336f029597ea5c0b6cbfea05798b05fbcc2e92f132815c5f72a8161fe597cae0538e2f4e])) (by decide +kernel)))))
  have e7 : 383 = n26d7.length:=by decide +kernel
  have f8:=S n26cfg (nx:=n26x7) q7 e7 rfl
  have q8 : L n26T 8 n26d8:=(A (A (f8 n26d8_0 (G 2033 n26g (Y n26j 1278 4096 [0xf7a6bbddd414d0be5f02c8b3bd87f1587e9d2b95a74ad872bba57de37de36620bbc6e566e126dcbf2fe5b2d2fcbf96cb4bf2fdd7baeb6b74975fdcb65bd4ccbf2fa660feebaeb312bbbae50d6358bae6d823105f288b0a11e50a8a2ded65be09437288304c4310c411886242428612bb6cb66bbaec1faeee92ebdd7baf1682c583f5df09c24e365b22c8d9bae25335dd769917aebcdf03cbf75fba9ab5464bd8e3f09322a60acae562b2b61cac21c5dd2be10df086cc36784372b375dd76c23095dd7774975eebdd71b06c84c23090f2c25d7f5335dd769917aebf836792fdd7f06cf2d5b238f648fb25565e8367a41b26f6410eca0c1b2f2cbc3095b2f2cbc,0x1263544931aa4c24d52635498d5306a9aa6acd73549898d5262635662e3acc9e611275727dce75eae4fb8d9aa6707ecce0fd9b354119cfa93cd5489939826366afd3150d5489939826366ab291784f1bc6894c8bc2f266ebd77158bc0703dd241fdd25d7e76ba4bae0f7f7f07c562f4d4d03506bc33fb374d63835216006a6db9b61835376037322a6500c282e61dd2f60f1785ef594b29f5322f0bc99baf5df6f9dbe5d241fdd25d75b5ba4bafdbdbdbe76f9dbdbc376ac7ed0069edf3b7c61f6f9dbe23fb5576aafb7b55707b5bf6cbdf6e5a5fdb65f97c692fedb2fcbf75eebf3b5d25d713b6897f4bf2f9194bf75d3307f75e6f81ebbbafb702db1a4bfde,0x5c96e404b92b45a2d1683af2bdf43b720dc837da461b93cdb1106c547eaae5560bac1777dc42e2171021605a2d1c95a259cdc95a2d168b47268fd21c97268fc8392e4a5c4e0b92e4a5c4fbdc94b89ad1c9baa79c9726eadd5726eaad2eadd59c725ba44e392e4b720e48ebbb693691bed26d237e2d8b8c5100783ef879abc3f819021c0c81035787d80989ac0ccb322599a0663c3f87cc677c988e572b23ba5641bd74dd9995fbdac05d100c3e2920609841545109937c0e2053e07dd4d7d10b884ae5eacc90fa9589eae810fd9aa1fb3543f66a87ecd51340c9e627397fd5ddd5c9f71aa1fb0fd9aa2498d526126a931aa4c6a9ab35f2cc1ab966a9835498d5,0x1ed951d47db22a82782fcbe441213da69189312624129e7348138ca478ca475d24379f378291044a4245711da6915c2648263c7849ec4878f13b24244fa6d67c0c0637d44c38753b24219241826244dac5244ced89f734fb9f6c8aa093df2f92418156328662305515630c467d4c2bc2a8aadfba1e6a1fd7346133324caf229302a8aa4ccc9350c999926cd1846608d14cb20aa2a85a91b1911e6238046f7bcbcbe1fea61ba8a6faa9ac3d0feb9b3850feb98762bd02fd599489939826379ae48d1ef30e3a05c91a59cd68b47268fc8392b45a2d168e4a5c4fbdc95a03b2d168b45a51fd83be8fdc9bab755c95a72fd68b45a2d28fc810a3fbaa0ec306fd83b09,0x107e038083cd2a81e0fb02a0783ef8bbc1e0fbe2ef07df14880f34b70783ec0dc1e40809910200fe378d0783f8de341fc6c89c6f1a0c063706031bf19138c799f7cfd82dca17b90448e1bee63dd4d5813da62ec9e53c482712094f3989b04e4ac8e5646c3624ae93ca6de7cdee212b9c202485720b90ae133324cccd02631228e4ec60213e9b59f03018df5130e1d4ec419e2686440c13084dac51099db33f3fb645504f05f97c884c53da669c48e3c4827120bb1a7124c712624988934899c4f39cac8e5646c36249c2026ba4f29b79f37b884ac85712ea42b940933324ccc98c48a3d3b10276a5109f4dacf8180c6fa89870eb0f432206098426d62884c,0x365e9e9e96a0fa1df43ab533a1e877d0ef147e3ec911f6e366488b3482e7148e3a7e9fc53fc52ba68fa3e8fbc1e1e71f12b6695b33c792783c2ef14827648e193b23d5de08f95e6ed33769caf7830f8a3e204080b6d320b61066488b3a51704528469fa7a224c463c40810235103e6af32d9648818761196ec6599be7d847abb1f1789e29e27883c58e0ead49213c05503ec1140fc070107df17783e4417bc0701ef8acf6e0fb030c1f80e0241b905522499102160a1e8707f1bc683e44976c0701b0455838d17b184afc5eec0c3b003186cf3391084891e41f3e55f3f54c16c1736033bbcceefb9b00220f238dcdf6de636036412b02440dd830107c889213,0x117b61cf2aac80934049aac80738a4039a85830542a17cdc96e9090de0b0e0d0507b2190fbb1a0a0d8d0f4343259a283991a2876f9dbe3f2ad56ab0f70f7559d559ded55c85563d2ad56c0b3a0558071802aceaaceddc2ab3aab3b4556eeab3cabc2ab26f9f6aad56ab31f4731f4731e8507323450f747f76263ec592e87a50285d73a503118ede45cf61ecb791722e76de7557f42de74a2def16ff0117cea275bf978c8f22f80cd045e34122fa5d022f1a0dbcedbceafa4e85bcedbce9354ca2de45c54577415153450a14037d3d3d2f65ecf4f4b2f4f774f7622a2bb155d0b7d0f06c887e9e8751be8b6fa7a2d5057d1f88d47d3d2d3bfa7a41f4a1e84e53,0xd76d96cd775d83f5da12ccdecdecdee2d058b07ebbe13849ca2d93766cd11299aeebb4c8bc6f737c0f2f9bdf7535d938e71ed519ec9c738e5ec71c3743322a60acae562b2b61cac21c5fb2bf4df086fd6cfa6e566c3784013841008387c31006d90d8360d836420135d8368fb8f620e131efb7865020f06cf36d86cdb619b27e2c835f80db20db20db20db21b3d06cf4f436cbcb29d036cbcb2f05e1785e5717b8e35c6be658d71a83dfdfc1e0d41afb8d78df45ee299aec5e4cedb1696edb2660fc5e4ccda35c33f95963ac77baac7a64114c8a994030a0b98774bd83fd34ff0de746ffc1a7c83f83f725e5795c930099804cf1e7f4be231add583fe2a7e35,0x517e8bf4e45fb0d17e8bfef4122fe126db1cbfb6cbf2f8d25fdb65f97cdecdef6d509666f6276d12fe97e5f0f297cded3307e6f737c0f5d9bdedc0b6c692ff7bbd35deeea0a68b7164582f9796e2c8b20591631de70fe2b0fd3a572b4e95b0e57ecafd37de37ec17a6e566e126dbf035f5f9fbdc7b06bc3c7be1d970ca0e7c3e1eb208386fddbdbdbdbe76f9dbdbdbb6ddbb6ddbdaffda01f6bf007ebf76f9db3a3f76f9dbe3f76bf76bf76bf76f6f6aafb7b556c7de207bdde207bddee188359041c3f481f71efbddec7b2839f0ec840c6d6358bae6d63285d6d6358d66db146db3585e51cb9431f2ec650c650c650c651eb1942eb9d18cc4311acb7b596f0d,0x316fc2f09e378d12991785e4c9bdd77158bc0703a12ce0fd09666f7b6a84b337b07bfbf83e2b17a6a681a8352b2c758fc33f95963ac766e9ac77e117b60f4db737eb7f4dd80dcc8a994030a0b98774bd83c32ac51aeda8888d5621978865e2b146be658d53f7c51a81fe7c0ff3e8d73e07e8d40ff3e07f9fb4081168cfd8835b3f69fb35b1ad4472533929d45c6eac6eac78e7d1ae7d628d5639f58e7f3e83d3cfe7f5933f6835aa235ad1512d8b11661aadae7d9326b11661a8058b7cfb75880cfa0ecf3f073f073e83b3cfc1b41ad511ad68835123f9fdb65f97e952fedbc55d3f6afc65f97e0fd0926feaed5f6e05b7deef77a085f2f991532f316459794e,0x3078c12baaba886ed45445753c3544a2aea247ee151fb852890a8fda891fb8547ee141b468aba88228a888573a2a79ad46151fb8fdc295d20d85241aaf0a512141aa206c2836150a42a9c2a15aed0a0d8506c29257483614906c1852890f30a670986a881aaa14a836150a8542a150436141b0614a7c2bddb7d97e5f0f28297c44be9983f4ccbf4a97cb76d8b76d9335da665f112fedc0b6c686bbdde17cbfdbbf8ef4e905fc5de5e62c8b2f28f8a47a741829d058706126dc2a2d93766cd1f6bbaed5ebbaed322f266bb572ddb62ddb64ccbe99aec4576853335a2d058b1a1ac46bbe1384b5467dbbf84ace895fe2ef34271ce3e866454c158304560b0e0843,0x3c3f87cc677c988ea3a8c8ee95906f5d3766657ef6b05a714e292ea8da714e290c3e2921709915326f81c40a7ef7535f5c6e212b57ab33c7ea5627aba06a1d57ea1d57ea1d57ea1d57e72626270d93abbbab93eeabf50ea8755f124d57c984d5f26abe4d57eafcd7cbe9abf9757fa6af9355f26abe249aaf937b57c9aaf9355f83abf57eafc1d5f2626abe4c4d57e62e38b3171d64c4598a24eae4fb9cebd5c9f71b28719c7a73338f4e66ca1c08c23650e48992263650efae250e48992e24c6ca1cb45a1b20f12d168b4782d01dbbc78bbc78a12d0f0ebb9e03c43c4f05a3c0dde6a79bbce579bb4cdda72bd68b4266e4c904c904cdf691bb626c514f1de3f1,0x15a2d28fc810a3fbaa0ec308f207612e4b72025c95a2d168b41d795efa1db906e41bb626c4d89b16d230db13626c4d89b1393cdb1716c4d8b8aab9571bb8ddc6ee3771b8810e2f0783c1e0b45a3c168aef0781bbcc03c0dda6f0785bb3c257ad168b4782d1680eddef0783c21243c1e0dc75ddb48df8bc1e105b13628a3cfc6173787efc795d5fdf7817679e1fbe5d9efdf783c1e0f0fdf1e2787efbc0f3c0f3c257caf787efcafb64fdf2ee579e95e00000f5e12323ebc0afa72278afa71a31e3cf07848caf913d2bd6c919a48c79c7a7233492368f5a913d22f0781e95f18f38b4e4657c68d23ef0fabfc3f81d1a3c0c810abfc3ec04c4d606659912ccd0331,0x9e3d9d6967a460c8c63d04f6671f9ecc4c9f264fcb0aa9e555ef603873cf27372c8da778369de4633960a5532992b95ddddca3b33a13d389edbe7974e6dbfe91c1fb07e7229155554524600f11f9d0703ce238322476c90114a7c554f8aa2aaaa2ae5e591f0f000c47188e0b084c8e440c462ca6533174d4d012cdf008967007679de278864646760cd7fecefd453abf3c8a555556c920cf5926967a460c8c63d04f507243d40993e4c9f4fa7cf419e5560d553d3b3d084f3bece10bbdccd12369de0da77918c688268777734592592793f69fb4439d9de2b45a39347e41c95a2d168b47252e27dee4ad01d968b45a2d28fec1df47ee4dd5baae4ad0d9168b4,0x27ad66b47978b31d556773b3aaa8ecf7f84fa44c913789f8526c63d936850a4d802bc9b7aaafaaac9b2aa4726d06aac1aabec2bbec2936c8e1c9b464853e3642ab3b554993e4c9f9364f9349b1327c993eaabded3e9f452aa9327c993feddf6ddc9b46c831c3b7726d192152baa578d9075559dceceaab0bf84fa44c913789ff4558ca1988c154558cbb188a6e98578551563ca879a87f5cd184ccc932bc8a7a455154999926a1933324d9a308cc11a2983154550b52335f91e6238046f7bcbcb16532994ca6e1ee984aa64aa6532994cdd4537d54c954d61e87f5cd9c287f5cc3b211b6652264898de6b92347bccba93817247ecb07bd154f0aa2a9e1573a,0x149089213c4fb5f556773bd8aab604f69a76cd3ea78904e24129e7313609ca8c8ea32361b125749f536f3e6f71095ce101242b905c85709999266668131891472764f99f19f4dacf8180c6fa89870e8de8648654ec4237a1921933c4d0c887a9326d554ced99f9fdb22a82782fcbe443d664dee1fc3d3fc3f87cc677e63c3d5d81aaac0d55edfa347b7dbc16f07ef7f7b98fbda63c3d3fc3d99664baa3c557183aac1e3aaf182aa0dc314e29b84c8a9985f4f1029f6fcda342a8aa2ac2842a8abeaabeaaa2a8ab06aac1aabec2bbec215455b763d98f2f16655676aa9327c993e2a8aa4c9f264fa29837bda7c55154993e4c9fe1eefa954ca6532994c954ca0e,0x2f1de3e02fd220bdf7b29ef652fcca594bf488fc698a34c84d9266c93909a58669c0418de2e03163ccfbe7ec166d8b4b66d8112386fb98cda359f8a734a7e39cd262d69b5a3da6dec2d36b47b4dad1e3d6b4dba6bc9a6d68f1eb4df89e6fc4f69b1ee3a6dc6d1ee21b133dc4f713c97c9d6f97ba6df2f969b7c97a5ebd5ebd5e97af758d61d6f923fdd3631ec2d36850a123fd850a1425ebe5ec1a108fbf70684424ed0846ebf0df91c1a120eec1a108e84891e97234247d7f41089f4227d089f4227d089f4227d089f4227e0d08aaced55235548d55835560d55835560d55be834fc1dd834a47c654181a722948e348daa16a463501d8843aaa9d835341f89f,0x43d841c3913017ec045efbdf9f9f818df8bf714efc9df803f70e2e03163ccfbe7ec1581c5a5ac0e0448e1bee63368d79d78eaf3b5f3aeafe3e7501c757f3d80d5f378889a238eaf113757801000471f3af9d78eaf4f20f6d5e897344b98000eec8973113608be9bc757cd00ca13e3abf880e2038cd0137888e2038802da9bf2b1357c6ab169f9f369f2fcac007cab175fa46ec8bf2b00245588d2319f322eed1a3007e7e7e7e56194bf2b0fcf97e103f48bf70dfa43217e56243eecac0090be64202432321000002d92295588c0181e72295583b67eb4f9b523b52f91d8fd7646ec8a9a47c9149f927ef38676431804e3a44ec8701cf2653224530de3bc74f2,0x304367d3e9f4fa7d3e8b5536b173e9f4fa7d179f9f173e9f4fa7d1515173eba2e7d3e9f4f955c9513bb2b95cac5b65b3173ebb59f4fa7d3e8a8acfcfcfcfaf2cfcae5707cac59f4fa7d3e9f459f459f4fa7df3fba2cf8edc5b716dc76e73ae8b3e8b3e9f4fbcb92b92bbcbb8e02a81f608a07e038083ef8bbc1f220bde0380f7c567b707d81860fc070120dc82a910ed4810b050f4383f8de341f2267960380d822ac1c68bd8c26ac5eec0c3b06b701c0418c38b2245c07016799c89c6448b2247907cf957cff8b0557b9e2677799dc6e6c00883c8e3737db798f137c52b025c4dd81f9f9f9fb017e911fa29f9f84001f8d926fcfc5e4fd217e61bf3f70f87c3,0x18ba88ba8d46a0edc5b716dc76ec8ae8ba88ba8d46a3cb92b92bbcb85e17bd7e7ef5322f0bc99e1d77a0efb6d077db70e0ff87c37641070dfdfdf85e4bed92fb67e7ee19fc44b1d6388bd7ef586fdebf7a0386fcfca9f91eab1522a556fcddfa0cbd95963cbf2f9032fcbe40cbf2ff0c40ec820e1fa40fa9997e5f4cc1ff0fedb41da0efb6aec41026397c8148a77bed92634bed85f2fbcc59165e58d531a3edfca794dbd8dbb1c1f58fd29de63f58fd83058e1216e2caeebb012bbaec41c3e1881050daec0484020fec368fa99aeebb4c8bdc3fb6d07683beda5f107db27fb6b54674271ce3e8435506a3fd254ca9f40d6e1b0421f64e3fa1be944a86fa1bec1,0x22a8aa2ac1258310415455bb044537646082a8aba5c8e6914aa66268213410551549999269609a449b34108f49820aa2acb04688e23cc472246f7bcbcbe1eec8a5532994ca65325534691b59ad48c6cc3b208954c954ca6537922913244de663a46ef79971d22748f87f0fa3478ff1f12599313092cd9966608ccded60931e1fc3e633be4c466486484795e3edf8b7666ef7b092ccbaa370c538a6e08f8a47c3ecb4b61f62053b4e299b46b3f1bb55bb8eabc73dda8d46a351a8d46da204e66dea351a8d46dc0cbdbd46a351a8993264cdb3875db7a8d46a35176575195caededbb7a8d46a3513264c99032f2f2dbca06572bd8cac5d46a351a8d445d427dae,0x7a6ecdfddf47d15bf2dffd177d1f44cfa3e899f469fa7fd177d1f45df465605e5de65f7b6fbcce73dbd89b10beedbe8ef23d0d6686936e9d060a7414329a18ce08715c3ac758eb1d63ac75edf1fa3f45c9a2b4f6c758eb1d63ac758ebdb8197b63ac758eb1d747f032e8feedbbb2bb63ac758eb1d6b4cae572bb7b6ed8eb1d63ac75d1ff1fe3f47f032f2f2d2a9032b95eb5cac5d62eb1758bac5d62eb95ca91d55d95cae576eecae572b95])) (by decide +kernel)) (f8 n26d8_1 (G 2033 n26g (Y n26j 1278 4096 [0x276ee1559d559da2ab77559e55e155f7f6aaef7bdfc0d7578e5f47f068fe0a143b7e68a17f6d1efec97c097ead01f50285d736d0313c16fe5ede45c8b9db79dc4750b79dcb28b7b1dbde2dfcbdbe323c8be03341178d048be97408bc6836f3b6f3abeb3a16f3b6f3b96516f2b63e1f36fd1a3edd07c3e3450a1407c3ef41f7a7a67d97a5fdb74bfb251f0f928074397a1e0d910fd3d0e86fa237d1f8f48d47d3d2d3bfa7a41f4a1e99f65e8b6da83e877d0e9bd687a1df43a90dd21bc8590ade42c859921642cc90ba7e9f21642b790b215bb0d86f2bcbe37f12867217bcf39290fe1372527a693d3796ec854847a4ecd2727728547a3d42a4dcd869353f1fb7,0x16a49b09d5b9d58455d5a3203e8c80fb09749f722493e4f93e2d058b1907c641fd8f9ec267b093945b29c8d9a226130927b09767230927c2b84527cdf03de64feea695e2d05010641f19570d07f74eccd4d2da094c23f0c25a5b6d2d9696db25b6c86c4f74f7b2f6d309e8b0f87cffb1f514a01dde5ed78367936c364db0cd90cd93f1643364336433643364fc2db64b6ebd65e5979af597965e186889b654d479649fd986c59b6fc391aeb1ec6febebebebebe8c5ca749d2749d2749d7fcda7462e53a4e93a4e93a4ebfe6d3a4a2c3d07248403bfb486437f64a3d25a03e347d53450edf9a2876f9dbe0f4ab00d56755677bfb556fcab90aac0355c600ab3aab,0x37bf8077f96e5f2d96f065b2de0bb6aff76aefb96cb7a97c097eadd1f5af01472e621892c989bb1ac6b1ac9b6289b620c418a0bca0bca397282f282f282f282f28964c431259310c4f06ec282b73938070381c0f3938d9d3ef23fdf5d66f81ce8fa4e9e690bffcce480e9d39466e6a6a6a6be986eebbaeeaca92a6899f56e7555d5a3203e8c80fa3203e8c80fb66e93ee44927f5727aa93ee07d1911901fef21907c677f60f8c83e320f83fb1f3f6383f9e0f82503e320f8c83e25b327dd3bf93c4dc2293d51b2c4671e34cce3c699b2c57993ee3658b5ed78d962698641f195707c641f1907f6383e0f83fb1c1f1907c641fd0f675e3658b5e3658bb2d96caa,0x1375ad262a4b26eb5de4b65bdb72c8932d33ff79644933e9069f4834db72d27e5ae6d99e5a4fba4f93e3911249e276d130b2d27e5ae465cb49f0ae55a4f9be07d0c9fb702db2f1a178d3e5cbcb65e5a6b2ddd414d08db811025e342f10c634d1e6b2ddd414d16e7273ebebebea7271b427bfb9ba8dd7ebe8a337f5f5f5f5f5f5f5f5f5f4747d7d7d7d7d7d7d453a0dc5486a3a8ea3a8ed9f304a84a1dfcd7d7d7d7d7d7d7d7d7d7d7d7d6dedbdf535f5f5f5f5f5f4945858da5161ea12994807eb29bbea51e92dd1f5dfaab65feed5d1ebb403edf3b7cbdfb7b66dbb66dbcd7cd7b5ffb5ffb403ed49ffb7ced9b5ffb7cedf1ffb5ffb5ffb5ffb47abdfb6f7,0xe7ec2f7d85cff7e7eff79f016ad516ac02a8b8fad6d73ec9b3f5f1cf8b3745901eb6f9f6feb019fb0b9f839f839fb0b9f8202d5aa2d580506a21659799bc52f4bdffbcb3856eaadf6a9be5b2d2f0f11d24e13db2a9798dc2e5ae7e5b3f2d968234c51a58f2d966370ac6f13c53c4f1c0e47f81df2e077cb2df282f9703a5e824493020e89267d20d3e9069f4834fa41a4149f736d4e4fba4f9927dc9ec8924feac69f49f4834130527dcbbf93c4dcab49f30dd6b338ed26671da4cdd6bd0c9f775d4bc685e3751a178d0bc6834f972fe51a658d077e342f1a178d25937279bad6949f2c9bad643978d0bc40d0bc685e34f9468341a7ca342f1a178d25936c54,0x9de4cde62338ef266f314324570c915b7eadbf56891566e891bc9ea93d91249fd5c570c90c9159fedfe2b7f9bac5693f9bcc493f9bcc4ff15bfc5715f6befed715f7c5709515bfc56ff15fc77f8adff8c5693f9bcc493f9bcc4ff15bfc57dae2b8ae2bed715bfc56ff15888ac5613c6f1a26137cf2653d5987b296f0bab55d5aaeae4fd0c324570c91581c0edfab6fd5a245591249f1c88924f07bfbf83dfe2b7f8ae6a6bb5f7b29ef653c41efefefcfcff15bff17e8ae6a6a43212b32ecba7b4720b2cbb74f278f6fb6ef1d9765d9703fcf81fe7d9765c0ff3e07f9f04976ad70621886218dbef5678f511c94ce4a7517af3febcf8b2cbdd16597f5e7fd79f,0x1ba8dda1bbb277d3a3a155ab5d88bbeddf7888ce223388ddaf623af5d888ce223388e23b1f3f63e239f88bfef1119c44671119c4467114aed7b11d7a0e2232ab11543388e2388e2388c119c44660e23a1ecdda8ec45ec4543d1972dd8c708e7a8f3f9930b66d8b66dae89f565ceca8d0d21ec7d8daf9796cbcb25a86b2d36c10d6af18f2d9663ec31a3d4f47bc4f14f13c4147e0a1f74fb078b83c54e4a383c587f39184c1ece60a0c8f3145b36c5b36d746a2b391654efe7ab0d0d42a150f86e0f41b3d84cf6112571a4acda951a57f0361e58485308ae1b0ac1c352b1495469838c1c8d828fc187c4b7976eacc3db89ead5756abab93f42aa1922b8648acce,0xb793dbb6d4e4f957df7efb95523091c9b9552393661e6e5512732a9c89954e6553995655f0bde6255ef954c4aa732a9ccaa91848e4dcaa91c9b3d599b95449ccaa72265539954e655312acab2af85954e4e6553939956b2498b59989824c5ac893140b9d4c3d123730f6e890c3f21c98643930338f4666d21c671e8ccda43b21c986439309c31599cf6e8f4c3dbc9eddb66727a6190ec8726024e53039129824726d21c91c9b4871ca607298261e17bfa530ef4c3a530394c0e5301272981cfa980848e4da4392393620da438e530394c20d304c130834c0e4e53039394c2b249a376b727251b95515547b2ab42efbc45df788bbef1177de22efbc45df788d1,0x4f10ce086cf7164879dfa7649084f3bcccd186d3bc1b4ef8631a209a1dddcd108610f93f69fb443031d7950127b0e55b61cab6c3b61ca9e579500e7def2c1795e53dfbcaa15e54029bcaf2b92f2bcaf2a43caf2b76e24bc86ef2bcb04f5d5d877153cf436ac558ab1562ac5588f394f396b1562ac5589e53009bca6013ac558ab1562794f3cae5baaa1777ea16b1562ac5589caa14f2852ff98c0f613d852fd5fabf552fd5e5e3394f3caf2e150b84f285c318f3904f09eac576b1562b47ad6172e1795e53ca1631e7179e150b1803c327cc4c39d4c3d123730f6e890c3c498a04cef7d9b954cef7d9b957df72afbee55f7dcabefb9544dd026724fa068130f,0x297492f6eedddbbb76925edda5c86dbc974ba521924ba497f5511b20c6af5516eeedbb8c9115151b20e90c06031d21adddbbb77e25d24e34973db52b5d2ad74ab5d6baa267ea83ca83da59ec3070c63d056bad73cb5cf1eaa93c7924ba49788390c78860c19e7bc44cf61b4ef06d3be18c7a0fa78c7ab5cf1e77773cb5d6b973e5f22e2033d58d406436c4a24a5125017fe007bfeffa0e1ff805d4516eff52d4a5c8a66974ba5d51f5950432a086014a389dffd1bfe82c3d3ffb0ceffef7feffbd28b5177a89827a805f3b4ed3c720331bcdc6a3b08610aa1aae679509610c214a43062843084f421d2cf61838631e827a83921ea039134b8e3cd2e974b9eb35,0x1bb2c8d86d50b5863504b2c7aa433812cb3c4be9a856a6a15f8974b2cc5dc3812cb12e7b577715ddc5eb00eac16cda3cc51292189490cde0b783d651776e6ce6c51bed6ca3be974b9428dd5dbc1d560b7d55bc15783eb9b03efd77747558ad570be9fd679f1fc7e5ad6b5aca83e499e545ad6b2a08670435ad6b38219c10ca8c8d4a89aed6bb35dac7bf3d9079f8b20860310c925e6b4bdad6b2497492e436de4ba5d290c925d24bfaa831906357aa89aeecd730e3d6b22d1e7e2c83a430180c74869aed6f12e9271a4bdbbb776eedddbbb76a800a9516eedddbbb76a8219c10d6eedddbbb76e08670432a32352a2dddbbb7776dddbbb7719222a36410c062192,0x1bdef7bdef70140ef4002830d079a8c3dc318030ccf0fa0003ba01a500c7cee3d2500d2807f5708f49403f30a4fe93ff800ed04600d8dc276814751fbca7794ef29de51b986e61bc9ede4fa1e874e9d3a74e9d3a79e524e9dd64e9ee524f7294f293f316794a798b3ce74604168f6759d080f6753cbf39d14efcebbcf77daef3ddf6b3a3cdf3a619e619e6f68f370d399ea1e874e9d3a74e9d3a74e9d3cf29d3a74e9d3a3d24e9d3a3d24e9e794a797e527e5c0e0dbaa41e58e0ff9a9665c9ff381c1ff50c3ff4b1c175c1a5e1a18691d402b4b85697703802b4b856970ad2e15a5dc10ce08696381c381c10ce08670434b086ef7097f7fee32a0c313c3effd2c,0x36af32b9ce03c62afc45abf116af90d8b5770dcc1ba804414362d454362d51a1b40ecde86d039f3e86bfac7e1845c308b86e1953fbfcce195fbdffbdfdfeeeaff40ddfdfeee1b8ad8775b575fcf89fdfc1efefefeddfdba77f4efe01fcd3eb9b71bec36e365b8f0dacad0e2d2d687594ea61b5966d1a0c4310c4310c431ef4489f79950310c4310c66dd36e0c4310c668621880bbbee32a7991dd4ca81886218862891344898c1129122774d97379a019466dc00b33459a1e870c66800c431165b806e02f7bdef7bdef7bdddc03b80bdef7bded5ef7be1018405ef7bdef76f7bde3618cef7ba25468c01fc1abf835bdef7bdef77f777fb4ff85feef1b41907a0,0xa56ae59fbe6dd856ca0e56ea7ee54ecaa4de9d6af32737a4e0275abccf1a743d603c69c41b2f2f97f89cbfc472b1fc42ed8fe26663f89a98fe266f58fe26af4818131b522731b523c31be1f0f87c377ce6a734d4dabccf87c077f70efee1dfdfee1dfdfef8bbe1c3e1c3c6e1e370f1bc76adc3c6f1e5b8fba5c5df0f84b8bd4fe6a6d5e61df9cd4dabcc5ade378feff7d350ed4d43bfbfde596adc62f078bc1fc20fe13bf84efe1f70ec3bfbb878fe106e1e39dfbf09dfbf05b56d5b56d5b6a7f6ae6a6d5bbdabccb6ada32ee322019e106733f0b6defd6dae49a9151df9bb8ae615802a9ef9f9e947c3e1f0f87c947c01dab77e5ed5e6fb8835ed7bef99e315,0x2ee3d0f553ffab86a7f86d5bb83d6a7f6ae6a47a1e927ffbe149ffefc37f777f103fe17fe1def7bdef507bdef7fbacd4bc741df6c2f1d04d4d03bd04d4d061a0f3518007b3f00f67f23ebf6cff0fafcf97e777e917ec2fcfcfefefc5b53a07e2da9c85f9c0e04b2c703812cb2a7f8477e703bed86a7f01c0e0efb618185bd2701e37aaf1b81c015fdc2bfbe9a857f7fba9a857f7fb857f7fb857f7fbcb1c0e1c0e1e370f1dabc5dc5ab70f1bc6e1e378fbdc7de59072c834241a1277ea1277ea1276849da13ee15857f770f1a120dc3c7e0f0783c1e0f05ab72dabcc0f5a9fdab9a94bcbf83c09797fab6adca3eb579bc1e02fef17b94bfbc5f9a59296afefde,0x1acabe45778ae92ba4afe2beebdd7baf75b878dc3c7baf75b7b56ded5bc60678f75eeb4bee97dde3dbdf7fba578d2fbac4fbac4f5627b0a13c7ec278e142fba7fbb2ecbb2ecbb2fdede870c4310c43115799bba0614f7dccbb2f40d8740ec2d851803d6c2dc6ecdddc2c86516432f16e195bf10ca1978865efe3771117065e21978ceb9d73ae75cca0740e67a29d73afee97dd2fba5f79d73adc3c6e1e370f1b878f6f7dde3fba578fd17be8a142850bee9fefebc7ec278c0c0603019bc277bfa83941d2fdc592fba5f74bee97dd28b3878dc3c6e1e370f1ffca38fb81bce8370f1c1f9d07e741f9d07e77dd3fddc3c7e741b878d28063d0f494031e87ab563e,0x292d25e5b2c92d25ddb48f5b577dcb65bdb2a4b497653a9bbf7b1fb1ffbdc7b5024965f0248a65bef2ca5f7bcc585e2f96c5f17e04a8bd1f6fe53ca6de5edcbe0cb2974e58be594a0c12fbcea58bf79b8f71fa0ec25c7612d5c7b8f696cb482dc719417db4c27adcb8f71df7f71e8d961b5dfbd8fd8ffdd25dafba7fbe84e38cdabd9b56d541550ca3fd254ca9f4196e33074287f6ae875e4ba52a33af250608cc3f0fb41d5f0787d545abc545c3f0fc5a9f170fc3eaf14af179557ba2e1f87d4fc1d52bddaaecfba2caeaaea7c5c3f0fabc52b8828367e7b23b55c2041745c1e7d9587f5b83c3eaf83b0557b39503154798b7253cb55cb4b54f3aafa8bae88b,0x1b84da359db88d57537d55be7d487a1e24023b087edcc986999b687a1fb7ab56da1e87ccd45dccdbcaeabb6d0f43e65c69ec6abb55db62046da1e87cca552a66adaf9797fbfd570811745ec6a32a87eb7b08788ec11c998e6dfa86979fcc3ba8b7516ea3baa7d75d1b759d4e75de084b52423cd425479c29d227a4a74941262816fc9f41f1eadc853a7a4a249eca2524e9d3a74e9d3c5b2a5658b654e9ee524f729274f16ca95962d961b436c7ab2986deb29bbed961b436b2ddb8f63ff7b1ffbdd3a95b11eb6aebfbfc367f4bee97ddfdfc44b1dff862b70dc33fa4fe930dfd27f4801a5fdfd53fa3d562a454aadfdbbfc1111f170c2249692db932c92f2d96,0x2178cb8ca17730eec0869d170a099a42767a2fa2e13b309d9a551f148f09f9969684fcf45c27a613b3d179b46b3b7b47b5373cdf3ea68da368da367a9868da368d50a3aa1a368da368d516af53466150d1b46d1dd68da3d2f0eac34f5d472a83954346d1b46d19cc76731d9ce139d4a80bff950d1b46d1ac4cda368eaa81628e0bd417842c8ea304bc3a98c7a7a90116e1d01bbc3c6c36b55ac31b525e1f42aa1014bc3f98523948e7cd4742fd9356e3b09d0bc09813b901f781281d03c094450662833349c9c9a63b8ed511d83ed5049c098105eb8128d65dec72178cb8ca1622e8edbb0e3bbb8d8d370c5340cbab49745d5147c523e1f65a5b0fbb807e4cba,0x599bdac132baaf9c7c47f55f2ef263c3f87cc677c988cc90c908ee8335bf16eccc1f7b0012d1539209c61bbc4f7f85eff0b3822b3395d3710ddaa82287a1c498a04c77218e7a98f0a3067af8510c31116b222b316b2dc437117343b7b9efac89249b6e21b9b11eefddfbbf76d5411eefddfbbdb1021441a76fddfbbf77eefddfbbdbd5dfb7eefddfbbf76217577885dbbb56dfbbf77eec47bbf768dd361eabbbeedb10236fddfbbf77eec428a0ce0842ea46d98c29ebaae1022eeb58bae57ad7ad7ad7ad7ad4475ab0d56a23aa61885a1e87f76afabddfbbeb56fa9beae36e36e7a9a78d8d269e364a88510a7269349cc771daa0d269545678db8dab2135339,0x3351d9b954ba207272423b8edf6262a938ecdb736c38ecdc766c4c7740d6702604acbbd8e42c6017957476dd871dddc6c42e18a520bab4975e975dc827d32eae05d17570553154c0381d302eb81a470348f43f2627b313d9cd4d2605d103939211dc76263ba05f5e6223b36dcdb0e3b3620dd6702604acbbd8e42ea3a8c2f2ae8edbb0e3bbb8d88246292eae05d5c0ba2e9523d523cb61f65b0fb0fc9dc0bab824244d8343469393934c771d88d5aaf8dfc61eabe6af1511d83ed5159c09812b2ef6390bc65c650b11066b761c77078d8d369c538a4bae3f70c538a430f7b5c52918a5523d523cb61f65b0fb9b2e02053b862948c53360d0d00262600ccb3304,0xa5de87a1e87a094a5c94a5d86c37a1e87a1e861b0d2e4a494a5de54bbca977a1e87a1e8795e87952e97ef4ba5ca25de54bbca97f5ba993761fade2bd0f43d0f43d115e8559b95f6e1d13796f2dcea5cb494969293a978af41bd92ef43d115e8f1fa5ea17967979642a5f8bc38abd78bc1e08fbc15f5557d5581a7d81a7d81a7d81a7d81a7d81a7de08fbc11f47d1f47d3ec0d81a7de09f7827de09f7827de09f7827d3fd29f4ff4a7de09f7827c52a6f047dbf1cfb27e2f14dff147e2f14fb714b8a4f0d4713a9f2d6065ac0cea7fd781bd93ef471f78f89f31fbc1bc8f0f13e4314f7209f4cbabda974aa62a980703caa5d7030fc9f0321c0c804fc27e9189a,0x2f43d0f43d0f43d0ab5555aabd0f43d0f41294b929])) (by decide +kernel))) (A (f8 n26d8_2 (G 2033 n26g (Y n26j 1278 4096 [0x17e1a9a644b3158c2b46d0abb8aada2b0688acdf020407e2c96db25b56df45b454573f3c57ce80c1d3f380c2b68560b08cc5688185528f87c940381cbc0f13c4315153b5c88d7ac3545473d646d0a28d7ad428bd646d951b27ad6545eb50b2a3648df446fa3d6f4157ad43d287a0001648d8d476a9191a3531a8ad04e30d4d0bb46ed1a165468d95ab5691b428a35eb50a2f5a346a1e5950a3e591df4a140efa468d44350fe2e2d0fd0feea50fc1561600a8b19417bc90fc650fd0fd058c3dd48c84319eca1fa1fb4c87e33a12131058a4173d85505cf95a0b2b196e336a8c898b8b1251c43a21c51c2fec26f81ead415028293ebddd6bd70ccad6ea6320a4b5e,0x258b37715cc2b00553df3f3e31b3f5ccc553fac6664a3e1f0f87c3e4a3e00feaefcbfd731b056bdaf1bcd722a8f7983a902e4556d0d7e22d4356d5b5de33668da6cbbd1776a79b66879c1b2ef435b68c1a305b39beb9ac3fd7ebf5b5b6066c8666a9b62c8678419e11847e1b3e9a8ef46c8aace4c551afc2a38b1669ef9eaf51b4d9836436cd157a0c26cfd5b398ab6d9fac2cc947c3e4a01fd797faf7535728f678eb9f4f446bf1a8e7e11ab39346c646d1b48d7746ee8dc532609a360d146977ab56a19b219b21b03404f40df425f992fcf7425e9a36768db48d82c3f346d19da37ddd3d28b53044ca290ea78d5e769da443dd0e868aea3836f7e8d7e16df4,0xf9651610e2e2c2184307c21f32689a268833171633bfb0860f843087c2708b353e138443f19d0ab84307c21f6421909917171517162b172b1595c5b78b38f17391716c7738bd1049d00c80c8746bde8937c0e28744fae1124ed937f517745cad906717a27d45843087171610c21f32689a26883645d9043086364d506c43fb2d0f6421843d0843087a1008f1b2286cf41b3d20d937b238f650a2e2d8ea717a27a740320321d1af7a278367828744ce362564d9f33d941b282c813b24ae7b28b55b5dda2e743ce0ef435b56d5b5b39beb996d5b6c3fd687f577fae68c38cf0832b353e11f804a5b56d197719050cf083399b22ab3b3157e1b7eb6ada3540b515,0x1087a138f6471c0484023384c3441e940d4ac20d841b04360a66bbaed322f70f0be9f2f8826d1a8b50d1d0791b23a06c5abe6d3e434746e39d1b4f91d037d11be83a7a0a8e9d54a3e969f3e81b91443474c8a23a5abb46ebe6d647a6450f419b219b21d2c8647419b219b2f44f71b1f8f419b219b2f436d3e681cf9f4366b1d2d3e5895466b1d16c7c9df4b4f96669d03be836dac8f2cb5ed7bcb25b56d5b435aa2746d3b86adab6ada1be88df45b56d94751f4b4efe81b9a886adab6dabb46ebbdacde99a87a0cd90cd92dab68cd90cd93f19e9ef64b6ada33643365e86dacccc53a3e86a51f0f87c3e1f251f00775dcefa5acccc13a077d397b59bcb2d7b5e,0xa0aa40322a4a13b56ba196e82dc332b055858028650fd058b416d5415f566320a4b5e4b5eb866562414d91365b8f71ecb0dac26f81d2582bba9ad09c7b2b57b36a86dabd0719b57436ae86d5d0b6414a905996adab9e332b414790645584b55ba0b2b05585802866ca2ec8650fc66d54144829b227a4641496bc96bd70ccaecb71ee3d961b584df03a4b05775356471ed5d0daba1b56d55482a3d84612d5b5654fa4a9f46e82c1384995a95a95aa1fe86d5d08d882f48ca552d792d7a08cc1f584613db2dc7b8f6586c56b85f4f49656b368d764e39c7b54674271ce397b069c7b238e022a0111e71ce3c10d953e92a75ea1be871e54b7012088387c31020ba1,0xbd4cc38f5ac8b479f8b20edd7272cf9f3e7541bd54a194328650ca194328650ca194328650c54545e7e7c5ca194328650b7555c6eaab9175c34c5ca194328650e7d733eb9151516d96cc5ca194328650e7e7e7e7ad0cf3eb9365722ab8dd545aa8bae4545bdb3db3db3db2aae2aae11faaae2aae2aae06f0de1bc37ca18a0de1bc3786f0de987570de1bc37ab86f0df16a7c5cc53e606f0de1bc37c5f92af16de6792dd5fc90de1bc3786f01e4e7f9316a7c5cc53e606f0de1bc378812da79f9eb3f34b69f933441e4c5f92af175fbafd86fe2ae1bebf75fbafdabd7eebf6afe4abf92969399e4abf92afe48c9c7e838cdaa1b6aaa4166364156adab9e332b,0x1341e827a31a209a283921a2867cf9f397d8bec78e9e3ae4e478ec43b249dd9242103421488d07ad3bc1baee7a31a20a44683cef69dcf1a0e8759e219e2853a90a14ea4e98dd31ba92314ea4e98dd31ba92314ea48d1a346cf9fa933f5267cf9f3e7cf9f3f5267ea4cf9f3e7cf9f3be1f0f8f84efe0f87c39393e1f0e4e5f09dfc1f0f871299ecc7978b31d72ba75cb3e77c3e33e7c5cec437c3e3ccf3a7c2773bf7e097177c3e12e2ea0e3d6b35a3cbc59a5974e96b72cfa6be29af99dc7c1ea40cf53f09dfc1ea40cf52e4e4f52e4f52e4e5f09dfc1ea40cf52e2333d9079f8b20eb95d3ae59f3bd4e77a9f33c43886e41d679d3e13b9d96fc26b7a90301a6b,0x13c020e86e8e83bb06ec183cdf5837149fd77ecbb03bf03bf176781d9b0efeb17fa7075c1d8c5c2758bc628f77396e15eb891ae24156f5c4faabd06141fd60f3313ce0feb0a0c59f0c613c5fea96c3fd7387d4b5dc9bd35535372c47b3d06e0b3c5cf62f06e8ef87c3e07be107a59e3d04f463d04f1eaa93c783bf03bf0b85c833b06760d019e4067a0dd72678f5a778369dcf463d07d9dfab5cf3054d6b9e77773c80d01973e5f22e419ef84b07be0f83cf87c1e7c69678f413d18f413d99c7e7b3077e077e09e27b83ae0eb86df3cdbe79c67479e5679d3adcdca7ad3bc1b4ee7a33960a57c2572bbbbb94b5b6f89fa6aa6a27cb0f01be13bf862e06c5dcb4b,0x172a1467673b09be0788702b6cbe05d75ab52fab5ab5814f26212f9a9a8485e5bd4bd4b21f52cbef3330fe04de954080589d02cb95c0ae95c0aba6f02ba565f2ca4caf372a17cb290be5fe8b02c2bcaf0b02c0b02c2bcaf0b02c0b02c389ce30e4e13c91956d1956c2c47b0b02c0b02c398cead9cd6756d68eab6d20ab63253ad4ad4ad4a4b52b529d3a74e4a534f06f8b8943f4750df0f8b899beb99f0f87159d0f350feb9ad1c1d9b0ee05c5cdbe1f01d9b0ecd877f41dfd46318e2f72f87c46318b84e91edc27596e0dc65c4fae662b9fd63330b3e1f1dd4c5feb8ba5c5ec3d0feb9b3850feb98b5a75f5a6a1da9a877f52c47b70f8f862f07f07c3e0f00,0x52be63cbc81bc4a0df31f9064190641906407a61e9990641906407575e7575f90641906407575e7575f95cae4190641904cbb2b95d79d53abaf19d78cebf20c8320c80675e33906bed6bf5f6b5e33af19d7fb76559d6777b745c8320c8320c822e400dd3bb43708aeb1f8c9dd7969d52d3aa775e1c5af8b9045c8320c801aa7afa846679190689ebdfa17e241e0f1251c2fe17e51d8443af8a17e0703d81d9cec2c330e0ab007bfbfbf9fee17eff0bf85fcd4d3fbf9385f13fcbdbf958f88f8be39f13f8888583fa4fe930dfd27f4a63faa7f6369d03fbf8c1fdfee7f6effc33fb1d5acf556b56b886ad67aab5ab5b005661c1560267a125194756b56a18eab5,0xa5c5e34b16b35a9623662d78325c5d2e2ef8f35fa6a1da9a877e6be5975c7dd6434118d0c6d048405a90d000b541210176434002ed046bb1ad5df7ac68c0243db77b683b6ef6ddedbbdb77b6ef6c85572155d02ae815602d2aed5a5580baab5b15600076fb218c0187271bd90a5a08c018327192d019aaaed5ab56acd4016b55ad8b662e03ced4aea577cedbab6080d10b7731002254f069e4a9e4a903c7903c7903c7903c7903c7903c7869e4a86a54f254f5a4aa552b692b8f20640f1e1b8f0dc786e3c371e1b8f0dc7e3ed63f1f6b1e1b8f0dc7abdb1f04f084a8474c362a56d1e6729a5629e492b6725418954834ee3cb481969033b8f0e2c7fa1bea5720,0x81c0faf6096de56de575cae4d4d6bd825f05e0bf22043e4248502e753a5581b546e2ac0dd28dfa931f98ffa9322a676ca8ea3ed80693f9018cc841fc02db1d07f0f84efe016dc93ac705fc277f00bd5742f4bbbaaeae64f57c31ff0c7fc31ff0c7fc31ff0c7fc31ff0c7fc20e659dcca173285ccb0732c1ccb3b996ec1ccb7d078f6bf32cee77f5be0942fd935306ccb1a942e36636d6ab4b9b38da8b5ccbefc3d83c5e0fcc7a5f04be1e63e0eec1be1f0f8d26585c59e92f87c6939aee92f87c6977735dcc7660ef5e1debdf0f80ef5e1debc3bd7877af0360c51771833e1f0f80360c58e718362ee306bae306cb71aff74977bccc3b3faa7ba4a5c5df0f8,0x52fa6a15a9a857e25c0c4331bcdc10ce0703823382180c434670434b1c10ddee12f1b17710684235d49c1a11093b4211c65d3991a12768423a12246e2d391a122ffa0844fa113e844fa113e844fa113e844fa113ff59093b9db5f555291923a83084e45291c691b542d48c6a1ea11eaaab2c83f60fc4fa4844909e27d0906aaced55235548d55835560d558d06aaced55e9834fc69dd8010a6e1530ae984b0ad984b6d807b36d9606d9600381e49025b795b795d72b9353524812f82f05f91021f273b98544ec0daa3715606c81b124281f5263f31ff526454ced99f9fdb00d27f203199052410a74425ab025fa12dc2a669096a484b096a4b6ca2db28fa07b3,0x1816058cfa29f4649926499264993eabde9926499264faaf7a6499264992e3139aa763577a79cc9324c9324c9324c93273e7cf9f3e7cf73fb9fdcfee7f9f3e7cf9f3e75739a34543a878e1546d1b48d15a368551b428a3456851152ed9d1a145ff411b6546c856ca8d951b2a36542ca8d97a8d8475061f9d1f51a94557f74184674528ad9ad1b542ed1335f48d41eafa4b2846a1e5925412a3e59237d11be85d7315f4152eb9fa51b5e96ad7a46a1e94237a11c8f656ad5070381c1ff46ac6ffce0707fd430ffce07038bcf0d0c2ffa015a5c2b4bb81c015a5c2b4b856970ad2feffcac94187a787dff92cb1c0e04b2c8d86d50b5863504b2c7aa433812cb3c,0x3cbbc1023c467847e03783cf1a397778e788cf1074b78a2f1a3ea7689ead4be132ef54ede233c416219bc6a9dbc42d1d8a26f1abd28b53094ca295fa91ba8bca0bca1aced3cd53a6aed3c63206dec76f3f21f91e347d1cebc1d65b9ea783b9678634ea7063283bc72fe0b7f2f37af44d3a32723f01a71e4ef0407679a7464e83a5a7514ef04080bdf39be079d0183e7e70193a327416179a74003270b7835bdcbc04bf5600fa072e51e028e5c6a04db006b7615bb795b4e31cc73a9c7596a70138ee5e5a74619264abcaf1926499264abcaf1926499264b8ccd66a66438ea2d4a7324d9926499264c61b8c37186e30dabc6ca461bb9f9bb9fdcfee7f73f81605,0x733b54feb9bc1e0f07d5cbf5cdf8eb0ff5a1c6417d73316cfeb19985bc1e06349f2ff5e5d2f2ff57eae51f7d734f217f78be3a9dee5c77fe0f017f78bdca5fde2fcd2c94fa9bef25f5964de6824e4ea276ec6ba95b2b6599372a72f3ce6f4e47bcc9cecd3809c8f79ae5397e6702e5388365e5f818f97f88c7e0f01e8d048fc0704791f0561e09cabd5382b0ee5f0518d05074b82a3060beb0599da6705f5cde0fafd5f1d61feaaf4146828231f82faabd061417d60b3314ce0beb0b30b7818ce7cbfd52fd5fa8fbea36d0c5e505ebbd3a18a0bfbc5fdecb72e914faf750535056fa70b7c127102273c6ec2cc9af34d1edd9668f772bf13b920d9645de397a70,0x2f0bd134071604cf3c2f74f53c1e78d4f0472391cf35ecdcb80cf397c1e0f046f04138ff33b94dc7f9aeb96d66d2ed5d3dcbf83c1e082cce3fcdf55c7ee54bcbf812f2e3eb598bfbc5fde2f3c5ee5f0780bcf17e62f71f9e71f97e6824ebc7273a14dca9d80cf2715b2b65653cc9cbdb3809d993a027106cbcbcaa3c1c45e79af34ce23c3564cd180cf3c1c46e699a3019e388f0e4941db67a9e0e23925076c9c038974d16a86976ae9ea0f14353c7925081e4980dc90d16ad5078283c50710a0f1c434141e28a05078a2878e48badc90f2eb78b7bc5bfc92de9de491a31a1c9285bd7b2742df40edbe81db791c8e51f13c10561dcabd73b0ee5f0783c105f5,0x149fe9403975d028807143c2afedecb7378b7a7623adecb534eb7c6345bcd11adf1a3508d42df4235bca266513328030180d3b9d8180d3b9d8180d1ad5a8de67cf9f3e7cf9e21b939393939393939074e40f593a873f1cf8e0e5d7768da5dd8c1c44a8da5dd0e150ce33fe33c48cff789a5bfe35dd64bb2750e5feee872ead8b63fdfeffbb18a7e6e64be1329f9fb9dbf5ef9fb9ef58d774bbb1a33fdff1afafafa3462edc1a65d985c0678c2fc46330abd538230b74f5a3da5daba78f31fc43df13531985aa93c5d4aa930a5873aa93deb19ed5eb1ff90f554ff92d5a3cc6798cf10240985cb31985633cc6798eaa4f554b19e74b9976f180cf3c31e8ec680e,0x2760ce9e833c80e0d01d7920d08d7d31f2211c145c0e0a2e0ce837e30f3ceaeb970da77a175df0afdcdcb412b812b96d3bc077489cb02ecdf868617fcdf426f80bdb39be036fbd50afc0afcd3513d4d44f13c4f7459cb0e0eb83ae0e9ec5cf36fb86dfef7006424ed092c034b1cac92776490840d086e9a30da77a175df0bfcd140d169de83ba4468a174d1868617f9a281a282f64cd140e8759f3e7cf9e21c19d7144ed13ae478e9e3ae510e1eaf09cbf335f89a73c1a0bb784e344de9debc5afe8310cf57af095396eb4185e7012a75d34062b7c213446a0f14353c2750809c68a11a83d5b7daa12ca11a83c144038a138a201c506828807142543c2899aeb,0x658e01670587c39c203b986c3c0c3030c070381dcc3030bb34e05cbd5b9d200acd85702cb0db81c0159b0acde9a857f4a6a15fd057f415fd46318cb2e5c0e08c63147bc5dc7d5c274e13aef706dc0849641a11c0e00a4a23e4a306d5336009c1abd878c829285d0a4c2af508507dfb8380ee41e185069520f2cd52c1696587ce0ee587c3430d08381860ddc7659dcbd5bb3b02bf02bf27678159b0afea59a6a6d4d4dfd383ae0ec62e13a9623de2ff5b98c7bdc51837079cb07c92c836009a110884a28483ba5de1b4ef42ebbe15fd997743d9dfab5cb91becb5cbbb4efa9dd222ef55d2ef0d0c2ff2ee8177a97ba65dea40680c2bf02bf3e45cf9170b85c83,0x1c2af0085866af8da1bb9c6e185434a3d2577a2ef45de86ef43fa8fb09ec27b0d0f0d0ec3fd5b0ff57c7587fadd94b7fed7fec6ca5f6bf8357f06aca4039a9ae35562de55f1b412dea090dee18db9ce2b9f35ef55aae42018b780390cb7a77218d21017643867721f64321f4a2c83abeca290d17790ea46c84f61909772bcbbd4be132ef53ff6bff6f6f6f69e769e3f3f3f2adf9564b5325a9c84ec84e952485fa805bcfd507908063d2ac03f3bdda5f7e701a8235000bb41840d40947a4b4145de8200fa80f61a09bfeacdf017be737c000fb47aed00c686af7bdef755def7bd01da03a30a083700523464d8066148e070466115fc07730c6404b2cdbacb1dc,0x53df3f3c594ca65329b873229c8a5532994ca6533750c2994ca68ca653412318825acd1a46d48c6cca6532994c6208a67fc8c112a98764112a994ca65346532994ca671e9c8e6917fe6268213411226f245226f332994ca653133324d189a449b34108f4982463b31d236109c89d234522ab174c558c46efb323cc472246f7bcbcbd9f8f5198657f437730c650d28063d0f4940377a1bbd0c7a1ebea3e77c343c3431e87ab0ff570d87c3f577fc7587fad0c9c1fc1abf990c1a8070943d0f493f9bc293f9bb07f777f053fe17fb0e36818127417b8725ef7bdef7bc6342d6e68338b0dcd005ad03bd005ad061a0f35180f4fc01ecfdf87a1e95ec31b8d01778d,0x3a17ce81e74185eac2172fb76798d0d70f8f4071fc3859d0b3ad1b47c3cca808c02fdd2637f995bcc173f7497c3e3ba8c613c5df119f1a4c660a9e936b3468d6a588d99f0f8d2733ff494b8b96bc192be1f119f0f871f9c6cd19ff983bd7877afd350efcd7a9a877e6bdf0f80ef5e1debc3bd7877af718338c19f0971796384af87c387c38c19c60d8be0ce306cb71aff68d7966b21d1f730f87c3e1f0f87d687c3e77a2ef447c3e4a3e00ddd28f87c3e1f5a1f0fa8e6a39928fb97cc947c3e1f0fa30f87c3e1f0fb4e88f9ddff98678419e135ef28ebde661f3fec7c3e1f0f865dc6688cd119ccd91560898abd5331d156119d13a2ab6adb4455dc5730ad115,0x1c1b633bd25def49cd7749c33bd27dd2749f4a24a51250175145a4d12639e924c132ed5f65de939b0e925100ba80557dbb44d6a75e4533d7ebf5fda79da7904fad04c1a0983145d5f6e0eb83ae0e80a548e3d826f2cc31f6139fb9bc1e06349b19cf97f046f0413952272a5e5feab952f83c11bc1e082ccffcc97971f664be0f046f0781cb9a372e5fde2fef4b3e77a59f33783c05fde2f7297f78bf341273094d3931d98ea730bce01d4edd856f5bc56dca9d37a7664e809c41b2f2e029bd93505b80b7177085b80b71e85c1fab133d5c3a5e1d2f0e960fcee1d01997872259cdf2fb9bc2e8913cc2fce])) (by decide +kernel)) (A (f8 n26d8_3 (G 2033 n26g (Y n26j 1278 4096 [0x2ffa2906f94520df1f21baec025038364a610364a0d7c86d10da21b457266f93a8d61f9d13a8d0ddd0364a46b074e4aa28d7ca3752368a348e4723c6536a4052f0e80a5e1d0140501b5aa361b58636a544630a840501d0aa84bc3a0297875446d5c3c65420280b904f0eac2ffd491cf985239f351caa0e55080a02731d9cc639c273a931ba8e85b0f4f09d0b5405ffca868da368da38c16efd30bd417842c8ea30a3b5374bbc369df35d77c2c2b32ef37aa3fab5d2ad74ab5d6b9e5af0499fc128c128da6fb3b976ee9137d8bbbadf6c39b0bfc98e7996bad75ae796bad71f69d5497507da755296bd2d7fc8b9f22e3a74f062b79e0cb8b340656d34061833cf,0x1d5c3ea8da98e36ad5198da2d4ff688bbd51b524c7e659263f3510240b4596636898f2cc65db1e598f5545f51d786219ea3af0d48c6f0c5137863689e183e6d1176f05dbc6a78d4f05373daf968d3be476a4a16ade61b9a50b83f805b13ce0fe16b5468d6986a71b57c277f00b8cf2b30bd0bf03b32f0f06760fe11a0e77f00bd4ff0b7219c6d519ffa92f8798f4be1e63fe18ff863fe18ff863fe18ff863fe18ff863e77b199676d7e6583f84cb3b9942e650b9960e65839960e6583997a60f1f6ad3e591cf94b25590e8a592a81c1b25156db3255a7ced4be6ebe4ed836d06be6d3e4364aa2f992b4286c6a3c3d18cf90d8daa8c60d92b551928bd2745f2f9,0x13b72028b00be80b3b015294402a5289294518a3c64eec3c1e70839d80a02c628f193bfac1bb9073b0140571b9ace4e5bc40919da786fb4f233c36b53da7d114cfb4fa288d80a02f686fb437da1bed0dc6383b7251383b73efd6f405b901405016318c6318c4a3836e362e20c0583f38a201405016d2d6ce333fced3d1ce33bacfce9df9c0280b75cb27199daed75232fb4fce9df9c0280ae353d470b7a9c16a6316a7b4f0d914cfb4f0a786fb4faed3e8a2360280bda1bed0df686fb43719f59c79c9d1449d00b725100a02c6318c631894706e346d5fbfd495a218fb104d2b45f118da26299c134533f63ba5dad72ee36a638c5d977198da22ed2268b42b1da,0xe1b90b8c0b3016d1cfeda368da368dcce616f0130b47b0bc216475185cec6e67602cec05ce0754b0ed013ce0f573b0eeed38c51e3005015dc72d9fd70c9dc62c9fd57de718a3c600a02b8e4d6766c0934ea2d4c62d4f69f44533ed0a14fa8ced3ebb42919f4511b01405ed0df686fb437da1b8cface231c274e13a016e405014058c6318c63128e0da5e1d4d18c2022c80fa80b3d5dc4052a0280a5e1e31478cce0ee587c2ee61b0eee20280abd18c70f191a33dd0bea0280bb987eb85da67f58c398ece55e48e4de148e4dd870fd280a02731d9cc767384e6c2302cc05b63b38ae42f38b0dc85b4706d1b46d1b46e6530b77f985a3d85e10b23a8c12945b1,0x1479d72cf9e2db3c5b67cf9f3e7cf9f3b93945b3945b393923dc91ee4e4e510dc9cbd26a4d672709a93526a4d672709a93526a4d5c8a79ecc6d301613537344d4d93526a4d49acd4d4d4d46318935b926a4d49a9358c6318c631dbc6ee4da5b9030180d3b9d8180d3b9d8180d76d5d724f33e7cf9f3e7cf10dc9c9c9c9c9c9c83a7271e738036c7ce9df9c060379d3bf380c0671d9ad5181679d4cf9f63e67cf9f3e7727272d8ec4eb939393939074e5f5531867abb88098407383b961f0bb986c3bb918a3c620280c66858c57bea6230c4620280bb987eb85daa7f548c24726f0a47251dc376118731d9cabdc39840501398ece63b39c27361d8ece2b90bce2,0x26ee4da5b9bb08c6af4496d752be892da125b18f52dad2551e95ba9547a561424b64acd4b6f6142bb0a125b6a4aa5b5d4aa552b4a4aa473e63d239f31e738f39c7a5b63ce52d8e71e738f39c79ce3e7676659d9d997d997d9952da650b4b6839960e65839960e6523ae3e65c7b4732fb04e3fc3ba95f6093ae75cebbb3ae09326c12d2551f32ea551f3275ceb8270d2b04f453ae75dd9d73ae64c4aa5664c4b5e96bd21ad7a435aff453ae75ebd2d7a5af4b5f04c19c60c063b83018ee0d3ae75b8c19c60ce30671836ded7e0daf4b83384245b01a2d9093b4245b01a2dbd424ee77ea13d145b0180de8a2d91e8f47a3cb51e8f47a1276848b60345b23d1e8f,0x161f6f9dbe23fb5576aafb7b55707b5bf6ac7eddb1433d0a1142341433d0a1143a2688c733e64d104cf425218a1142c793143a21d010ed126f81c193442f9e8bc6ea2846828450f7bbd1d4ef77a6a6b52cbef222120d21216e124cc3f9e9bd2a9e93b6e569d74ae7aae9bcf574af6cded9b65d9e89b66f6cdc59b628450cf428450cf428450e89a231c4f99344f67af4e8142284e8087688bacc4064d11acdb28142285ac5de9b5862189a9651792dc2484979849092f28f47b584754d65bdacb7c182d65f376b20c1310c465c9e886218916147b3acc4c313275ceb3040c109d73ae61021326a6bd11bf453ae759b9a9a9a8c631f45733ae75c6318c6318ede,0x66c10578af15e2be09000410578af15e2be64001320995820afb8578af15e2be65d95cae572bec132b76ef60914578af15e2bc57c515e2cb3bb43708ae0e2b8edc5b716dc76eb1fa51457c515e2bc57a74e2bc578af15e2bd24e9d3a74e9c3926931b24fae9292903f5ec483c1e24e8d7bd7b3a3440648af5ec0e07e64087732688c733e64d11fc1e0f7f9baebdc57af7af735340d41a990c1a8353e27f117197b8ae5ecad2f642c00f360f36c3079b079b980f540fa007f7d05c0f6e0f58e0fd7bd7bf41e0ff4e8d7bd7b3a344064edf3b7ce64087732688c713e64d13b7b41fdbaf7af7dbe76f9dbdbd8deded3e2ed1115a5ee5ec452f72f6220069edf3b7c,0x4a0bca2de419acdd96f2f282f28967c7e25d690db2caeb2b656cadb1a839cac8933cc656cad95b63b7bc5bcad95b507396dec873345bd8d78b33e1ce8b195b2b656eeb96d664165abb46debc599f0a742dfeb1af1666639eaf58d2f2fe0f025e5feadd729db7af1666619d03b6f1f5acc5e505e5056cad979417946eccb20c5056cad979417944b3e2f12eb486d96575c23931e9cc28472959a730a11cea007295d4012bedd8508e75254e6ea552a9510954aea4aea16899cc2842cf3f629c88d5752b14e7c4ad9c9506257c4a9d4a96ea2d4a9dd563f39850857fa73e9cfa7272727273e9cfa7308e611cfa72eb1c823cdd639d5bf4578af15e2bc578af824c,0x72c2f8be56a56ac9b3384995af497e5929652966097c1f72d96f6ca92d25d94ea4ad70be9f71cad752ef22fde5ac810d65bc96468b7164582f97de62c8b2058c7161445840aa2051f16459058f94dbf94b214d8edf16729205b903062c8b3862064c988387e903e9463ef426384c7058e0a665f97d3307fc3c2fa7d7620815e6125e62c288b0811aef4dac634d48c700b22ce0a01636a4d55a90f31c0330ed5591e67a0163b7bc5be01b7a740330ed56dec8d3345bd8da9321a928b1c02fc590f8d3a300ddd56d64325ced5da36f7e2c87c59d0b7fac7f1323e26af58e6b805f8b219aa7026b8056cd54edbdf8b2199e740edbed5ac82f282f28804a0be012f,0xcbcc6e148ec73c440b224d8de1baabaa9b903c481e074bcf03d08f103c0e7b654e165e6397b2d73d8c813cc65f16372178bec62faa8161feda2f8bf965f2b813244cbd3b7c82fb7814af6d17c5fb005327cc15617542f25fa52ca52cdc5f2b13b6896e24b496cf934964bfb29d4d84df03dc70517ea5c0b6e042fc092284bf372ccd5e62c2817cb62fb18bedc85e2fde45fbc8bf79db5540b0fc5f17f2cbe5702645997a76585fdb5bc0a562f8bf600a64e982ac04eda27a4bcfb6694b294b3717cadb892d25b3dcd259f64eca7536137c0f71c145e51b6505fa965e2fc092287d93372ccd144582fde45fbc8be2faa8123f2d9617c5fe536fe536f6f028396,0x34a70b2f4bd2f6de21cfdbcf8acf70b96b2f4bdb6975ae3e94d2ebb6de94aab95d2a6eaab92f4bd2f22bceb99f5c13b75c4ba89dbc5fa2fce9447e47e47e97523f23f4579d733eb8f6caab9b7b6edd2a2a94e17ff72f4bd0596b9f9ebd53cb5ae25d60ab95c4bac157378a66f16f14cde297a954a70bb6e16e1db72f4bdb78873e7ac439fb7885c2b7555d2a6fb68ed3dbae3294f6e0bcf505f6eb982cdb82fb72f39305e736eb905e727aae417db23f82ef6cab6e08f4f5b6edc1385db4be2c55029904785fbc8bf7917c5fd545fcb2f45fc0991e65e9cde048bf3d05c55eeabf117c5f3d0245f9d49e6e5c7572fd4b816d97c08f17ccde26354c678812065e,0xfaf8faeeac78dd588df5d06ffaf8fae8fad6cf5ad802876c8ba02c8e3eb76458ddf5f158b2ecbb2f75975887b70eeb758b0eefadbfaeed165d9765d62fb3bd637d760f7ddf5c1f5a0b2ed85bacbb2fdede87b45d76d68bb6c88202ba028370621886218ddbb6a214f7ddeb58fad622cb2ecbdd65d97f5b7f5d1f5d85efba30f5ad802bb6c8ba02ba66f14c70b9b7a97ae1d2f67c567ede21cfdb70b96b2f4bcde0baaae574a9baaae6dc17ae32a4e0bedcbd2f4bc8af3ae67d71bd41782e276eb905c4ed91f91f91fc1723f23f4579d733eb8f6caab90514deb6f6ddb70a10797a5e82cb5cfcf5eb9e5ad720bc1572b905e0ab8e177891f325e97844bce173,0x58e662ca7b32ecb906190b0b61461f8eb0b765655c2cb2fc5970cbc45965d9765db8d7344c8010beae986006b6e359da86521c6ba0cac32035b2ecbb2f046bb0be0e83df6146bef1aec2f838601946b166c2b2ecbf7b7a1f2ac9837656541b27ceb64e572845d648621886394188635d65100a7beeba35ada889744463898d61946bdb511193a6220651ac598e465d9720c32022585183e3ac2dd9475eeba195628f5f58b237eefac591be1956237d93a6220df6fc6efadbfaeed158865e3778ac417e7755b3882fefaec15b3d707d6c973ba7c53bab18f72a4588df8f72a41bf751fbb0ed91040574050722d19022d1254c887692a5d876a209320a93211f,0x89e0f60f6278704cbf43304626def330bc4f2f13f30cc330cc0bc4f2f13c4ff3613c4f28278054cbfe813fa62f0e213cbf302f13c4a3646c8d84ce4e23646c8d91b23646d39388d98646c8d91b236cf8acf9c9c46c8d91b6523646c42e5570539f74e4e236308d91b23646c4228828f9f9ea3dca3dd3378a637e2aab97ca9bf1ae6da2cceb88b33e3b72f4bd2f4bd2f4bc225ecf8acfdbc439fb75c47eb92f4bdc51fdbae08db7b6555c23f23f23f23f4579d733eb88ad38a4569ededbb75c47eb92f4bd0596b9f9e5d4cb5ae721c157032b2ede4c88574dc832ecbb2fdf617bec28b36159765fbdbd0f957655c1886218e506218d75944029efbb30fcecc9f3,0x39d1e6f9d30ed1e61c63dbaf75b7b479bb8fcf36f819b7d213d213d21a13d21a13f75eeb484f484f6dfdbc2789e95b7d213d6209f4a63a532c4e94409a4f319e349e34c2c2e42c2e42c2e42c2e42c2e42c2e23ecb88fc8a51a44ea6c716954ac86749d2a2e478fcb9eb1fa7b30c83a5c2d8585b0b0e9718d1f63e391c7238e471c82e42c8585c498e7d9097173b218cb8c65c632e319718cb8c65c2e74970b9d25c11b9b1f85cb3663f0b8c65c632e6619866198661984c99326661986619803d89e0f627e61986619803d89e0f627fb3264c6769ccf6645cc330cc330cc22e61e3f13e2e611730cc3303a279683d9683d9d13dbe437c8cc330cc3306f31bcc,0x4b5516aa3aabb7c037edf2be57caf95f6ea9baaa1e8737b37bcaa7a1be855274e57caf95f2be9d3a74e9c3926968ba4fae95c124e57f58dd6a3a8fbaf75c6318ac4b9dd7bae318c5b986e6375eeb6ff56ff5b97118cd4d2c437baf75cd4d5cedefa4b7334b10dda8460bb58826d68f2c41368426c63d136f6142b50a109b176784da767501cecea03f501fa80c4d901f6c136834070680dbf1b479bf18c7a1421363dc44db8da3dc6aa4f2039da034be5e1712f9785cf9173e45c1362e7c84dbe45cf917101860ccb85c0c09a03f9173e45cf73a3020b47bdceb75eebdd76b75e74203d9d2c4dd7baed6ebdd79d36fb86df031d6df031d6dfdd7badc36fb86df,0xfc70a10774fd8bf1a9e615e2fc708affa1d13f8e11d572d572d573aaf0a17c6038fc7c55f8abf101c4079c750afe71c895fe3f7e3f7e3f8fe3f8fe3f7e3f7e385f1faeb7c6fb575be31dff7e3f7e3f46b8d71ae35c6b8d7cea64cce86b8d71ae35f3a9bfbf3a1ae35c6b8d7993264cf73a9932d4cf73a8a35c6b8d71ae35e28d70e09a5146bc51ae35c6b9d985b30b661d999d1e6f9d0d71ae35c6bb798de650f43f8fdbe86606f4dbde66274e35c6b8d71ae9d3a74e9ec7e95c12d88968ba49c6ba457caf95f2be57caff6fc576f95f2be57d515f2bfdbf9fdfdbe57caf95f2bf1515ef6fc51855ef6fc52be57caf95f2bf14afc52be57caf8744d28a57ceaa,0xcee77ea112cb1c0e04b2cbb86d50bb8541d41c9c9c0e07272bb8b9d424ed08e0705dc3430be14e81d7aa75caeb93967cee07067cfa6be67535f33cb0ec43703833e7d8ec763b165f9fbb1d8ec6142d8ec763b1d8ec762e5b1d8ec7627763b17272850b63b1d8ec5c8e7af565e9b214ceb907482d3cfb1d8ec7639f3ec4ea0acceec763b1d8f99e745e8c2f5ec25e8d27be5ec25e8bbaf27c8d278f1a43be7f285083ba7ec5f9528d368f45f90704fe50a10d7f4e9e2d34969e3a69f612f47b8fcb89ee27b89ee27bce33e3de71738f7c97a5ebe5f2f97c97a5ebd5ebd75be47b575be40a135e97af617c663df8fd84af0be353fe3850be361007c6a7a9e1df3,0xb93935ab935ab9395d72424ed08d6a066b5bb234245f16740eb9395d7272cf9dad73b5ae7cf9f3e7ce1d393967cf754dea0297874052f0e80a0280daa3770ddc2a0ea30a120280cececcb3b3b32fb32fb32b46d1b46d1c1ccb0732fba17d857614240501bb868e17c39d19967732a473e63d239f31e738f39c7a02809ce3ce71ed1c191d71ed1b46d1b46738f39c78f43d0f5ebf17970eee1f5f928063d0f494037ea2eefc3d0f5747ceefcab90aaef7bdef7bdddeb74eaaeee13aaba2ab7755bf1ec2fc3d0f577eae1bb86ebba0b2d5da2ab3d8556ffdaffda3d0f493ff9da93ff9daffdaffdb7bf7f9af6def7bdef7bbff6bff6b81c0e0424ed08e0707a84,0x1b5a6a6ae76f7d25b99a9af6086246ec8fb04b5ad6b5aedad04a262096a8dd91bb2330ea36b5ad04c19c60c063b83018ee0d6b5ace306718341246460935dad6b5db5ad6bb234645f1a747060360c96be6bd7a435af486b5f6b5ac96bd2d7e0db7b5faf4b8325af4b5fb3f7e02ecd13e340bfafdb3f91bb23ebf4d605eeeab648cd605df9f2f97e02f45f205eeda7cbf2ae42ab02eaba002eb5f3ba75577644eaae8aadf2ab7e91917e02e7a440bad9237646ebe592e76aed1559e9155bff6bff6817ed7f02e93ff9da93ff9daffdaffdaabf35ededbdd56ffdaffdae108d6a066b5424ed08d6a066b52d424ee77ea126b6b50301a6b6b5bb236a85d9198750,0xcd3fbff6ac7e1845c308b86e19bbfb74efe9dfc03f9a7d652ca7db2c3686d6554fefe8f2b5b8e2a5562a557a7e9eddfdfe09c24cea4e12656ac9b3384995a9f108b861176f68d0d3fbf95963ac7e19fc44b1d63b374df963f6ac7f5f9fbd6efcde13f427e00fdc34cbdd45ee18bcfe17953f3f23f875df7bf0a9558a965e9bf2ad638a9d3f4f6efcfd078707fc3e1b264c41c37f7f114bd88963f6ac71a1a7e7ef6d68c51e32d6b5a318c66bb9b5ad68c6318c51e32d6b59c966a40cdb36489dcb88c529a9ae30dcd66ed6b5a6a6ae76f7d25b99a9af6d68c51e32d6b5a318c66bb9b5ad68c6318c51e32d6b59c9263c8cd136459dcb88c529a9ae30dcd66ed6,0x78c8980f1c07883f8aae20f9f718f20ff9ff160bc701c041e8f83cb789de25bc4ef1c0701578a576e0fe2c30791c6e0883cdf6de63c701c078b747e446509aba3edf8b7e20f47c1e971f38a5c7ce380e02af14afc317b18303cc5ef8b0f8bfac7c7abff0cfdc3377f6e9dfd3bf907fb013c6d809b2c3686d6554fea9fdfc83fccb0b8fdeffdefefecdb37fa024a9f0c0703b77f6efefe41feeb03a9b0b064f982ac1fcf89fdfc1efeffc34d4d3fbf88963f6f0c56e19fb86c7abff0c22e1845c30884f1b6025bbfb74efe9dfc83fd85961b436b2aa7f7f996171fbdffbdfdfd9a26ff40ca7860381dbbfbfdd607536160c9d305583ff683fb5fcf89ff869a,0x68e2911475561aa61eaaaa8aaf63ba3e8bd68975702eae05d5c0ba2eb1f81154c553302565ded592e95f4fd3c81cca40e65edf0fc9f6fd1edfa2de0b7834688d0d5678dab38131e5d51a3adc07010630e2c8980e02cf33])) (by decide +kernel)) (f8 n26d8_4 (G 2033 n26g (Y n26j 1278 4096 [0xe85559d6759d672a6ea9bc550f43c588a31692af1524abc556759d6759d15159f9e306099e7d161d1b92a2694f38b4a79c5e572b17729f83c3f760ea837b74a59c543eaa1f55045608adc954adc94938294738395c1ee87eec1d55c329519a3468dc954add4707cfa23271fa4652a96bc96bd70cddeb668fafbf19b57436ae86d5d0dab6aabdc75482ccb8f6586d65b555f3c660a0ac4a19152d68716b439ba0b06ca92ecb71f22d5a344650fd058b191a1a19b5465056c8cc5fb7257d06a98c8354df5df5f56197d7b9f5d524ccc652626faefaefefaefaeab3c660a0acc931915b92a95b925a63292b382fae5efaefaf73ebaab8652527af6bd95415f5d05,0x2c0e2d6076d7639e220598e6c6f1744fab2e75cc7c481823435d843d8d0fdaf96c640dd3e4835228950d4835253c041fd86808ae0260f17078b0f86e0f67305064790d8a0112a5ac0e2d60711c34c1c023314c351b746a2b3915c1bc404834688d0d00983c3e1b0fd06cf0d01288214ee9a68dcaae8aa371a6ef78f9bc12d49096a484b0965c98fc100f6704a304a2a91ea91fa7e9f0b101c2c406de0b783ea01a4fd498fa404bae570686bd40319fa931f2e04be0bc163cc5cf9560eab1c8bb3aceb3aceb3aceb3ace8b6759d6745b3a2e2a2eceb3a2d9c0c6f16ceb3aceb3ace8bcfef8b2d5475516aa3aaaceb3aceb3a2a2a2f559d169c738bbcaa4e29b7,0x391645314f99472c0516149c0bb2b95d421f4f6d0fa7b795caeddc2047610fcaec5d8bbb087b36ee151f326762621f33b1053a0a75d9614a1e4e0f5ac1caf62e43eeec17f78bfbd766fe0aecb613997c59d25f5754a594a59b8beef76df45fbc8bf7917c5f67b9c10bf9092d54091f653a9b2a4bd545fcb2f830266a997a716b438b5a1cde0506cb71eca92f205f2fd4b816d978d0d17c0a08bf6fdba0bdfa0bfe8d89b119ea705b13562fd8976c4435997a1a4d1fb11e5d89b1266c4cb2f8302665997a75d9614a194cbd0c6707620cec4d8976c42fb1fcb32ce54be0576a126348a2bb31a4c6908d4c640903d88bd88a87b1f631c239ea3cfe631ab9028f2d,0x62f5945dd81d582d9b4795515aaaad54eae0c75706d3f4f6f05bc1777d651eb28d128df6b651dfd7ebfe3f3e3f28d1ba36f517762e0476dce739ce739ce739ce73a2b9ce739d15cedb34b9db693f3db55ae4de9dd79b9ce739ce73b6e067ed96dc76e2db8edce739ce739d9f159fb795db8ae74fae8ae739ce739ce739ce76572b95caedd2a95b695de5c95de5ce739ce739c698a34c0cbcfcf6159c0cae56e88b9f5d83dc08c5e459164591645916459145c8b22c8a2e4517912bc5e86e4df9dc22b90da717916459164516a7c596dc76e2db8edd9164591645314f9917958b8b916a2e8b916459164591645914cbb2b95cae562d4f8b4aef2e4aef2ec8b22,0x2954a0986b655008ae1bf1bf255cc355c8e1a60e0119ae61a8d574aa555f88090510a6c6721b901aa7808906a41aa7868080237911b8301914180c064506030180c060301967378a0c0603228301ea8180f06030180c2d6e75b96b73adc1e3007830180c064545247cdbc5060301914180f6ecbf07830180c0630d8691b36519aa61b0d86937f1ba4dfc6e0fe378d07830180c0645450c060c333ef61b0f5efb56e696f71eb9b9e6f71a6ef78fded7da048b40916812810f5026380b33f5016273262ba3d5d1e757063ab8369fa7b782de0d025025021ea04a049930a33dad941427afd7fcbcf97850a6bcf6add5dbddaadcdf556f72bddeded68faeee2bbb,0x2a7e0f178397ee2e1f87ece60a0c8f316955517164154599d72675cc5dd4e7c5c5dd4e7c5dd4e0f746a2b39145dc958b8bbb2a2c27f95353516d9a31716d96cc5b67076cb662a1f95cae57576046aec21e87a1fb7c55d1fb732953264c9e2789e27811b5f2c46dc1e3076ee1176558f2cc79611a6504236bb104fc63106b10390c705d863ec084b5824b56382572051e8873787c98f5563daec73c440b364d8de04658f6662389030510a61a72c790c640a4c693188d4c640c587f2b95caabe0ea7e0f0fc3f0faa57e316a95d545c518391a60e46aba552aaf17078c18bb92b76554f0d4a86d1574aa555e8abd1c1e8d1f0355cd60115c35b38386e0eae9413,0x18b578a8b87e1f2dcf3a952d4a9da0d177539f170fc3e958a4add117a8bab295c8ae8bcaa56e8b87e1f09fa570755957256e4adc951f12a9257ca3166ecd9a25fb8bc1d3921f87d2b1495a341b3f3ec8741ae4aa56e547b554afd6759d675807554c1755b36f8e3cf0355dbeaf15dbfd67585a671d365a671d360703f59d601c0ede8c1d55beab068f6ff4d1edfeb3acd562b559be0728fe37da9bb2fc63be6fe3faf8fe9dd9beb3acf8dddfc7f453ea05f8cdfc66f5176a35176a10f1023b1b7d8ec5b687a1f8e11cf51e7fb730c13d4c306d99d72675cede21cb9eb10e5ede21ec5d13eacb9db77654f57656dcd4d6dedb3d6dbb705d8db67d74fa7d74fa1f,0x901264816648169f73ed89f73ed8dc6d5bdccbfca48a9dc2539a640484fe0bb294c27f05ce63b398efe5c17e5c1547bb5170843d0f43d0fc736c8e4cf50c0f3f99b732652a66da1e8796e59ddae5b96776bede21cbdb43d0f99e6d9732e8db9f5d59ca73aedbca88bb6d0f43e65c43b014852941789fd34a0bc63e9ededbb687a1f30c105320b6be5e58c7f6bdd95059504c9dd756fadf5beb7d55147d155451f460947a608b7d6f9699c74d9699c74d81c0eb7d6f81c0f7436c31f9cd668824cee826568dd045beb7e8dd46e9be0728ce411e66eca73ab66ce7e8e7e9d11b5beb7ce4d9cfd5dfaba6ce4d9cba2ba7d72bc3f0fc3f0fd9ca982a5418aa3cc5aa,0x187e2c3f0fc5c1d545908a8bb39530557062a8f3170fc3f177539f16672bdcd0633b3ee55f07a0d0fc3f9f159f1706eca83177445ea2eac88c8ae87e1f13d990c1d5655c14e7dd170f2d96cb1d4e2d25736d31349b26d5f07ce487e1f211441b341b3f3cab741aeca6cdd15dd9ed7c37d66b7acf7ace957eb22f59d645776ab81988ae0607554c155ecdbe38f3ef59d601c0e85ee4da17b936eecdf59d601c0fc0d47e06dd5eee96fd372bf59d60884e28442737c0ff1f86fe3f0d947f1bed4dd97e31df36eecdf59d67c6eefe3fa29f502fc66fe33647262754e7d36b703018cbfec1832b8fa764f8fa192454e0c86d69da0ca0c84a744d50daaa980c300dacc,0x89ece0be0b04f6705ce63b398efe5c17e5c14c41928f17b1a883721fad43c421e240210f8a87a1f17b1b68f986047ede39b647267a94a79fcc43d0fdbc4397b66708b9dae6765dc88ec6d743d0f99e6d97336e0dd95076ee8db9f5d5910e75c87a1f32e21d80a429dbdb76d2106ccc92823623b08ca87a1f30c105320b6be5e5b14cf6bdd95057457440993f0dadfd6adff56ff4885bf156fadf8ae89b61030db15089960aac26085beb7c0e0742f726d0bdc9b7446d6fadf0381db641bac20b6cba3d31f9cd66c0126772df5bf617585d37c0e73e1b39f0d9467208f3376539d5b36e88dadf5be726ce7e8a7d40a726ce5d145c1e7d06e87f5b0fabc3ed0757,0x341a1f87f3e2b3ee88bd45d59cac8ae8bcae55d170fc3e13f2183aacab829cfb926c9b6819a4d936c7b38b1646cb658ee71783cefe1f87c845106cd06cfcf62a9d06bb29b371b3da9be9e9eb3a7ac03aaa60a62cdbe38f3c0d57033115c0faceb10bdc9b42f726c0e077766faceb00e076ee553ba8c9bb3bcee6559f0351f81f59d60a6ce28536737c0e51fc6fb53765f8c77cdfc7f5f1fd3bb37d6759f1bbbf8fe8a7d40bf19bf8cd904ec991c989d539f4dadc0c0632ffb09df311ea2192453b46fa764ed9a73ce0c84c194900dad3b7a94ed4edea094e89892138a86d554c061806d66546175185e7f6ccfed8c3419371b56f732ff2939e77094813389cd3,0x182e731d9cc77f2e0bf2e0a620c947bb51709013d50fec487e39b647267a86079fccdb9930c1336d0f43ccecbb9dae6765dced7dbc4397b7d8dae87a1f33cdb2e65d1b73ebab394e75db795cabb6d0f43e65c43b0148529411b0794a08db1fcf6f6ddbec2efd0f43e61820a6416d7cbcb62d9ed7bb2a0ae36099337d3d2b7fa56faab7accb0556130836c2061b62df5be85ee4da17b9360703ba236b7d6f81c0f7436c31f9cd66c01267736ccad85cdb16fadfb0bac2e9be0728ce411e66eca73ab66ce7e8e7e9d11b5beb7ce4d9cfd14fa814e4d9cba2ba7d7341caa90f97ee1fb395305200c551e62d545908a8b87e1f33b3ee68319d9f7341a2eea73e2f07,0x16339fcb765415ceb274e60818209d3e594cb2895ca7b948814cb2062e31754297f242e21705214a74f50c5a8528b50a74e9d3a7a8524f15c7c62cc4490678989b91fb84b0d9626eb947ee6e2135f2c84e4c78ce4c44b8dc9e7c6ee395771bb8dc24c50371b47cddc4030e608189af9796dd49af723f7457f25153224c5030a101c0fe99d7337d97e7edc9b0381c498a06142726997b3374e05937c0eeb2652126d32741b4cbf92eebebdfaf4dcd4d11c989d539f4dadc0c0632ffb060ca209d9320864e1b348a9c194900dad3b09832129d135436aaa6030c036b304909cef0bef0bcfed99fdb1868326e36adee65fe52454ee129cd312427027f05d952613f,0x1134728e4e4e51ca394728e4e4e51c61a8e51ca39473be2b3e8e099ca394728e51c6ea9bc17a1e879c9ca38628e51ca39470c451851c6061476198f7b15d9426e304c304cbccc2de5fcb97f2dd7397977374cf36cb99957655d79b8b732e21790a4290c711933e4d8f2771badfb3d4cddd30c06099f2fcb9796c693f96ecacabaf25bf76e0ddd8a15db70bb16de572bb17b74f48f986047edf62db9930c14a99b779985bdbc4397b797b7f2e21cbcbec5b775ce5e5dcdd33cdb2e66dc1bb2a0edf62dbcae508bb6ef3716e65c42f214853b7b6edf62db0f28267b9c1762dbb8d96fe08ddd30c105320be5cbcb])) (by decide +kernel)))))
  have e8 : 298 = n26d8.length:=by decide +kernel
  have f9:=S n26cfg (nx:=n26x8) q8 e8 rfl
  have q9 : L n26T 9 n26d9:=(A (f9 n26d9_0 (G 2033 n26g (Y n26j 1278 4096 [0x171b8e70009964133938404f2fc4ce38dc738c30982267271861396267262c338dc64186cb2139399426727271c7942671c6e316421710cab8290a67281a06727281a06726261c6e320a39051f2f2d47b947b8939424939426c3e6395313010cab9bd10cab9c65d47754796e2e04670a184ae48c14bba5fc24c502fe7f01c0e9936fe7f01c0e24c502fe7f314cc1e56d70ca6f81c4a74e24da64dbf9fc9775f453ea059a9ab2a7b21a64a264c14814c14815c1b81605706cc14814c14814e8126dfcfe7f7bd26f3f9fd9f3bf9fde679d3a4de7f3f98a269fd31ab676cf9f3a67ccefe7f67cf9f3e7cf9ecb9d33e2666f99c8fe670eb3e70ea6f99efbcce7467,0x59931a9ac210ba78d4d611e25cb49496929f12e997f78974938d25eca9e2a65fcfe8a9900a8289730a80097709782978297709782a86e976ea882973a04a5fd83eaa3c6fe25fd6feaa3c83e25dc7bb1036c7d9dfbb1036c7d9dfbb1036c58ea72ec2652bfcf9f639f63e67cf9e74727272d8ec5cb63b13ae4e4e41d3941b90b1dd8b92635c3925d8a4475cb019d727f9d72d2ceb91334e21b9395bdb8c49017612e3718961b2c4cc66bb8dc6426be5901394272b2a71c6e323221710cab8290a4498a0663cece371908793040c4d7cbcba329af76518bab39594ade98e54c4c0432ae6f4432ae7196da5cda65b8b8119c299495c9182974c5c625c76f62662e3,0x5b35d86b4caed32b86d76c7b3c6a85d357aee54d94a9b2aeeca54d772a6ca54d90688101b5d8835abb66435b1a9acae6b08b29532a6c95ed06da0d57b2aeec836bb0db20d1b10b66366995906d906d94269835a6572bab4c6b2bfa1a99aecd6578471ac99aefe39acafe5916ca92d953e5910e6b08f2c920d4837cb2b568374271d3fa76428e0dd09c7001aaac950680b24289d941b283648513b2821b7d657c1b06c94fb2f60fa1be1ade597a6b7a1be41f2c9fcfe7f2a31a98543f9fc4a52e4a52efe7f1294b9294baa040854265fc6b265fd2658d44635358425c949294b894e9c4a5dfcfe492e925d2e512e972897492e925fd5418106047aa84c9ac99,0x90f4a6397d99294e64cc92ff2928e52512f9472997f9494729286321c410e218e5f35843224cd697cd6a51ac2157ecc86b63528e53ca4a3d6321c410e23d634ccbe6b08f32359332fe2fcd6a52eb2de525bca575b4c6b081036b18dac620a25f286397d8ca18dac4189b58aec50c650c650931f86b2ebf4d6498d758da36b1de62c67628ac6b1de62c47b191ca08ec68f284179944128825082f32882c77c517cc704a3d83eb1f86b2ebf4d6f58fc82bac40828858f653dc7b850b1eca14c7b850b1eca14c7b63f9e993bdabb7b9f3e7c7bcf8f79f3e7cf9f3e7c7bcf8f79f3e7cf9e6dce94a0279ff84a5013f73ce99e74cf3a67cf9c3acf9c3a69836bb332,0x8d6bd21ad7bf9fc96bd2d7ebca6bf5e535e96bd2d7d952d62ef609e37f35feb7f609e5de6be2a65fcfe8a999b0429af31049baf71afefd7f7ebdc6bee8237d7b7825daf3a04ebfe3bf0bcac9c68bdebf7c7e3f1f8fafc991794cb1aa7ef8a645e7e53df85ec6aae2f1acd32b8a9ed153da2f768a9178b454f9da5a2a7ced153da2a7b5f91f7e17b1af117999317fc599389acaeabf66435b1af68a9153dbc6ebf5d7ee3da2f76bf0bc93f79da93f79dafddafddbda84f3eded77bed7eed7eed5b1f844b1c6afb57e26fc2258fe80f5fbc6fe76fadfd7ef0079da01f9576aa7e01da84d3edefedefed4269f6807e6fdaddf8076a3fda43b1cbf665052fb190f4a,0x9374a7fa49bd4fcc7d988026e94f9826009f834fd469fa8d3f069f9b04989b8a7cc712626829f98b8eb3ab74c598b8dc71662f48f1f56b8f0a6f1f56bbc4f96b032d607e27c11f7f84fa44c913789fcfc53e9e09327e24d9e0a7fd7f093140bf9fc0703a64dbf9fc0703893140bf9fcc813332564b329be07129d329c49b4c9b7f3f92eebe8a7d40b3535ad7f3faca9e2a662bf9fd6434cfa998a9931ec0a63d815c1b81605706cc7b0298f6053a049bf60863898e3ec11fcfe7f1acfe8228f0442e9a7ed9938a7ef8b3227edfcfe3abaf3abaf2d3abe6bcb4eaf9af7f3f8eaebceaebe088fc1132fe7f1acfe7f27ef89adc591266b6bcea9d5d7894e9c4ebd2,0xcd00d6d3e2d8b8cd01378d2b880e203880e2026ce26f70fdb5e9e1fea9fef0f00afc3d81a7d81a7f87a7d81f0f6069f6069ff66fb3642e1e913787cd4853e6a427d81b034ffa9ff53fc3d3fef0f010a1004fa7fa53e9fe94ffa9ff53f0ba53fd2afea7e63c3fa53eebf66663c3fd85069fa8d3f51a7e0d3f360cd48e29f7fb8f4a4414f80009fe99b2e18a66a4541e6dc314cd4854aea95e6a4789f2d6065ac0fc4fc2fe13e93adfc27f3f14fcd9052391dd3c5233c14fb8dc7aedd33171faf1cde71b8d81a7d81a7dc6e36069f6069ff4ded5ba6138dc7ac8f1ee78fab5c9f606c0d3e4c9f264fcc5c7ecc5c64c9f264fa7e6be5f4a7f2d3fd29f264f9327fd,0x2a7cdc8e1e470f209bd26f677c989a77e1137a4d0804226844d089bd268577de983d673720c70fa60f59b8bcfde2eb6b04c96b04d37d83ecd4854aea95e6e479c32dc82de1f9910bf8758992269d157fa8a6dd8c229f632aff514c68f2453eaaff5feabe12298cff4526ed1a3467fc68509149bc8a7d37a37a6f46f677ea2983b644531a0f57f071a0dff0664739afd2abdfeabd2a99ff1b30eff4aa648a33fe36038cff8d0bf8e949d6fe231d837fc65a09bfcec1e2ff8ad0d9317eb4e34aa5715a52a6ad38e2fc0715a03b005a528000a571c5fe2ff8ad35903c9694a9b29496f34b7980006ec96f3f78a3fef15a719ab49b29403880e3378cde37d378b62,0x335ee3c7aeaccd8e65399c5226aa83711d571579b320dd1662e371c598cc485572a5799738019f767807170233850f257247a6dde937b089a138dc6e3f5c70a11bf4e1137a4c03d71b8e1429afed47089bd26b5ffb07eb8dc7f7b3c7bef7ec2bbec2e3089bd2683eb8dc61e47ae3d76d770eee1dc4de937b3171b8fd71b8c9bd26f49a6be5fb089a1137a4ded66efa53de2eb6b04c96b04d37d83ec598b8dc716636f63d6aeb47aedaef3865b716f0fcb811f7f8758992269d214ef98f677fd26f61134298cef9826f49a633bf0a14ef80579dff66fb0a14eff4809df9afed47089bd2635ffb07e8053c07b0aefb0a77f23873beff7bc61137a4d37d83ecd48,0x131c54db89adc4d6e37dc6f93badac29b2753649d675a16b0eb3aceb278aa6c63d85154da111fd8537d3be96fa5be9df411f6748531f4e8f53a74cfbadb8c490f5f8971b8c4b0d96266335dc6e32135f2c809be1331beca9c71b8cd9085c432ae0a42912628198ebb38dc6436d4c103135f2f2edda6bdd9462ed6b8dc759beca8b318ae371ab7a6395318b313010cab9bd10cab9c65b69736996e2e04670a652572460a5de89e3eae9c1357f44b8dc6e300e312a78998b8dc601c6e312c3001351808357a8d5e0f8fb8dc6014f00266899b271fee3fc5220ddc55e6c83738dc735232aaea49372a02e0170930784fa7ba55fd57e3e79c6e33ca79e3d35c01e8f2,0x2e371c598cde247b88fc66dc77896dc5bc4edc08898b318b3171f9c52b92e3e5cfe7f3fa1427f3fa1427f3f8a1428521427f3f9982676b76a5e450a14289d3296b099f5fcfed6358d61d685ac6b1654f1532fe7f454cc223fb0a6fa77d2df4b7d3bec2bef614df4e8f62a662a65fdf1f8c89357f1e449bc55e6abf191002bc89c7e380e3220bd80910029e026a3f351f9100719126f19aafc5dda6c01c407101c7e3fc7e3222797bb488014f009233491980019e49233008f80be9bc62c893402fe4f8c59123cf19aaf378b05573bc4b4016f13a0011e3378cde331e3e7148025c7c01094d8c7aa6dec2efdc253651d4da142536e9be536bee9be37a15f42536,0x1b29532a6c866c866cb43d9b5a1ec8cd90c8d9b1f3f63d967d956fec866c866cbd61356bb7f7ab7b76b7b3d93fde8756d0c5d088b5655e5916ca92d953e595e756bbcb2d7b5ef2c95c653fa764b1331957b2d0dad080195564a8640596c7b2836506cb63d94119beb2be198365a1eca5075ef356f2c92d5b5ef20f9642c2c5bf834a2d3b9d8b0b4ee762c2cc4a44766fd37f9f38b0b67cf9f3b93925163a9459c9c9c9cbffe397a75ca0ceb9253a95223ae580ceb93fceb969675cbffe39251671b8dc6278fd878971b8c4b0d9625c6e3cb9af97c7ef84cc6fb88971b8dfee37711fdddc6ee37093140b8dc7c7e37e638f989af9796ec935ee47eeacdf718b31,0x251ca4a32dab5ccef3d5ae2d96cb7ab4cd5ae5fdbd26acf1ca394f2928f72dab5dd75d5bdba2de4b65b8b7955b5698bacb79496f295d7a1d5ae2f282f28bc96c6dbc96cbca0bdacf972fe528cb288f6282f282f28967cd5975a5ab4b2bac417b3b143634bc4145e46dbca3cbc8e50472f47947ca5104a20947ca5104bef8a2f8be094250659f3565d696ad2cf90575de4b62c2ddbfe94a2def49bc2c2def49bc2c2ccdb3adfb5d63db3e74a2de2516cf9f3e7cf9d28b782d9f3e7cfb7b6f671ace359d2f8946b38d671ace359d28b0b671616ecf67d92aeba1ecaa4163c73c29aa78fd9ecf6654d94a9b2ecf6654d94a9b2612ed5aeecf65e935678fab2ad5ae,0x7bf1fd38f39c79ce3d21091cf8dfcc7a4dd239f04798ff4e7a71fd273ee3eb3ed6669cf4e3cc1ccdc7c1e3ea3c7d478f83c798107272df1f7cdce4e4463eb2492b15812bbc84456f5ba793c7b7db7f5e3c511158ad1444a9e3aa78e562b6ada1542a7b454f6958ac5a2a7ced2d153e768a9ed153dadde3b778e562b3d22acdde91beaca97f6f49ab3c7ed1522a7b5ffb5ffb44456ba222b24ffe76a4ffe76bff6bff6f6f6befed7dbdfdad75ed7fed7fede2fe357dabf337fe3da22ba2248024ffe37f3b526e93ff803ced00feabb553f80eded7dbdfdbdfdbdafb403fb7ed6efe03b444562d96f11d3fbbc96f2cf493091cf4930b65b2df2928e52505b2df29,0x148cf052e618ba6cff330070381c0e639daff6619be7ec809588e9be076dfa5dd072775dd7d7ffffff37ff37dbf373535ada5dd6b66e6a6bfe6febfe6e6a6b5badd68931409bcc973e967e9f49bc0703a17fa42ff407038931409bdaedd23bfe93799ba7575ef29fdcdf03894a69389eea6bba9aeebbafafff4f49be937d26e6a695a253f75ac1bf53fd27d6fdfa9a9a8337f5066e6a6a2eb75698f49262d649316b249248effa6b2493c29dbede91bdbedbbd25befde937892492d207e63cb481f98f2078f2078f2492481e3c81e3fdba3d85ab1bc6f124936fb6fab376779ead8f20640f1e91cf98f48e7cc79ce3ce71f5924fb59249ce3ce71f8ff0bdfd38f,0x116f0a249c6a31d70ff8cb4337f9d70ab2acab2acab2ad3664d98ab2acab2adde9653ef4b39aacab2acab4c01df312ce7264ffb4b39aacab2acab4c9b262594d2ca63084a4b29cd6f35bc55595655a2aad799b33be876f35bcd61cd00d6f36e01569aab2ad3404d6f3287a1db806e026889bda6d3695401500b4da494a5c94a5ed36925297252979a913522e1699b70b4cd488a9a90972524a52e925d24bda6d2013a700974b944ba5ca25d24ba4971250a25d3d8a094bc5b85a6d316e1d32770978297829770979b066a4374bbfcdca24414be8b804bfb3624323a6fa91709b709a9115153523c4b969292d253e25ee169f12e9271a4be76e979b20a4741ca37,0x19a941d61506320c08f55165bb650fb1eb59168f43b647850b720b5b4f322cadc9b53a79b7a6e9ba6e9ba6e99398493894a2f4dd374dd374d17a6540054a8e9ba6e9ba64ae092a0a67aa3a6e9ba6e9bfe941493a7083a4e12cf8acf54645d5474dd374d77a6e9ba67f926e9274f3528294d488a9b9177233f213a7e9ba6e9ba64802a69274e0124e9d3a74fac2a26e4189beaa3a6bbd338acd26e9274e9d3cd4a0a535222a2a6e47800b720b73fcc8e9ba6e9a6d4e9e6d161616311bff7185858c467fc64a2cff4a2d0951a3467fc648a2450585922894648a2518c389bab816168ce06eae23387fb8dbdff29e987fc68c6bffd8c95fe95228cff8d80e33fe325,0xd4293f3167900c14d31be2fa91be2fa91be37c6f138e099c006912004c6f8df073dc2a82a9c678961b3c4c6f8df9f159eff2034dba44154dd54d905204a41a44fa91be6fa91be6a4088ae439a212002467a42478a2a495143c24c1e131be379e8a3c7937279f9fffb4dc9a41e3c90e573a537489aaa0aa23aa6eaa6d2a0a47a266a45bd9a7d13ea4df52949115154a48830151a45479f0691ea46fe93dea47a7a6a4249949b916cadc8b656e371b880d3493a70092a1cd8f2a1b8dcffa50524e9e39127092a0a03ed50dc6e39b1e3ce6cdd24e9e0a4a8c8baa8b2b72ed95b8ffb3d907a1db22ee45dc848a3493a7129db8dc4e9d3a74e9d3f4a4dd24e9d3a7,0xa74e53eff729f7fb94fba5f74bef16e169b4c5b874c9dc7dea3fbd47f771f737650a7dc55e650a7df45ca7dee1d37057f557a53ef63fd363ff7378defba7fb94fbc2e957f7ee562b159500540044569a56efed7de92132b15bbe2b3db806e0044569a569ade6aa112efe6c0143d0e9213532ddfa484cac56011403b5f6b184effb5806180f5bcd00c1936fe80114d114511685515a2888eb72def2d6e77be2889566e568a22f1ba40126fe007e5f9465313cbf3ea8fecf2fce723f3e94eff5f97e7bca7794f4c37f6797e6f9f96fab37d5a87a1d3a79e5f949f94e9d3a74e9e7949398493bad3ca53ca723a49e6a47522d48b523a9459e58d927e62cf31679,0x152558ac8aa4954d0329f70b29d0329f771f7a8fef51fddc7dea14ec6c53eea4f4a9340fd378a7dec7fa6c7fef77a23dfba7fb94fbc2e911efdff9fe7f9fe68194cba07fcff340eea07705214ff3fca74e9d3a73769d3a78b50ff3fcc5a84aa524e1653493b4a4dc274fffa8d3a75253cf29ea1f6a1850a142850a1424e9d3baceb27ecf67b3d9ece7c567f67b25526ee819bb546eee0a73eeecf6681c5503d8fb1f3f3cf7fb1ee3766eee8ba1ecf662e84446ed538cfa8eea8f3dc5d7937771437695c91bb297685a6d0b4caea9a654aed334caed367abdcae22e6995da65769aef55da657f6eb4da6d369b1ffbd8ffded3692a98a2a9fbd8fd8ffded3692a9,0x1493ffea34e9f20ee13bf2fcb7376dcddd0f43a4c6c93f2fca49d3a74e9ea1493a73769e79f679850a14284eb274eeb4285093a72d96cb65b2dccf36cb985b2d96cddcc37772251549bba061485316f25b2dc5bcaac6ee638cba8eea8f2dc5da1377716cb730aa4aa667cbf2e5e5add7e5b8dd9bbb92b8a1bb48dd94baf243de487982087a54c21c871043e58821ee104388b887bbd104388f6e21c410e2058585859a3a67bf2e45ba8b0b245122891448a25164838b347cdc348cdc441dc5239c6deff944aabd2aaff557faabfd55febadac2af71eaaf83f558ac562b2c7fef63ff7562b281dd40eefbd8fd8ffdd58ac4bee97dfee53eff729f74e53ee6ed3c5,0x98caa18f0a30283f8510c31116b3313762093adac926fab335b91c411dbcd1075b96f796b73bdf16b3740924c5acf8dd210937f04371b97bfe9b2b73de9379b8dcf4a1bcdc6e7494e929ef49bcdc6e34c4eeeb5c8f7529d3d25124f654f656e24dc4e9d3a74e9d3c5b2a653b735b656e25654e47493cd48ea45a916a47524f7c9279a945b294693722d962888ac568a222b158dde855158ad51f7b86f51b770308acf2b158aa5566e552dcddaa44a2a937740e87a1cac564a81946e9372940e81c5503ed7dac605c9dae81b0e8188be388be3f1f5bfc76fef157e2ab8fc7f8fc7e3f7a3ec3e3f1f8fc7e2fcbf2fcbf3de53bca459e5f97e62cf29c2ca69272a9,0x3444ebdc427714a3e37f35f7cdca51f2ef35f16e169b4c5b874c9dc6bfbf5fdfaf71af4b5c528b7d7df372946ed7e8bcdd794f7490a14d24f7a6d7ba4852d6927bd26f6921429a48915ab49167cfa499f4915be67cf9f3ab73e7cfa499f493ccf9f3e7cf9ff8cfd3e674a2253ce53c4a22534b3bffccfa5e7cf9c3acf9c3a03062030629dcec31018314ee761880c18922b56922cf9c31670c59f3e7cee4e4189c83124475c9c9c9c83a72f4eb9419d724a189c9c1d4a18b01b92d6cdfee4e4de73d2dc9c8782710dc9c8924987adbdd649226deedec4924922586ef124924f7f85eff0a24dd88acdbd89ac926f892ff3710dc1ea2287a1c498a04924930ae73,0x12e8de2e9a0fd25d2a579b4552bcda3ea9fe975455cba2d207e63cb481f98f2078f2078f2eb1e40cba2078f2078ff61429b3d9be9753689742793a2a789e4e8e3c81903c7a5fc63d2fe31fee3fdc79758ff4ba9b0a14dc7e3fa71f8fe9c7fb8ff71ee23311d347c6fe63ef9bf4d1f04798f85d38fe957f71f59c09d38f5fd9d1ace04f6141e3ea3c7d478f83c7a58474d16f8fbe6fd344463e6cc7fb4637fc7c48e747de3f69b4da66da555155462a6d18a9b46d3693abaf3abaf2d3abe6bcb4eaf9afb4da4eaebceaebe8cda336e169b4cdb4da448a7462848a7475e754eaebd2d7a5af486b5e90d6bed3699a9d3cdd7ebca6bf5e535e96bd2d789a2535ec153,0x5ff69feff8de5a4ad256bcb475feffb5b547f9db5d36954605462d3690381ee06ed3690381cc43c9550c5a6d2608a304df03cd4d5c0dda6d2604e9ca7d14fa8166a6849481587665049b8b70b4da62dc3a64ee0dc0b02b837945205ae8a40ba2f02dc2d3eda4deb85a6d36955c0e6988a9bc0d57a60578a37ad3692d33bc365a67786d0bfd217fab81bb4da40e0731c0e6981239989bc0cdedb5e9683f49bd69b498228c06d0bf7435dd0d1b4ff49feae06ed369309d394fa29f502cd4d4e14e07e14f0db09ccc1429e09f0d89f4a7a50a7d30c4fa4a2b89f7ea2dc2d3698b70e993b837519ba8cdb837945205ae8a40ba2f02cd9b15ce62473b81742473a370,0xdac8f3235ed7bc53c64ed436d0cab86f67b3d9b5d90d64e9d1b4a8362ad0caa19b547b3d9ec86f099e1a47b5073ed0cc119aaa5ad8f6bb3d9cf8acf0dba886df644119b43306eecf66d5da37555aba8dd9f70c868c86e87b3d9b5d9ec8caa19a233b1f3ed67e78cdab433903377a1b6ae96f51f434a5ab5909e08ca7b43336d41ba2e87b3d98ba1115d55e6796dc5b9fe5d79b577991af6bde5c7bf8b57e0483f7efc5a64d9c6c076a33f0d0138d80ed3f116b19ff19f88cff7e1227fc67fda7fc6b5a656a2d5f8adfda7e2d5ab56ad3fed468b59767dfc5abf088ec7abf08f58d6b01da8d19feff8c472391fda073fed4639ffeda4a3e7fda0c73fd28fb4b,0x2d9b4d927ac5b4d16664d967ab65a68bd0d5d7b3d9211441b3b1f3f3ff7fb1eeca6cdd399517372a0dcc2936119e5654e418b13eb4d1794d36558666d3652b89f6e8b8ba1ecf662e844594a9c67d4775479ee2ebce55c53292b926c94bad34c1b77519d0dab6867436ab4c1b6ab3d5b36aaa57b432a866d510d6995ed2b86daad033a3695ed523da836ad0cc119a7ada4009da0d61097a61b6ab084bd3b568a9f46fb2208cda1983901b914436d5c8a36adabb46eabdac8a39147214f195719b41aaf6836d5416d5195719a2336ad0cdab433903391d36ad642782329ed0ccdb5055fd0db4aed32bfa1b65b8f695d7fe746cb71d6c57f2896ab96d1f15c6d,0x586cfcf61a72731c318e6398e6386228c28f9f9ea3a8ea3c799c8b8e6398e6398e45c73d49c702671b412e04e7532a7271d4675d4e4e1412909484ce34dd955dd420de9510ecf67b39fb1f3f63e8763f67b39f159f957655dd9ec983288652acab829cfb9b901e79ebdc9a1f64ecf6484510d8fb1f3f3c48363dd9595709cacab987a79426e8ba1ecf662e844594a9c67b6973699ee2ebce55c53292b92ca297687b2afd96995f43d9ecf65545cd63098020476f514022d545b27cda620aede9a68a2117d9ecf660c5ec7ba9839fb1e2f3e2f63dd4e7e7b4d17a1d8fd9ece7c567df45c1bafb2a0c5b4d1795ca11745f67b260ca2194ab2ae0a73eeb5169fd3,0x1f73ae3e20b491ee75fcff3fcdafe73a102467550ff3fcdafe7f9ce8a00ce8b6d78905a91e5afe7f9b490916b3aba6e7575220dd75220ddfcff2919548ca80b805c9d3a79b53cdbfcff29d3a74e9e6a74e9c4a49cc249dbf67313a74e47549d3a78b50ff3fcc5a866249d5249dbda6e13a723e7a74ea4a79e539429f41429f474cde99bf44d29f467cff467fa33e7e99bd337e89a53e89b26cf33e7cfd39fe8ce53cfa26e7cf9f3e797af99e6f99f3ff19fa7ccf17e8ce53c8bf44df2e1e74de670eb3e70ea6f8c6de4f39f3e7138e63824c02672731cc731cc731cc7272731c61b1cc731cc733e2b3e72731cc731cc70c11460])) (by decide +kernel)) (A (f9 n26d9_1 (G 2033 n26g (Y n26j 1278 4096 [0x17aa3ffd834b8bbfe32dd4dfe971748a33fe36038cff8ce41d4db192dfb67d2dfefff7f93040c10fe7f9cb299652a127dff3fc90299640c5c62efe7f921710b8290a53a7a852fe7f94e9d3a74f949d3a71292730927d6ff3fcd752a14aa18b5098124ede924edf13709d3ffdb44e9d494f3ca7b508c1a6a12b6b4915095b422b631e95b7b0a15a8508ad8d29056c5a69f120b523c34c28456dd200ad8d2909069ba910522ea441488508ad922695b245a48481090012002425f2f1d6f978bd2f5e95b7cbe456df25e97af57a853612f509bfa76bd759d6f911d57aeb3adf284bd425ebd40349af463e5ea01a4ed7abd2af57a6f79c1c25e88f51c25ea6fb097a,0xe7ce1d67ce1d018b5818b5cee765ac0c5ae773b2d6062d71a3468d9f396bce5af3e7cf9dc9c8b5b916b727272727f9d0e9cbd3ae50675c9296b727075296b488eb96033ae4ff7216a9c437272f4a328e7270a328ca328e7270a3618a328ca328db428da149c9c28ca328ca36a89b722cc4d65e651b46d0a094e9d3946dbf28d228ca328ca328d24e9d3a71aa30c9d3a73a13eb4a328ca328f5b28d228e294660493b7a493d45dc274fff6d13a7ca493d74927b2a7883c1e2ea8e8c3e2f071a51d078bc6eaa62f0719ff078bc67fe2ed5338d1a33fe341f9bf6f317f37ed8bc6f37ede46cfbf6cf06760cee2e75c62f18eabd4ebfdc9feff7227d93ee74837fc6,0x7a4d3e973d498fcd2e0b7a6fa931fa5242a2e2a48a51720cb951972a32e41973d85d334b9ea471fe3e101348f78fab158ac00ac4800900149562b002b1580f62783d89e5a0f7e09e5a0f7e09eac5603d89e0f627cdba6dd75220dd75220dcac5624655232a2783d83d89e909e909e90d09e90d09eac562427a42789e504f13ca09e9e689f353899b04f7359cd1227b61ce65d48f15782791d55d48f267827c552558ac8aa4cc485427aa489827b813f3c4fcf13dc09f50a76369a2794f4490a14124f631bc24918a0927b1aefa2491ae8925d8d76367ce2499c4933e7cf9d5b9f3e7124ce249e67cf9f3e7cffc67e9f33a50629e729e250629a45e67c07e671a,0x1e921eab1585a67786cb4cef0da17fa42ff4a49b562b00e07badb20dd74c416d86f6572845deab15842e2171b42fdd0d774346d3fd27fa524dab1589775f453ea054f02984f3975b67853c36c2b33174a7827c3627d29e9429f4c353e928204fbf51549562b22a92602102b7a2102b837519ba8cdb83750a763681400034b4fccd2a484b0809a429212cde096b54e9097ec28400d3e80f4259a5202596c2cf0b85b0b3c2e42c2e42c2e04b2e42c0970b0b90b0b975220a45d488291ea41a7d096913425a408484810905c8590b0b897f05c4bf82e7a5cf4b812cb9e84bf4b9e970b9d25c2e7497214d2e4d84d893a55d48f15785c23aaba91e52bc2e429a5c,0x319feff8c36abb0dbf13978f61b7978c910db1a33fc6d8c94697abffc7fab5fe90dbe466a495fa903526ec4df8f26ec48a3244b53348a33fe33fdb4e6ff8cff8c75fe7547f9d8df2fcbf29429214a1490bd337a66c859a5242e7cf2173c85cf9eecdbb3642cdbb216ecdbb373e7cf9e42e790b373e7cf9f3e7cf7d9ff8cfd3e678b217394f22c859be5c3ce9bcce1d67ce1d543e67bef149cf9fa5586082cfcc82b1580703a926d58ac0381cc5d9572b15842e2174df03cd4d2926d58ac4bbafa29f502a7817293892902b0fcca09371549562b22a92602102b7a2102b83702c0ae0dd429d8da0552559eab0de52558ac56186d80080404cc006d86f1020b54,0x31ad006ff7fdabb1aec600e35d00d2248aea4575ff6adea913fe35d77bbbb3f00daeb74034aef9752bbe2d96aeda5b16c2da98994f216d4ef7cdffa3af7d47463b774bba76346b56a3465b235f5f5f523a0e58e8eb474b20d942775483963414ddeb2cf60c37fa5e9777d834b2c4e4d2f4bba9658915dc07a5e977522d2e0dff760e58ffbb2cd2eebfeeb69cdfe75ca0fcbbe4b3cbb2cbbe5d9b6ef936ddcf773ddcf06760cecb0eb89635dccead7ccebfdfeff7fbfdc9fee57d7de2dd7e272e9872f6e5fe224518d1c9146e5d228c6f548b97f88ff8cdab37fc6e5dff19b526ffe5dff19ff1adea913fe37bf11ff1931cfff6325e5dff196f26ff4bcba44ff,0x945375f7a944d5737dfcf22906b19f58cffc4e99ca29d0a2f6749d2749d214272f5c8053ae005833b06760cec19de9839d2ebb2697a5ddf4c0b0b0b3fc58c3294c31a6301e96915dd2eea45a58b0b5d7fdd30945859fe2c2da5dd7fdd6d49bfd228914486aea4357458592289144aea574c38f7ab859c9e9675c69774eb816166bc9b86da9b87fb8bae36f5f5f7ae00d98e71eb8483c1a51616163a2d06ca336e59c1819227180dc018585a0ed916ee706067fb8d2dc0185859aaa78f5f470f20d0d0b674a2c2de0b0b0d0d0d0d383ae0ea516163a2c2ce0eb83ae0eb83bff28e3c2e4d9f8064e1a4001fb773ca369777d8c94039dfc6d2eea500ed46b51803,0xa516161631189118c06a3c618f705861bbe6a3fa2c2c6231fe634b51e30c7b6ec617166a3fa2c2cd593fdfe9017b2b63121a289f3da33c8c4e53d4e53d4bd22c2c91448a24512286230eb8cc7183ae0c7a06faa41b8f52c18b0b35f4dc36e4dc461dc5a39c6de618a3fd57aaf283e969787d2eea5e1d57fbc3ae2ccc70f80f4b48aee977522d2fd55eabfde1da126dd13e1fd8509feabfd55fef0effbbc3e9775ff75b566ff4bf8ba97f176142e1cdee1fd378debbedd59d9e96760f4bba760fd9dfad1c1addcda36bd9c1b6dce0dff07760efafaf8eb94ed294598e834a5141fa517d520ca29da450780e0e77ecefd289a0e6dcf328a76ff83d2e0e77ecefd,0xda6d3699be5c3ccf9f3e7cf9ff8cfd3e678b70b4da62dc22dc2d3d37916e01d67ce1d4df33df799f45f394298ec50a63b5a0168063b00b58ed9f3e3b67c76cf9ee80ba031d805dc76bb6ae80cf9f3e7c76cf8ede679be67cf9f3e79b9ff8cfd3e678b8ed9ca79171d802a7e679be68bf81d67ce1d543e679be2939f3edd7df4458d31e8bd9b08fbe8a6c23e8bd9ab9b3f7d14d5cc9fa29b26c1a1af4536fa24a6d9b66d9d0ec19df4475c7a29a7457267669dcc69ddbde07494eaaf1631ade6f1998161631464517302c2cd5b31202704c38d5122896bd4a25edf8b0b245122891448a187058e7094b7e2c2cd7f370dbb370a8e70e8e71b7bfe5128b7a2cabfd,0x25356fde937b56ca14d5bcf9f56f3eadf99e741177dd5b117756ee88ba23ccf9f3f4e7d5bcfab7e67cf9f3e7cf7d9ca3f33f4f874791756f394f22eadcdf3391fcce1d67ce1d543e67bef149cf9ca7a3be50a0effaa7fa3bf355c77f3e71dfce3bfe679d269bc3bf34a0efcd53e6f99f3e7e9ce3bf9c77e6f99f3e7cf9f3e728fccfd3e1d1e451dfce53c8a3bf37cb879d3799c3acf9c3a9be67becf9f3ab158ace9e3fd3c7d58accf9d58accf9eedd76e562b2edd76ecf9f3e7562b159e67cf9f3e7cf7de293fc67e9f33c552558ac8aa4cdf3391fcce1d67ce1d543e455262a92ac636cf69b4da554d5536d369cf9ed369cf9fa66f4cdb4da66c54dcf9f3e7,0x1bbd63bb6b9812776deb1941b6edb213c12f4e3697cd1b60dd16f25b2dc5bcaad76679965b716e5f97686d5c5ec65ec7792d96c6d2d96cbf552f985ff2e58da368da5e368da5f905f74b252edbcc8486d967cb84a439c9c48690c0e073a0da434860703ce4e243486d5f3ee41c7363a6f81d389362539d01c8741b3a121a439a9a814a7d6bd4a40b353451a78a746b6741b3a121eb52198270db7a9c36e0d893702b83795386eba9c3699126d21a43487ece7a90d21e7ce90d21f99e749cf521a436ae993d7b1d58ecf9f3e7139ce848690d21f99f3e7cf9ede67cf9ca3cf14e8d6a4348714e848690e29d137cce47f338759f387537ccf7de674ce729eead94,0x25e8fd558c87d54873cc62f87db555dc99e17fe51b608da3697c12f5c70da7e531b58f2d966317f2c7b3317f553c7b55bec8825e3697c1c86321f2087a2c62fc3b643834e88bf7755b590643b5768d1c8a391d236c3b6427825e9c6d2f9a36c1c8f58c87c821c47ac7654970ed90c0d3876b2a4b5b355f32c5b905a7b33f322d5ac81020bc4178dac6206d6317e042f97eaa5faa978da36978da3697e417e44b3d30ede642436cb3e64082f2f2631b4bc43196cb65b1b4b6c76f6981d43cc647d551e5e3697a3e616cb65b63ef65b1fca36c11b46d2f825f38e1b7e51b4b65b9878f4c63bb6b9c167458efb220978da5f06e2d96cb77665abbb1b6aed1a3751,0x4c06099f2fcb9796987f96ecacab92b8a65259452ebc96c416c8711792d96cb647db9a6047cc042bbb3239811fb643ed98087993177a64398295336cb65b2dc1dbf9710c1cbf976f2f6fe5c43979643edde7e52d96e679b65ccbedb9b9506e7f9c1e77d95076c87dbca21f2ae11321f2845db65b2d96f2a6655d4e060ca20148533995b7372a0dcc2d36129e5654e41db13e90fb79443e5586e643e50813eddb7ad2d96c63f79cabcc5bcaad9531c65d47754796e2ed0e55c36edb3b410db0558edb21f6ecca0b71d0443edde67f65b2dcc30414c82f972f2cbdbe5bb2a0ae4ae299494114b86d21d8deea5f7917c6d2fbc8be43b18bfb8e8217c8faaa3cbc6d,0x1e43109d4e4370bc86208e2317fc874af440811e8823f11c8647fc86208e208e47114a2391e94208721c43852470751c2a2ecd176647239a3917662390f90c408e43e4310476669cc04247985b2d96e696f2fe5cbb874cf36cb985b2ddc39492e70e9a925d7d308f73fc47bee3f792d96cb6148528ab3b9492e559492645bc96e2de4290a74247bae1ce64bb93b874c2391e616cb7f2fcb97966f5f96e524524caa922925c4396cc060991d4304c2d96cb797f2e5fcb79f94b65b99e6d97332b2ae7099e55c5b2d96f2a6655c40860ca2014852272b2ae6209e509bb5a5b2d956ef395798b7955b2a638cb6d2e6d32dc5da1cab965e786478e6c75e711c5b2dcc,0x9df5ff7deac47fdf2c4be7fdf3fcedf5f1d1a1a58936ac44a6d887b7b3a53a34342411046727011044110467270116181104411044830d96404ce4e650904411044110441121710b8290a6e89c8a088220882208c5044c02671bd099c702671b412e04cc672727011300882208822414720a3e5e5a8f728f72424a09484ce2250651648129c059be7769aff5f4d16577f35febe166f911a77c19459b0b7c2ccdbebe9be759bc0863352c18bfdc0f037d3432aafcc86194595fdf634599b7d7d3511a688d3bebeb7aa234e6a5b819b294d413a53850424770a438870abbd321dc2d288e47a50821c8e21c2e5a91dc2df5288e21fe23df11c40821c410e204385,0x3ebaceb7c97ba76a12f5dfbf612f5adfb0bd40eb998f92f5ea075cd7a23aa84bd4236a12f447a8e12f578e8384df8da3cdf8cd3d0a119b1ee266dc6d1ee3c867b89ee27bde975be5e3adf2f17a5ebd336f97c8cdbe4bd2f5eaf5ec25e97a8537d859d18105a3dee74fcbf2fcda7e73a101ecea797e5f9b4fcbf39d14efce8b7bfc3c5bdfe5a7e5f9ef3ddf6939849389493a723aa4e9d3af64e6278b3ce724f294f2fceb5f94e47549d3c23313a723e7a74ebd13709f3a3cdf3a61da3cc39a79f97e5bda3cdd490f50f43a4c6c9274e9e6d4f36bf2fca49d3a74e9ea1493a79a9f20feac45ea998589eb2a4ef1deac46859af44d627a760ceac43ae1625f1dbe,0xafb4cc4d7eaaf55fecd6d0d371f9cd7e9d833b359d7135b5c4ceb8eccefaabd57fb35c722face6b6b19d3d57d26b8e3b2405d43a343535cdb35a536c43dbd9d29d1a1a161616f59566e393f4585bd3b06745859ae6675c6a677db5ffe3bd16166b09d551f1d38e3a1875f099d1a1a16161a1a4bffdbde0b0b2536ce8fca8ea3bf2fcf794ef293c86d4df97e7bca77944e6124e2528b3ca32cf294f2fceb5f94ede924e60493ffdb44e9d7aa6e13b730dcc3f2fcb7ca6f9543d0e931b249d3cf293f2fca49d3a74e9ea1493a7ca4f6a118b53c99b5a3d3c99b4233631e99b7b0a15a8508cdad1e3362db5e1e2d3de5a8508cdba6bc866d68f1eb493adf223aa,0x552bdd7f54ff6a8bf29efdc35157e1aeda57bebbdeb63ff7bfafa4ee9fd4eebf3292a47ee199495270c5b77ce25bc7cbb454fa2df8dd7f6eff768bf23efdc31ee3c32d9c6ef1baae643b5768f13dc4f23effc5feebf71bafdc33fbff0c93ff9c527ff28bfabbfd17f5b1fd6c7fe2ff478bfddabf5d7fe2fc562b15ae95bd7ef76e1dd6febf5f5d61a7bafe9dbbfcd5b28c511158ad1444fd4553f455d7f54ff6a8958ad7742a9f81af7bf5f5d185d7fef7f7c75ded774ac562deff1b96b7f061159efc79bbf30eebfb77fbb44ac56baab37badeeaaec6dabb4687a1dfdf9fdf844562b5d2b15927ff1ba4ffe517f54ff45ffb5f7dd183fad8feddfe8aaff66b,0x12143d0eb3135b55fb98e3844094562b2440a3749b94204228876bed630270ed64186404456e256f8fc444562b15a71b83e6b7ec010beae98738001e27d6e0f9abf8e438d75f1d8627d200f8a222b15a2889503c0108a000f540f20af14401e562b6568557783fb5df10c3b583fbc1fdaef8861f1c1e22ed6562b547dee1bd46ddc0c22b3db83c010618007b70790e2c3200f2b158c0ab373037ca554e060ca2143d0f741e357c6dde37b1c0ff8e0f564e357ea7c6fc70788bbc8ac56488146e937284084510e37b58c3483b5906190bbf1dfab91fc45c35d7f1170df1dfb865fa9f1bc35f5d6fc53dd7f4eddfe6ad947d7ef8fc6ef1f5facb0db77eb671b2c36,0x94ce53c1a1ad6b8dc7591579f18b3171b8d5bd61f3171cd71899b61e248f74de247e336e71b8c4b0d9624b6e3bc4b789db9c6e39b35f2e6d878998a5b8898b310444c571b8e6b8dc6d6d3e37714b5dc6ee37093140a5779c52e3e5ce371cda83989a626be5e5e61e6bdc8fddad7f3faca9e2a65fcfeb21fa997f78fe85088fec28537d7f3fb4fd3fffe96969dc2e5abdf3f43a4cbf8b5fda7e9f0a15f7b0a14df5fcfe6b298a397e2758dc2fa7a74ca4351532747915fcfef1fcfe1a1a9d33ff03435f1cac25bb1910ae9b89211444562b45112a20a88158ad95a155dfdafbfb588bb5958acda77b86eda3770308acf6e41b902b158c0ab373037ca5440860ca,0x7d9a63d4f35223a49ea19bfcff3e94cbf4b523a916a4752fe7f99a532e6fb718f62d42a4a517f9fe66ff3fccdba6dc148529d3ff316a19e528bfcff297f29d3a74e9ea14fac17ec3dae6149b004fdbbb3d9eccdecaa9aaa6f662e8444aa2f67b247ece7ec7cf2fd96dc773cb73ceddd9ece7c56797eee4b5d174379ba2f67b337b3d91229cdd0aa4b5c14e7dc5fb8472ffccbf695de3344d25fe9f97684ff7d9eccd8a9bb1f63e7e7863b63dc964b5de9428a984e653d5569b4da7cb4aab7b2ae9b4c5b874c945b4da48f692dc2f85cb4ee172d0ead369d3f4fe975fafecfa6f954d297c526aab4da6ded156f6c2fa78d0d45b868bf916d369f2d3694ae0967,0x16069f624aef1bc926059f9716cb7321184667cbf2e5e5ade4fe5b92c96baecc5d6758e6f9bfaeb3ac7252efb08e7d8473089316b2498b592492493e926d51badeeb7b7b518508df6708e7d399be924925bdfe372d6fe77c2857ded4708e7d39fc77b07e92493df1df7d1f6e8f615d8509bc239f4e6efa4924dd6f45bb82ce8d0f43a473e3ac733a1cfa73ed649249f4924939f4e7d39f0bdfec2398473e9cc2ba52e6159ddf6e562b159e2b3a668b7a691ee9b748f766dcac5616e17c2e5a770b96874ac5669fa7ddbaedd1549a8528aac564d562b2edd76ec2fa78d0d455258dbc8aac5678ac562536e7299ca4db36a92eb2730927fe7f9aea18a87f94bf9,0x19b1be378914f8f21aae29d41229f21cde39fc66a460a2a495144059893140fbc7fa78fbc7a78fc6f8df362a6984dc9e7e786353727351f9a92652be49ba49d3a74fd295dac410c71bbc7d823722d95b916cadc6e372eb7101669274f35282513104b546ef1bbc43ed45b8dcbe4bbd24e9d7d669384a0850a92085b77ce25bc7cbadc6e512854945ba49d3dc94111f82595b8dcbadc6e5de3478b834e8f1bbc6ea451a49d3894e9e6d4f36b71b89274e9d3a74fac762af2b985a6c0f3f6e2d96cab631fbc96e696fb14c846645bcaad32296cb734b65bcbf972fb116dc772cb72cedc5b2dccf36cb99d8ae4b5d16f3a1ba296cb734b65b9974dbc85214f62f32,0x25bde75b96b73bde2586ef124924f7f85ef9b74098b5924c5ac899a22b334492492d6f36e21ba58450f43a423c6e937f04093140924933591c62698f0a308c6f8510c311e267c6e45b2b722d95b8dc6e11d24e9e6eb1d26f371b85a5a770b96875a7e9edc6e69fa7df249d3cdd63a4de6e371ace6b1335f99b6370be9e51a516cadc8b654b3d973b71b8343536e71a1a1a9ac166df529bf123aab955f2a6fc582674abb8ffa26c3f8d87f1f44c6f8bea46f8bea46f8df1be6c6f138e099c9b04cd12474dd9c552b8aae308a6ece953637c6fefcf70abbd538cf12c36789a8f3e0f8d47c60f8fc6f8df9f159f7c9bb36fc6e54df8a59016774d128f89f5237c6f,0xc2d63589b15ceeaaf17076149b074e2e0ed32be0ec33369b0723abb0557be578f2ae4753c8ea7e0f355f072d573a95532d239d53da623abe0f4188f83cd53e6dd0af34456444d53e68811355f071096c1c4f27354f4b084b082388495fc6399a4c1b3f14f2bab4cd334caf83efee5bd83cd53e6a554d2aa64723c6392aa6212c9611e67e9578aeed84e7d315dd9bceed8627d2eed5aaec155f588f3e91fd5723abfaeec3ecaeeecb4b4ee172d0eb4fd3ddde17777a7e9f7caf37a6fba66abfbd26f3bb4f660a9bbb0fb29e1f6c2fa7947ee7b2fb9ff89d33bbb9d1ddfb3a67e9cfd3e7f1fc4d988824c5ac9262d6492492491c44d6e476f344099b6f6249249,0x24390e23b1b5f6bf629508ed7a55d022688ac889a2044d1022688ec084b76294226884b08dae21211e71924c1f3f040821c8711d8ebab024fb14a84611a5220cd1067b5f6ba6391066212c9611e67e91115d130aceec57446f3a261a9f4ba223889b748f76688f669bce8a6b9acdd116969dc2e5a1d69fa7ba2c2ee8b4fd3ee8f758acdd9b77d9a22ecdf5d108bae8ae88ba230be9e51fb9ecbee7fe274cee8a74745ece99fa73f4ce93a4da9e145cb631ec5cb68596c63dcb68537d23c28536142cb69a632d8b7d3be96fa77d850b2dba71f796d37a71f736e8f674acc28536142cb610632da6889a23a4463ec4274cfa9ce8f53badac65b27cb6d6358d61d6,0xcc72a6226635d4c44d64936f75d1244926c3c4d64924924b7aae8c0deba6e60aea718ce62585e626727195e625d1a626709249a8fbdc37a8dbb8ef9c6184f7899c9c6184f7899cacb0c4924f7b0ddec309ba04ce4e65099c9c9cca12499c24926ba6f94ddc1e79543d0e91828dd26e50c4e503744ce4e50340ce564c12492a3a8ea38c0c28ec3313608fba888bd86169b084e2f608711d861b990fd8c7044da57a94a9a2044da552a688ec52a11ec16883a88332ddae74408])) (by decide +kernel)) (f9 n26d9_2 (G 2033 n26g (Y n26j 1278 4096 [0x5b413652529b71b8da146d0a5749274f949093140b71b8d6b3e7aafdccf1c51b46d0a2451a49d3894f6549b8dc4e9d3a74e9d3c5accc66e51275a49d6c930f5ae8931492498b5912c69361c9896f55d181bd74dcc15d124922586ef12da77b86eda3771df59f0a4924f7f85eff0b39372ab2266ce5d0249249ae9be5377089e550f43893140a460a3749b94aeab23bf24924c341cc3644cc785182e2cfc29861e545b2a666d6e6b5b9eb72f7e93722d95b916cb16ca24c502de924e9cc09371b824a36827fe93689274ebed349c2565e96e371b428da14126281ae924e9f2926e371ad26cf55fa9ee38a368da144f36d944f89ca34aca9371b89d3a74e9d3a7,0x39531ca87ad7449b0f24b7aae8c0deba6e60ae8480b188662492496d3bdc376d1bb8ef12c37789acf8524927bfc2f7f851374099ccaca1394249249ae9be5377099e550f43a460a3749b94ae8498a06b37fb24924c1550c364ccc78518145fc29861e524994af7e9373d6e37a493a7302424c502dc6e7fd26d124e9d7de693848494])) (by decide +kernel))))
  have e9 : 132 = n26d9.length:=by decide +kernel
  have f10:=S n26cfg (nx:=n26x9) q9 e9 rfl
  have q10 : L n26T 10 n26d10:=(f10 n26d10 (G 2033 n26g (Y n26j 1278 4096 [0x5defc1a1ad6d24fe9f80f54b5bf22ab62c229021f010a508f9fff3ffe7ffcfff89649fef1fe492de45d6bd798caff5b98eb7375b9b319b2ed317aef5e6335e6bcc66a7bce6bcdd6deba59ebcd98cd4b4c5bf7366ce07819af35ebbd798f2fc57f319a2edc65353de69ef39af35d8c93de7352dc0eb696d6e2cc7813baa5a2cc6119bc08219bc0a7bcd2dff9bff9afc0bd79a78e4b2b66ab52dc0eb7ea66590c267d7afea669ead544ce9fa7a670ba64b70bce8f5fd4cadad1926451dcec4642c985f4fd6d5beab7dd6fc4cce899f674ce8113cf0f3e7f1fc2b55bec54ca7f4fcc83fb153308fa087c043ec23e2044fcfff9fff10227e25bd7fbc7fbd4b78f5fc,0x2087ca83f4eb7e45b8021f2eea522dc15aad5687ccfcfff9fff010f896042ff78ff0214b7908c23e6b75badd6fffffffffeb75a68eb64f5fdafffffffffff5badb7aeafddeab5b3fffffffff35fffe3c8deaebfb768badc57aef5debbd77aef5debbd77afadd6eb6dee69bb4dd6eb6defffffb7bd6eb66fffff36dee6f03175a968bad2bacd9b381ffcdffcdb7b5b5db5b7bd6eb66f996bb4dfffffffffd64ffcd4b703addbdf030f54b6b7362a5a2c2337810433781fffffff37ffffffcd8bad6c6a595b355a96e075bad8472b245d6f4c902cfcfa75badd3f4fd6eb74fd3fa797eabfe9d6eb751caece6566585f4f1a1a8bad56c5d6a536e7fffffffe7ffc,0x3367024fb9bac6b150a7a8526066a4ad6055aad4b2b55ac0ab66eb7eb02d07f5818b50b035c8945a86119ac08219ac0ae385626ad56b03ffffab55ac0a595b355ac0db234da18dfd796848f2f59a0848f37439ed341091f4247493991da6d0ec723e86691c8f35a69bc0e866a5b4308f03c0f03c091e6b4dced76ad36855d8bcb43348e479a9273493991c8e76a92739a96e075b69b8164725b5b9b1743c0bdd52d1742ff702927323ffe6ffc8fc0a5b815cc9a595b355a96e0757fd3700f69abb811e1123f4dc21123dc34fd3ee185ee1a7e9fd22edeedd370f32776b84224723c2385f4f56f8adf2e1e2b6e108ab55aad56c239c3e679f3cbc56f8adf35be9,0x66c2308cd4309a184fe5f97b7e86139a96e055b347f69656a5b8135faaf4bbfb04a4aabd5eaba7355e975ebd8e4aabd8cbbc957a5d64247255ba99dacfefb7ead87956aaf4aef6ad4aadcf256945d5b3c8adadfaaf1ab5fdaaf4a66588e4bf544f22c6963937fe8e0e42dffffffffb76e95263d9b7ea4f4cdf649aa4cdabaa93a7e9ea4e175274fd3fa66f02a4cd4b293364d985f4f56f8adf149f15aa4cdf15b9c09679eb7fe2b66a5bc4b2b55badf4a5bc2aa74eb7e455252de5efca45526119a96f010cd4b7804b3f3ffe7ffc4b78ad56cd7f92de4797b50a238c543ecd4aa7b50cd6f2a87d158993efda849f64fba8668ac4c9f737d9a96f6a19a96a866c,0xc23c0df4dbe9bf1c8c920ff1c44e645c82256cd7faf95b7c7fb9b08e479a917348b9df5f4fed22e736fafa6baffd9e620e6279f7aa87bff6791e4ddfcf3e85b4efbd9e436a77d3cdf05b4ef82da6c08997ac0eb7ec59e43c926062cf2c082156b0308ab581ffffd5aad60577e16d356ab7d4b5f7b3ca5afa79be4b5f25afafafaf95aff2b758d62794f3ca4c0b02ad6055aad56b02c0ab55a9656ab6d7e43de53da392f243c2337392119b798466a724237921d0c27f290f79f97e5bccd847e59a43f02409c0de781a704b5e781e0519611e0781f966eb643f03c8e4b6b7362de7815739a5a2de611e050c2696ffcdfffcbc0a5b8121c59020e43de6ccbff779,0x1845fed6eb6fbff7d61fffbeffdf7fefbff7dadd6df7fefbff7c96beb0f8badd6a5b5bad7faf92d7d4e096bebebebeb0fa32283d87ab5fe7faf95b7d7fb7fb5bad7aa3bb2f3cd31bffffdf5f123bfe96bebe4b302a65eb03adfbadd6eb55badf651cbed3f410ab5816061156eb75be946d3dffab7fead605815baab7feadd6eb5b428da14f457ff75f5fe56b02c0a595badd6addccbc8b93ff651b46d0a6b1ac45d6eb55badd6a4c0b03ffffab55ac0ab5816055bebff8e2244adba88b5bbe9329aff5f6b7362888d926bfd7d1444479a479a229a471125b81be48b9df7c71176bbe117fe6bfd7dffbe48b9cd847be9b7d36fa688a6df08a118466c233781465,0x5fe8b597fafa2d65ebd651ebadd6410bfd08df3fd7d08bfcf5debd64bd97e6759ffdf3fd7dffbe0475f5f6b77dadd67c2df566f811d7c08e7af7daddf259ebbd7aca5afab2ff5f25af88112d7d7d7d7cad7f9febe56df3fedfe7aef5eb2abffbad6531deecbd135c99823811d7d7dde408e4b5f5f2595badfa1bf4a2d95818b65d6fdb2b7218b282156b02c0c22adf5ebfb655205f89d97feadffab58160691cad4079ab7de937acbd38fbb2e3efa71f7d2ff2b5816052cadf5ebfb65db5283d956f2776a907083f4e3ef1f7d2ad6058156fbadab7db2a7b2a4c0b02ad6055ac0b02add6efb4c9fe7fafb5bb0fd6eb75a96d6d87c61f2a961e085fe846f9febe,0xeb7ad764ee46059e7535badfffffffff8bffd6eb7ffffffffe31b864fbf9dfeb75a18d8dfa2527b7ffffffffe6fc1e71eb3758b08ed6eb731c1ed78ecc6fffffffffefeffe88e0c7441e3da2eb75bd6bd78badd6eb410898449ea08580670889d6c4aa3b5b96f3d713add6ffc4ffd86ffb0dff13ad89ffb0dff61b5b1317ffadd6b0dff61bfeff094b33b3fdd074b09d6c4caff5b47abd713add6fbd6bcb6eb1c9ff61986ffab44a7f4cc2b4c0dd44eb626590c37218d6c4c5564d6eb4c4d598a8b98ffb0c6012bfe6330e61b7e967afdfb])) (by decide +kernel))
  have e10 : 19 = n26d10.length:=by decide +kernel
  have f11:=S n26cfg (nx:=n26x10) q10 e10 rfl
  have q11 : L n26T 11 n26d11:=(f11 n26d11 (U 2048 186 [0xa0408801510a1e00811512a4208801514a3e0081101f03c0880101e03c0080f01f03c07c114ffa1c08801501a1800a8bd04a154200f81e03c07c114fea1a08801500a1600a8c503a394640f81f03c07a8381fa0b45a84d06]) (by decide +kernel))
  exact hh6 n26B q11 (by decide +kernel)

def raw : Nat:=14846941538948907027
def wit : Circuit:=⟨[⟨.and,[4,2]⟩,⟨.and,[3,1]⟩,⟨.or,[5,4]⟩,⟨.and,[2,0]⟩,⟨.or,[9,8]⟩,⟨.and,[8,0]⟩,⟨.and,[10,7]⟩,⟨.or,[10,3]⟩,⟨.not,[6]⟩,⟨.and,[14,11]⟩,⟨.or,[15,12]⟩,⟨.or,[13,1]⟩,⟨.not,[17]⟩,⟨.or,[18,16]⟩],19⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 14 :=
  ⟨wit,legal,by decide,hh69 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 14 ≤ t:=by
  by_contra! hlt
  exact hh37 (T:=raw) (Tp:=n26T) (V:=14) (p0:=0) (p1:=2) (p2:=19) (p3:=23)
    (by decide +kernel) (by decide +kernel) n26B n26L h hlt
end PEqualNP.Outside.V_meta_127280__k14

theorem PEqualNP.Outside.V_meta_127280__k14 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846941538948907027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846941538948907027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127280__k14.upper, PEqualNP.Outside.V_meta_127280__k14.lower⟩
