import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128596__k12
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
theorem hh18 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh2 u bank a) : hh2 u bank (inv a):=by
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
theorem hhf {R u} {bank v} (w : Wire R) (h : hh2 u bank v) : hh2 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh6b {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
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
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhf _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh4b {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh2 u bank x ∧ hh2 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh18 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh18 hu ha,hb,cost_inv a,rfl⟩
theorem hh64 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (comb d a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4b hd ha hb
  rw [e,← cx,← cy]
  exact hh6b roots op hp hx hy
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
theorem hh1c {u} {bank : List (Wire Row)} {a} (h : hh2 u bank a) :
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
    (h : Reach u (roots.map observe) p bank) (hit : hh2 u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (observe T) → L ≤ p
def hh6 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh42 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh31 {u roots T L} (hp : proper T) (nT : hhc T = true) (nR : roots.all hhc = true)
    (essential : ∀ a ∈ roots,hh42 T roots a)
    (noRun : hh6 u T L roots.toFinset) : Lower u roots T (L + 1):=by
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
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : hh6 u (W T) K (rootsW R).toFinset) :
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
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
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
theorem hh5 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh4 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh52 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh4 rows) = kept k (hh4 rows a) (ws.map (hh4 rows)):=by cases k <;> rfl
theorem hh2b {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh4 rows (comb d a b) = comb d (hh4 rows a) (hh4 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh59 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh4 rows goal) s (ws.map (hh4 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh52,hh2b] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3a {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh4 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh4 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh2 u bs (hh4 rows goal) → L ≤ q) :
    L + mass (ws.map (hh4 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3b nc (hh59 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh2c (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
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
    have e' := hh18 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh2 u bank (RF f a)) (hb : hh2 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh2 u next (RF f (nb o a b)) ∧ ∀ v,hh2 u bank v → hh2 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2b]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4b (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh2 u bank (RF f (P.getD i 0)):=by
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
      have out:=hh18 hn.1 got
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
  | cons v l ih=>rw [List.map_cons,hh26]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh5c {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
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
theorem hh76 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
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
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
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
def hh25 (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => hh25 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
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
      · exact hh6c ht hct hnx hn ho4 nk sub hi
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
theorem hh66 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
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
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply hh77 ndW hTm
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
      exact hh66 ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=hh78 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh30 {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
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
theorem hh39 {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : (Index.flatten nx) = next)
    (h : hh25 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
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
        exact hh18 rfl av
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
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : hh25 true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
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
theorem hh1 (z b) : Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd : Index Nat:=WX 481 18446744073709551616 32 [0xaaa00000aaa00000000fffff00000000000ffffcccc00000000ffff0aaa00000000ffff000000000000ffccddcc00000000fcfccccc00000000fcccfeee00000000fcccfccc00000000fccccccc00000000faaafaaa00000000faaa0a0a00000000f888f88800000000f0f0f0f000000000f0f0000000000000f000fccc00000000f000faaa00000000f000f0f000000000f000f00000000000eeeecccc00000000ecececec00000000eccceccc00000000cccccccc00000000c0c0c0c000000000aaaaaaaa000000003c0c3c0c000000003a2a3a2a000000003333cccc0000000033330000000000003030fcfc000000003030baba000000000fff0000,0xf0a0f000f0a0f000f030f000f030f000f000f0f0f0f0f000f000f000f000f000f000c000f000c000f00050f0f0f0f000f0005000f0005000f00000f0f0f0f000cccccc00cccccc00cc88cc00cc88cc00cc00cc00cc00cc00aa22aa00aa22aa00aa00aa00aa00aa0000fffff0f0f0f00000ffff0000c0c00000ffff000000000000ff000000ff000000fcfc0000fcfc0000faaa0000faaa0000f0f0f0f0f0f00000f0f0aaaafafa0000f0f00000f0f00000f000aaaafaaa0000f0000000f0000000eeee0000eeee0000eaea0000eaea0000ceee0000ceee0000cccccccccccc0000cccc0000cccc0000c0c00000eaea0000aaaa2a2aaaaa0000aaaa0000aaaa,0xfff0000afffaaaa0fff00000fff00000fff0000000000000f0f0f0f000000000f0f0c0c0f0f0c0c0f000f000f000f000eee04440eee04440ccccccc0ccccccc0ccc0ccccccccccc0ccc0ccc0ccc0ccc0ccc0444cccccccc0ccc04440ccc04440ccc0000cccccccc0ccc00000ccc00000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0aaaaaaa0aaaaaaa0aaa0aaa0aaa0aaa0aaa08880aaa08880aaa0000faaafaaa0aaa0000aaaaaaaa0aaa00000aaa00000a0acece0a0acece0a0aaaaa0a0aaaaa0a0a2a2a0a0a2a2a0a0a0a0a0a0a0a0a055504440555044404440444cccccccc033300000fff0000033300000333000003030c0c03030c0c0300030003000300,0x3030baba3030baba3030baba0000000030303030f0f0f0f0303030303030303030300000303000003000ffff000000003000baaa3000baaa300032223000322230003000300030002aaa2aaa2aaa2aaa2a2a2a2a2a2a2a2a2222f2f22222f2f22222aaaa2222aaaa2222a2a22222a2a2222288882222888822222aaa22222aaa222222222222222222220000222200002020aaaa2020aaaa11114444111144440fffffff0fff00000fffffff00f0f0f00ffff0f00ffff0f00fff0ffff0f0f0f00fff0fff0fff00000fff0fff0ccc0ccc0fff0fff00c000c00fff0fff000000f00fff0fff000000000fff0ccc0fff0ccc0fff0555000000000fff0000fffff0f0,0x4fff4c4c4fff4c4c4ccc4ccc4ccc4ccc4c4c4c4cffff4c4c4c4c4c4c4c4c4c4c4444cccc4444cccc44444444cccc4c4c44444444444444443fff3fff000000003fff00003fff00003f3f3f3f000000003f3f00003f3f00003f003f003f003f003ccc3ccc3ccc3ccc3c0c3c0c3c0c3c0c3bbb00003bbb000033ff000033ff00003333ffff000000003333f0f03333f0f03333cccc3333cccc3333cccc000000003333aaaa3333aaaa33333333000030303333333300000000333330303333303033333000333330003333000033330000330033003300330032fa32fa32fa32fa3222faaa3222faaa3030ffff000000003030f0f03030f0f03030c0c03030c0c0,0xa000aaaaa000aaaaa000a000a000a0008f8f00008f8f00008c8c8c8c8c8c8c8c8aaa8aaa8aaa8aaa8aaa88888aaa88888a8a8a8a8a8a8a8a8a8a0a0a8a8a0a0a88cc88cc88cc88cc88aa88aa88aa88aa8888f8f88888f8f88888cccc8888cccc8888aaaa8888aaaa8888a8a88888a8a888888888cccc8c8c88888888aaaa8a8a8888888888888888777700007777000070707070707070705fff00005fff00005f5f4c4c5f5f4c4c5f5f00005f5f00005555555540404040555555550000505055554444ffffcccc55554444555544445555000055550000550055005500550054445444fcccfccc5050f0f05050f0f050505050505050505000500050005000,0xc000c000ccccccccc000c000cccccc0cc000c000c000c000bbbbbbbb0000b0b0bbbb0000bbbb0000baba3030baba3030baaa3000baaa3000b3b3a0a0b3b3a0a0b3b30000b3b30000afffa0a0afffa0a0aeaeaeaeaeaeaeaeaaff0000aaff0000aaaaffff8080c0c0aaaafafa0000f0f0aaaaaaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaaaa88880000aaaaaaaa80808080aaaaaaaa0000a0a0aaaaaaaa00002222aaaaaaaa00000000aaaaa000aaaaa000aaaa8888aaaa8888aaaa0aaaaaaa0aaaaaaa0000bfbf0000aaaa0000aaaa0000aa22aa22aa22aa22aa00aa00aa00aa00a222aaaaa222aaaaa0a0ececa0a0ececa0a0a0a0a0a0a0a0a000ffff00000000,0xccccccccf0f0f0f0cccccccccccccccccccccccc0000c0c0cccccccc00000000ccccc000ccccc000ccccaaaaccccaaaacccc4444cccc4444cccc0ccccccc0ccccccc0c0ccccc0c0ccccc0000eeeeaaaacccc0000cccccccccccc0000cccc0000cc00cc00cc00cc00caaac888caaac888c8c8c8c8c8c8c8c8c444ccccc444ccccc444c444c444c444c0f0c0f0c0f0c0f0c0c0f0f0eaeafafac0c0f0f0c0c0f0f0c0c0eaeac0c0eaeac0c0c0c0f0f0f0f0c0c0c0c0eaeaeaeac0c0c0c0c0c0c0c0c0c00000eaeaaaaac0c00000eaea0000c0c00000c0c00000c000eaaac000eaaac000ccccccccccccc000ccccc000ccccc000c888c000c888c000c000eaaaeaaa,0xeaaaeaaac000c000eaaac000eaaac000ddddddddccccdcdcddddccccddddccccdddd0000dddd0000ddccddccddccddccd0d0d0d0d0d0d0d0d0d0c0c0d0d0c0c0d0c0d0c0d0c0d0c0cfffcfffccccccfccfffcfffcccccccccfffcccccfffcccccfffcccccccccccccfffcccc0fff0000cfffc0c0cfffc0c0cfffc000cfffc000cfff0000cfff0000cfcf0000efefaaaacfcf0000cfcf0000cfcccfcccfcccfcccf00cf00cf00cf00ceeeceeeceeeceeeceeeccccceeeccccceee0aaaceee0aaaceee0000ceee0000ce0ace0ace0ace0accff0000ccff0000ccccffffccccccccccccffccccccffccccccfcfcccccfcfcccccfcccccccfccccccceeeecccceeee,0xf000ffffc000c0c0f000ffff0000f0f0f000ffff00000000f000fcccf000fcccf000faaaf000faaaf000faaa00000a0af000faaa00000000f000f0f0f000f0f0f000f0a0f000f0a0f000f000f000f000f000f00000000000f000c000f000c000f0005000f0005000f0000000f0000000efefaaaacfcf0000eeeeeeeeeeeeeeeeeeeeeeeeccccececeeeeeeee0eee0444eeeeeeee0000e0e0eeeecccceeeecccceeeeaaaaeeeeaaaaeeee0000eeee0000eeaaeeaaeeaaeeaaececececececececececa0a0ececa0a0eccceccceccceccceaeafafac0c0f0f0eaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeac0c0eaeac0c0eaea0000eaea0000eaaaeaaaeaaaeaaa,0xf3f0f3f0f3f0f3f0f333ffff00000000f333fbbb00000000f333f000f333f000f3330000f3330000f300f300f300f300f2f2f2f2f2f2f2f2f2f22222f2f22222f222faaaf222faaaf222f222f222f222f0ff0000f0ff0000f0f0fffff0f0f0f0f0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0fafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f00000f0f0f0f0f0f000003030f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f05050f0f05050f0f03030f0f03030f0f00000f0f00000f0c0ffffc0c0c0c0f0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f050f050f050f050f030f030f030f030f000fffff000f0f0,0xfcccfcccccccccccfcccfcccc0c0c0c0fcccfccc54445444fcccfccc0000f0c0fcccfccc00000000fcccf000fcccf000fcccccccfcccccccfccc0c0cfccc0c0cfccc0000fccc0000fc00fc00fc00fc00fc00eeaafc00eeaafc00cc00fc00cc00fafafafafafafafafafafafaf0f0f0f0fafa3232fafa3232faaafaaafaaafaaafaaafaaafaaaf0a0faaafaaac080c080faaafaaaaaaaaaaafaaafaaa0aaa0000faaafaaa0a0a0a0afaaafaaa0000f0a0faaafaaa00000000faaaf888faaaf888faaaf000faaaf000faaac888faaac888faaa0000faaa0000fa00fa00fa00fa00f8f88888f8f88888f888f888f888f888f555c444f555c444f5550000f5550000,0xffff0f00ffff0f00ffff0aaaffff0aaaffff00ccffff00ccffff0000ffff0000ffff0000c0c00000ffff000000000000ffcfff00ffcfff00ffccffccffccffccffccddccffccddccffccccccffccccccff0fcc0cff0fcc0cff00ffaaff00ffaaff00ff00ff00ff00ff00f000ff00f000ff00cc00ff00cc00ff005500ff005500ff003300ff003300ff000f00ff000f00ff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfccccc54544444fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccffffccccccccfcccffff00000000fcccfeeefcccfeeefcccfeeeccccccccfcccfeee00000000fcccfcccfcccfccc,0xffffffff0fff0000ffffffff0ccc0cccffffffff0ccc0444ffffffff0ccc0000ffffffff0aaa0000ffffffff0a0a0a0affffffff03330000ffffffff0000f0f0ffffffff0000f000ffffffff0000ccccffffffff0000aaaaffffffff00000000ffffff00ffffff00fffff0f0fffff0f0fffff000fffff000ffffccccffffccccffffccccccccccccffffcccc55554444ffffcccc00000000ffffcc00ffffcc00ffffc444ffffc444ffffc0c0ffffc0c0ffffc000ffffc000ffffaaaaffffaaaaffffaaaac0c08080ffffaa00ffffaa00ffffa000ffffa000ffff8888ffff8888ffff5555ffff4040ffff3300ffff3300ffff3030ffff3030ffff3000ffff3000,0xfffffffffffff000ffffffffffff0000fffffffffcccfcccfffffffff0f0f0f0fffffffff0f0c0c0fffffffff0f00000fffffffff0a0f0a0fffffffff000faaafffffffff000f0f0fffffffff000f000ffffffffdddd0000ffffffffd0d0d0d0ffffffffcfffc0c0ffffffffcfff0000ffffffffcfcf0000ffffffffccccccccffffffffccccc000ffffffffcccc4444ffffffffcccc0c0cffffffffcccc0000ffffffffc444c444ffffffffc0c0f0f0ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaa0000ffffffffa0a0a0a0ffffffff5fff0000ffffffff5f5f0000ffffffff5050f0f0ffffffff33330000ffffffff0ffff0f0,0xfffffffffffff0f0]
def n0T:=0x2626262626262626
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
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 3 5 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=K 23 0x7c9868 512 455 [0xa8491d0bc50943e2fef0f8ae6d0]
def n0d1:=F Wd 481 (Y n0w 497 512 [0x2f707])
def n0x1:=(B n0d1)
def n0d2:=F Wd 481 (Y n0w 497 512 [0x934dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 481 ((U 512 56 [0x541fcd0]).take 3)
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
  exact hh5 n0B q3 (by decide +kernel)
def n1T:=0x6262626262626262
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 3 5 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=K 23 0x7c9868 512 455 [0xa83c5d0d550943e2fef0f8ae6d0]
def n1d1:=F Wd 481 (Y n1w 497 512 [0x29f3c])
def n1x1:=(B n1d1)
def n1d2:=F Wd 481 (Y n1w 497 512 [0x934dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 481 ((U 512 56 [0x541fcd0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 4 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh5 n1B q3 (by decide +kernel)
def n2T:=0x2262226222622262
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,6,14)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6142) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (JC 16 5 0x4614414314110))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,5,6,9,13],[0,2,3,4,7,8,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 5 5 11 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n2d4:=F Wd 481 (Y n2w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4 : L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n2B q4 (by decide +kernel)
def n3T:=0x6a6a6a6a6a6a6a6a
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 4 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=K 15 0x7918 512 455 [0xf1f86a050683a3e2fe]
def n3d1:=F Wd 481 ((U 256 64 [0xe8d0]).take 2)
def n3x1:=(B n3d1)
def n3d2:=F Wd 481 (Y n3w 497 512 [0x9f9713])
def n3x2:=(B n3d2)
def n3d3:=F Wd 481 ((U 512 56 [0x541fcd0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 8 170 [0x306a]) (by decide +kernel))
  exact hh5 n3B q3 (by decide +kernel)
def n4T:=0x2a6a2a6a2a6a2a6a
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xcccc,4,[0,2,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6412) n0B n0L (by decide +kernel)) (zNil))
def n4C:=(BC (JC 16 5 0x4614414314110))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,3,5,6,9,11,13],[0,2,4,7,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 5 7 9 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n4d4:=F Wd 481 (Y n4w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 8 170 [0x118000011]) (by decide +kernel))
  exact hh5 n4B q4 (by decide +kernel)
def n5T:=0x6a2a6a2a6a2a6a2a
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,6,14)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0xcccc,4,[0,2,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 5 0x4614414314110))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,3,5,9,11,13,14],[0,2,4,6,7,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 5 7 9 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n5d4:=F Wd 481 (Y n5w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x118000011]) (by decide +kernel))
  exact hh5 n5B q4 (by decide +kernel)
def n6T:=0x2a2a6a2a2a2a6a2a
def n6R : List Nat:=[0,1,2,3,4]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,6,14),(4,14,30)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0xcccccccc,5,[0,2,3,4],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x86412) n2B n2L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 12 0x6916816616414614416316114314116a10))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,3,5,9,11,13,14,17,19,21,25,27,29],[0,2,4,6,7,8,10,12,15,16,18,20,23,24,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 12 13 16 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n6d5:=F Wd 481 (Y n6w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 6:=by
  have f5:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 4) rfl rfl
  have q5 : L n6T 5 n6d5:=(f5 n6d5 (U 16 128 [0x111ba98760000000005432]) (by decide +kernel))
  exact hh5 n6B q5 (by decide +kernel)
def n7T:=0x8f8a8f8a8f8a8f8a
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,3,7,8,9,10,11,15],[0,2,4,5,6,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 8 8 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n7d3:=F Wd 481 (Y n7w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n7B q3 (by decide +kernel)
def n8T:=0x7272727272727272
def n8R : List Nat:=[0,1,2]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 4 4 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w : Code:=K 7 0x64 512 455 [0xf8d41fcd0]
def n8d2:=F Wd 481 (Y n8w 497 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 3:=by
  have f2:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 1) rfl rfl
  have q2 : L n8T 2 n8d2:=(f2 n8d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n8B q2 (by decide +kernel)
def n9T:=0x3072307230723072
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xff,3,[0,1,2],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x642) n8B n8L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 1 0x0))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,4,5,6,12,13],[0,2,3,7,8,9,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 1 6 10 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n9d4:=F Wd 481 (Y n9w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n9B q4 (by decide +kernel)
def n10T:=0x7f227f227f227f22
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,11,15),(3,0,8)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,5,8,9,10,11,12,13,14],[0,2,3,4,6,7,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 0 9 7 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n10d3:=F Wd 481 (Y n10w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n10B q3 (by decide +kernel)
def n11T:=0x3f007f223f007f22
def n11R : List Nat:=[0,1,2,3,4]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,11,15),(3,0,8),(4,1,17)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0xaaaaaaaa,4,[1,2,3,4],true),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff,4,[0,1,2,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x86421) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n10B n10L (by decide +kernel)) (zNil))))
def n11C:=(BC (JC 32 5 0x821892c29))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[1,5,8,9,10,11,12,13,14,24,25,26,27,28,29],[0,2,3,4,6,7,15,16,17,18,19,20,21,22,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 5 15 16 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=K 87 0x770af264e4c9fc4c9c51d0 512 455 [0xc9f9751e2a8671a1e6d368a974aa2d0a831979bb9bac45b2510a5619f9367a4cee618aaf378d7602317fc5fde39b081d1e1]
def n11h : Code:=K 11 0x5d0 8 1365 [0x2b222]
def n11d3:=F Wd 481 (Y n11w 497 512 [0x159be80f3eddd245e9387498c])
def n11x3:=(B n11d3)
def n11d4:=F Wd 481 (Y n11w 497 512 [0x1eec7bddcf9798f2fd1e5ea3cbe479788f2fe14bbd50ad6afaaee8bbd10c8bcd4e179a4117a48e17a98117a4f617a9fe17a4b617a4cc2fb12ef48be6a32f9a98c,0x1bddacdf35b77d88377a40e3d9e])
def n11x4:=(B n11d4)
def n11d5:=F Wd 481 (Y n11w 497 512 [0xb779a17bc56bdd5dcf97d89779a615de9245e6a7045e6a470bcd4808bcd4f6179a96c2f352fc2f353185e6a66179a5de6a4c])
def n11x5:=(B n11d5)
def n11d6:=F Wd 481 (Y n11w 497 512 [0x379a9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 7:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0x99879682726555]) (by decide +kernel))
  have e4 : 30 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5 : L n11T 5 n11d5:=(f5 n11d5 (U 64 85 [0x40438801008041038407c26a20994e109848208b4488024494ca48d4420877cc38378e0dd0dc5023c431508a0db5824045c21891460c10412050c11c0104]) (by decide +kernel))
  have e5 : 17 = n11d5.length:=by decide +kernel
  have f6:=S n11cfg (nx:=n11x5) q5 e5 rfl
  have q6 : L n11T 6 n11d6:=(f6 n11d6 (Y n11h 5 32 [0x1e469e00008ce3e7e655961007c46975ae49a74012e9b]) (by decide +kernel))
  exact hh5 n11B q6 (by decide +kernel)
def n12T:=0x20e020e020e020e0
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,6,14)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[5,6,7,13],[0,1,2,3,4,8,9,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 4 12 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n12d3:=F Wd 481 (Y n12w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n12B q3 (by decide +kernel)
def n13T:=0x2a00ea002a00ea00
def n13R : List Nat:=[0,1,2,3,4]
def n13E : List (Nat × Nat × Nat):=[(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,14,30)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0xcccccccc,4,[0,2,3,4],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x86412) n12B n12L (by decide +kernel)) (zNil))
def n13C:=(BC (JC 16 1 0x0))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[9,11,13,14,15,25,27,29],[1,3,5,6,7,8,10,12,17,19,21,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 1 8 16 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n13d4:=F Wd 481 (Y n13w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n13B q4 (by decide +kernel)
def n14T:=0xc0eac0c8c0eac0c8
def n14R : List Nat:=[0,1,2,3,4]
def n14E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,3,11),(4,1,17)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xaaaaaaaa,4,[1,2,3,4],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x86421) n7B n7L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 1 0x0))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[3,6,7,14,15,17,19,21,22,23,30,31],[1,2,4,5,10,11,12,13,16,18,20,25,26,27,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 1 12 16 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n14d4:=F Wd 481 (Y n14w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n14B q4 (by decide +kernel)
def n15T:=0xe4e4e4e4e4e4e4e4
def n15R : List Nat:=[0,1,2]
def n15E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  zNil
def n15C:=(BC [])
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 0 4 4 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15d2:=F Wd 481 ((U 512 56 [0x541fcd0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 3:=by
  have f2:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 1) rfl rfl
  have q2 : L n15T 2 n15d2:=(f2 n15d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n15B q2 (by decide +kernel)
def n16T:=0xe4ece4ece4ece4ec
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,3,11)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[2,3,5,6,7,10,13,14,15],[0,1,4,8,9,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 0 9 7 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n16d3:=F Wd 481 (Y n16w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 4:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n16B q3 (by decide +kernel)
def n17T:=0x3e3e3e3e3e3e3e3e
def n17R : List Nat:=[0,1,2]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 5 3 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=K 15 0x7914 512 455 [0xaccc1a0467f543e3e1]
def n17d1:=F Wd 481 ((U 512 56 [0x2b2fe]).take 2)
def n17x1:=(B n17d1)
def n17d2:=F Wd 481 (Y n17w 497 512 [0xce893])
def n17x2:=(B n17d2)
def n17d3:=F Wd 481 ((U 512 56 [0x541fcd0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f1:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 0) rfl rfl
  have q1 : L n17T 1 n17d1:=(f1 n17d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n17d1.length:=by decide +kernel
  have f2:=S n17cfg (nx:=n17x1) q1 e1 rfl
  have q2 : L n17T 2 n17d2:=(f2 n17d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n17d2.length:=by decide +kernel
  have f3:=S n17cfg (nx:=n17x2) q2 e2 rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh5 n17B q3 (by decide +kernel)
def n18T:=0xe3e0e3e0e3e0e3e
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 5 0x4614414314110))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,4,5,9,10,11],[0,6,7,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 5 8 8 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n18d4:=F Wd 481 (Y n18w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh5 n18B q4 (by decide +kernel)
def n19T:=0x3e043e043e043e04
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,2,6),(3,1,9)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xf0f,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n17B n17L (by decide +kernel)) (zNil))))
def n19C:=(BC (JC 32 4 0x820c500))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[2,9,10,11,12,13],[0,1,3,4,5,6,7,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 4 6 10 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=K 19 0x7a298 512 455 [0x1a18cb264ea050f8f86e6fe]
def n19d3:=F Wd 481 (Y n19w 497 512 [0x147a6689])
def n19x3:=(B n19d3)
def n19d4:=F Wd 481 (Y n19w 497 512 [0x5aa677a7e74f9])
def n19x4:=(B n19d4)
def n19d5:=F Wd 481 ((U 512 56 [0xc9d41fcd0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 6:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n19d3.length:=by decide +kernel
  have f4:=S n19cfg (nx:=n19x3) q3 e3 rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x2a9010c]) (by decide +kernel))
  have e4 : 3 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (U 8 170 [0x1b6db6cca40000180000]) (by decide +kernel))
  exact hh5 n19B q5 (by decide +kernel)
def n20T:=0xe040e040e040e04
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,2,6),(3,1,9)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[2,9,10,11],[0,1,3,4,5,6,7,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 0 4 12 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n20d3:=F Wd 481 (Y n20w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 4:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n20B q3 (by decide +kernel)
def n21T:=0xe043e040e043e04
def n21R : List Nat:=[0,1,2,3,4]
def n21E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,2,6),(3,1,9),(4,12,28)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xffff,6,[0,1,2,3],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x8642) n19B n19L (by decide +kernel)) (zNil))
def n21C:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314012312212112010421411)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[2,9,10,11,12,13,18,25,26,27],[0,1,3,4,5,6,8,14,15,16,17,19,22,24,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 25 10 16 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n21h : Code:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148308338bdaa2]
def n21d6:=F Wd 481 (Y n21w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7:=by
  have f6:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 5) rfl rfl
  have q6 : L n21T 6 n21d6:=(f6 n21d6 (Y n21h 25 32 [0x4003298840fdfbcfdd79c70edbacbcdadad538c3f5d]) (by decide +kernel))
  exact hh5 n21B q6 (by decide +kernel)
def n22T:=0xee4cee4cee4cee4c
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,1,9)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  zNil
def n22C:=(BC [])
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[2,3,6,9,10,11,13,14,15],[0,1,4,5,7,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 0 9 7 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n22d3:=F Wd 481 (Y n22w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 4:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n22B q3 (by decide +kernel)
def n23T:=0xee44ee4cee44ee4c
def n23R : List Nat:=[0,1,2,3,4]
def n23E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,1,9),(4,3,19)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0xf0f0f0f,4,[0,1,3,4],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x86042) n16B n16L (by decide +kernel)) (zNil))
def n23C:=(BC (JC 16 1 0x0))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[2,3,6,9,10,13,14,15,18,22,25,26,27,29,30,31],[0,1,4,5,7,8,12,16,17,19,20,21,23,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 1 16 15 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n23d4:=F Wd 481 (Y n23w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 5:=by
  have f4:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 3) rfl rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n23B q4 (by decide +kernel)
def n24T:=0x3e0c3e0c3e0c3e0c
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 3 0x4314110))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[2,3,9,10,11,12,13],[0,1,4,5,6,7,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 3 7 9 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n24d4:=F Wd 481 (Y n24w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 4 256 [0x9000]) (by decide +kernel))
  exact hh5 n24B q4 (by decide +kernel)
def n25T:=0xe043e0c0e043e0c
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,3,19)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n20B n20L (by decide +kernel)) (zNil))))))))
def n25C:=(IC 16 (BC (JC 64 16 0x610584967a50c142850a9418590141a60630a10200)) (BC (JC 64 7 0x1a816605aa168851016225961)))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[2,3,9,10,11,12,13,18,25,26,27],[0,1,4,5,6,7,8,14,15,16,17,19,22,24,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 23 11 16 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=K 111 0x73b64e4c9f264e4c724f151ae258 512 455 [0xc9e73c9b0d564b238ec3e1b0176b8d7eb555a9d4a190b8340e049444210f849200aa6ce82d8bc5daccfe3de7e5f194047f1f0d41a1e6d9214b4467f632e7e2]
def n25h : Code:=K 47 0x79f4c93a2894 32 819 [0x82928bdcd628f644d69854821dcc5]
def n25d4:=F Wd 481 (Y n25w 497 512 [0x62b217f5f9452fe3703fb6b062febf38d42fe8d517d11945d2514917f42a8c5642febf3a043d1a07d0225])
def n25x4:=(B n25d4)
def n25d5:=F Wd 481 (Y n25w 497 512 [0x5e949442fa340dafea5f15940fea481f95149165cb6bfd7f1a03fa3907f4481fd2207f49210bfa56545f4680f4a881fd02a51ecfc6944a2fa3407f1a81fd0289,0x3d7d9bd7e9bd7c9bd7d1bd7e1bd7febd7deba97f5d697f1d697f2d697f4d603f8ce685b2fe943517f4aea8be8d01fc6a485fd29945f468017b3c1ba52fce5a0,0x5972daff5fc23417d1a391dafe3045675ac85fd7d5bd7e5bd6cbfe7af8b7afe3bf1cd])
def n25x5:=(B n25d5)
def n25d6:=F Wd 481 (Y n25w 497 512 [0xbe8d05972daff5fc6a5fc2b01fd1c83fa72d0bfa5242fe955517f4a885fd2a48bfa042fe954a2fe949517f4a89])
def n25x6:=(B n25d6)
def n25d7:=F Wd 481 (Y n25w 497 512 [0x17f4a])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 8:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 16 128 [0x88]) (by decide +kernel))
  have e4 : 16 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 64 85 [0x285b98214514411a9500a06645141031000440c60011000460400c418412108514519e1e54d419d34275d19728a6c088a6850c40d76041039098c10e064b01c,0x1e1581c799f043]) (by decide +kernel))
  have e5 : 59 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6 : L n25T 6 n25d6:=(f6 n25d6 (Y n25h 23 128 [0xbbbbbbfbbbbbbc90933b433d7d7d7d6723d490837b0a6e6affeff7f6482642c2c0222d20268715771ffe1cc99269a622f198f67b363d1ab24b4579525defffd7,0x2e3ffc39da4902ca2796c866112ba3951af8c1253f3babffba794d554a2a2da82571a65f525895b5ffdd59c95dbb61356d0cad58b65e4b5b452b568e08249077,0x47bd9256f136cc8e9945855911d3af7aff7dd6c2d149b65c74b69ad64968b681ef5fefbc9daca492a89943b1da299c4ccca0fcfe123ffb8a28041975482d8907,0x92d2a749fbfba6a8d4c39228b8b630304c9349554dbdfdf77bb4b50976bb26e3351930e3f4902b4c536653780145f7f7494f8490833048a602c1adeef607b87f,0x659ea59bffffffffffff3628c6d852e587773666a11b674b973affff0ae9f0061c9319248]) (by decide +kernel))
  have e6 : 15 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7 : L n25T 7 n25d7:=(f7 n25d7 (U 64 85 [0x1991830d89037061a10d78c37861a075b89f04004004004005a025040040040]) (by decide +kernel))
  exact hh5 n25B q7 (by decide +kernel)
def n26T:=0x4440c4c04440c4c
def n26R : List Nat:=[0,1,2,3,4]
def n26E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,6,14),(4,3,19)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  zNil
def n26C:=(BC [])
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[2,3,6,10,11,18,22,26],[0,1,4,5,7,8,9,14,15,16,19,20,23,24,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 0 8 16 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n26d4:=F Wd 481 (Y n26w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 2 512 []) (by decide +kernel))
  exact hh5 n26B q4 (by decide +kernel)
def n27T:=0x3eee3eee3eee3eee
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n27C:=(BC (JC 16 4 0x4714610441))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 4 11 5 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=K 9 0x1c4 512 455 [0xfe687c72750]
def n27d4:=F Wd 481 (Y n27w 497 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 4 256 [0x3805]) (by decide +kernel))
  exact hh5 n27B q4 (by decide +kernel)
def n28T:=0xeee3eee0eee3eee
def n28R : List Nat:=[0,1,2,3,4]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,12,28)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x86420) n4B n4L (by decide +kernel)) (zNil))
def n28C:=(BC (JC 16 10 0x6a16816616414714616316110441))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,5,6,7,9,10,11,12,13,17,18,21,22,25,26],[0,4,8,14,15,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 10 16 12 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n28d5:=F Wd 481 (Y n28w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 6:=by
  have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (U 16 128 [0x9876540003211]) (by decide +kernel))
  exact hh5 n28B q5 (by decide +kernel)
def n29T:=0x3eee0c4c3eee0c4c
def n29R : List Nat:=[0,1,2,3,4]
def n29E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,6,14),(4,1,17)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x86420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n27B n27L (by decide +kernel)) (zNil)))))))
def n29C:=(IC 16 (BC (JC 32 16 0x648a3c51a28b1448b1c5862c11438a0c502247122890c48230)) (IC 16 (BC (JC 64 16 0x8a224a388d2a20591281821a48612006b45a9168459d16645951)) (BC (JC 64 9 0x22195268058c182644a3911267860511263860d952))))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[2,3,6,10,11,17,18,19,21,22,23,25,26,27,28,29],[0,1,4,5,7,8,9,12,13,14,15,16,20,24,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 41 16 16 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=K 71 0x73a86d939327c99388 512 455 [0xc9e73c6f4f8e5bc3507f78b1b44984aa531c8d4622f0579b6da8b75a295489948214e637f34ad0cd0]
def n29h : Code:=K 83 0x79649b9c993c993897898 64 682 [0x75a5c228f38059b2c4a258607d955445034c2481850c19e48a979899c4c78d2]
def n29d4:=F Wd 481 (Y n29w 497 512 [0xbeabaf92ebf8b0])
def n29x4:=(B n29d4)
def n29d5:=F Wd 481 (Y n29w 497 512 [0x5f3269f3cb2be64d6ab1bcf5f22baf965d7cd2ebe516d3539c0b4f9df02be7078af9c2e2b539c262f3ad022be75bd15f3834])
def n29x5:=(B n29d5)
def n29d6:=F Wd 481 (Y n29w 497 512 [0xbfa8f5f32b69f3add3e7420af9c0e2be70d8af9c162be70115f380c])
def n29x6:=(B n29d6)
def n29d7:=F Wd 481 (Y n29w 497 512 [0xbe70])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 8:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4 : L n29T 4 n29d4:=(f4 n29d4 (U 2 512 []) (by decide +kernel))
  have e4 : 3 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (U 64 85 [0x1c7186a28a5a00adc6da02a81f02979e9246a398099c]) (by decide +kernel))
  have e5 : 18 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6 : L n29T 6 n29d6:=(f6 n29d6 (Y n29h 41 64 [0x1d65e97e7c30ce4e384ffb12385b85f2f497259a6ac93671994bfffbb7dadab5a6239da08000007ffd718623ae3ece0b40e5e6ec861ed9f39fefd387686658dd9,0x1fda5ecf9db99e22945c679db56498e3ae7ff82b8fb3c76c7e5f66a87a9c4b39fae9f6d64b63fffbb86fd5bd5967d65cf31eca6993e4d5269d9522fb5a76a774b,0x77ed1582bc8229148cef4cde3a244facd9cf3bf]) (by decide +kernel))
  have e6 : 9 = n29d6.length:=by decide +kernel
  have f7:=S n29cfg (nx:=n29x6) q6 e6 rfl
  have q7 : L n29T 7 n29d7:=(f7 n29d7 (Y n29h 41 64 [0x1dfb196db6db6d53fef94cdae96db6c3e6c871b6dae1c21]) (by decide +kernel))
  exact hh5 n29B q7 (by decide +kernel)
def n30T:=0xeee04440eee0444
def n30R : List Nat:=[0,1,2,3,4]
def n30E : List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,10,14),(3,6,14),(4,1,17)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0xf0f0f0f0,4,[0,1,3,4],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x86142) n20B n20L (by decide +kernel)) (zNil))
def n30C:=(BC (JC 16 1 0x0))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[2,6,10,17,18,19,21,22,23,25,26,27],[0,1,3,4,5,7,8,9,11,14,16,20,24,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 1 12 16 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=K 11 0x724 512 455 [0x327507f343e39c]
def n30d4:=F Wd 481 (Y n30w 497 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 5:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n30B q4 (by decide +kernel)
def n31T:=0xeee04443eee0c4c
def n31R : List Nat:=[0,1,2,3,4,5]
def n31E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,6,14),(4,1,17),(5,3,35)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x5555555555555555,6,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0x3333333333333333,5,[0,2,3,4,5],false),(0xcccccccccccccccc,5,[0,2,3,4,5],true),(0xf000f000f000f,4,[0,1,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xff00ff00ff00ff00,8,[0,1,2,4,5],false)]
def n31z1 : List SliceD:=[(0xffff0000ffff,5,[0,1,2,3,5],false),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xffffffff,8,[0,1,2,3,4],false),(0xffffffff00000000,5,[0,1,2,3,4],false)]
def n31Z : List SliceD:=(n31z0 ++ n31z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (zAppend (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0xa86420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0xa86421) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0xa86402) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0xa86412) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x860042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0xa86142) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0xa80642) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0xa81642) n25B n25L (by decide +kernel)) (zNil))))))))) (show hh0 n31R n31T n31z1 from zCons (mkMap (m:=0xa08642) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0xa18642) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0xa8642) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x1a8642) n30B n30L (by decide +kernel)) (zNil))))))
def n31C:=(IC 384 (IC 192 (IC 96 (IC 48 (IC 16 (BC (JC 64 16 0x43e50b941e503923e48b921e48398ee7886e617982e603962e5839)) (IC 16 (BC (JC 64 16 0x86be5ab969e5a3967e59b965e593947e51b945e513963e5879)) (BC (JC 128 16 0xa1619c0d6102aae231521040aa20755040ea990dd5411baa247755044e941029)))) (IC 16 (BC (JC 128 16 0xa46104c2048c0908920a2c626c882956103aae20754cc6eab08dd5133baac2274408c4d51052)) (IC 16 (BC (JC 128 16 0xad44048845a08291034526892c1a28d5903a416b755240e9104a2016302c226cd841543082)) (BC (JC 128 16 0xa54375544548804d1223a2252cc06c59814729a166054ad4e9900a23302ae4414d6a6b910134a9))))) (IC 48 (IC 16 (BC (JC 128 16 0xae21754ac6eac88a951323a6012884029a2cd042aa854405450aaa89129502252b120155444e8c5510ba)) (IC 16 (BC (JC 128 16 0xa92274c406c58013001621288400889105589002200244248a8d7112aa284a549014ac580557113a)) (BC (JC 128 16 0xab22a5408b4aa085d332182034a80e8854d2a052ab2275408aeab488553353aae2214d04529a08a9113452)))) (IC 16 (BC (JC 128 16 0xac40755c80eaa98dd5621baa26b755884eab515d22110a23534c814ab88d553203aaa2375448ceacc85559908a)) (IC 16 (BC (JC 128 16 0x6144055a46aaad95d51b2ba6840a552c8ea8591d20516352ce26340d8b1aaa28ba557014ac59c5592052)) (BC (JC 128 16 0x6b86750ad6eac9a2d2035ba426b7564d6eac5add34a03a654414d680eab510558b45a426974d2d6e901a29223182)))))) (IC 96 (IC 48 (IC 16 (BC (JC 128 16 0xae23754cc0ea8999d57903a665340caaab08554341b3611566454a821695610baa580a54ac0eabc89d5032ba)) (IC 16 (BC (JC 128 16 0x850345154acd02958b30aaa80a55c86e9984d5303aa26a755e80e9814d3302a6263150f658d885534052)) (BC (JC 128 16 0x66607509014a021293229a7607548c0e98991d56a3baa4611544ce2a028d0472a446614cc882a8a39559b02a)))) (IC 16 (BC (JC 128 16 0x606675010d498999d434052ad2315050b4aa184532b03a6760750b014a021693132ba6880a50b260a12932303a)) (IC 16 (BC (JC 128 16 0x628e5488c049a181d34b03a6a607558882a01a295620baa9605552c0e9819dd3033aa8087a4c4ceea1e02950b30a)) (BC (JC 128 16 0x8e605505154a2a02951330a6760550165944c440528088a556c0e9904d4303a626874c4d4e885a2551c72a))))) (IC 48 (IC 16 (BC (JC 128 16 0x6247748f01491581d10220a204404c50aaa0912942b02a4460748ec0e91981d2240528044a4c488e981a9d404552)) (IC 16 (BC (JC 128 16 0xa662550206bc8dd5691baa682a54cc4eabc85d5690baa562554b054a9589d224302af427540d2e9811dd4023d2)) (BC (JC 128 16 0xae447489260a8b549a862754cd02aba0a93409af43755a86eaa98953133aaaa82a554c4ea89a1d3129)))) (IC 16 (BC (JC 128 16 0x8287a4d1054aa589532313aa660154ac00a9580533313a8482a4c0c8e91e4d723ba68449562892ac511d42a9)) (IC 16 (BC (JC 128 16 0x606874d2c4e9a989d4134528a6894d1152acda2559a202b0689560880abd05d54b13a6762550f05499d89d32b13a)) (BC (JC 128 16 0xa144048f05491589d4123d2604424c10aaa1589522313a4762748cc4e9120a930223a68627511054a0a22930a9))))))) (IC 192 (IC 96 (IC 48 (IC 16 (BC (JC 128 16 0x6782554d174a0a4d542524482748f04e91512923413ab220154b04aa0111d225182528c06c510151a202)) (IC 16 (BC (JC 128 16 0xb2601543094a0191d4251ae2304c904aa962e933412ab147a5648f491609d4023ba47a3510b49a20a5342252)) (BC (JC 128 16 0x8786a500ccea1a8d642d2658275470b4ac18454032ba85a2cf04ea1a1e932413aa68aa553094a9980133413a)))) (IC 16 (BC (JC 128 16 0x826b5500d6eac9a2935c12a688274d304aa09a554034bab168a4d304e9ae09d35413ab246a54b154a019dd43d1)) (IC 16 (BC (JC 128 16 0x4447a48e88e91511d50a23aa2660504c8aac51a94551b266155d04aa01a1d4451806a74d115499910141344a)) (BC (JC 128 16 0xac46756489499d4d6a23a6b4474ca88e9954d8a2528544a50acaaac591556223aaa64754cd0eac11292323ba))))) (IC 48 (IC 16 (BC (JC 128 16 0x4460050accaaba1552242d28644a4cb0aa88e155223452b36754cf0aaac911d33b32a86b354ceeab11dd5335ba)) (IC 16 (BC (JC 128 16 0x4468948ecaeacd9553011b344a5590aa99a1553242aa698554d70aa9161552342aab34754830aa90a155562202)) (BC (JC 128 16 0xa268948c84e9094a1223aa168b542d1290511d2320ba41528ccee9a21ad22333a476674890d491e16933223a)))) (IC 16 (BC (JC 128 16 0x68447489114aa195d23343a8844a48cd6e9a511d2334baab65554cd1691119d23223aa568b4888ae91d4d1345a)) (IC 16 (BC (JC 128 16 0x8547a488cae91612951322a22928ac8e9919955722baa56b74d28ee9991dd59a3ca666455510f4a95a1d50a3ba)) (BC (JC 128 16 0x646754d2c8ea1516522c9852294c4661486550b22a21928f15491da9d22b53a8a47a48f0d4a191e932a3ba)))))) (IC 96 (IC 48 (IC 16 (BC (JC 128 16 0x676475090b499995d42c252a8859508d14a15a2559323ab16474c8cee9999dd4243d28784a4cac8ea9239557a23a)) (IC 16 (BC (JC 128 16 0x6768750b114acd95d57a3baa865550ad149ad05d32a0baac465552c8a9a212932212aa268a482c8a905ad550b452)) (BC (JC 128 16 0x42665482ccaa19a2954b32aaf4674d10f699d99d32b33aaa6674ccceaaaa1a959a3d2a26574cad0ea221693532ba)))) (IC 16 (BC (JC 128 16 0x656a74cb1caacd91533a33a6887a4c882a9059dd43b452ac45554f1caaaa1e93533baa9677542cee9a599d344352)) (IC 16 (BC (JC 128 16 0x41685480a681a2957202aad40555a80e99da9d43c5528e67550b154a2a1e93433ba8887a50f114ab919d32402a)) (BC (JC 64 16 0x426ae90a3aa8e41a905aba418eea3507a4186ea1507a6841e9ad06a4169e9a506a6941e9a614168e9a907a))))) (IC 48 (IC 16 (BC (JC 64 16 0xa244aa390aa6b42a9a50aa6a42e9a10ba4742e9110ba6b42e9a50baa963ea990aaa923eaac87aa542a9063aa)) (IC 16 (BC (JC 128 16 0xb34575608aeab519d34a2baa568a48aa51dadd35a22a446b548e8ae91511558a22aae44555a88aa91a292229)) (BC (JC 128 16 0x696b54d6d2ea91a5d583452685344d0aa9da295723aaad4755448ea911add35a32a6b46748ca699a2959a2aa)))) (IC 16 (BC (JC 128 16 0xa66b54d4a6c5a9d58b52ab368a54cd4aa95a9551352aa7697488d2e91da5d32a202436974d30cea15a5d34c03a)) (IC 16 (BC (JC 128 16 0x8e8b74d51ca99a39530c72a68219514d14aba1d54029436b7544d6aaad81534b53aa88e54d31caaae39558b5aa)) (BC (JC 128 6 0x2bd15d534452ac4575588b2a9622950b43a))))))))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[[]],[2,3,6,10,11,17,21,22,23,25,28,29,38,42,53,57],[0,1,7,9,14,16,20,24,30,31,35,39,43,46,48,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 758 16 16 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=K 129 0x1e770e0e77264e479227ec81f391d1a60 512 455 [0x1f17f7968e4e433a18dcc9ddc339e3f0f4272af11f2a6914711be1af76098b70dd65a3503dc7a79a6cd02f15ba2ec3e727c9e2da6ff63e7c51cc5580a532671b09ecca612c95f7b2750]
def n31h : Code:=K 1517 0x1fadc991be4c9c993c9939327e4c64e4c9e4c64f93273ac8992da649fe4c9c98e48f1b726464e4c9b1ff264e4c9e4c9c993e4c9c993c9939327e4c9c993c9939327c99393279327264fe4c99393279327264f9327264f264e4c9fc99393279327264f9327264f264e27c99393279327264ffc99393279264f264c9c8f2d1361f25a39364e4c93fc993932793193c9323d6897263c4d325ede4c9c993e4c9c993c9939327f264e4c9e4c9c993c9939327c932713d31879f51318b27925e84 1024 409 [0x1df739cb71dc36cdaa6a5a867d99639876157c5e9745c56d59d6357d464c52f4b91b45d144491043d0c41504404fc3d4f4398dd330c9318c12f0b72d8a12749c264952488d200791bc6819060130350d002b62cbb2ac7b1ac2acaafab696a32859ae6797a4c92a418fa2f89e2589205811ee66d88609765a9414e9374c92b499254751a4390b3c4f0358b4298a426c9124072194380ce75779dc5b109388d13089e1b4570b00f02eea6795b081a35783d0202f9403b0280908ee179d5506417520aa6c02864c771d4420487dbd2c891dc42a0510f82b9ee709aa659725591622885db6d1a6084456618b5f9785c9624d927491063d8ee360d2340b0260962508119c4d96e386895a53cdc31c9a1fadd6b46a1743164044075150e6deb7259754031a61082cf936c5913dac52454631bd6581c9a5af2ac7b1c455bd8321aed4b3ec3afeb4ac2aea768fa2e8aa26819fa7499a4e922428f63b8ea398de308a2268721884a0e822017fdeb795e3781d6719bc619735a5615714c5293c4e52a4a5234892147d1342107408f73bced3acea3a4e4368ba27c972308b224821d07012041092ba9123f809ec749cf735b563d35338c82c8b11d85c1003f0f2e0b6eb1769b64ece017a5d141c2550e331463162538b1d90042932c0009c22bd6f3a99e4751344b19a5a04774c4a6107c875b7540b51cc43774493b0b9b6ad93659c69d51,0x7c53056c5b12c0af6b5acea7a204e01a87a0e7698a498f2368ca1b86a116eda46818a5dd3048118435033f8f8384d7350d333cc42ecb329c8a214620dc26046bba4e7396a177f1e2785d76ad915654550933470c32f4a983e0d590f23295d1e8160380c7218d2101a06083042f2bc2efbb9fd5490a9454e1b0140a8e504ef1b32c9b0692a354d35640745a5685795d55750d3f4a0ad2808819a2b3ece71e05b648e812c5665d8303430baee9ba2e7b9ae5b92e381de85990016a0a6c9533ccc01483a0b81e5001b186e2b5ed6b56d3b4ad1b42beaf2b9ae2b6aaeaaaa6a8a96a3a8a9fa6a97a4686a027a9ca719be6e9b268992639825f9625694a4f9364b8d2338ba238821e86614831fe7edf97ddf67d5f47c9f17b5ea761d0731ca725c5705c06fdbe6e9b96e1b16b99d65594625816017f5f57b5c16f5b96b595605615652d475113e4f5384b51e46516444ff3f4fa37cde334bf2f8b82bcae2b0a528ca224c8f238872187f1b85f118360b42501c05012edbb2dfb3acdadeaca92a1a829ea729ba6698a5694a428ea12829fe7d9f2799e2779b66195e5491a438d6318b62a8a61f85a1584e0981a03801fa7e1f37c1ef7a5e6]
def n31j : Code:=K 1559 0x7fceb227138b4c9dc993c98c9c94f49bb9322713c9be4c9c993c9939322bf264e4c9e4c9c993e4c9c993c9939327ff264e4c9e4c9c993e4c9939327c99393279327264fc99393279327264f9327264f264e4c9fc99389c993c9939327c9939327932724fc993927138a6ed09b89c5a3f9364e4c9f264e4c9e4c64f9264753872e89724f98cc9772647c99393279327264ff264e4c9e4c9c993e4c9939327c9932724e64c97b5a895c93713931ee864de4c9c993e4c9c993c993931f9327264f1327264 2048 372 [0x5d4678ad820c0a68caf03d0117d2f8a500760a405009046b84f395503205c141481546c0c98770ea10afa8120fabd1642473882a02883e0569ed3826a4ca9712aa45444884ed9b434c660c597e2f05c8b113624e490830f61dc360690d01602604b09410219c26a5b470688ad14f1b831c4d07ec08b74d686a0ba0c42204abf180b0099022b7c81081d3aa00c1cade5b89650820b0d23e46d85909e6b0a4df9318151349bd32c070d78ab0f61c4190555a8b3d61abf568ac15729d0d6a3d45a8a512a053f2744cc9392424247a8ed1d23946e8c1142264388610920e410804ff9eb3ca78cf01d638c6f0c31732d2584ae14c2944f09c92a25248c9112123e44c841072043dc778ed1d63a8748e41b42e84f89711822c448820e81c024041048ae92223f4047b0e91cf39a6d4c793519c320590b10ec1702003f078b816dab13b46d89d8e00bc974285fa2a8708718c50c77f2fb253458bd8259d90b009c112f55e6a9afb84503e32cf21d42684b30199a0545a0239d33081f10e9b72a02d4398433ba1245cada5b23670019c34e5440a84e58ab11602bd56aacd53a8850ea0d3b2624928f11b232436869089bb348680c51772604808c10d2063f87c0e11ae350698cf1882ec598a71142143103704c0455da934e69690b9fc3c4784eb9ab322564a2942266470618bd15283d069641e4394650012ba1e80b00e018720c6884,0x27e4a0568a0110199158fb1ce1e02ddfdbf66487401e0ad7f81799701b7ccc1806060bad74ae85ceb9972ae45c681cf4166200169051b22a63cc600520740b9712d75acb5569ad25a2b415f2bc572ae15b2ab554aa5542a5546a894fa9a52ea45432804f49c938a6f4dc9b0a00610369a1322634c097d2c2564a493d26a4b4688cd172234408790ca144187f8fd9f93ee7d8fa9f43e47c4f69ea3b0740e61ca392714e09c037e6f8dd1b93706c4d719d32a650c49813005fcbe97b2e05bcb716b2ca580ac15629651ca213e27a4e09691e232458888ff1fa3e86f8de19a2fc5f0b815e2b8560a51462884988f11c21c4307f0dc17c2303605a09403805008bb5762df59cb355baac548a855029e538a6d4ca9852aa514828e508a093fa7d4f89e53c2774da9852ba5448c90d1aa3145a8a914a1f42c85509a0940c80d001fa3f07ccf81ef3d2798ef9ce39671ce19b33546a4d419f332638c39852f85e8ba1712da59cb195f28c4c49792e23645c8a11222043c861052084047e0f51e83986e8cc192318608bc16e2d85089d1382644a89211a2003c86f0d01903004c06a0d0012d8596b2963ac6584ac957aad52ca3142a6b4ce9792624a4828f917a2744a89102a043dc66cc41822ec5a8a093a26e4c89592624a4748d10e2163c4780d61682985209b122240390650700cd3a9de3b85b0848e21a23084f06d0ae0b00780b,0x34060418105e4bc177aee3fa548a690a0277fd2894e0d805076053000bc5662c9582a49468d5480744d29a12f25d4ab943]
def n31g : Index (Nat × Nat):=PX 512 21 262144 113 [0x944a178bc3c1f72b969b4d0f8788845000008a44030180201763b0964b148a43e1f2994c4221150a88844229143c1e]
def n31d3:=F Wd 481 (Y n31w 497 512 [0xb558957d95b92fc75ed2dff0cbdaf4e3041ed2dcd5e1bf6cdfdc431edb5fbfe0afb4b897bb2b12afb17f889e12f6cebdc583967c1feddd797f99593025e09f,0xb4acf5a6bdaadc4d1ed391f8955bf0b7307b7b3eeebff5ef5c5ff6970bfdeb72f2dbabb0be5d53dbe5bffb6cfa1ff4b7ffbfe6bce2b67febcaddb6dc178564bf,0x1564c6fc2e81ec65cffdb73e59b1addeeb57d97e582b977bb51b1de5eda5c17f5e39da5bfff705f51f56cadffee2d990fbb3bdb6ef75abe5da5db9fd6d2b2ebaf,0xd2f5])
def n31x3:=(B n31d3)
def n31d4_0:=F Wd 481 (Y n31w 497 512 [0x1ea2cd9d4241ff9917f88decadc7a6255ea2dc5bfee8fedf04bc13ed46255047b4cd89540fed3392206f69972e05f6a0738f813da68118c682b802f6a2cd8e00f,0x25bfe0af84bda5857d0ac98ec15bb47da955b876ae2c587fcc1c473ecadc425e0ff6fc2dff03bdb4aadc41bed415931a95396cbcbef5efe768b1d45d0ffa58cc,0x8b18149fb161ff05fdbd4b1f82bed32e5c29ed45abea564c76eb7ab72bed5faaddf9e2c192f5c656e263f6ea8be8677f0b71769f71798fd2ddf9ff98b7fc30f6,0x1a539e516a597b6352cbb23da965d77ed4b2e76f6a597ae352b8955a94b7fcd4b2e4ff0dfb42b710c7b42b7])
def n31d4_1:=F Wd 481 (Y n31w 497 512 [0xb8b3d2fd6cf4bf65d2de75f67a5c3567a477ccf4bb6c41ed7a5c59e976d87fda587ea1b1fc1df6d2974c76a5980ff6955ba97bedfe6aea599fbf6965f1e21bf,0x16ee7e5c4b8d7a5c44fed7a5c44ded4158b22c7e127b57c27a8263fd3991ff7e49b162d6456d97c0479f5ab5e2e7af4933af4c93dd9e393d795b8b5973d33f,0x145f7e16e2f31ff11bda8cd9548bed458721fb5166c764588d58acb890bda95b88f7da95b95f6ae23af69798ff871edea58fc30f6bc5cbb3d2e22df6a56e22cf,0x254cb767bb2b2fd6c565d6d919b2ab6da8cd9549bed2c3fe267b7e163a58cc767bb2b2e2cf76565db64af6f5])
def n31d4_2:=F Wd 481 (Y n31w 497 512 [0x513edd4b063f645b983ff37a963f173da82b12bfb4e647fd46c4d459e91eb62b22b6d4bd5cf18fedf35057d0afb512afb5163a58ccfc53f6f5bfabc0cf196edb,0x10e19920f76ea587e7b22c3d7d907797b22c3c3d92c2cdb22c38fd9161bfecf3c774ffbe07f746fee7ffdcfbe5d323f708ffbf43b83fb2ed2f162c3a3fda94b7,0x1ea2ed7fd6befe77bcfef77fdee7fbd6ff784feef7e5b8bb67b95a3dcacdee2ebdee557f1df85d0ffb4bdecbcb71754f7161c5d0ff33a58ed7bf0b717986cefc,0xd2fc77cd97b9e3752e6bcb])
def n31d4_3:=F Wd 481 (Y n31w 497 512 [0x56cbcb60cee97beb7f5775f8eea9cb5fee585f2fbd4bb4f86ea8ba1fb75ef0be58cc6ea8b363754241ec8b115f645889fb22c427d916209ed4bd5de0ff85bfe,0x5a565c4dded458735fb5161ccfed4659b337b5e32dd9e338265f6a32cdb3c8fa8e9ffd78dfaf19b163362e56336296f64e265641eb8556fc971307b697aaef5,0x28ff6d2ab7144fb516279ec54b9762a727bc2f97ecbb4bc56dab65f2e83f6a97b6195a95b89f7da82b261e3dab2be3ad7b2f77c12edb2f9747fd71a81d19e71f,0x2f4bf5aa7da565fad51ed39362a7f6bc72ea6f69c9b151fb54b8a7fdaa5c53bed7a47ad37ed2a7229af69597eb4cfb42b714c7b42b71])
def n31d4_4:=F Wd 481 (Y n31w 497 512 [0x65ed8d7a5c58fed7bb2a5cbb3c727af4e33a5acb8b3d2ecef62b2ecdfeb6fc12ec3f6bdd959715ffb51b25d75ed2b2e2b3f69539158fb4acbf5b6ad2b2e2aef,0xc97faf2647fd7a643fd2b29abb7c12f0f64addd5ec8e2b36c8e0727b6e7c4f7e49b8d5960fc387d8a9cb7bd8e5db9ec565db7ec72ed3f16bd2e2caf6bc6e54df,0xabed2abed7bc2f58e7b47eed3f9b8ef9ee3b77b8ed5ee7bb2b67f73dd95b2fb8ad73dc56b7ee39ffb9e56edcf9b27b4aae6bfd3996ff4ace33af7656655fd39,0x34b9af735f7c7fefe77bdfef03fddeffbaef870cc])
def n31d4_5:=F Wd 481 (Y n31w 497 512 [0x33cf36d415931c3ed582f72bff856d82f0afb563397ef962a732ff678e718c6989feac3719c991fb19c11ff62a731df62a7316f65f653dcaebe3b4bd5cf1ab71,0x1ea82b2637e16331be163a58cc56c5f76df0afb56f89df0cbe997986c632eddfd32ed5fd7bb2a5d97fab65f57f960afb526322cd89ab22c44bdda8cb])
def n31d4:=((n31d4_0 ++ (n31d4_1 ++ n31d4_2)) ++ (n31d4_3 ++ (n31d4_4 ++ n31d4_5)))
def n31x4:=(I 192 (I 64 (B n31d4_0) (I 64 (B n31d4_1) (B n31d4_2))) (I 64 (B n31d4_3) (I 64 (B n31d4_4) (B n31d4_5))))
def n31d5_0:=F Wd 481 (Y n31w 497 512 [0x23aae39363d40295fe8915be815b1e7d6a07f6a071b2b201b2ad813daa5c4b8c848d6a03f6a0713ff807da8b12eca5cd8b2971aab22c3fe6425db6ca5c4b800f,0x281aa3d403655b639ed3aaee346a89958c389559e0774b9b707f28fe639363d0e3fb7cc8056ca3ec61c47dec7d8e3d371328f3d8fb1c477ed2e2b7d971fc5c64,0x23d6ca5c441e08f698980ff4ee9e1da9f1741e3b3ec9718ecfb33570987fbf4c4be3fa72ed5e9cbcfba6989f72c3ecce4b9e4b9be99c1e51612e297f640e3656,0x53c13d4726fa84fe6db23023ff646047dec8cb9ea915bea91fdd472db2e027da961c8b297])
def n31d5_1:=F Wd 481 (Y n31w 497 512 [0xb27923556462577ec848ab3d91c8a8bd90914bfb239132b231276f64626b8c8c09559768cb1d4589ea2c3f53c0e526dc87947aa46abf9901fdbe646249fe09f,0x4cb936c8ee9e3a8c2bead4ff6b4bfdad078723ec9ea30e47d99af51899ff51cc67fa84c3ffa82b7ea399f753c937d481b5e2c8c4db19189647b2c8f8724ec1eb,0xb5207b6047da625c421ed4298a15b8c7615cb883fdbf25c7f03bda82b7106fb4c4bf4d03cffa680d8b18711e7833da68094417ed312e20af6a7858964658a632,0x28e5ed8c8e5eb8c8dc4aacbb465bf53c71fcc9c7f6f9948add6a12f])
def n31d5_2:=F Wd 481 (Y n31w 497 512 [0x883c33ed32c4bb3c12fd47d99c971cb9be99c1e51612e3d6c72e355612e3f98c4bb6d8e5c4b8c25c441e17f6989710b7b4c4b884fdabb46adcacffda572e212f,0x2e29cf652e2656425cedec84bd7190712ab22c3fe6526c77cc84b93fd94b9b6db20e23ff641c47dec8b97ea976d971949b1ad437ed3c878710d7b5038f5b2071,0x2d458a63b22e5cdb21301feaba78720adcbb25c876bb33572133f7298cfbf5097c7f54bb57aa5e7dd4724df51c1e516425ed8c84bb23d90975dfb2971517b29,0x28fb34971cb9b1612e3d6c72e3556481eb8c25c7f318976db071eb1e7877da625db61cf])
def n31d5_3:=F Wd 481 (Y n31w 497 512 [0x1793b6b178fe2fc12fd52f3eea392e7a5cdf51c1e5169736296f646e38a3fd94b8995949b1df3358711e7883da8b12eca5cd8b2971aab212edb0f7b4cb12e1df,0x45ca95f64589e96a81ca67c3d122e55b65f2011f322c3f549b1fcc8e4df5095b6dd6ad40ee9f1117b5e340e21f6b5a371cbe14b51791e9daba7873ddbcbb78fb,0x197172fe6522b7be6ea8e7aa5d6db6ca5c485e5c69897114fb50976d897da8cb936cbe41d791bb83e84f57c2f0fd03be0971641d571c9b172b3c81ca4d8f5b20,0xa971577b22e5fbd5768e48f65c5cab6dd54bbe0b992e3d])
def n31d5_4:=F Wd 481 (Y n31w 497 512 [0x15b6468c7eb59b899592cedacc3f5075bea3732d7079ed5d8e3d63bf6bc72e231f6a2c3fe187b7aa32e5b8de2f07c5f8bb567fed573fb55bf9729c6394a6ae25c,0x1fc42f6a471b2907dbd51811ffb7aa302c61c5cac838f58fbdad66118edd5f179de2ebbcc3f4c3bdbc590725b63358ed7638f5b20e3656549f71ea029bfea0365,0xaed2c39e8629736cf0a54e5c5909748fb230e556ea84f53c0ef83b1992ff9907fdbe6db51872a937dbf0763325c495ed479ab891fda8c39548bed42635164587,0x5e14aa3777fc5f8bb5abfedac5e5f8bf0c4f50983fbb23976ab75])
def n31d5_5:=F Wd 481 (Y n31w 497 512 [0x11d8cc772336e42351e87172f5015bfdbe6a0adc4a9edf825c59161ff14bdbc1f483a90403c5900b956ca3edea8c4b06212e4ff6f54f04b75bd3c1d7bb2a72edb,0xb22c3adb212f5c652e269f6458731fb20e255612e25fffcd4587fc5df6bddbc8dcd6627a82b715397210ff7e8629362c726c5caca4d8f5b22c3f7aa0e413577c,0x3dfc17325cdf549b8d7bd5077c1d8cc7f2f54bb5bc59e0774b9b707f28b959097b63212ec3f6eaa5c9e77f05cc971aab212ebaf6f81c541eca5c539ec8b0e89f,0x141df7fd52ed5ea12f0fef55da592e529ab93c])
def n31d5_6:=F Wd 481 (Y n31w 497 512 [0x28cb736c8b0f1ab754f0750984ff7e3ced5ebfbf85f6acffdab17f6ab9fdaab7873c198e7bb2bdbc2f17c52abb78fb6b1779e2eefc5dcf8972988fb90887b8fe,0x12ab5056e261f6989712ffb7aa77546586ea8b12df3b0c17ade2f517e2ed3ced2cefe1f6b35fda3858ea14c52c6677e161c58cc9ea2c26aec8b0efcf64587256,0x254e5c4356af9038b20714179b7da903d95920b2ad9b3daf1cb8997da54e5c4c9ed415b898fda8cb0edd518ea0e4bd46e472e46e6c58c38b959071eb646e355])
def n31d5_7:=F Wd 481 (Y n31w 497 512 [0xb359a633c37546258312373bc1f5db5ecbd07431769e769676d6625d8c4ba3fd90975b6ea8d3a1891c8e5ccb5c6a40f656482cab671f6a7825ce1ed78e5c435,0x17147fb29715b32b5238d9501ed40e27ff3f7b44c3fdc4f5ed425c4f3ed415b89e3da82b713bfb7aa312c1884b9dbdaf1cb8b1cb8a5bcebed472e274f6f5468dc,0x2848f500b96cac806ca8cf5b6a312e83f6f54688c60c48e4728c76e6fa34ef5473d5f247062ed2cedace5fa68ef6f1639ed3aaee346a8b959207b632971eb639,0x1e17a0720adc57b2abb2d4578fb2a92fd426351640d5172b2971517b23914e7b21229bf652e28ef6])
def n31d5_8:=F Wd 481 (Y n31w 497 512 [0xf5a5bdbb6f483af1cb8a57da8ce0ea30e293f6a3392292f6a12e291f6989463a3fda84b8b207172d95a81c6ca8cf6953971457b5056e289f6edbd07213cf915b,0x4e5c551ed78e5c54bedea8e7a18bb4b25c545edea8e7a18bb4f25c539ede0fa4029bf69534029af69539714cfb7aa122c25c5ca97f6eabce5fab0e4d8b4b9b1,0x7bfe2fc5db58bf0e5c6aadf83b1992e2bff6f546258310975dfb4a9a07587b4a9cb8b6ad2a81c55dedea84f789e25c584b8b03d59ed472e2abf6bc72e2a9f695,0xbc2955dbc7dbc2954edac5e3f8bf05dbf8ed764b90ed7666afd52ed5ea979f751c973d2e6fa8e0f28f5b7aa793d])
def n31d5_9:=F Wd 481 (Y n31w 497 512 [0x134c4fb961f66725cf25cdf4ce0f28b95bd51896ed78ad6bb78d03b212e4ac93b6e472e6ed8dea8c4b23dbd5647c77aa4ecea1301fe96a9daba7873dd95971eb,0x42b7f2b75481b5ec84bb67d91cbb63dbaa40d7f16bc72e2cef695397166fb4c4c07fa774f0ed4f8ba0f1d9f64b8c767d99ab84c3fdfa625f1fd3976af4e5e7dd,0x67a8e719d4729af51ab777fc5e378bf05dafaefe1f6acffda572fd39774f9b6340ee7f640ee9f737b212ee4f6f825e356415bb87d8c4bb83d8311c719cbdf8ea,0x7bbe2efbc5db7aede586e0c471c672f7ee473cf])
def n31d5_10:=F Wd 481 (Y n31w 497 512 [0xf7a5e261ffd3410efea0877f57a84c1fdd8a9cbbf7d9056efcf6ea8dc8ce4f51c931aac68dc718977b7b20addf04b92b1a0776fb75473d0c52f3e6ea9e49b1,0x8bbcf1773e2ebbcfb3bef87057dacf505735fef6fd1e6bd567f0e415d33af0a54e499d2a8319d47327febc7324fea4edb91cc8bfa84c7bfa18a633fd47311f,0x8a15f6bd7bb785e2fa78eea7f65af7c2fede79dbcb3b7b55fdbda8f373c79bf73c295338e4778f73c29532ddcff15ac5f8f3beaf8bd2f179fe2f3bc5e5f8bc4f,0x2853])
def n31d5_11:=F Wd 481 (Y n31w 497 512 [0x1128f6ea8e633edd50987fb71bd20817b2f85e1fecffbe17aced7da1fed7d99f4771bd647dc6988f7062ba78ef1bd27677b1e2f5bc5eabb59afed60ffb4702b71,0x52c32e5831172e6dbcef34c6786ea8c2b6792c3ebddbc8ce77aad4fbbaad2fbbaad07b9acce0ef547d92dd518ef547d99ab7546267ec54d04bfd9e3418c66b34,0x16e3359a633c231a8cb13cf67bb2bdbc295465f7bfe2fc5db58bf0cb723b47b91d9bdc8ec3ee4757f12c188b14c60c48dceb5989463231308f76a32e5daadeabb,0x7aa785896f54658a637aa34])
def n31d5:=(((n31d5_0 ++ (n31d5_1 ++ n31d5_2)) ++ (n31d5_3 ++ (n31d5_4 ++ n31d5_5))) ++ ((n31d5_6 ++ (n31d5_7 ++ n31d5_8)) ++ (n31d5_9 ++ (n31d5_10 ++ n31d5_11))))
def n31x5:=(I 384 (I 192 (I 64 (B n31d5_0) (I 64 (B n31d5_1) (B n31d5_2))) (I 64 (B n31d5_3) (I 64 (B n31d5_4) (B n31d5_5)))) (I 192 (I 64 (B n31d5_6) (I 64 (B n31d5_7) (B n31d5_8))) (I 64 (B n31d5_9) (I 64 (B n31d5_10) (B n31d5_11)))))
def n31d6_0:=F Wd 481 (Y n31w 497 512 [0xa0ed0755dc68e6c47cc681c4f7ec625c4efec7dc12e3f98c4b8ef98d038947d8e5c7a81c56fa68e23e2e318971147b189771a0363d41da0715be9a011f56a07f,0x2fd340e340ed5e9a373b5883b312e4bd340f3eeac340e34edf672e6fa681dcbfd312fe516340e295f641dbecc4bb903928adb1a76681dc68e4a265658681da1f,0x2e219f698a6704b885fda681c419ed340e20bf69a0817f743e9d9e47fb34c4f871a76683b1c68291ee5883b6e782bcee2c314ce097189a638fb883aae34102f,0x4d038b33d9038f5b1a071aab1a0716d58d008f83bed340e341db])
def n31d6_1:=F Wd 481 (Y n31w 497 512 [0x7a903b97fa84bf945920714afb212e2b6c903b9239289959239b11f3240e27bf6425c4efec84b8fe6425c77cc9038947c41ed3414cf71897e9a071a073621df,0x10355ea402b3f5b6483aa3d4807ac7cc84b8fe64625db75ab5ac578578d3b4989f0e4704b909a63920eabf52373b6b41da12e4bd481e7dd7907693b7da151cb9b,0xa971fcc8e5c77cc8e5fa8e5c5b65c6a12e3d628f6a32c4bb3c683a90757a90755fa8e4d8b212ee480d8f5b23971aab240e2aaf648052bec84b909772413e1ea4,0x9a07115fb51972ec8ce4b920c638b2971eb6472e2dab240e2aef652e2b6c8e5c4356])
def n31d6_2:=F Wd 481 (Y n31w 497 512 [0x1362c8c4badb2151897ea12e3f991897df36da84b8fe257b51a763891fda8c4b8b212e3f885ed461c47fed461c47ded4790f0e236f6a3c8f8711a7b5e340e231f,0xa12e3fb7cd4625c590971fc52f6a40e3d6c900ad947da8c4b93fda9e769e0a960ab3de7da339da3b0789ea3130af764625c959189777fb239736c9e097ea397,0x9cb8d55909715ffb212e2dab212e2b6c84b886bf9a8c4b8963da8cb12ec8ce0727825c8c531fa8c492f51c9b16425c7ad91cb8d55918915b6461c4efec85463b,0xfc153c152c17e18a8e0972129abf509725ea151cb9bea12f1af50a8c3f94590971eb642a])
def n31d6_3:=F Wd 481 (Y n31w 497 512 [0x9a07ea347132b2340e3eae351a06a89cbdad7dc7bb854d0393c12fd4681abd472e6c591a38994356a41d57136fb51872312e2556aed1963a8546589764f038fe,0x9b1eb64680537ec90389ffc7cd425c7acefed4625ceded78d03f51cb9b13afb51a0713a7b51a373a9676d6683a8c4bb2312e4ac8d1b8e6b340e2c903adb23472,0x1145fadb51a391a0463b359a392c15acd0391cb92755fa8d1abd472e4a2c9038f5b234715c7b240e2b6656a151a0713ffb57ddc6b340e5f20eabf52076d78b247,0xa4edf68e5cd8b212e3d6c8e5c6aac9038a8bd91a014e7b24029bf6481c51dec900d959207])
def n31d6_4:=F Wd 481 (Y n31w 497 512 [0x112e297f6bc681fa8e5cd8a57da9038d95a54d038a2bda9e0a8c4b8a1fda8cb12ec8ce09e9514b5ee3c681c90527dc90523dc9e097ea40d5ea12e4bd472f3e15b,0x1468205fd5a1f14a9a768f23e1c8d3b1c9e097241d5716d5a8c4b8abbda854625c559ed4681c557ed4b10391cb8a8bda8c4b8a7bda8e5c539ed4625c537ed42a3,0x3dbed0a8e5cdf5097f28f5b51a071617b5acd0393ced3c152c3ed19c97ea397251aab520715efb518975dfb5687d03920eab8ae7da8d038ad7da8d040bc565ed,0xa4ed20ec724148f72782a582a3825c84d31c9040bdfa903b57a84b92f52079f75e41da4])
def n31d6_5:=F Wd 481 (Y n31w 497 512 [0x592076bf8b5acd038b3fdaf1a071677b4a9a07166fb53c12e2caf6a41dbea312ec90392b2340e6ed8d4625d91ed48205fd6b15e14a8af1a76b23fda4c4f871eb,0x1646989febcb0d0752c3723393d468319d4b13b6e4f3b7854f054b055aaf3ed19c97234eabf4d03ba7cdb2312f1ab23383a8ce07f2b2151a076d7b2340ed8f,0x454625df7ec8c4bbe7d9189ea312ef8f6472ed56340ef6f646704f51a0947f53c152c15acc4bf52077d7f4d03bdbc959189777fb23979f32340eebf6340ee9f,0x28546261ffd5f0ab43e83abd462615fd462603fd483b6e462601eec54d03bf7d93c])
def n31d6_6:=F Wd 481 (Y n31w 497 512 [0x3da3b07f68eb9fda3adff68eade1c8fb1c8c4f3dc854615cf518723eccd7a8c4cffa9076dc8c4e33a8d049ffa8c4c9bfa8d048bfa8c4c6ffa8e633fd46253571,0xa3cbfe43dc8ee9ee46963f7234ac78eb59a0a77f5768c2bebdd95372d4ff6b4bfdad07f6d62f1fc5f82edfcfb4f0e768ef5fda3bcff68eeffda151d9ffb4762f,0x2298c8d1b9d6b3408c76a32c4f518946392b51972e6daf2c340c8c4c07d9acd1b9deaf8bd4f157c2f3bc52d45e478bc3f1785e2bcb05d778af6abcfb78f37e8e,0x14670b12c8cb])
def n31d6_7:=F Wd 481 (Y n31w 497 512 [0xa79da782a5865897])
def n31d6:=(((n31d6_0 ++ n31d6_1) ++ (n31d6_2 ++ n31d6_3)) ++ ((n31d6_4 ++ n31d6_5) ++ (n31d6_6 ++ n31d6_7)))
def n31x6:=(I 256 (I 128 (I 64 (B n31d6_0) (B n31d6_1)) (I 64 (B n31d6_2) (B n31d6_3))) (I 128 (I 64 (B n31d6_4) (B n31d6_5)) (I 64 (B n31d6_6) (B n31d6_7))))
def n31d7_0:=F Wd 481 (Y n31w 497 512 [0x11db72151897ea40e4bd5dc4681cd8b240e2b6cbb88d0388f841ed340e21df6ac340e341db71897e9a0725e9a07362c681c56d8d0388f98d0389718d038d6a07f,0x16a39716481c7ad91a0716d5920715b6468e23e64681c4352e3518971147b51897ea3406c592071eb64681c6aac903920715b64681c8d0388f991a0710d6b56a4,0xa0736275f6a340ec8d0392b2340e4a35c6a341db72312fd4681c97a8d039b10d5a854625c7f3518971df351a072341db7128fb5189764625c5b6d4683b6e248f,0xa58683ab43e2ad0f9a072ee2341d57ea340e4bd468e6c597711a071eb64681c573ec8d038b6a3e6a340e27bf6a312e277f6a3])
def n31d7_1:=F Wd 481 (Y n31w 497 512 [0xa73da8d038a6fda8d03f51a0736295f6a41db72312fd481c97a8d03cfba8d039b16481c7ad91a071aab2340e2b3f64681c5b55b6a3472340fd469da340e4a265,0xa312fd481c97abb88d039b1eb6a58681c8e5fa8d03928d55a8c4b8afbda961a072341db72312e2dab51a071577b51a07156fb51a071557b51a071517b51a071,0x14681df3ec8d0751a076ab2346e392c15acd03918972564681e7cc961a0ebddc4b3b8b55e681c8d3b6e472e6d91a0772fb2312fe516a340f6c6a5881c9076dc85,0x53c152c3ed19c13d462699d468319d468251fd468237fd468233fd42a341d5ea34102fea34100f76])
def n31d7_2:=F Wd 481 (Y n31w 497 512 [0xa32c4bb51a046392b51a0817b2d0ff6d62bc29534723c8fb91e43dc8d313e3a8d1c8d076751a0a4ff51a0a47f52c4ed1a627c76fa9e0971])
def n31d7:=(n31d7_0 ++ (n31d7_1 ++ n31d7_2))
def n31x7:=(I 64 (B n31d7_0) (I 64 (B n31d7_1) (B n31d7_2)))
def n31d8:=F Wd 481 (Y n31w 497 512 [0x2683a8d076fa8c4bb2340e4ac8d039b16a151a071eb6a340e3556a340e2dab51a0715b6a340e23e6a340e21ab51a0712e351a071ad5a854681c441ed340e207f,0x52c])
def n31x8:=(B n31d8)
def n31d9:=F Wd 481 (Y n31w 497 512 [0x51a071])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 10:=by
  have f3:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 2) rfl rfl
  have q3 : L n31T 3 n31d3:=(f3 n31d3 (U 128 73 [0x44]) (by decide +kernel))
  have e3 : 50 = n31d3.length:=by decide +kernel
  have f4:=S n31cfg (nx:=n31x3) q3 e3 rfl
  have q4 : L n31T 4 n31d4:=(A (A (f4 n31d4_0 (U 1024 51 [0x4bbf844112f6bed344d31b4d314c4afabf308a4b01bf566be3211116819d82be71219ef6bdef6]) (by decide +kernel)) (A (f4 n31d4_1 (U 1024 51 [0x307c196811044c1f06c9069c0f02c30695ef1ec0305c16ff]) (by decide +kernel)) (f4 n31d4_2 (U 1024 51 [0xc9b25c06fdc930959a0a82b09c3b0bc3f2014451c2312bef03]) (by decide +kernel)))) (A (f4 n31d4_3 (U 1024 51 [0x4411044c57174471b11044a4b13c4b0ec3711c330bc4044c2b26]) (by decide +kernel)) (A (f4 n31d4_4 (U 1024 51 [0x16b1131f19f19c6044c1c44c19f07c325c7b05c9314c744412def7bf1ac5b1ec5c4412f19c6044c004443b15110588284b]) (by decide +kernel)) (f4 n31d4_5 (U 1024 51 [0x327599685a323c8b23c8b20bf31fc771cc1300c4f27]) (by decide +kernel)))))
  have e4 : 355 = n31d4.length:=by decide +kernel
  have f5:=S n31cfg (nx:=n31x4) q4 e4 rfl
  have q5 : L n31T 5 n31d5:=(A (A (A (f5 n31d5_0 (U 1024 51 [0x210c220ba666a2f610bf5285e44460c44bf04f07efc6d85114f89668b0146f99d9fa1a6f6ebc47946e1]) (by decide +kernel)) (A (f5 n31d5_1 (U 1024 51 [0x166c4c4411168c54445a3171130ff2f0e110533208c22f08c220b01469c0b0d110531a4b41a701bf700c3303c1f06c2705c2fc4c2b0ba66ffc2ad22f7042fefe,0x4bc84825ab01bf718c7300bff1fc6b1bc77264d251947b10a429e1319c7a0abfa05c4314c4d6857568110535a5685a044c45685a1685a1685a3175a3165a168,0x16a]) (by decide +kernel)) (f5 n31d5_2 (U 2048 46 [0x128a1665a8415029b53c815948695f67cd950446521a595844620c8d813222684d09a326268c94ae95d2cc5a0220442d45a89a04b0d24d034b206484d193164,0x6967a79d9f33c416ced9d0072ba1a59cb3866e1a59b2e94ec84d9ab3480cccd990e47de90598b30458cbd9729b]) (by decide +kernel)))) (A (f5 n31d5_3 (U 2048 46 [0x1a93517d0d3da7b50872d221c3426941102234169ad0da6347681079a497a68c1a5a302986d0d219844864d202234a822d15a5c106885e5a120b0d21a50833e,0x7ec0b1f3a794f49a9f33e45002f5c7b8c710df93e2106e4951ac3614ef11da735340a1a502b50]) (by decide +kernel)) (A (f5 n31d5_4 (U 2048 46 [0x1b74136dad9429b6281ed8db13aa75811d28982304609ef9f83d0c65ae0294a2e5ddc3d9416a6034a7d0d21a42a42420d08539a738409cc6541a1921520a2c8,0x210420ab907a104208410805341adc4223416e8dd9a036c08883db9b75096dadb8bc454cebdcfb70]) (by decide +kernel)) (f5 n31d5_5 (U 2048 46 [0x21004b702dfdbeb806f885d3e42e862590ae8440a6ff5d2bae74814c23a51524ddc14b770520a41482967eda8f937655cab814a0f420841b920f41eda550375,0x590511722e9d3bfa75efc1c30294a2f1128a79748f751638f70a11d28b92776f60298ad73e11d28b93774df014829052d09bf8290527d42721609c11029b7e,0x29ac872b04d6a394722e420738e81cef1cd399164b41c5853714e9c603a47fab505e8be]) (by decide +kernel))))) (A (A (f5 n31d5_6 (U 2048 46 [0x288510520a5c6b903eee45fe36c17a2f4288510520a5c62e15c6e3d7104b6c3051fdb6b17a1a45e8bd17ab8434b916f8ece0f869760eb9d6bac83b03dc8029,0x1df4556dae6dd0c5775e14dcb449634e6014a51610d922438776014d28b94766829b12d1772110b4853172145b3c326dc11c8301d08e1113984708859c14829,0x14a5163aed584bc58af14928a9367ceac29ba6052e512c3b48a2ec814a516a8f0d94ba908e0a58dba2052945833bf6f2f0a2bba18a0d99cf36f73ad75d0378,0xb215d614c21943c1706c7de53c76d0f01dfbc577af25ae3c8792a61c2bc6624ea187bb66cee8e2bb9f8acdb94939c768a4928b1e790a692882978cedd85398,0x22082096f680f81f03ef55eb2ef0d2ba97740c874c80b215d088f512cbd279af31e72fd7a6f417e3cf6cadc0ffb717a8f45e7966]) (by decide +kernel)) (A (f5 n31d5_7 (U 2048 46 [0x13ea760d2d3c273e505812df186979af89f10ec2c8601f00440a611029a92088d14333440881982a0215eef7916321458f30223de7b88b1162f97b6b5022343,0x1f28192ba1113526a6fcf98580b06e4f9d3b2416c30853f04b7f2f693526a]) (by decide +kernel)) (f5 n31d5_8 (U 2048 46 [0x2153f41c2ba887bf8876112048692f41a42242b1aa1382204b0d2265f68597d902c34c0a096f389404e2a0ca81484e5f61100fbdb5d4bb53b3e9824575353e8,0x881a4220e40d2111a304e8801102210e1930020107a168110348440d21382204486411216a927eefd825bf615cfd434405]) (by decide +kernel)))) (A (f5 n31d5_9 (U 2048 46 [0x21ec1687901ca93e208854e0384b80007dbfc027ea110223ff088dd20210e21cdb212bee8024a9a33f41c0111ff0446e700df63f71c8441b5c247b50688784b,0x348696a01a61287a823078b207a0881983bc102c903a06c4608814dc4a927d70cc22053088ffcf49e81c2384223fe5d4bb1f6c415d01120bc3f79efce1f3f1,0xd2f40f34422a711e2007a42f0d825844]) (by decide +kernel)) (A (f5 n31d5_10 (U 2048 46 [0x2220440a6ce0220440a6198f4357832111a606983612e0c0445d70680f8590cc7a1ab4150f4d2c3d0695d49f920b227c25742205309c12df54342ba11029bdd,0x703913ce7a1e88297e501c148698524a8349f33d013834c286c212df30290d2af434c276b508c2234d808dd834c260970882220a806dd5ac1668a9071b0382,0x2245308859a253913ec0a41484f09ed02040290521a45a0691681a433829052198340670ce0a414829052110223488000a4148e01c00a414be585638070867,0x323858c4daf95d6f7114220532ce598b31662ccd78b3168626dea219662cc59a2a166]) (by decide +kernel)) (f5 n31d5_11 (U 2048 46 [0x17dc427aa0a41482909c7d1a54020520a5098698831003c42b1be890b415d2c8604aeb2486f1621ab592bad55964302ba590bfc0d08814d95c2f2c904422053,0xf8829052a754eb2789c82a2620a0528290537553c82d05be741482d05a9d41482d05a0b7b082dec3b075e829d3a0a74d12dd22927b281debbd472801034bd3,0xf11e22f841496406be888ebea27b5b89af5814bb30520a414b76]) (by decide +kernel))))))
  have e5 : 763 = n31d5.length:=by decide +kernel
  have f6:=S n31cfg (nx:=n31x5) q5 e5 rfl
  have q6 : L n31T 6 n31d6:=(A (A (A (f6 n31d6_0 (U 2048 46 [0x190191322644710e20a8150e19c2088704221c0088c1d8b99a086630db1bb642ca422045088fa0cc30260860cc8b0460660cc7301604c58c69af35ec618299a,0x19b608928cda9b5378c4186b0f0a614c2985336a6f0db3110a614cdf8510a2144df1bd0a21122a84461ac38c40036186cd8319160e644718e336c60c01803,0xc504408a112af30331cc30c19b360ec098f98334a10c01b14334c4ccd18c31866984b15334658d19a12b6688d0cdb332658cb98900665991326316c18de311,0x2be31f31e6c80fd79306c74c7b1e31a6498831b608c758731c3226440180331060c3506a2584b03d07a0884ac22564088614c818c03e0780fd6361ec698cb27,0xcc81fb0a668cd314334c14cd02b05666c0fd8403e658cb19a334c5ccd31333472ce51a3346c818b99a392630c615a2b256abeb180f80f8cd31530611022844,0xcc05536c6d9889b536c6d8dd31b16a2d45a8b5088110dc84f3706dc019b63226d98898364a6458932463a1142259708862001b1c635658221b5368668c6305,0xc790020015c2b9b2364660cc0fb1f607c0f99732e6acd5b0b6483e47c8400806a0d60036506498f5be03ec21918e71ce0fc1f992324c2992803648660cb983,0x1603806fce1d60069088111602bf708e095f3616c8184640616c6185b10c718631c6388b18631862891122185b0061118244488901202404808b11023c4718f,0x1d90c70823e8208c81ec31c63bb1082554309552aa7b03082e0c27f4fe8611907f4feb887121857881f03e7f46408c0c2321beac06fee195fabf580e0dbe381,0x1a70c23180fbad]) (by decide +kernel)) (f6 n31d6_1 (G 1521 n31g (Y n31j 758 2048 [0xd9efbd67dde573610e7c50a190f6efeb1a2c477c1fc5fdd7de44622bfbb3bc7652feec675d3b697f8b6ebf8fd7f7690fc7fc131cd334f4fcc470767475fcd358,0xb030565982dd976c0177917cb01b9d6cadc7f799431e042b78b0c8e7d5b8dac378eec075e1c4e685d9e93bdb7bd5d6010de9dde7cce8d9a14f8ade2410601cd,0xc3b580fef3ec86061915bc69dec4fcf5faf73c387f79b72f0c7830ff9be2f10a5eef27853bf9954f2a7933c199f7364ead56b02b5815a6f4d91846118c15a2,0x2f1ecdf9bd37e6fcdf1788442218bc4317c5f17d78e78c5ef229fe2fce633a47110fe1079725edf215dcd841e14f02e7db68977cfb234f8fef3acd85df4f3e,0xbda97ecf8e7b1719e4f7bc9ed4e8bcd133c9f93d8b32f667ad3d49eacf82c29ecff2853bd29e9d50683bb9e35908df818643219c0c3381e072e381e6fcdef2a,0x217d1a1f25a34304b049ef4177b93d39f3417ae70a2170bd6f90dee533bfc35ee4f76f1dfc9af863ef19c63039edd8f0247f40ec63f6dd718b95cb029ebcf4a,0x309eb720d7f3d2d8a453ab9e49053bd59ed4f9a55d2fd6f658133fc2dc2dc2dc2dcfef76a4a41c27fa4a463db1ef1e37cb604e360b3df97e63e2a638b82ef52,0x63ede72f2c74bcf9bedf62c53b6fb27f17913e6fe86febb8c9a19b4196cfae7d534373b907da85a0d086d4349a02e5408082164d068340808373b9dca8773b9,0x17d53f497f4ff27d33f99af7e6e773f33ce9e5792727a3c09e05d0babf3a65fdcee7732d6f264ccba7e13069f6d6afba5ed3fb9f7d1abf8fa67ed6e773f3202,0xacd7f9fbd10b1d30850a8772a150ee772ff6dcbfab72fde99dee7e69b54d2f01f4a6f3e4f59eb11d888dcbf5bca351b6efd6a3352dad97cfce7d93f2983cfc6,0x804e6ef376012cbdb5c6c9750a8542a14be6974ba874a76613fe9fa4974ba5ef557a24bfe0ab9eb07da5cee773badeeedc974ba5dbeda17d378fcaced35696,0x1009])) (by decide +kernel))) (A (f6 n31d6_2 (G 1521 n31g (Y n31j 758 2048 [0x322a83967c8fa6f1662d77c20cce1306a398f172d9e424e3e9f166541787c47c40071f1b5cc3ab8ea7c598d05a617415a7c60a56bc9d6f07138012a0e7bb94,0xaf7a19508a9509b62e4239442886a3527d30bb734db84740c2e8805c6a5f6545f67cdbb54472b5130bb61059f5909209f83b41eaed4d5cd398f372d9e4351ce,0x18555adac37a1ad9b41a0404121350606083dab48080854c0d17085244c2ed9110f0a2606060232dd8180835df54f4acea19a6dca8950cce84926de7082eb086,0xe6d084b758555e18d75940a6039153b7ea06424833eb76a54e39dfbe7a16c39e53e3ecdb3dc0c30b3a81b77227dc0c2fa1350c60a9d7ee428535ab34a15cf4e,0x30eacc76da03b6abd9bd9b66d43b876f3b71dbb7203bf7eede867674fb1705ceb0e28474a81705c66b439a9f79a6176c8891077b2420171a02e4239d750350,0xc44a245cbcbea3aa0f915a75110a88b37fcb5f9aae10512a791cae7bf1666d768f9f0fe88139ece63d5cb67911463a7eceffc6718c328796387d529771d2e46,0x622d9dae8d114e8a568d187b61d44c9de512eb5d15d20b85c98e8c3dc1c4baa6f1f5fb7f5df6510acfcd113aa0136f9d4337a24cea1d430da21d11a88f564ba8,0xd9e4765abcfd1ea8fca379ab9b3f67bef590b1b10a8b56767eb212939dd03b3f9d9fac838dd0dfedf12acc424eedfd1aea135939e84c3d64e7146cc01c95136,0x3073f9d9fac86bcf4bac7da766938ddace28c54fa0df506fb1fa9fe5e5e591dc5cafaa22cf17e5f3522a3056fdc619078771a28c35f7ce54cd20b004773f7d39,0x5ea51c688b47cbe646dd5acf68adb41d87a365112b3fa8f3d448cab052fb83566cfb67346b957553f5791d587d1969feb3fd67e34d1aa47a553f58ed33efc9f,0x18e1448a4853f17a65b398f7676791148ea2cd3f5ea15b61675472ad6d640d1fecf9795e459d88519ab5bedf636cbeaad346e9d078df46ca3848f63bcc0c11be,0xf71a8f71682913560a20547e83d72bd17a308e935325a0a1e1dd7c7367ce2b5d638d3f19293309befb51913498b1c7b8d45bfc72f2395e46725ab3fa88ad7a8,0x16cd6a3dc771a8c6ea23d1aabedf7518c145da11527e9254878e71c7b8])) (by decide +kernel)) (f6 n31d6_3 (Y n31h 758 2048 [0x64b5449197dd79a9255fbe38cc1ecf935132f449aa8f6de4b57b3db84eb88b3c51678b3ba45cdc759d7237cc468cf5fbeeb918690548994fc54d4c7463a353,0x37efdf6e365d31cbcbe5f2f97cbdf4c33ea50d16a7ab499a4759791b494a4c52f1d17efeaf5638cc1eaefdf265efa622bd449da8be85e984c33da5059725112a,0x72f7efa6130984c45b99fccf294549ca47d7efdfbf97cbe5f2f24e92b2f8a4fd26e8a95fbf7efdfbe388e238cc1cc18e3232833490a1fcffe72749ea4bd7efdf,0x16c678cf19ed0295936db72ae19e33e55433e544c4a94f3729a19f2966e2b5bebdefaf706e83f3715a6ebdca9a12d2b6f1af7bc54dfbf7efdfbf976e565f2f97,0x98186e7e365dde4bc86ea79a87ecfdea402a5d5a9a9a9a87ecfd9fb61d4d41ec8479acb6bfaee5adfe2388e22924325b4f7721cb3a5a5f88190b949b6e70cf,0x1d4d48b34c1a2f176834c6a5ed302d41f4a529d44a6f05a92fa97f4bda5d5a8a3e398e6398e6394e627d87f9ae6b60747f601d2f6f1673c59c59c9896a6a1547b,0x6645e791cc731cc72ec21ec7b1ec7b1ec7bd4d41ee02d3021ecc0aa551efffcabf8db01b30e8094bfb672c3cd9cd9cf3c98f585866b9ab95a614dd2d4d4a6cd4,0x2f5ab83655c0deec7ca454d599cb533226c19360e8a3e67cc6854cdb60fe625294ec1a4efab9977f5dbbe9d9954cb9ee97b86664c15be78dc6cc5b53535353c,0x66cd041e4e1989d3628209ab4dca6a52ea9c5041a9b35a832b35282d641defbdd772b95cad772a0b5f902e69595caf7badae82cefa66f5a21b8358d8c1e323,0x19c567395b1e7ecfd8db1f2c609bb4d7a0b180d4dcac6c6c4646e5e9bd108d0e9c14d4a6ec42315a6d4ef69ad109468c182a706fde37820ff6948d1b37e1ac52,0x67653d6f15eceba78134eaa8be8bfc4f23685def7de9546ce9ad6408a744c5a9cf2795ff2799cd4b1a5c53d04c0c0a0d9c747b1ec7b1ef93921b9cf99ce7301e,0x2a83f3c26d4c549d94eaa9440e9148bc3cceb93562]) (by decide +kernel)))) (A (A (f6 n31d6_4 (Y n31h 758 2048 [0x53ca79faffaf3030e838835a2d39e39f11c4678cf6695e785e14f81516bcc7e69f5705cf1e0b5b2432d65acf13cb17a76d0509a951597b41bdec53c685ca5acf,0xe7d8174fc98c53ee05b008173ea8314d3a79ff9657ffcb9a7cc0b5bee8d9746ef65fe36efe38636d8eed567bf4a2d4f6a2156dbf2bd64a3ebfebe79d3befaf,0x1f723f447db6db1f0be8fb9e98a1a36317cea87c8be51f224f8721cb44a84493e1cd14319a83c93e4a28a344893fe2a6949127da7a9d02bcf029e3f40a1f954c,0x1fee14f9ee66a21108d16a234eca87d74ba5d33ca6e84a36b6a240fb82a60fbf78f8ff17b7e8f85c1b1cc54368b950c87e8753ae1f20ffb9f73ee7dca7dcfb9,0x75eebdfe8d588d19a722d1e65cc4c31117eb12520c1dbdb7ad1aa310c192fdfbf6f6fa6fdfa2d51a345e20c1f8a9a7edb241832166aaa1a9d159f3ebda8c743e,0xa4c637016048e43dbe0690c915b1f4d8d95eabdcae5468d058d3e8d5e8d57b95cab9aa8e4478323c1d14536d36b47a8ecf0644a5e0d277d5ffdde57feef2beb,0x5ee3f5ba1fb155258974be7fd48a9b1302ced21bcb913b8a91d186ea1b48a924e0e0e0e088b82236c253535353a1922305f0c8c36f53445b76360652c4153456,0x34c29ad03a60c2fa5163d39a2ba4d63b7b7ab7762e897527a824caea6f535a934e1c5fe83e6732f7cce65eeac2b0f7ad53deb34f77bffeffeaf63ddee54ce6db,0xb76ddb77732e65bc9bbb99032a5938a577fe3bb70cc349218eca2583d2ca5354ae15343e70312eff5c527a92c2a67f45748b64ab65bb33fe2bd7b4a6b1ef9e4b,0x180352a9a4d4ee]) (by decide +kernel)) (f6 n31d6_5 (Y n31h 758 2048 [0x8f6536a98c3d9bfbbfbecfb3fe23ecfb3889fe8b0d68b4c46c75331e234ce7bb7f5df972682952b9a554f2a4691a45e63ccb7f66e6830de6389b1dc5389bbcff,0xa4efab3619b0f7f77f62b8ae2bd7baf6e2d15ebd81b530a0f2f301f7d80e6b9ae6a3fb9ab7b6f74dea6537b6f7de5bdb7bda6d3faef69b4aeebbaecfb2bb1ec,0x14a5207a5378e81d540ba7f4fa8574fc5e2e6bdd3fa7f4f36674848fd23fe9ffd3fa9f49703ce95069fa7b9b9b2221f17a21d0df17f17b4ba9ec88644a529443,0x112faab02c17fe22b75d1d0aae540060069df8e180781edb6a8762f1607ce07d3fba7f4f00807ffdce4db7580f6db03c0f03e324de2f16d32a893750203e9f49,0xd19f1d0c6aa8b3c0a92d93e4a28b5c9f15940262f62f69b55a8160beefbbeefbb1de7562eae9434a1f955e1a0beafd5fabf57f7dffc40aad690ffaec44790f43,0xbb38332a2252ed5d41bccd3e90a9255329741ab55363ee0e0c8f8acb4f557cb5b2d649871df67473ba1f0e5a0ed5ced57670555c8993e4c9fc9f159451451406,0x1b63114d4d4d4f27218c6ea8d3ddee4222288909e0191fae50f932b31ca050fdaa87c8000001e1e0f77bbc1a934420fccbac643f1bea5d2e974bb596f536db,0x6970aabb339eab8ce16709575ab854ba59083f671909752ba7127fd55e938938c72a8f3c2a93c4256e9b157267ad0a7f3b9ab5d1be42ad3aaed52e96421096ca,0xd288844a52f9b0e30e3d1ab14bc35e19d3a4c993264213a0c7aa930dbe15cae11bb5a974ba5d2dc472aaa5ca9a974b8e352e82ccb2bab5729c72831daa454b,0x6a05302b179c9b958ed7cbfaeed45e51226dd5f6b0484f4b4642cdd3fa6f3f6f1a7e639fabbc4234fabc54ba59084a36baa24c153dfbc2f4285ab1faa54f0e,0x5b6db1faff0fd11f68329f29f802fa3ffb6d90552e6e94d0b2bb70fd7e92981f57c92122f877c34f4ea7a76e7c46c15c889f841845a1890c983384aba7e5376,0x108b451fc70c96f38768e3ac42ced9f73ea6a45ef7dec859cbfb092a62ee866c97006f701b6c6e37a346e00fb21aa6570094517007c2e6c3a09b8e9363f6021f,0xd8d890908db81588db1b17cb0d7c558d8881881cb486c0ebb8356c5c7e1bb071bc76b9a34d3685da79c024bd5e00e1ecdbf64a46e00ec140b5ba2e777b471d6,0x2426be9e9346a346c34426be2a6d46b8d135244ea864554d89a928a12921352167a1853]) (by decide +kernel))) (A (f6 n31d6_6 (Y n31h 758 2048 [0x65256e938bb1b29aa3dafc402e143258bac559bd49b0859f892c5dd15622210946d7d448db7bf7b52ae3c17b5cce6733994e67e66e7bf6bd2bddad7badb0a9,0x1a571724a28749364b2736d91b88886a95cc8b92323aa74dd2aa0e44211d1cd9027b613e815dbf686a75cb827905715fc78ae2b8ae915e5f1f81efde6c910c2f,0xa5c7fdeb2d33a8a15b6aadd7efdfbe9b66fa7edf4a6fdfbf7efa6fb7f76d110f1258dc7efbedb764643d3ab4df74b3642e5b2e686f8ad0d56b9b172464954f9b,0x3031c8393ab4ba69ba347fde7d23711bf7c4356ae7417b564b5509ba592524203c6db221e2d07bdb9ed56faf64ddafbd16cf51b2b7dd0f95d365add565243d0f,0x6d96f2de6bb2b34e0e0971ee0006e0e094b8383838254dbb1fd55d9bdbcc86ac949d5a5bd4411b37c859fa34ead36ce0bbc78062ba9bf9b7acf9093f8b0567ef,0x6175792331ba2665649c686eb359a3449c4894b74b627125143868232714dbe3250a7371ef536444a6a456f7100bc444128851e0a9a9168d16ef5763796f29,0x1b9f252f1aa6158d21a185796a3468e984d5ca280000a3a66ae00514252f16a5f6ae128a286868d984396659966781682f03c07c157aaccacf252f12a5d599482,0x2a74b94b8d62ba332e11c1c1c7801b852e25c28b64f836fe0fc54c763b6af5d0be0c8c9aaa3253f064a28a363b5f631eeb430d46bb5e907b5fb5f6363623f146,0x9227d69a251393468a6aacdb6db74da6c90da84f5eaad1c4a134b5ac7d46aa2d90e0db3836fc54dbcfb9f5acd74a383cfac9eaa52527064a28a2d91971b65cf1,0x8fdd4ad3c014524d1a29aad5129e54f22b53537a99c486f428af5d69220fcb6ac843f9ee7b9ead1699ecafa8d124809bacb6db73e6a3468d1b054f39b6db6db,0x36d2bf7efd91b7fdf7ef43dad575a9e936dd7bbef5b2bf7efdf43efa537efdf4df4df80151a36a296151a2490347c896cab59132bf0caf2b9e10fdab87c914e,0x1b6b21ff7fba1e87a1f3e26a15b9ac0df7fbfdfef33e8835b7aafd7efdfbf7efdfbf7efdfbf7d37efdfbf7d37efdfbedba79bb71378beff76feff7fbfdfeedaa,0x1f029f2bc8e02ed45623938f21e85b4715784279287515bda8a33572e78ac435b899724d94554e79753881677abd5c7e207ddbcdf7fbfdfef2926d336baddd6ce,0x73f5f0c34463e18da86d43e338c24491e338ce338cb5b138c9eb5c2a2637a1fb2488db90004f025aba57da5418aa5582159780467404677f87fc30021096aa,0x7ffde743608d672b98c4c83e0ff2ebd61efa2640603011b46db5d106d1b46d95e571b46dfff79b539ac6c7c7f72bcaf6363ffef321b23197b1b70ecfdcfdcfd,0x2700945163627389c9ce1ce58d8c731cbcf86c12acfd61efb018082c16c63189ed3ddaf889eddf7487b4da10908db8958d8d8d898182df2c606f8a303b1b1b1,0x17cd5d9884212f5d7a6272f96ac448f57ab09c2ac6d438e57d5853e57b1c95e57f0838fc3c25791c91c95e57753364381eb381437ebf5d1a27008ca6aa9374ea,0x39ce7313e27c4f89fe5eea09d77680a7b0180cce27b339339e5ed86e391d7b6f2d39614855e733f6bbb4e2b398bbaaaec599cce6733236210999338dae576a,0xb87bda139ab92d1287575df85715c5715c9cb9cbe5c15c5e31c471a057a1547435daf7dcb841b77a]) (by decide +kernel)) (f6 n31d6_7 (U 2048 46 [0x77579c5a8b516a2d414a94526a4c5aa954b32692c8b5166a4d49b5ebe0a501480d52682949a59934ed928045bc481c14a0a95a12a4cdd9]) (by decide +kernel)))))
  have e6 : 451 = n31d6.length:=by decide +kernel
  have f7:=S n31cfg (nx:=n31x6) q6 e6 rfl
  have q7 : L n31T 7 n31d7:=(A (f7 n31d7_0 (Y n31h 758 2048 [0xb002b0ac2b6b411adc2bfc2bfdbad370affff3fe52bd7d4be29baf7a6f375ed2f990281c9f374af31314af64935b5cdf2be6e81cf3409b26ca6c659367f367f,0x2626315efe582c1b1b5c673ce335daefac7f5aeff5dfdadadae6f0560aafea0ab5afda6ebf26b603024c6b82a6263054abe6ec6a6334de6ecaa6374de6ec0cf3,0x2c32658cb2170bcaf619015313102ac566b6b60964f9bc2f3ce1660619b1934c3f30fd7e4d715ed6bda61135b5b5b05a331963931d9835376534dd83cc128af,0x17f2d6be66293059adadadad87d379bb119fc9898bf98af60b701b5a65339a6734cbd5eaf56b7afef5fe2dd1367aff3c3c802a0557ecc3a02ac365f14dd7bd37,0x12c657b169865379bb178b05802ac32caf3131caf61730a984cd6d6d6c62623257cdf73733fd23733dccf71212123f48fe33517e48fe363406b6273f97f2c4a,0x15f7322990cc7a31313161b2fa9904c5a6b6b6b6b62535b039804c7e6210a28a28a28a28a28a28a28a28a28a2a5294a52d6d6d6d696b4a5294a529621902058,0x1fcabf957f2a955f8700d7376b6b6b2af6be58d655e626255f0566ec3a64735b139824bfe64f311ae371cee39dc4020100fe01ff763eab5afe9adadadad80cc0a,0x60203f66b3b2ecfe0b9ba5798e4f31c9e62ca29be4fc9f93dae6ed7376b64d4dd92d3764764f6414dc0acde6f3762f30898a599d733ae7f954ea753aca2a6e55,0x28c4623118ce2464f3ce8c9e746231188c6631355d5766f3369d99e77659a53a31188c463b2abbb2cce7649bb2cca809e0201188c462319ccabaae0b80059380,0x6fcdf9aec661efcdf9870af28502bcfcb3f9563d38ce79c647863c3aebb0fd875daeff5dfdefcf5eaeffa75b5d69d4f3b3e899f27fbdebf46231188c55e755e7,0x29c35f30b5f2be4c2170ebe57cc3e0e1429838d2ad3d367d62c73c2f385e7fc2cc23871c3302d2d2d2ec7f71878614c3307d96e057e9df9bf3a7a7a6cfebf319,0x1a03d35f6995f6bedea99cff7aa6734ce6993ec3ec7aaf63d74debfbd7f6e1bd74da44d1a4be9c3b529a1d3ced167aff992d492f9fc5cbfc1c6852f95f29c3,0x28b1cf3ef727dcfb48dccff48dccf733dc1fd1fd4876c820482718285c2c6907e4fcb478fce9afb5f6cfed3d3d387875f6beda9cbeda4d0e7e4a143f215ecfe,0x148a28a91522904fa9f485ab8ba72cba72a74d31faa1299334819298d526374970941c6974fb9f70f0f3ee7db54a7db4ca1d070a1441c683340b4f4f4da6cd16,0x228a2a7d4fa9f53ea7d4fba7a7a7a69d34a5299354829294a5294b848add6eb75badd6ee9b6de9e9e9e9e9b3c9b6da7c50a375bad0a6db69769b46856e8a28a9,0x1ae1807bb25945632fd00c6fb96300b75badd6eb75badd6eb75ba50a146eb75baddd3d3d3d368f69b3d99dcd4268937456eb75badd14514514515228a28a2a45,0xcc8fa72b6596082b7c13adf1b25e25ad8099b26c9b39ffb9439a70fbe77cc3d0e14294385c39f7cef9d369133e99d4d4668b6f9b8ef9df39dc73b8806e35c3,0x68341276c5b1e2f7883ef49fbdf08241f1e3ee39cd9366fddfb2d2d7f54e7239cc0c20244e71af1aff1e3c47e17b435f5ad5e1af1af6cb56b58bc56a81f9323,0x341f7b6c7bd6b51048241209048341a0d0682d6eb62d826d66f7bef49dfbbf77eefddfbbf74568ad15a2b382e02e4f3d17d17cefb69e7a0b5c88241209068341,0x13671d1868c3c74ec70e13b219c0e0f3f7ece81cd039fe81364eb3b609ad4d7e9ff9e12dfd068341a0904824120d068341a0b5da82415f1104824120d068341,0x540db1ca07e0d61ac6cd1acf1af497f12e97f11f8be6358976c358e58e298974bcb2cbe12f2a8e4be2a636c5297a97b579b0c8152f409b2a5ea5fe3c1b24ca63,0x3e1bf1e3c3569b6bb5d4aa956bb36d726dbf1e1b1de07d7d4a55b6c5786c13559b3c401460a3219adf8965f12b7e1ba1b90737776d228a93586b3c78f097503,0x1330cc330ccc1a716e86dbc1c1330cca7122fb8cc6db454e24a282040cc3324846636414d4dbebf5dbebb71a68d136dcada384db70f64b628a2b6952aa554aa95,0xf41ce5a5a2a39dfc5e4f427303081f7504d7cd7cd7cd7afca6beb495b5ab2359195c72e5c75b5392f95b5b5b5b5a304ad6db05615857757853c089ff3bd2bf,0x265f3c2da79e1e50ba9e760679b0066302f6e1056dbe9c92bb60b5e418bfcff9e0d5f92e12e36e8972804f84fd0a0bf609f09f09f965651ce15857d07d06ffa,0x2de7b9ea9cb2b7bf077e0e0c679b6db6db6db4b61f43ea5b9ec9ec6e34f603b97b97b01cbd8015b97b97cb2856dca9618578f8e7fa7fb0e63fd9f1e7f5c389fd,0x106030180c06031b64de0b6db60c06030180c0636e9b6db6db236b9b9c4062fe8180c06032e8db7746e337746d53699ba57425d1b6d746e167b9ee7b9ec97b3d,0x268682a5228a948a29dcee77153878a28a28a2a4548a92068684244494a5b4a53bcee773beaf7ef3beac58bd2638c9dba74f4c0371ffbb25275d35706030180c,0x5aace3671161f87e1f87b86b0fa1bfce2ea0d0d0d0d1c5494b8c9293b9dcee29dcefab14570f25c4c9343434346d361ee0270b1dcee686987b848d0d053434,0xd4185f47ff66c79fe79ffe3c0d20df253af29c9f0a9a1a1a1a1a1a1a1a1a1a1a1a61edaac3f0fc3f0f34343434705381a871f38ea83b9dcee686868686868e0e,0x523a472121a6db7296f0b85c2fa3efde17d1dd056b42451534d69af8f0ab3c535a6ae461be79e78f0bfea6acea7251da6b4d4ee2e62e786be6f8c23559bf7aac,0x15345ef536e264df28ed3949228a948e91d23a476d75c1b979cb4e5673f39e82e1748e91dccce76b830bb9cae0c7e87313a0a860124767739bae0dcd4dfe74310,0x5b64da2d168b45a2dba1db4dbb4a8f1f1a1a17493569d9cebe45bad9cb4eaa60550df6795f75322dd3d7dc0cee676f5f2042868648d42eca21d7a37eff1f153,0xd0d0df45a2efba89177efb829c04eea7715fbf45f7475f74b50d0d0d0d0bb5a8687c7c7c5168bf15376d3b49d64dee76139392e9abf7d2dfaa1a1a1a1a1a1f1,0x539b452ea6eaf1277d17691fe690908177f177757873d41650d0d0d0d0d0d0d0d0d0f8f8f8d0d0d0d0d0d0a2d168b45bae91743979cacec67575142c06a1a1,0x2a3cbb00ff9804024946ff272fcdc9b93726e5b6c5dba39e0d6db69b93725dbbf85372948a28a28a9145145490f21f90c847892da63bc5da659652ecbba13216,0x5e6d6161e0f63df9a9a961616160f3eb0f2c1e5437c8bc5e2f177933c8bcd47a36a79e0f63da458242428f51fb960f2e3078f3cc922c121237373f484076c48,0xd86a6a0f7a9a8362f178bc5de7517b0b0b0b0b0b07950d1ede843dc5e2f178bc5de35a9a9e587f61616161ffffee7ffc5e2f178bffa9a9ffffee7f6161a9a917,0x167b3d6aabc94504323e47211d68e950dc949ba28b5b5a2d68d1e883b2681451684bd38bb77d7a93d533fbd721f63b0b0b0b0b0b08bc5e2f178bc5e2f17b0b0b0,0x24548ad6d0a9f408a915adada14281360911567d0d3a4548a9df4f42753f7efa9ed3c9e1527fe79ff91f23e47c8e4aafa28cfe7f23e47aaf250e62a28607647,0x1b61db0f1dff5c387fd1f2f66598c1ff8cd773cf38cc67ffebb5d893575ed5f83b57aba495ec44c6cf38dff3fc9c48bfaed76bb06e839467f0b8ebb04a82f1cc,0x19fa47e2564ac9592b3c272b3cadadfd8e560b4ac67f3d9a2744c993a11d08c560ac977dae7fd860fe5fe5e0e0e0ef668cf97c66bbe5fe5f5d07aed75d875dc7,0x90bdb8901090c10404dac50306886bb5d21212121f4f4f4f48098ee3943b8208376572a4c907d5eec4a9c6b113b03949c7289c4e877041f57b9125b0378d4660,0x6b6b49d6d6a5c64dd6ebadf03bf0eb75f8f1e3c7826c1e75d76baeb75badd7e91caf41d8ec763bf04fc78839777dd93ada9cadf16072f8adf48e54e4fd202121,0x598de075be07e075b607d395aa92cb5bd38a8c22f03adadf1cf1c70354965]) (by decide +kernel)) (A (f7 n31d7_1 (Y n31h 758 2048 [0xb0f95b5be30b0b0b0be9987c611be0c0c0c0c56d6b09985a04363d79378f1e7d7791ef8360f205354d8208061f1d040c2f9e7c1410795af227d5401070748d4d,0x18208068c0c0c0c0c3e6862061617c156d6be889041041078c2a616833e2a3d823d21d61613be9e9060a9c153c637ef18363c1b8de0cfe8f07fbff3cff616161,0xb0b0b08dadad18181818186161730b0b0b0c7b5b1e8d181818188f5df51ef8c2c2c2c2f961b5b0403460606061f25e12082b5f0d1ec7a4616161616161820ad,0x8d92f9ff8598679e70b0ecf6c30cc8bf3858763f29ad46060fc227f9388f7ed66302ec304885fe4f1f86060619fe756161616161611818181818181818616161,0x3428134bacf7eb3f4bca04d7f94fe048e526a62a530df9da5fa5e4c3261c2f4be1661a5fa5e5a5afc6307df786060605d8618f8c3c61e3e7638719d90ae0707,0x1a1be521ea335b48a2a4e46fde758eb2d65ac758eb1d6785a5af82f3cf28ad159d864eb1e55e187861b23d91c105ce4fbeee5a909035fb4d6ea04d7fb42e78123,0x67008074ae95d2ba55b74dd0a141d24fe62d2dd2ba55aecdb5c9b7ef50a141fa4e667ff30db4ab429f9d41f94e0e80110451a28c85ddfbd176a0fda96596850,0xd02dcd4bb08ffcf3fc9016f2817d80d79e5042a4e55333e8a8e83d7bd79696c2e4ef5ef5f428507eb39186f837c61d3d79818728f946365965a1e4b8b92d03af,0x5af9be090c966fde4b092cbe5befe1318bdcdb7432fa5f4390e68500e6817d2fad7a4bf897f285061f17d6870d3a5f4be9d363c0e77ef0e5a7f8a9d4f51c51c,0x9d88d0df279e7f3cb73bf7db9618c2fa38366e7ff14317b9b51b23cc7962f62f2590268f31e5f7c37cf3c2584b1ec5e2063ca049620502763cc793a45e45e81,0x92248ca489121d36c36c6060a983950f3cefdf9e55b3ff0993f38be5eeadbf5dcbb9b736e60556e65b1dcbb97e1796e6dccb64b602c7720b01602c05875dcbb9,0x25fa74e97b2f72962f634eab67f6f77efb7b543f1532a1f84c9f89fab9f6af6c92248922488383838dcf39e60659e41c91245f8d036203b00916067960300e9d,0x43dd57aac3df233aae33198cc64eeabd56760f43493cf3906fd8dfbfec6e7ffbd1e7f4706ca6d97babbd82f65eededbd02f02fb7a05e5ecbdb5f8697e97b2fd,0x522f45b6a738e713cf3cf6df0d3cf823671ce3e790bce30b859dce39c4edbefe79fbf79e7925946df465b9a243e21ae7dab9beeabd57aaf55903dfb1f63ec7d8,0x39fe5585954aa1e8046ce37f93b7eae55cab9572dc20f5d2d04e2e9755cab90f47c557228a948a28a914548a290921c90c841192da43d9650f65487a9a13226,0x3e7f1eefc2384708e11c92a3a28dbedc2384795190508e28a2edc548a29008e11c8410a07c94c959b4a65ecbd4cbd1605c98f524ee774b329da5d82b07b052,0x184341f88e6a84113022e070381c08a28a28a28a9145176e28a28b0b21642c8590b21625296d29177edf7edf6f02a4a52949de5160fcd5849125ff31b3f9192,0x614d09e6c303e3c3886cf38d7af915af3f8f37ecce6aedc929210d9ff03afe7fcaa55c0e070381c0e070381c0e05d44e9e2423a1144c0e070381c0e05f94d82,0x1c2fdccfdb1db1207c8f98510f907ef3de5ecc0e0e0f8f8fde7bcc3abbcc2ab1c7cb8703e5ff5ecd7fa0e99ef2997ae699cd33bd9bd8f57abd7f7afebd8f507,0x20f4264549813263e49289efd8591792f38f8e5e4bcc3b8bc8dc7efd70e3bf5f14341c1c1c68d4ec9f70bcee2467fa46e6e67ed91d91d904090904d233480ec,0x5294a52512292c964b2592c960edc66c1c1c1c1c1dd4cda286542f9c382592df9cd8a86342c81e13c292c54a4514514548a2a4847d8fa4173c581903a6596507,0x12592c964b25b870e0964b2592c1c1c1c1e1440ef5a737430a1344b14964b2592c514514514548a28a28a28a2a458fb1f63ec7d8fb1f520e0e0e0e0e94a645c9,0x20f8f65f65f8e65ee1c197cfecf65f65e0f0a61ae4a86d0db8d97e7f806e371cd5877100eb0f58601965941f397a636ecb8e6ac300c7dbbb0024b2592c964b,0xe3b34abccf5e71f1ebcb892f7125ee21bd3c9783ce0f383c35a7869497c31abcd799f3b0eb5e733ae675cff2a9d4ea55861c30e740e6e6c0d8abe1541865532f,0x4e8743a1d00f9e703e20d3e2f178bc5c40b16743a1d0e8743a4f3cf8b87f4f8bc5e2f164c0f03e1f474fce8743a1d0ebfffffffe2f178bc5fe0781ff9d7ffff,0x1a288975112a20434cd32495a6504204501ea1b92d374519fcfd19fa02f4310b4c689426957094502bd5a848b40a93a1d0e8743a1d3178bc5e2f178bc5e2f178b,0xc101b103fb7f7e25d2fe4101d3afedfdca69fdf87439f0d8dfbcd81818f15678c467f6d161b9ffe7f9f99ffa6699a6698455c7573aaa8a28b5b5d334c55cb5,0x72bcaf2b93165714ecaf2b80b363edc5087c9bed77dada85e59432c4a0c8643219ccb479a3599851427b32e1a7094afb324ccbbfb323eac25e9cac247dfdbfb,0x1213f38c849e79c84e7889c85392b13babda450a60c86432190c86432190c865d74eb62454a29440c86432190c865fa4d8e1f8b145187c8e721f8af44fad72b,0x18556d1ea5b4f19b5916a49491568a325c9aa404a3a84fe2661f56a442a42450a55312ea8071ca18399fcadeafeaf42b2d48ea47d5fd5efd64ba5e2ac4c916a,0x54c8b1298a9ab3564aeb56459a825e825d2fa719362914f4ba5fc08000114e00f0f0c8f22cde7878787818e6418e406bc9437800000001e1e7878783d5ead26,0xa5d2e4e850a140e9dafb5f653d5f487439c153361a7efded3ea7930bd0e2bebf5d0b562b57d69542bb3ff3fd9bc53d2e53ca7a5dc46a625e5549654baa25d4c,0x3196204120d20e49c907186205afde7cd40f8e96596082872948ea86bb6c5a62ad2e8594107e7114b18579d3cd922cb0854d7dafb406b4f69f17669f42bed7d,0x179c4079c1be0d46a351abe99f3de58cacac7cf20f83e0f48486990d80bcfbc7974b2bc80f8c558ab1562b03704103afa31d77bbb1562afde6db8c5410403ee76,0x189fe641cf9079077393cf0413dce462a7eb8fe73e73e73c8094fe66e6be8bcf3c6b8e762f641ce910fe9d21e85e157c2a8d40b1b11ac61a0f40f20f83fcb1b1,0x67633776785b58f78158ff33ff3fd394e60814d81394e7c5af5aff2081394e5394e65649cf89cd0f14d5354d53462018f0b5ec624e5a6c3627bd1bc7994b3bc,0x182c7c163de2d63fceef7608209c6e378cf0de0eef77bbdd7f14fe4f3cf00dc6e371bc1e4104104077bbdd3a5be34194f94fc1771befde371818f02fa3c06c7fb,0x7ba371b8dc6e371b8dc6fddeef77bb00de0806e371b8de01bf77bbddeef77bafe29e0820806e371b8ddf2504104107758d5ddeef77bb63e7b1f38dc6e371bd8f,0xa01c6a84c133c9e79fbdf7b3a744c132544267874b7c398ffb3fb372ee807bf7a0192597cba1fe266e098266e201fffee7fb9b9b82f62ffc5f7336dbef77bbdd,0x60c53e67cd2ca593c6fa9646e8ecf99f274b5fb1fb217b31ddc9d2cdfbe961396524f99f33cf3ce4e00e00ff5a1c2e7cd2c858bd37dcdbc4385c2c4c133bdf7b,0x1bbb1d8872ad3aca8dcffcff65b2fd740eb2d9674b67b1943bbfaf7eff5d4f0be8ed3d96cb65b2e84f3cfebf5fafd742850a13f1563732e785d67fe7fc564e2b,0x3f8dca93cac12884848487d3d3d3d20ad82082083d203a74848654c4234ed4f27e9bf7fa0c0c0df15380d8212126d96ad6c9569382082089d34e56b5dc0e0703,0x4848487d3d3d3d20f421212121218e71090fa7a7a7a3e5a082082021212121f4f4f4f4f48208206cb364a08202163910909090fa7a7a7a6560cac195fdded95,0x6df773f6318c6318c2ec979f79f1debcf2ece9d6318c95531843a3679c6de7efdf79f7b1fb18c6132ed48617fe8ed532c626532994ccbdf99abdcff4f4f4f421,0x2730e60bdc18f36a0c6730e61bd37a4d84d98d91e23a74de9bd9571bd1a74df7fc6cdfbf1b092ca34de9bd264ec86d7018eefb86f7fdcdcdc5cf8bff17dcb57,0x131fffe753abbd3a8bd5a1e6dc5ff8b3a9d7f3ae7bcf7f9ecd87595d9ec9e7b3a773d939e71bf9fbf7fe7a90c2fa3850f3de7b27192fcffcf66c66cfef60e667b,0x344b4a815c572150916815263cc7bbd77adca8fb3bd8f91d65918f2663ce9d31f6436b93cdc2fc2f3abbddfbdde93965218f31e4c98d26ef5de938ad7e6fa75,0x1a2254c7e39ed428610a9153eb2104e2e96b14728e51ca3b7087436dd1d7eb9028e51c878f8d18383460b651ca3c2191cf5450e8a91b50c7a28ed3e85f4219057,0x171b4b68e79cf20cba39ecb639e4081cf6f936dc8c8e79cf6e77ac0bfac0befd1f7e8fbdd8d23e74105f47d1ce79cf7ff465a8cffacf5915ef5913ea1d0512e,0x12133e67ccf6daf33e67caa92aa4b2126d51b6d515151de4dbbb9b6e404dd0ece6f373667ccf6cb5b6db8c52a2a45895228cc8299e2b62a458813696e18ca9086,0x8478ef53dea6a6a7be18db70c5353538637e2eda6dda4db7429a984044019b6e35cfe66db8c7432294c86081522a5c1b70865432114e3a96f106714cf6e6790,0x12010104020202021bc108]) (by decide +kernel)) (f7 n31d7_2 (Y n31h 758 2048 [0x210edaf176929a9a98404040404044029b6e3650c86432191528650e7e91f5010c8a08080808704b6e098853843218e108e863838f9c2d2e270a1c1e0ce104e,0x7e47e27f19b9a771cf3edc6a9156f3c647141ce018834e012a95597dd594ebfae45429c9d562d78d2131a1010101010101010101010110c5353535353080808,0x112a257c4fe3c78a83f0744a8953be3e38a8ec77e3af507bf7d41ffb9c4a8957f54fe3ccfaacd1cd86490959e19d9ff9fe50739419419d7cf2aa4b2ce75ea9f23,0x23ec7d8fbd39f4f4f4fc7f8ff1fe3f4ce8fb1f677c74fe630e1870ee3d7f1fbf7f8fdf1faf1e46fdfc7d8fb7f74fa6427e13f2e23efc7dc6e37197b807ab56c,0x30529dcee773b9dced527549e222222222242510a876773b3be3fef3ef5e237ef88df2028827159e773b26a8a84a9e17c2b6ac969dcf0d26ed51bb267fe7f8fb,0x18888888888889dcee773b549e79e222222223fd113b9dcee773b9dcf3c44f111111104d5099276c9a9dcee773b6ee79dbb86b4f11111110ddb7d9bb23764dbb,0x1a8e4ea39d3b51da71af9a3d8c2bbf7e15df27ac2a4d6bd530aaa2a05f8ae8f104e22a3d4726349d4f54548b52a1364f5476a3436b3ff3fe773b9dcee773b8888,0x1f084f9c27ce13dbd4409f1faa3c3e1f0f87c3e19e79e7a1bc527ea0813c2793c3a6f87c3e1f0e9a50a69ba6e9a50a14d374dd374dd374dd374dd36a3d473acc2,0x422110884679f367279b9b9a4cb92e4811651044221108d233cf48c37a7a45bbd48d1489734892912748c15bc3e1f0f87c3e1f0f87c3e128534d2850a787c3e1,0x1f67f05fb3fc43bd99e7f661cd3d66b359acfb2b4f6569ecbc2bd982d044221108844221108844239b9b3e6e6e684422110897339733972de62173202a02211,0x5e1db4f16eb75bad168b7acd66b359acd66b3595bad16eb75a2d2b2b45a2d2b359acd66b325eacad2b300e0582c160b8db3fea79e79e7acd66b3595a2d168b4,0x723c3c3c3c000000000024c401e00191e1e1919190ff26cd792ba9477800000001e1e1e1e1e001b4fc17b4fe225b46a7352b690ea871000000006d3c369e1b4,0x1401b07c1f07c1e351a8d46a357b958d8d8d8f901fc1701fe22d016a941f018770d1a8d46a3580d8c0612501789407c6ed02c172820000000000000000c8f0c8,0x3e3c7875b299d6eb75bafbbfe7eeff9c763b1d8efbbf1ddf8eec9f7705e401a8080351a8d46a351a8d46b620bb193758c1f62346a351a8d649c354083e0f4040,0xc570f29fd7ebf5fae2ba115d08ac9c5706675badd6eb75bac763b1d8ec763b1d8edd6eb75bafc78f1e0763b1d8efc0edd6eb75badd6ebf1e3c4e3b1d8ec763b,0xee45d02338cb65b2d96cb65fafd7ebf5fafd7ebf5b2d96cb65d0f5d0a1ebf5fafd743d6cb65b2d96cb65d0a1427f5fafd7eba14285065b2a996cb65b2e2b9e7,0x8a29565595655caf8aba1d0d2d6a13d4f739ce547cb0b713ddcdc4f53df0670673cce7394f53d4f53d96527be27b0bf147a8f51ea3df5cfaaf339967673e7917,0x4514514517dbedf6fb7dbed2adba4559565595628babd5eaf57edf6fb7daeea7733b89dbd44b8a5bd2d2a053b8babd5eafdbedf6fb7dbed801367a5b52c6145,0x3edf6fb7dbedf6fb45f6fb7dbed]) (by decide +kernel))))
  have e7 : 145 = n31d7.length:=by decide +kernel
  have f8:=S n31cfg (nx:=n31x7) q7 e7 rfl
  have q8 : L n31T 8 n31d8:=(f8 n31d8 (G 1521 n31g (Y n31j 758 2048 [0x2daab2731f8652d2d2d29baf78dd7ed4b4b4b4abf2a55f32f697f4beea5a5a5a55f11b9bafaa2e2e2e969696962e2e2e2e72727296969696c3737b27271bb76d,0x11ab02b44b4b60b68cf67b0089c9d81c358f1fc6a358f8b8b9c8b67b3e2e2ce22e2fdc7f1a8d7dc7fb7f8b6fd042c086b843059ecf6f558549ca93ce369ac9c,0xb3d9ec0627276090d63c7f1a8d59ecf8b8b388b8b1a8d46b60419ecfb09c9ec9c9cc7e18351a8d46acf67b3d9ecf678d46a4e4e964e4ec22d19ecf60d0406a35,0x3a3fdfeff7fc666465875196134669f7d6eb75badd6fbeb44d2dfeffd77febbfdfeff6f36856615989740976691f198f8cd9a33d9e351ab3d9ec1e080d46a35,0x5feff7fbfdfeff7fbff5badd6eb664cd264cd1feff7fbfd88cffd6eb75badd6eb586da30cb44b4b7fbfdfeff61730aa64c62153ad5ed6b75badd6c652e32c3e,0x1d1656565657055705570c4e5c316ada80808080e0240d103dd021d0d65675d675d656567ffa156d136792d2dc24dae4b4bb348f5c47ae2cd35badd6eb75bad,0x1862020202020202cacacacacacacaca0202020154343d0aacacacacacb18964aaca02020202020315b44b4b59595959629154343405ef202020202e12d70c5e,0x1e9f4e385e17b21b871fc3e1f0f871f39171717d3e9f4fa71f171717170cf7e1f0f87c3e1fbf0db7d64e6964e74fa7afd3d7e9f4fa6dbab0a85e542f9cda716cb,0x460620d97c55bf43b19651e2d8f16d91f87c3e1f0f87c3e9f4fa7d3e9f4fa7d3e1f0f87c30bd89c17b24ba7d3e9f4d91dd3e1f0f87c3e1f0e3b09a3b22ba7d3,0x50d97c5646be291c8e472316b0198042d65d32d8606060605a545a545b1c5acaef791c8e472391fbc8db6cdb2665331b48ee0ed19a4cce655471818d718d718,0x59551c4d2ec6774799e3ccf64791c8e472391c8c6060606060606062472391c8cab1490d0c60606060a8c48e472391c8e471d85cc2a66b476610c0c0c0c1543,0xc9c9c9c7081020467d28d7cca351a8d4667605686767b6393939393338433b3c8cf1cceceaf751a8d46a351fba8e81a058e4e4f5e4f5e4e4e4db14cfe2a10a84,0xb2da4d6156acab57385ae2fa70c51a8d46a351a8e4e4e4e4e4e4e4e4e4e4d46a351a8c2315b408d0ac727272726d069351a8d46a351a8d86da30cb44b6816393,0x10582d9d54b4da965b2d96cb657356d5d20b05c782c160b0582e3e2e2e722d96cb65b2e3e2e2ce22e2fdc160b0582c17ee0b6955939a5938cb65ebb2f5d96cb,0x2d22b2734b27303035f035f030302b5c5b46ac9c6e1593840563c160b0582c160b65b2d96cb65b2d96cb0582c160b6ad8b4d5b4c996cb65b2da5ccb0582c160b,0x17ebf5fafd4343c0c0c0c0c06a16015c07ebf5fafd7ebf59e4c3a6a334fb030303010d0dfb1efd7ebf5fb1717178181818116562e2e2e2fddfafd7ebf5fbeefd,0xa423e6b358f388645c583c1f171717170cf7484d66bee90411160fd7c7f5f1f07b47ac2bde57be71a2d64e371ac9c08431fafd7ebf5fafdc0c0c0c0c0c0c0c0,0x3170c9acd66a0f07d9dfdf64e4e04219359acd66a0f0783c1e0f07cd66bdfdec5ed3bfbdabd8c1e0f6ab63f359acd59ed8d87da358b46a9630783d96ddfded4a,0x3292929292d609303a5ad4e6a541c1c1c1cb4acb4acb590d2da63e5b6328a3e5b6520f07cd66a0f07b56b1f9acd66a0f07b2ebbfbda9c908f9acd41e0f8b8b8b,0x12b07292929292928cfa62152d866bf5307070706cbe2a8686876d949494947034a360a53de51a24d0ed29d1af4d6ea60e0f5e0f5e0e0e0c6197c55be8728bea,0x52582da24b54b1d050505024afa4b4f925914934c7a4b2799356325a3dc2d1e936532929292929290707070707070707292929288686d762b0707070706d7283,0x1d8d868163d12db2da50505050330b87869b6ec6c6c6c382b61b25b1efb126d02c74141af41af414140ce667133799b4557d0db34bed6ea5fe97b0beed8d8d8d8,0x1f1e3c781c60f306871ab4d561c431c6a1151c63731a9c3438d3a1c6470e34bb636363636362828282828282828363636363874e1c741414140d8ea0d8d8d8d8,0x5ab6636ab249aad32f1e3c78f1e3c78f1e3c782ac624343f1e3c7864131f9894dda6eb372b5f07c78f1e3c786833119ba4d8e43436b91565331e9b9cd6af0bf2,0x742bfdfeff7fbfdfeb42b1e8de2d31fffffffffa1a1b5d8ab2ab1b1d98e4df66ef35bb1ff57edfdfeff7fad561168d56af63fffffffff6a956a958f6ad8c668f,0x1131361ee30da8cc38ec369b7f7fbfdfeff7fbfffffffffffffffffffdfeff7fa87a154343fffffffff2bfff7feff7fbfdfefbff7950fffffd7ffebfffffff59,0x74dc4bdc6f16826262626dd213585858585858d24d2d2d2db2da09898989b35a3ee6e3619afcb0bfa585858588fd23d876691ec36b369668c34b61b58b41313,0xfbac2ff9634585858b6ac2c2c2c2c2c2c2c68ffd04c4c4c4f5c4f5c4c4c4f5c4dbfda0989898989898989ac2c2c2c15d0aee2595dc6f968dee])) (by decide +kernel))
  have e8 : 17 = n31d8.length:=by decide +kernel
  have f9:=S n31cfg (nx:=n31x8) q8 e8 rfl
  have q9 : L n31T 9 n31d9:=(f9 n31d9 (Y n31h 758 1024 [0x1dfbf7efdfbce9d3a765bea9705b7efdfbf04b79d3a74e9d3b7ed7cd83581dbf7efdf7e52cb81476f68e9d3a773be2bdecf01b00b7efdfbf3973bfecefbb3bfa,0x13a74e9d3a777ef]) (by decide +kernel))
  exact hh5 n31B q9 (by decide +kernel)

def raw : Nat:=1075802052148202572
def wit : Circuit:=⟨[⟨.and,[3,2]⟩,⟨.and,[2,1]⟩,⟨.or,[7,5]⟩,⟨.or,[6,0]⟩,⟨.and,[9,8]⟩,⟨.not,[10]⟩,⟨.and,[11,1]⟩,⟨.and,[10,6]⟩,⟨.not,[13]⟩,⟨.and,[9,4]⟩,⟨.and,[15,14]⟩,⟨.or,[16,12]⟩],17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh69 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t:=by
  by_contra! hlt
  exact hh37 (T:=raw) (Tp:=n31T) (V:=12) (p0:=2) (p1:=7) (p2:=23) (p3:=31)
    (by decide +kernel) (by decide +kernel) n31B n31L h hlt
end PEqualNP.Outside.V_meta_128596__k12

theorem PEqualNP.Outside.V_meta_128596__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075802052148202572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075802052148202572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128596__k12.upper, PEqualNP.Outside.V_meta_128596__k12.lower⟩
