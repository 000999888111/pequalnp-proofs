import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128909__k13_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero:Sig:=0
def one:Sig:=BitVec.allOnes 64
def neg (a:Sig):Sig := ~~~a
def bin (d:Nat) (a b:Sig):Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a:Sig):Prop:=a ≠ zero/\a ≠ one
def allowed (u:Bool) (d:Nat):Prop:=d < 2\/(u=true/\d < 4)
def flipOp (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
theorem hh8 {u d} (h:allowed u d):d=0\/d=1\/(u=true/\d=2)\/(u=true/\d=3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d=0\/d=1\/d=2\/d=3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h:allowed u d) (a b:Sig):bin d a b=bin (flipOp d) b a:=by
  rcases hh8 h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hh81 {u d} (h:allowed u d):allowed u (flipOp d)/\flipOp (flipOp d)=d:=by
  rcases hh8 h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (target:Sig):Nat->Finset Sig->Prop
  | 0,S=>S={target}/\proper target
  | k+1,S=>∃ (U:Finset Sig) (a b:Sig) (d:Nat),allowed u d/\S=insert a (insert b U) /\
      proper a/\proper b/\a ≠ b /\
      bin d a b ∉ insert a (insert b U)/\Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target:Sig} (hp:proper target):Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
    (ha:proper a) (hb:proper b) (hab:a ≠ b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target:Sig} {motive:∀ (k:Nat) (S:Finset Sig),Live u target k S->Prop}
    (stop:∀ (hp:proper target),motive 0 {target} (Live.stop hp))
    (binary:∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
      (ha:proper a) (hb:proper b) (hab:a ≠ b)
      (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail ->
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset Sig} (h:Live u target k S):motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma hh42 {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hh4b {u target k S} (h:Live u target k S):S.card<=k+1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
private lemma bit_zero (i):bit i zero=false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bit_one (i):bit i one=true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a:Sig):bit i (neg a)=!(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b:Sig):bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b:Sig} (h:∀ i,bit i a=bit i b):a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u && bit 0 a then neg a else a
theorem hh86 (a:Sig):nrm false a=a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a)=false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a=false):nrm u a=a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a)=a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a)=nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh79 {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem hh7a {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact hh79 h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem hh25 (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh87 (d:Bool) (a b:Sig) :
    ∃ e,e < 4/\nrm true (prime d a b)=bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,hh25,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute:List Gate->List Sig->List Sig
  | [],w=>w
  | g :: gs,w=>execute gs (w ++ [gv w g])
def hha (w:List Sig) (v:Sig):Prop:=v ∈ w\/¬proper v
def Repr (u:Bool) (w:List Sig) (v:Sig):Prop:=hha w (nrm u v)
private lemma bin_laws (a:Sig) :
    bin 0 a one=a/\bin 1 a zero=a /\
    bin 0 a zero=zero/\bin 1 a one=one /\
    bin 0 a a=a/\bin 1 a a=a/\bin 2 a a=zero/\bin 3 a a=zero/\bin 2 a zero=a /\
    bin 3 zero a=a/\bin 2 zero a=zero/\bin 3 a zero=zero/\bin 0 zero a=zero/\bin 1 zero a=a /\
    bin 0 one a=a/\bin 1 one a=one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws:neg zero=one/\neg one=zero:=by decide
private lemma hh30 {w:List Sig} {a:Sig} (h:hha w a) :
    a=zero\/a=one\/a ∈ w/\proper a:=by
  by_cases hz:a=zero
  · exact Or.inl hz
  by_cases ho:a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,allowed u d/\a ∈ w/\b ∈ w/\proper a/\proper b/\a ≠ b/\z=bin d a b
private lemma bin_rep {u w a b} (d:Nat) (hd:allowed u d) (ha:hha w a) (hb:hha w b)
    (no:u=true->a ≠ one/\b ≠ one) :
    hha w (bin d a b)\/witness u w (bin d a b):=by
  have rz:hha w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:hha w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he:a=b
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
theorem hh44 (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem hh69 {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b)\/witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b=bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh86] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh87 d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh44 a,hh44 b⟩)
theorem hh21 {u w} {v:Sig} (h:v=zero\/v=one):Repr u w v:=by
  refine Or.inr fun hp=>?_
  have:=hh7a hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact hh21 (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h:Repr true w a):Repr true w (neg a):=by
  unfold Repr
  rwa [nrm_neg]
def isNot (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gate_rep (u:Bool) (w:List Sig) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2)
    (mono:u=false->isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g)\/(isNot g=false/\witness u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) \/
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))):=by
    have unit (v:Sig):prime d v (if d then zero else one)=v:=by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,hh25,bit_one,Bool.and_true];simp only [ite_true,hh25,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (hh21 (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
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
private lemma hh6a {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
    (hz:hha w z\/(c=1/\witness u w z)) (sub:∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k'<=k+c/\Live u target k' S'/\∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w\/a=z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=hh42 h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht:Live u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu:∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv;exact ha;rcases Finset.mem_insert.mp hv with rfl | hv;exact hb;exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs:List Gate) (w:List Sig)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2)
    (mono:u=false->∀ g ∈ gs,isNot g=false)
    (hp:proper target) (hout:target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k<=gs.countP (fun g=>!isNot g)/\Live u target k S/\∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep':hha (w.map (nrm u)) (nrm u (gv w g)) \/
        ((if isNot g then 0 else 1)=1/\witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=hh6a ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w:List Sig) (j:Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
private lemma run_bit (i) (g:Gate) (w:List Sig)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g)=g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _)=(_ && _)
      rw [hh25];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _)=(_ || _)
      rw [hh25];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero)=!false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma hh5f (gs:List Gate) (i) (w:List Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _=_
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R:Type):=R->Bool
def inv {R} (a:Wire R):Wire R:=fun r=>!(a r)
def combine {R} (isOr:Bool) (a b:Wire R):Wire R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def comb {R} (d:Nat) (a b:Wire R):Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a:Wire R):Prop:=∃ b:Bool,a=fun _=>b
noncomputable def cost {R} (a:Wire R):Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs:List (Wire R)):Nat:=(xs.map cost).sum
def hh3 {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool\/Constant v\/(u=true/\inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)):=∀ a ∈ xs,hh3 u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat->List (Wire R)->Prop
  | 0,b=>b=roots
  | p+1,c=>∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank/\hh3 u bank a /\
      hh3 u bank b/\c=combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:hh3 u bank a) (hb:hh3 u bank b):Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank->Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:hh3 u bank a)
      (hb:hh3 u bank b),motive p bank h ->
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h:Reach u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def kept {α:Type} (save:Bool) (x:α) (xs:List α):=if save then x :: xs else xs
def Run {R} (u:Bool) (goal:Wire R):Nat->List (Wire R)->Prop
  | 0,zs=>List.Perm [goal] zs
  | s+1,zs=>∃ (op:Nat) (ka kb:Bool) (a b:Wire R) (rest:List (Wire R)),allowed u op/\(a :: b :: rest).Perm zs /\
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:Wire R}:Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:Wire R} {s:Nat} {xs zs:List (Wire R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:Wire R} {s:Nat} {a b:Wire R} {rest:List (Wire R)} (op:Nat) (hd:allowed u op) (ka kb:Bool)
    (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))):Run u goal (s+1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:Wire R} {motive:∀ s ws,Run u goal s ws->Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h->motive s zs (Run.perm p h))
    (two:∀ {s a b rest} (op:Nat) (hd:allowed u op) (ka kb:Bool) (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h->motive (s+1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem hh2c {R} (a:Wire R) (xs):mass (a :: xs)=cost a+mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh67 {R} (a:Wire R) (xs) (k:Bool):mass xs<=mass (kept k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem hh18 {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a)=a:=by funext r;simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a)=cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh18 h,hh18⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh13 {R u} {bank:List (Wire R)} {a} (hu:u=true) (h:hh3 u bank a):hh3 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh18 h))
  · exact Or.inl h
theorem hh51 {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem hh53 {R u} (op) {a b:Wire R} {bank}
    (h:Constant a\/Constant b) (ha:hh3 u bank a) (hb:hh3 u bank b):hh3 u bank (combine op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [combine,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [combine,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [combine,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [combine,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [combine,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [combine,ite_true,Bool.or_true]⟩)
theorem hhc {R u} {bank v} (w:Wire R) (h:hh3 u bank v):hh3 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh75 {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:hh3 u bank a) (hb:hh3 u bank b) :
    ∃ q next,Reach u roots q next/\hh3 u next (combine op a b) /\
      (∀ v,hh3 u bank v->hh3 u next v)/\q+cost a+cost b<=p+1+cost (combine op a b):=by
  classical
  by_cases c:Constant a\/Constant b
  · refine ⟨p,bank,hp,hh53 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,hh51 op ca cb,ite_true];omega
    · simp only [cost,ca,cb,ite_true,ite_false];omega
    · simp only [cost,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca:¬Constant a:=fun h=>c (Or.inl h)
    have cb:¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p+1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhc _ h,?_⟩
    simp only [cost,ca,cb,ite_false];omega
theorem hh52 {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:hh3 u bank a) (hb:hh3 u bank b) :
    ∃ op x y,comb d a b=combine op x y/\hh3 u bank x/\hh3 u bank y/\cost x=cost a/\cost y=cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh13 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh13 hu ha,hb,cost_inv a,rfl⟩
theorem hh6e {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:hh3 u bank a) (hb:hh3 u bank b) :
    ∃ q next,Reach u roots q next/\hh3 u next (comb d a b) /\
      (∀ v,hh3 u bank v->hh3 u next v)/\q+cost a+cost b<=p+1+cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh52 hd ha hb
  rw [e,<- cx,<- cy]
  exact hh75 roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x=a\/x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem hh41 {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next/\hh3 u next goal/\q+mass ws<=p+s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,<- (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh6e roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh67 a (kept kb b rest) ka
    have hlen':=hh67 b rest kb
    rw [hh2c] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh2c,hh2c]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh14 (f:Wire Row) (r:Row):bit r (table f)=f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh22 (v:Sig):table (observe v)=v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact hh14 (observe v) ⟨j,hj⟩
theorem hh58 (f:Wire Row):observe (table f)=f:=by funext r;exact hh14 f r
theorem obs_neg (a:Sig):observe (neg a)=inv (observe a):=by funext r;exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b)=comb d (observe a) (observe b):=by
  funext r;simp only [observe,bit_bin,comb];split_ifs <;> rfl
theorem map_kept {α β:Type} (f:α->β) (d:Bool) (a:α) (l:List α) :
    (kept d a l).map f=kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(kept k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma hh1c (a b:Sig) (U:Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)=U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha:j=a then Or.inl ha else if hb:j=b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha:j=a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb:j=b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem list_run {u} {T:Sig} {k S} (h:Live u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset=S):Run u (observe T) k (v.map observe):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er:rest.toFinset=(U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:rest.Nodup:=Finset.nodup_toList _
    have bm:=kept_nd kb b rest hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,kept];rw [h];exact ar
      · dsimp only [mid,kept];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=kept_nd ka a mid bm am
    have ht:tail.toFinset=U:=by
      change (kept ka a (kept kb b rest)).toFinset=U
      rw [kept_fin,kept_fin,er]
      exact hh1c a b U
    have hf:bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm:(a :: b :: rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun hj=>if ha':j=a then Or.inl ha' else if hb':j=b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem hh89 (f:Wire Row):table (inv f)=neg (table f):=by
  rw [<- hh22 (neg (table f)),obs_neg,hh58]
theorem hh72 (d:Bool) (f g:Wire Row):table (combine d f g)=prime d (table f) (table g):=by
  apply bit_ext;intro r;rw [hh14,hh25,hh14,hh14];cases d <;> rfl
theorem hh1d {u} {bank:List (Wire Row)} {a} (h:hh3 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh21
    cases b
    · exact Or.inl (bit_ext fun i=>(hh14 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh14 _ i).trans (bit_one i).symm)
  · have:=hh89 a
    refine Or.inl ?_
    rw [<- nrm_neg,<- this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem hh4d {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l<=p+k/\Live u T l V/\∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hh72] at sub
    have rep:=hh69 d (hh1d ha) (hh1d hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh6a (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm'=>List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a:Sig):Bool:=!(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all plainWord=true):w.map (nrm u)=w:=by
  have e:w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha;simp only [plainWord,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem hh7b {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:plainWord T=true) (nR:roots.all plainWord=true)
    (h:Reach u (roots.map observe) p bank) (hit:hh3 u bank (observe T)) :
    ∃ k S,k<=p/\Live u T k S/\∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1d hit
  rw [hh22] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh4d h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(roots.map observe).map table=roots:=by simp only [List.map_map,Function.comp_def,hh22,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem hh15 {u T k S} (h:Live u T k S) {r s:Row}
    (diff:bit r T ≠ bit s T):∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a=bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem hh3a {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated:∀ v ∈ roots,v ≠ a->bit r v=bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=hh15 h diff
  by_cases veq:v=a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh2d {u T k S} (h:Live u T k S) (none:u=false) {r s:Row}
    (pos:bit r T=true) (negRow:bit s T=false):∃ a ∈ S,bit r a=true/\bit s a=false:=by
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
def Lower (u:Bool) (roots:List Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank->hh3 u bank (observe T)->L<=p
def hh6 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop:=∀ k,k<=cap->¬Live u T k S
def hh48 (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T/\∀ v ∈ roots,v ≠ a->bit r v=bit s v
theorem hh37 {u roots T L} (hp:proper T) (nT:plainWord T=true) (nR:roots.all plainWord=true)
    (essential:∀ a ∈ roots,hh48 T roots a)
    (noRun:hh6 u T L roots.toFinset):Lower u roots T (L+1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh7b hp nT nR h ha
  have he:roots.toFinset=S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm=>?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact hh3a run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem hh19 {v:Sig} (hv:proper v):¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply hh21
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):Sig:=BitVec.ofNat 64 a
def full:Nat:=18446744073709551615
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p:Nat):tbF w p=w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1)=(w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def tbMask (w m:Nat):Bool:=!(Nat.beq (Nat.land w m) 0)
def xN:Nat->Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r:Row) (a:Nat):bit r (W a)=a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b:Nat} (h:a ≠ b):Nat.beq a b=false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem hh28 (w p:Nat):tbMask w (Nat.pow 2 p)=w.testBit p:=by
  unfold tbMask
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p)=0:=Nat.eq_of_testBit_eq fun i=>by
      rw [tb_land,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p=i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz];rfl
theorem W_nb (o a b:Nat):W (nb o a b)=bin o (W a) (W b):=by
  apply bit_ext;intro r;rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0:o=0
  · subst h0;exact tb_land a b _
  by_cases h1:o=1
  · subst h1;exact tb_lor a b _
  by_cases h2:o=2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val=_
    rw [tb_xor,tb_land];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [nbeq h0,nbeq h1,nbeq h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [tb_xor,tb_land];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u:Bool) (o:Nat) (h:(u || Nat.blt o 2)=true):∃ e,allowed u e/\∀ a b,bin o a b=bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b=>?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full:W full=one:=by
  apply bit_ext;intro r;rw [bit_W,bit_one];revert r;decide +kernel
theorem W_inj {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a=W b):a=b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R:List Nat):List Sig:=R.map fun i=>W (xN i)
def LowN (u:Bool) (R:List Nat) (T L:Nat):Prop:=Lower u (rootsW R) (W T) L
def baseOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i=>!((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64/\plainWord (W T)=true/\(rootsW R).Nodup/\(rootsW R).all plainWord=true /\
  (∀ a ∈ rootsW R,hh48 (W T) (rootsW R) a)/\proper (W T)
theorem hh24 {T R E} (h:baseOK T R E=true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,hh48 (W T) (rootsW R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [<- hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [bit_W,bit_W]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T)=false:=(bit_W 0 T).trans h0;simp only [plainWord,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i))=false:=(bit_W 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [plainWord,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,bit_zero,bit_zero] at hd;exact hd rfl
      · intro hh;rw [hh,bit_one,bit_one] at hd;exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E=true) (h:hh6 u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1):=by
  have b:=hh24 hB
  exact hh37 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val=q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh63 {l:List Sig} (h:l.Nodup) (a:Sig):(l.erase a).toFinset=l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh80 {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d->∀ ka kb,a ≠ b->bin d a b ∉ ws ->
      proper (bin d a b)->(childTwo ws a b d ka kb).length<=cap ->
      hh6 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh6 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset=S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=hh42 tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset=(ws.toFinset.erase a).erase b:=by
      rw [show rest=(ws.erase a).erase b by rfl,hh63 (hn.erase _) b,hh63 hn a]
    have her:((insert a (insert b U)).erase a).erase b=(U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(kept ka a (kept kb b rest)).toFinset=U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact hh1c a b U
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases hkb:kb;exact ar;simp only [kept,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(childTwo ws a b d ka kb).toFinset=insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset=_;rw [List.toFinset_cons,ke]
    have sc:=hh4b tail
    have len:(childTwo ws a b d ka kb).length<=cap:=by rw [<- List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem hh35 (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset=(kidW rest a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem hh54 (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length=(kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem hh77 {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x=z\/(ka=true/\x=a)\/(kb=true/\x=b)\/x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh64 {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((kidRaw rest a b z ka kb).map W).toFinset.card=(kidW rest a b z ka kb).length:=by
    rw [hh35,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,hh54]
def nth:List α->Nat->Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n+1=>nth xs n
theorem nth_mem:∀ {l:List α} {n:Nat} {x:α},nth l n=some x->x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_+1,_,h=>List.mem_cons_of_mem _ (nth_mem h)
def asc:List Nat->Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && asc (y :: l)
theorem asc_ok {l:List Nat} (h:asc l=true):l.Pairwise (· < ·)/\∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv=>?_,i1⟩,fun v hv=>?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem hh7e {l:List Nat} (h:asc l=true):l.Nodup/\(l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
theorem hh74 (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem hh4f {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma hh10 {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s)=false:=by
  cases h:Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [<- Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem hh4 {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN)=true):LowN u R T (K+1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh5 {R S:Type} (rows:S->R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem hh59 {R S:Type} (rows:S->R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (hh5 rows)=kept k (hh5 rows a) (ws.map (hh5 rows)):=by cases k <;> rfl
theorem hh31 {R S:Type} (rows:S->R) (d) (a b:Wire R) :
    hh5 rows (comb d a b)=comb d (hh5 rows a) (hh5 rows b):=by unfold comb;split_ifs <;> rfl
theorem hh61 {R S:Type} {u} (rows:S->R) {goal s ws} (h:Run u goal s ws) :
    Run u (hh5 rows goal) s (ws.map (hh5 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh59,hh31] at ih ⊢;exact Run.two op hd ka kb ih
theorem hh40 {R S:Type} {u} (rows:S->R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (hh5 rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (hh5 rows)))
    (hl:∀ q bs,Reach u roots q bs->hh3 u bs (hh5 rows goal)->L<=q) :
    L+mass (ws.map (hh5 rows))<=p+s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh41 nc (hh61 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh23 (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row->Row) (roots:List Sig),(∀ r,bit (f r) (W s.1)=true) /\
    (∀ a ∈ rootsW R,hh3 u (roots.map observe) (hh5 f (observe a))) /\
    ¬Constant (hh5 f (observe (W T))) /\
    ∀ p bank,Reach u (roots.map observe) p bank->hh3 u bank (hh5 f (observe (W T)))->s.2.1<=p) /\
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d:Nat):List Nat->Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (sumc d l)
def mkPool (u:Bool) (P:List Nat):List (Nat × Nat × Nat)->List Nat
  | []=>P
  | c :: cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row->Row) (v:Nat):Wire Row:=hh5 f (observe (W v))
def PS (u:Bool) (f:Row->Row) (bank:List (Wire Row)) (P:List Nat):Prop:=∀ v ∈ P,hh3 u bank (RF f v)
theorem rf_apply (f:Row->Row) (v:Nat) (r:Row):RF f v r=v.testBit (f r).val:=bit_W _ _
theorem rf_land {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat):RF f (Nat.land v d)=RF f v:=by
  funext r;have h:=dom r;rw [bit_W] at h;rw [rf_apply,rf_apply]
  have:(Nat.land v d).testBit (f r).val=(v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f:Row->Row}:RF f 0=fun _=>false:=by funext r;rw [rf_apply];exact Nat.zero_testBit _
theorem rf_dom {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true):RF f d=fun _=>true:=by funext r;exact dom r
theorem rf_xor {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (m:Nat):RF f (Nat.xor d m)=inv (RF f m):=by
  funext r;have h:=dom r;rw [bit_W] at h;change RF f (Nat.xor d m) r=!(RF f m r);rw [rf_apply,rf_apply]
  have:(Nat.xor d m).testBit (f r).val=((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat):cn d v<=cost (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0)<=_
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:Constant (RF f v):=by
      rw [<- rf_land dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom];exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte];exact Nat.le_refl 1
theorem av_ok {u} {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v=true):hh3 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [<- rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [<- Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e':=hh13 hu e;rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row->Row} {roots bank p P} (o a b:Nat) (ho:opOK u o=true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:hh3 u bank (RF f a)) (hb:hh3 u bank (RF f b)) :
    ∃ next,Reach u roots (p+1) next/\PS u f next P/\hh3 u next (RF f (nb o a b))/\∀ v,hh3 u bank v->hh3 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b)=comb e (RF f a) (RF f b):=by unfold RF;rw [W_nb,heq,obs_bin,hh31]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh52 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhc _ (hP v hv),?_,fun v hv=>hhc _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row->Row} {bank P} (hP:PS u f bank P) (i:Nat):hh3 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh85 {u} {f:Row->Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P):∃ next,Reach u roots (p+cs.length) next/\PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big:∃ next,Reach u roots (p+1) next/\PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>hhc _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,fun v hv=>?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
abbrev CutV:=Nat × Nat × Nat × List Nat
def cutNorm (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cutNorm u d m)
def cutRest (u:Bool) (d:Nat) (P:List Nat):List Nat->Nat->Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def cutEval (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:CutV):Bool :=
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
theorem avD_ok {u} {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d))=true) :
    hh3 u bank (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)=true \/
      avD u d P (Nat.land v d)=true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cutNorm u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [<- rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=hh13 hn.1 got
      rwa [inv_inv'] at out
    · exact got
theorem hh34 {u} {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),cutRest u d P l acc=some s0 ->
      (∀ v ∈ l,hh3 u bank (RF f v))/\acc+sumc d l=s0
  | [],acc,s0,h=>by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [sumc,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cutRest at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=hh34 dom hP vs acc s0 h
        refine ⟨fun x hx=>?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc+(Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs))=s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=hh34 dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx=>?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc+(Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs))=s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (l:List Nat) :
    sumc d l<=mass (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,hh2c];exact Nat.add_le_add (cn_ok dom v) ih
theorem hh66 {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a+mass l<=mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row->Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (hh5 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row->Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1)=true) /\
    ¬Constant (hh5 f (observe (W T)))/\Reach u (roots.map observe) c.2.2.1 bank/\PS u f bank c.2.2.2 /\
    ∀ p bank,Reach u (roots.map observe) p bank->hh3 u bank (hh5 f (observe (W T)))->c.2.1<=p
theorem hh7f {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o=true)
    (nd:(kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c=true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=hh34 dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka=true->(ca || avD u c.1 c.2.2.2 ma)=true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma))=false by cases ka;rfl;simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb:kb=true->(cb || avD u c.1 c.2.2.2 mb)=true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb))=false by cases kb;rfl;simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum:s0+((bif cz then 1 else 0)+((bif ka && ca then 1 else 0)+(bif kb && cb then 1 else 0))) =
        (sumc c.1 rest+cn c.1 (nb o a b))+(keepC c.1 ka a+keepC c.1 kb b):=by
      have e1:(bif cz then 1 else 0)=cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0)=keepC c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0)=keepC c.1 kb b:=by cases kb <;> rfl
      rw [<- hs0,e1,e2,e3];omega
    have key:∃ q bank',Reach u (roots.map observe) q bank'/\PS u f bank' c.2.2.2/\hh3 u bank' (RF f (nb o a b)) /\
        (∀ v,hh3 u bank v->hh3 u bank' v) /\
        k+q < c.2.1+((sumc c.1 rest+cn c.1 (nb o a b))+(keepC c.1 ka a+keepC c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh5 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh3 u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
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
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem hh5e {u d} {f:Row->Row} {bank P} (dom:∀ r,bit (f r) (W d)=true)
    (hP:PS u f bank P):PS u f bank (P.map (cutNorm u d)):=by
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
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,hh23 u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true):∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=hh85 q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh5e dom b2,lo⟩
def rename (f:Row->Row) (a:Sig):=table fun r=>bit (f r) a
theorem hhf (f:Row->Row) (a:Sig) (r:Row):bit r (rename f a)=bit (f r) a:=hh14 _ _
theorem hh7c (f:Row->Row) (d:Nat) (a b:Sig):rename f (bin d a b)=bin d (rename f a) (rename f b):=by
  apply bit_ext;intro r;simp only [hhf,bit_bin]
theorem hh7d (f:Row->Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a=bit ⟨j,hj⟩ b
  rw [hhf,hhf,hr] at he
  exact he
theorem hh3b (f:Row->Row):rename f zero=zero/\rename f one=one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhf f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhf f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh6f {u T k S} (h:Live u T k S) (f:Row->Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh7d f onto
  obtain ⟨fz,fo⟩:=hh3b f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh7c] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM:Nat->Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM:Nat->Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM:Nat->Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def swapN (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val+shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def hh6d (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val=true/\(sig i r).val=r.val/\(decide (shM i<=r.val) && (hiM i).testBit (r.val - shM i))=false/\(loM i).testBit (shM i+r.val)=false) \/
  ((keM i).testBit r.val=false/\shM i<=r.val/\(sig i r).val=r.val - shM i/\(hiM i).testBit (r.val - shM i)=true/\(loM i).testBit (shM i+r.val)=false) \/
  ((keM i).testBit r.val=false/\(sig i r).val=shM i+r.val/\(decide (shM i<=r.val) && (hiM i).testBit (r.val - shM i))=false/\(loM i).testBit (shM i+r.val)=true)
theorem hh3c:∀ (i:Fin 5) (r:Row),hh6d i.val r/\sig i.val (sig i.val r)=r:=by
  unfold hh6d;decide +kernel
theorem swap_ok (i:Nat) (hi:i < 5) (v:Nat):W (swapN i v)=rename (sig i) (W v):=by
  apply bit_ext;intro r;rw [bit_W,hhf,bit_W]
  have e:(swapN i v).testBit r.val=(((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i<=r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i+r.val) && (loM i).testBit (shM i+r.val))):=by
    have s1:((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i<=r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2:((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i+r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN;rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (hh3c ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val=r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i<=r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val=r.val - shM i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val=shM i+r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i<=r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def permN (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>swapN i v) v
theorem hh68:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a)=W (permN l b)->W a=W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a)=W (swapN i b):=hh68 l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext;intro r
    have e':=congrArg (bit (sig i r)) e
    rw [hhf,hhf,(hh3c ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh78 {u T k} (l:List Nat) (hT:symOK T l=true) (s:List Nat)
    (h:hh6 u (W T) k ((s.map (permN l)).map W).toFinset):hh6 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:hh6 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh6 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (permN []))=s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':hh6 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1:(s.map (swapN i)).map (permN l)=s.map (permN (i :: l)):=by rw [List.map_map];rfl
        have e2:permN l (swapN i T)=permN (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(hh3c ⟨i,hi⟩ r).2⟩
      have r2:=hh6f run (sig i) onto
      rw [<- swap_ok i hi T] at r2
      apply hs' k' hk
      have e:((s.map (swapN i)).map W).toFinset=(s.map W).toFinset.image (rename (sig i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev KwD:=Unit
abbrev KwM:=Unit
def mkKwM (_:KwD):KwM:=()
def kwOK (_:Nat) (_:KwD):Bool:=true
def kwFast (_:List Nat) (_:KwM):Bool:=false
theorem hh29 (x y:Nat) (h:x &&& y=0):x+y=x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x=0
    · subst hx;simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0=false\/y.testBit 0=false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x &&& y) / 2=(x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih':=ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [<- hxdiv,h])
      have hdiv:(x ^^^ y) / 2=x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2=0\/x % 2=1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2=0\/y % 2=1:=Nat.mod_two_eq_zero_or_one y
      have hxm:(x ^^^ y) % 2=(x+y) % 2:=by
        have hb:(x ^^^ y).testBit 0=(x+y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso;rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0;exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have:(x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have:(x+y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc:(x+y) / 2=x / 2+y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x+y) 2
      omega
theorem hh49 (a b:Nat):b - (a &&& b)=(a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b)=0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b)=b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=hh29 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem hh27 {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh16 (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i=_
  rw [Nat.and_comm a b]
  have he:=hh49 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem hh46 {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem hh5b {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v=v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i=false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem hh47 {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i=!(v.testBit i):=by
  conv_lhs=>rw [<- hh5b hv]
  rw [hh16,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem hh11 {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1)=false) :
    ∃ idx < K,m.testBit idx=false:=by
  by_contra h
  have hm_eq:m=2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq;intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt:idx < K
    · simp only [hlt,decide_true]
      cases hb:m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N:Nat):Nat->Nat
  | 0=>0
  | m+1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem hh38 (N:Nat):∀ (m x:Nat),x < 2 ^ N->Nat.mul x (mkRep N m) < 2 ^ (m*N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m+1,x,hx=>by
    have ih:=hh38 N m x hx
    change x*(1+mkRep N m*2 ^ N) < 2 ^ ((m+1)*N)
    rw [Nat.mul_add,Nat.mul_one,<- Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m*N)) (2 ^ N)]
    have h1:x*mkRep N m+1<=2 ^ (m*N):=ih
    calc x+mkRep N m*x*2 ^ N < 2 ^ N+mkRep N m*x*2 ^ N:=Nat.add_lt_add_right hx _
      _=mkRep N m*x*2 ^ N+2 ^ N:=Nat.add_comm _ _
      _=(x*mkRep N m+1)*2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _<=2 ^ (m*N)*2 ^ N:=Nat.mul_le_mul_right _ h1
      _=2 ^ N*2 ^ (m*N):=Nat.mul_comm _ _
theorem hh39 (N:Nat):∀ (m x:Nat),x < 2 ^ N->∀ i j,i < m->j < N ->
    (Nat.mul x (mkRep N m)).testBit (i*N+j)=x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m+1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (mkRep N (m+1))=2 ^ N*Nat.mul x (mkRep N m)+x:=by
      change x*(1+mkRep N m*2 ^ N)=_
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<- Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x*mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge:¬ (Nat.succ i'*N+j < N):=by
        have h1:N<=Nat.succ i'*N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,<- Nat.add_assoc,Nat.add_sub_cancel]
      exact hh39 N m x hx i' j (by omega) hj
def packU (blkM pow2N:Nat) (w:Nat):List Nat->Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w:Nat):∀ P:List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length*N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,hh28]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2 ^ N < 2 ^ (ps.length*N+N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w:Nat):∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,packU,tb_lor,hh28]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j=false:=by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2 ^ N).testBit j=false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft];simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j=true
        rw [Nat.testBit_two_pow_sub_one];simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
      rw [h1,Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2 ^ N).testBit (Nat.succ i'*N+j)=_
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))*2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i'*N+N+j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub:i'*N+N+j - N=i'*N+j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def packVraw (w:Nat):List Nat->Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem hh2f (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh2f w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh28]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2))*2)) < 2 ^ qs.length*2
    rw [show 2 ^ qs.length*2=2 ^ (qs.length+1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem hh45 (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j=w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,hh28]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0=false:=by
        change (packVraw w (qs.map (Nat.pow 2))*2).testBit 0=false
        rw [show packVraw w (qs.map (Nat.pow 2))*2=packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit q then 1 else 0).testBit (j'+1)=false:=by
        apply Nat.testBit_eq_false_of_lt
        have:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2))*2).testBit (j'+1)=_
      rw [show packVraw w (qs.map (Nat.pow 2))*2=packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j'+1 ≥ 1)=true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact hh45 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem hh4a {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p)=true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q))=true)
    (hlt:mask < 2 ^ (P.length*Q.length))
    (hne:Nat.beq mask (2 ^ (P.length*Q.length) - 1)=false)
    (hcov:∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i*Q.length+j)=false ->
      if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j])=true) :
    hh6 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=hh11 hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length=0:=by omega
    rw [he0,Nat.mul_zero] at hidx;omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i*Q.length+j=idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0:∀ w ∈ l,if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j])=true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=hh2d run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W];exact hpi.2) (by rw [bit_W];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=hh15 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [bit_W,bit_W];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α:=.node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α:=.node (.inr mid) left right
def hh2b:Nat->Nat->List α->Index α
  | 0,_,xs=>Index.leaf xs
  | fuel+1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (hh2b fuel mid (xs.take mid)) (hh2b fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=hh2b 16 l.length l
def get16:Index α->Nat->Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α->List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem hh1f {tree:Index α} {i:Nat} {x:α} (h:get16 tree i=some x) :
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
theorem hh4c (xs:List α) (fuel n:Nat):Index.flatten (hh2b fuel n xs)=xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [hh2b]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
theorem hh83 {l:List α} {i:Nat} {x:α} (h:get16 (toC16 l) i=some x):x ∈ l :=
  hh4c l 16 l.length ▸ hh1f h
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List CutV:=t.1
def Tabs.kws (t:Tabs):List KwD:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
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
def suffOr:List (Nat × Nat × Nat × Nat)->List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match suffOr ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def chkBr (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (prefWs bsWs:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs'=>if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | []=>none
def hhb (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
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
def pairKill (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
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
def goBK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)->List Nat->List Nat->Nat->List Nat->Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs'=>goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def goAK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)->List Nat->List Nat->Nat->List Nat->Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs'=>goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=packU blkM pow2N w PM
  let vw:=Nat.mul (packVraw w QM) repM
  let vw':=bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def hh2a (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat)->List Nat->Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs'=>hh2a u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c)/\t.kws.all (kwOK T)=true/\t.perms.all (symOK T)=true /\
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p)=true /\
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n))=true
def hh5a (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:hh5a T t=true):TabsP u R T t:=by
  simp only [hh5a,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hh76 {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
    (hct:(Index.flatten ct)=t.cuts) (hnx:(Index.flatten nx)=next)
    (hn:∀ s ∈ next,hh6 u (W T) k (s.map W).toFinset)
    (ho4:opOK u o=true) (nk:(kidW rest a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i=true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2:Nat.blt i (t.cuts.length+t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length+t.kws.length)) next.length) with
      | none=>rw [hp1] at hi;exact Bool.noConfusion hi
      | some l =>
        cases hn1:get16 nx (Nat.mod (Nat.sub i (t.cuts.length+t.kws.length)) next.length) with
        | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩:=hi
          have hall:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s=true:=by
            cases hel:l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0:l=[]:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
              subst hl0;exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5:∀ j ∈ l,j < 5:=by
            simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
          rw [<- hh35]
          apply hh78 l hsym
          have hsub:(((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset:=by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩:=hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            have hm:=hall x hx
            obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp:(((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup:=by
            have hgen:∀ kr:List Nat,(kr.map W).Nodup->((kr.map (permN l)).map W).Nodup:=by
              intro kr
              induction kr with
              | nil=>intro _;exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,hh68 l hlt5 he⟩
            exact hgen _ (hh64 nk)
          have hcard:(s.map W).toFinset.card<=(((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (hnx ▸ hh1f hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu:(!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k)=true
      · simp only [hkwu,ite_true] at hi
        cases hg:get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none=>rw [hg] at hi;exact Bool.noConfusion hi
        | some qm=>rw [hg] at hi;exact Bool.noConfusion hi
      · simp only [hkwu] at hi;exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact hh7f (ht.1 q (hct ▸ hh1f hg)) ho4 nk hi
def WInv (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length*Q.length) /\
  x.2.2.1 < 2 ^ (P.length*Q.length) /\
  x.2.2.2 < 2 ^ (P.length*Q.length) /\
  x.1 < 2 ^ 64 /\
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i] /\
    x.2.2.1.testBit (i*Q.length+j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) /\
    x.2.2.2.testBit (i*Q.length+j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length*Q.length) /\
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i*Q.length+j)=false ->
    if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j])=true
theorem hh55 (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem hh9 {u P Q m1 m2 l1 l2} (h1:KMaskCov u P Q m1 l1) (h2:KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem hh12 {u P Q x} (hx:WInv u P Q x):KMaskCov u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm=>?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem wInv_mk (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M*N):=packU_lt N w P
  have hvw:vw < 2 ^ (M*N):=hh38 N M (packVraw w (Q.map (Nat.pow 2))) (hh2f w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1=2 ^ (M*N) - 1:=rfl
  have hvw':vw' < 2 ^ (M*N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact hh46
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M*N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj=>?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i*N+j)=w.testBit Q[j]:=by
    rw [hh39 N M (packVraw w (Q.map (Nat.pow 2))) (hh2f w Q) i j hi hj,hh45 w Q j hj]
  have hlt_idx:i*N+j < M*N:=by
    calc i*N+j < i*N+N:=Nat.add_lt_add_left hj _
      _=(i+1)*N:=by rw [Nat.succ_mul]
      _<=M*N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i*N+j)=(if u=true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,hh47 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem hh6c (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) ->
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh55 u P Q
  | x :: xs,hxs=>by
    have ih:=hh6c u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=hh12 (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs:suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0=x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,<- hlz,<- List.singleton_append]
      exact hh9 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using hh9 hx ih
theorem hh56 {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length*Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i*Q.length+j) =
        (if u=true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm=>?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem kz_cov {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length*Q.length)) (hv_lt:vz < 2 ^ (P.length*Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i*Q.length+j)=z.testBit P[i]/\vz.testBit (i*Q.length+j)=z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length*Q.length) - 1) vz)) [z]:=by
  set K:=P.length*Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ hh46
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm=>?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i*Q.length+j < K:=by
    calc i*Q.length+j < i*Q.length+Q.length:=Nat.add_lt_add_left hj _
      _=(i+1)*Q.length:=by rw [Nat.succ_mul]
      _<=P.length*Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,hh47 hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem hhe (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset=(kidW rest a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hct:(Index.flatten ct)=t.cuts) (hnx:(Index.flatten nx)=next) (hn:∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o=true) (nk:(kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2=(prefWs ++ bsWs).length) (hfit:(prefWs ++ bsWs).length+(bl ja+bl jb)<=k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin:(((prefWs ++ bsWs) ++ extra).map W).toFinset=(kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs=some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length*t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact hh76 ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2+(bl ja+bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [<- hefin];exact hh4a ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem hh5c {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TabsP u R T0 t) (hct:(Index.flatten ct)=t.cuts) (hnx:(Index.flatten nx)=next) (hn:∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm:(a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit:(prefWs ++ bsWs).length+(bl ja+bl jb)<=k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka:KMaskCov u t.mts t.xts kaM [a]) (hkb:KMaskCov u t.mts t.xts kbM [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:hhb u (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs=some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:opOK u o=true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(kidW (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (prefWs ++ bsWs)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases hh77 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold hhb at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2=(prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set allM:=2 ^ (t.mts.length*t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length+t.kws.length
  set nl:=next.length
  set cuts:=ct
  set kwms:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor kRest kz
  cases h1:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (hh9 hkR hkz) (hhe (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hkb;rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hka;rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) (hh9 hka hkb);rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z true true) h1
theorem hh70 {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TabsP u R T t) (hct:(Index.flatten ct)=t.cuts) (hnx:(Index.flatten nx)=next) (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm:(a :: b :: (prefWs ++ bsWs)).Perm s) (hfit:(prefWs ++ bsWs).length+(bl ja+bl jb)<=k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs=some hs_out) :
    hh6 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    hh5c ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (hh12 ha) (hh12 hb) (kz:=kz) hkz (hs:=hs1) (hs':=hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb false (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o=0\/o=1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=hh56 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=hh56 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb true (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else hhb true (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else hhb true (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o=0\/o=1\/o=2\/o=3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.land a b).testBit _/\_=(Nat.land a b).testBit _
              rw [tb_land,tb_land];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.lor a b).testBit _/\_=(Nat.lor a b).testBit _
              rw [tb_lor,tb_lor];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh27 ua ub _ ha.1) (@hh27 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.xor a (Nat.land a b)).testBit _/\_=(Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh27 ub ua _ hb.1) (@hh27 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _=(Nat.xor b (Nat.land a b)).testBit _/\_=(Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst ->
    (∀ x ∈ ws,WInv u P Q x)->KMaskCov u P Q prefK prefWs ->
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs=some hs_out ->
    ∀ w ∈ ws,∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) /\
      KMaskCov u P Q kRest (pW ++ bW) /\
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs'=some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=hh6c u P Q tl htl
      unfold goBK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr;cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl)=(Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:KMaskCov u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=hh9 hkP hsf_cov
        cases hpk_eq:pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst ->
    (∀ x ∈ ws,WInv u P Q x)->KMaskCov u P Q prefK prefWs ->
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs=some hs_out ->
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 ->
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) /\
        KMaskCov u P Q kRest (pW ++ bW) /\
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs'=some hs_r) \/
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) /\
        KMaskCov u P Q kRest (pW ++ bW) /\
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs'=some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ z ∈ tl,WInv u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr;cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl)=(Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs=some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E=true) (ht:TabsP u R T t)
    (hct:(Index.flatten ct)=t.cuts) (hnx:(Index.flatten nx)=next)
    (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length+t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs=some hs_out) :
    hh6 u (W T) (k+1) (s.map W).toFinset:=by
  have b:=hh24 hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh7e ha
    have lt:=(asc_ok ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e;subst this
      have:mem1 x s=true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:winfo.map Prod.fst=s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo:∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply hh80 ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex:∃ xa ∈ winfo,xa.1=a:=by
      rw [<- hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex:∃ xc ∈ winfo,xc.1=c:=by
      rw [<- hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1=2 ^ (t.mts.length*t.xts.length) - 1:=rfl
    have hgo':goAK u (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs=some hs_out:=by rw [<- allM_eq];exact h
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (hh55 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1)->WInv u t.mts t.xts (p2,u2,v2,k2) ->
        (p1 :: p2 :: (pW ++ bW)).Perm s ->
        KMaskCov u t.mts t.xts kRest (pW ++ bW) ->
        pairKill u (2 ^ (t.mts.length*t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length+t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs'=some hs_r ->
        allowed u o->W (nb o p1 p2)=bin d (W a) (W c) ->
        ((pW ++ bW).length+(bl ja+bl jb)<=k) ->
        hh6 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact hh70 ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length+(bl ka+bl kb)<=k:=by
        have h:=hlen;unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e:(childTwo (s.map W) (W a) (W c) d ka kb).toFinset=(kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold childTwo kidW;rw [W_nb];ext v;cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length+(bl kb+bl ka)<=k:=by
        have h:=hlen;unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=hh81 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb];exact (bin_flip hd _ _).symm) fits
      have e:(childTwo (s.map W) (W a) (W c) d ka kb).toFinset=(kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW;rw [W_nb,bin_flip hd];ext v;cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem hh36 {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E=true) (ht:TabsP u R T t)
    (hct:(Index.flatten ct)=t.cuts) (hnx:(Index.flatten nx)=next)
    (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    hh2a u T k t.cuts.length (t.cuts.length+t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs=true ->
    LevelN u T (k+1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh2a at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length+t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact hh36 hB ht hct hnx hn ss hs' hl st hst
def cfgChk (t:Tabs) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (cuts:Index CutV) (kwms:Index KwM):Prop :=
  baseOK T R E=true/\TabsP u R T t /\
  n0=t.cuts.length/\n1=t.cuts.length+t.kws.length /\
  M=t.mts.length/\N=t.xts.length /\
  pow2N=Nat.pow 2 t.xts.length /\
  blkM=Nat.sub (Nat.pow 2 t.xts.length) 1 /\
  repM=mkRep t.xts.length t.mts.length /\
  allM=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 /\
  PM=t.mts.map (Nat.pow 2)/\QM=t.xts.map (Nat.pow 2) /\
  Index.flatten cuts=t.cuts/\kwms=toC16 (t.kws.map mkKwM)
theorem hh2 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E=true) (ht:TabsP u R T t)
    (hf:Index.flatten cuts=t.cuts)
    (hc:cfgChk t n0 n1 blkM M N pow2N repM allM PM QM=true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem hh3f {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx:Index (List Nat)}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl=next.length) (hnx:(Index.flatten nx)=next)
    (h:hh2a u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true) :
    LevelN u T (k+1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact hh36 hB ht ecuts hnx hI Wpart hs h
def fOf (T:Nat) (x:Fin 6->Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T:Nat):Nat:=if T.testBit 0 then T ^^^ full else T
def hh7:List Sig:=rootsW [0,1,2,3,4,5]
def sample (r:Row) (i:Fin 6):Bool:=bit r (hh7.getD i.val zero)
theorem theList:List.ofFn (fun i:Fin 6=>hh7.getD i.val zero)=hh7:=rfl
theorem sampled (r:Row):List.ofFn (sample r)=hh7.map (bit r):=by rw [<- theList,List.map_ofFn];rfl
theorem ti_row:∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0=true then 2 ^ 0 else 0)+(if p.val.testBit 1=true then 2 ^ 1 else 0) +
    (if p.val.testBit 2=true then 2 ^ 2 else 0)+(if p.val.testBit 3=true then 2 ^ 3 else 0) +
    (if p.val.testBit 4=true then 2 ^ 4 else 0)+(if p.val.testBit 5=true then 2 ^ 5 else 0)=p.val
  have hp:=p.isLt
  have hb:∀ (k:Nat),(if p.val.testBit k=true then 2 ^ k else 0)=(p.val / 2 ^ k % 2)*2 ^ k:=by
    intro k;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem hh6b (r:Row) (i:Fin 6):sample r i=r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh88 (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r)=r.val:=by
  have he:sample r=fun i:Fin 6=>r.val.testBit i.val:=funext (hh6b r)
  rw [he];exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T)=fOf T (sample r):=by
  intro r;rw [bit_W];simp only [fOf,hh88]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates hh7).getD i zero)=(C.wires (List.ofFn (sample r))).getD i false:=by
  rw [<- b_read,hh5f _ _ _ (fun g hg=>(h g hg).1),sampled];rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0) +
    (bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh62 (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh6b]
  change (((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0) +
    (bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0)) % 64).testBit i.val=_
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1:(bif b1 then 2 else 0)=2*a1:=by cases b1 <;> rfl
  have h2:(bif b2 then 4 else 0)=4*a2:=by cases b2 <;> rfl
  have h3:(bif b3 then 8 else 0)=8*a3:=by cases b3 <;> rfl
  have h4:(bif b4 then 16 else 0)=16*a4:=by cases b4 <;> rfl
  have h5:(bif b5 then 32 else 0)=32*a5:=by cases b5 <;> rfl
  have c0:a0<=1:=by cases b0 <;> decide
  have c1:a1<=1:=by cases b1 <;> decide
  have c2:a2<=1:=by cases b2 <;> decide
  have c3:a3<=1:=by cases b3 <;> decide
  have c4:a4<=1:=by cases b4 <;> decide
  have c5:a5<=1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 1 % 2 != 0)=b0;rw [show (a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 1 % 2=a0 by omega];cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 2 % 2 != 0)=b1;rw [show (a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 2 % 2=a1 by omega];cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 4 % 2 != 0)=b2;rw [show (a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 4 % 2=a2 by omega];cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 8 % 2 != 0)=b3;rw [show (a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 8 % 2=a3 by omega];cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 16 % 2 != 0)=b4;rw [show (a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 16 % 2=a4 by omega];cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 32 % 2 != 0)=b5;rw [show (a0+2*a1+4*a2+8*a3+16*a4+32*a5) / 32 % 2=a5 by omega];cases b5 <;> rfl
theorem hh71 (x:Fin 6->Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=by
  funext i;rw [hh62]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh73 {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((execute C.gates hh7).getD C.output zero == W T)=true) :
    ∀ x:Fin 6->Bool,C.eval (List.ofFn x)=fOf T x:=by
  have heq':(execute C.gates hh7).getD C.output zero=W T:=eq_of_beq heq
  intro x
  rw [<- hh71 x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false=_
  rw [<- theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E=true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u=false->∀ g ∈ C.gates,isNot g=false)
    (h0:T_raw.testBit 0=false\/u=true)
    (computes:∀ x:Fin 6->Bool,C.eval (List.ofFn x)=fOf T_raw x) :
    ∃ k,k<=C.gates.countP (fun g=>!isNot g)/\Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh24 hB
  have goalEq:(execute C.gates hh7).getD C.output zero=W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm:nrm u (W T_raw)=W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp=T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw)=false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu:u=true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp=T_raw ^^^ full:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw)=true:=(bit_W 0 T_raw).trans hb0
      rw [ht];unfold nrm;simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext;intro r;rw [bit_neg,bit_W,bit_W]
      have hfr:full.testBit r.val=true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates hh7) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates hh7 legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold hh7 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq:S=hh7.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact hh3a run hh7 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E=true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L->¬Live u (W T) k hh7.toFinset:=by
  intro k small run
  have nd:hh7.Nodup:=(hh24 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh41 (hh19 (hh24 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh82 (g:Gate) (hg:g.op=GateOp.and\/g.op=GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false=true->b.getD i false=true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false)=true ->
    g.op.eval (g.inputs.map fun i=>b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem hh17 (gs:List Gate) (hgs:∀ g ∈ gs,g.op=GateOp.and\/g.op=GateOp.or)
    (a b:List Bool) (hlen:a.length=b.length) (hle:∀ i,a.getD i false=true->b.getD i false=true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false=true ->
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false=true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg'=>hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,<- List.getD_eq_getElem _ _ hltb]
      rw [<- List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j=a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact hh82 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs:List Gate)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2)
    (hno:∀ g ∈ gs,isNot g=false) :
    ∀ g ∈ gs,g.op=GateOp.and\/g.op=GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma hh3e (gs:List Gate) (h:gs.countP isNot=1) :
    ∃ pre g post,gs=pre ++ g :: post/\isNot g=true /\
      (∀ x ∈ pre,isNot x=false)/\(∀ x ∈ post,isNot x=false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:isNot g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g :: pre,g',post,by rw [eq];rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h'=>False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP isNot=0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma hh33 (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length=a.length+gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma hh32 (p q:Nat) (hle:p &&& q=p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false=true ->
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false=true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn];omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he:(p &&& q).testBit i=p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma hh57 {wa wb:List Bool} {va vb:Bool} (hlen:wa.length=wb.length)
    (hle:∀ i,wa.getD i false=true->wb.getD i false=true) (hveq:va=vb) :
    ∀ i,(wa ++ [va]).getD i false=true->(wb ++ [vb]).getD i false=true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,<- List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i=wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma hh20 (g:Gate) (hg:g.op=GateOp.not) {wa wb:List Bool}
    (hle:∀ i,wa.getD i false=true->wb.getD i false=true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false)=true ->
      g.op.eval (g.inputs.map fun j=>wa.getD j false)=true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval];decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false=true:=by cases hq:wa.getD idx false;exact absurd hq hwt;rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma hh5d (gs:List Gate) :
    gs.countP isNot+gs.countP (fun q=>!isNot q)=gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem hh3d {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp=true)
    (hnm:nm2OK T p0 p1 p2 p3=true)
    (hB:baseOK Tp [0,1,2,3,4,5] E=true)
    (hf:LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ full else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1=p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2=p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3=p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length<=t at hs
  have twoNots:2<=C.gates.countP isNot:=by
    by_contra hlt2
    have hle1:C.gates.countP isNot<=1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p)=T.testBit p:=by
      intro p hp
      rw [correct];unfold fOf;have:=ti_row ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno:∀ g ∈ C.gates,isNot g=false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false=true :=
        hh17 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh32 p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot=1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=hh3e C.gates h1
      have lgpre:∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\q.inputs.length<=2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost:∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\q.inputs.length<=2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op=GateOp.not:=by cases hgo:g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit:∀ p:Nat,C.wires (x p)=post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01:∀ i,(preW p0).getD i false=true->(preW p1).getD i false=true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh32 p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false=true->(preW p2).getD i false=true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh32 p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false=true->(preW p3).getD i false=true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh32 p2 p3 h23)
      have l01:(preW p0).length=(preW p1).length:=by
        dsimp only [preW,stepW];rw [hh33,hh33];simp only [x,List.length_ofFn]
      have l23:(preW p2).length=(preW p3).length:=by
        dsimp only [preW,stepW];rw [hh33,hh33];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2=false:=by
          by_contra hv2t
          have h2t:gval p2=true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=hh20 g hgop hpre12 h2t
          change gval p1=true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3=false:=by
          by_contra hv3t
          have h3t:gval p3=true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=hh20 g hgop hpre23 h3t
          change gval p2=true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=hh57 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false=true:=by
          rw [wsplit p3]
          apply hh17 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [<- wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3)=false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0=true:=hh20 g hgop hpre01 hv1
        have hstep01:=hh57 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false=true:=by
          rw [wsplit p1]
          apply hh17 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [<- wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=hh5d C.gates
  have lt:C.gates.countP (fun q=>!isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base:Nat):Nat->Nat->List Nat
  | 0,_=>[]
  | n+1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def hh84 (base width:Nat) (words:List Nat):List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q+(if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64
def hh43 (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r;tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b:baseOK G R' E'=true) (lo:LowN true R' G k)
    (h:hh43 R T R' G d vs m fl=true):hh23 true R T (d,k,vs,fl):=by
  have bp:=hh24 b
  simp only [hh43,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:Row->Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:Row):bit (f r) (W d)=true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs:∀ a ∈ rootsW R,hh3 true ((rootsW R').map observe) (hh5 f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=mapCode m i
    change Nat.blt c 2=true\/Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_=mapValue c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i))=Nat.beq c 1
      rw [bit_W]
      exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_true])
    | false =>
      have hj':=hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:hh3 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:hh5 f (observe (W (xN i)))=fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i))=(bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp:tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact hh13 rfl av
  have e:hh5 f (observe (W T))=if fl then inv (observe (W G)) else observe (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T)=_
    rw [bit_W]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (bit_W _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (mapRow m r.val)=!(bit r (W G))
      rw [bit_W,<- hr,Bool.not_not]
  refine ⟨⟨f,rootsW R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact hh19 bp.2.2.2.2.2
    · intro hc
      apply hh19 bp.2.2.2.2.2
      rw [<- inv_inv' (observe (W G))]
      exact hh18 hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change hh3 true bank (inv (observe (W G))) at ha
      have hh:=hh13 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem hh60 {R T d k vs fl} (h:hh23 true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h:∀ a ∈ src,hh3 true dst (hh5 f a)) {a}
      (ha:hh3 true src a):hh3 true dst (hh5 f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=hh13 rfl (h (inv a) h1)
      change hh3 true dst (inv (inv (hh5 f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach:∀ q ws,Reach true ((rootsW R).map observe) q ws ->
      ∃ dst,Reach true (roots.map observe) q dst /\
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
      · have eq:hh5 f (combine op a b)=combine op (hh5 f a) (hh5 f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact hhc _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)
abbrev IL:=@Index.leaf
abbrev IB:=@Index.branch
def U (b n:Nat) (ws:List Nat):List Nat:=hh84 b n ws
def hh1e (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n:Nat) (ws:List Nat):List (Nat × List (Nat × Nat × Nat)) :=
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
def wireRows (dict:Index Nat) (bound:Nat):List Nat->List Nat->List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x bound then wireRows dict bound xs ((get16 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:Index Nat) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I:=@Index.branch (List Nat)
abbrev B:=@Index.leaf (List Nat)
abbrev Z:=hh74 true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=hh4f hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl=prev.length) (hx:Index.flatten nx=prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:hh2a true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs=true) :
    L T (k+1) d :=
  hh3f hs hc hp hn hx h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value:Nat):Code:=.node (some value) .nil .nil
abbrev J (left right:Code):Code:=.node none left right
def readCode:Code->Nat->Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then readCode l (Nat.div w 2) else readCode r (Nat.div w 2)
def hh4e (tree:Code) (escape b:Nat):Nat->Nat->List Nat
  | 0,_=>[]
  | fuel+1,w =>
    if Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      if Nat.beq v escape then Nat.mod rest b :: hh4e tree escape b fuel (Nat.div rest b)
      else v :: hh4e tree escape b fuel rest
def Y (tree:Code) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (hh4e tree escape b 512)
def G (base:Nat) (pairs:Index (Nat × Nat)) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    if Nat.blt h base then [h]
    else match get16 pairs (Nat.sub h base) with
      | some (a,b)=>[a,b]
      | none=>[]
abbrev hh0 R T (ss:List SliceD):=∀ s ∈ ss,hh23 true R T s
theorem zNil {R T}:hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:hh23 true R T s) (hs:hh0 R T ss) :
    hh0 R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha:hh0 R T a) (hb:hh0 R T b) :
    hh0 R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=baseOK T R E=true
abbrev Lo R T k:=LowN true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p*n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def cutIndex (z:List SliceD):Index (Nat × List (Nat × Nat × Nat))->Index CutV
  | .nil=>.nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCut true z))
  | .node (.inr k) l r=>Index.branch k (cutIndex z l) (cutIndex z r)
abbrev IC:=@Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC:=@Index.leaf (Nat × List (Nat × Nat × Nat))
theorem hh1 (z b):Index.flatten (cutIndex z b)=(Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=(IB 484 (IB 242 (IB 121 (IB 60 (IB 30 (IB 15 (IB 7 (IL [0xaaaa,0xcccc,0xf0f0,0xff00,0xffaa,0xffcc,0xaaaaaa]) (IL [0xcccccc,0xccffcc,0xf0f0f0,0x33003300,0x3300ff00,0x4444cccc,0x4444ff44,0x5050ff50])) (IB 7 (IL [0x55005500,0x5500ff00,0x55445544,0x77007700,0xaa00aa00,0xaa00ff00,0xaa88ffcc]) (IL [0xaaaaaaaa,0xaaaaffaa,0xaf00af00,0xaf8caf8c,0xc0c0c0c0,0xc0c0f0f0,0xc0c0ffc0,0xcc00cc00]))) (IB 15 (IB 7 (IL [0xcc00ff00,0xcc44cc44,0xcccccccc,0xccccffcc,0xd5c0ffc0,0xddccffcc,0xee00ee00]) (IL [0xeeeeeeee,0xf000f000,0xf0c0f0c0,0xf0f000f0,0xf0f0f0f0,0xf0f0fff0,0xff000000,0xff003300])) (IB 7 (IL [0xff00aa00,0xff00cc00,0xff00ff00,0xff330000,0xff33ff00,0xff44ffcc,0xffaaff00]) (IL [0xffaaffaa,0xffc0ffc0,0xffcc0000,0xffcccccc,0xffccffcc,0xfff0fff0,0xffff0000,0xffff00cc])))) (IB 30 (IB 15 (IB 7 (IL [0xffff2222,0xffff3300,0xffff8888,0xffffaa00,0xffffaaaa,0xffffc0c0,0xffffcc00]) (IL [0xffffcccc,0xfffff000,0xffffff00,0xf0000000f00,0x330000003300,0x3f0000003f00,0xa0a00000a0a0,0xaa000000aa00])) (IB 7 (IL [0xaa220000aa22,0xaaaa0000aaaa,0xaaaa0000ffaa,0xaaee0000aaee,0xc0cc0000c0cc,0xcc000000cc00,0xcc0c0000cc0c]) (IL [0xcc880000cc88,0xcccc0000cccc,0xccccff00ffcc,0xcf000000cf00,0xdd000000dd00,0xeeee0000eeee,0xf0000000f000,0xf0300000f030]))) (IB 15 (IB 7 (IL [0xf0a00000f0a0,0xf0f00000f0f0,0xf5000000f500,0xfafa0000fafa,0xfcfc0000fcfc,0xff0000003300,0xff000000ff00]) (IL [0xff00c0c0ffc0,0xff00ccccffcc,0xff00f0f0fff0,0xff0a0000ff0a,0xffa00000ffa0,0xffaa0000ffaa,0xffc00000ffc0,0xffcc0000ffcc])) (IB 8 (IL [0xfff00000ffa0,0xfff00000fff0,0xffff00002222,0xffff00003300,0xffff0000aa00,0xffff0000aaaa,0xffff0000cccc,0xffff0000ff00]) (IL [0xc0c0c000c0c0c,0x4400cc004400cc,0x88888800888888,0x88aaaa0088aaaa,0xaa00aa00aa00aa,0xaa00aacceeccee,0xaaaaaa00aaaaaa,0xc0c0c000c0c0c0]))))) (IB 60 (IB 30 (IB 15 (IB 7 (IL [0xcc00cc00cc00cc,0xcc00cc00cccccc,0xcc00cc00ccffcc,0xcc00cc88cc88cc,0xcc00ccaaeeaaee,0xcc00ccffccffcc,0xcc00ccffff00cc]) (IL [0xcc33cc00cc33cc,0xccaaee00ccaaee,0xccc0cc00ccc0cc,0xcccccc00cccccc,0xccf0fc00ccf0fc,0xccffcc00ccffcc,0xccffff00000000,0xce00ce00ce00ce])) (IB 7 (IL [0xec00ec00ec00ec,0xee00ee00ee00ee,0xf000f000f000f0,0xf0ccfc00f0ccfc,0xf0f0f000f0f0f0,0xf0fff000f0fff0,0xfa00fa00fa00fa]) (IL [0xfc00fc00fc00fc,0xfcfcfc00fcfcfc,0xff000000ff0000,0xff0000aaffaaaa,0xff0000ccffcccc,0xff00cc00ff00cc,0xff00f000ff00f0,0xff00ff00aa00aa]))) (IB 15 (IB 7 (IL [0xff00ff00cc00cc,0xff00ff00ff0000,0xffffff00cccccc,0x300030003000300,0x80c080c080c080c,0x8cc08cc08cc08cc,0xa00ff000a00ff00]) (IL [0xa020a020a020a02,0xa0a0a0a0a0a0a0a,0xa0a0a0aff0aff0a,0xa0a0f0a0a0a0f0a,0xa0aaaaa0a0aaaaa,0xa0e0a0e0a0e0a0e,0xa2a0a2a0a2a0a2a,0xa8a0a8a0a8a0a8a])) (IB 7 (IL [0xa8a8a8a0a8a8a8a,0xaaa0aaa0aaa0aaa,0xace0ace0ace0ace,0xafa0afa0afa0afa,0xaff0a0a0aff0a0a,0xc000f000c000f00,0xc0c0c0c0c0c0c0c]) (IL [0xc0c0c0c0ccc0ccc,0xc0c0c0c4c4c4c4c,0xc0c0c0ccccc0c0c,0xc0c0ccc0c0c0ccc,0xc0c8c8c0c0c8c8c,0xc0ccc0c0c0ccc0c,0xc0ccccc0c0ccccc,0xc0cfcfc0c0cfcfc])))) (IB 30 (IB 15 (IB 7 (IL [0xc0cff0c0c0cff0c,0xc4c0c4c0c4c0c4c,0xc8c0c8c0c8c0c8c,0xcae0cae0cae0cae,0xccc0c0c0ccc0c0c,0xccc0ccc0ccc0ccc,0xcff0c0c0cff0c0c]) (IL [0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf000f003f003f00,0xf000f005f005f00,0xf003f000f003f00,0xf00cf000f00cf00,0xf00cfcc0f00cfcc,0xf00ff000f00ff00])) (IB 7 (IL [0xf030f000f030f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0cffcc0f0cffcc,0xf0e0f0e0f0e0f0e,0xf0f00000f0f0000,0xf0f00000f0f0f00]) (IL [0xf0f0000cfcfcccc,0xf0f0000ff0fff00,0xf0f0000ffcfffcc,0xf0f000c0f0f000c,0xf0f0a0a0f0f0a0a,0xf0f0c0c0f0f0c0c,0xf0f0c0c5f5f4c4c,0xf0f0f000f0f0f00]))) (IB 15 (IB 7 (IL [0xf0f0f0f000a000a,0xf0f0f0f0f000000,0xf0f0f0f0f0f0000,0xf0fff000f0fff00,0xfaa0faa0faa0faa,0xfcf00cc0fcf00cc,0xfff00000fff0000]) (IL [0xfff0aaa0fff0aaa,0xfff0fff0aaa0aaa,0x1010101010101010,0x1100110011001100,0x1100330011003300,0x1f001f001f001f00,0x2020202020202020,0x2222222222222222])) (IB 8 (IL [0x22222222aa22aa22,0x22222222ff22ff22,0x22222222ffff2222,0x2222aaaa2222aaaa,0x2222ff222222ff22,0x22a222a222a222a2,0x22aa22aa22aa22aa,0x2a222a222a222a22]) (IL [0x2a2a2a2a2a2a2a2a,0x2e2e2e2e2e2e2e2e,0x2f002f002f002f00,0x2f222f222f222f22,0x3030303030303030,0x3030f0f03030f0f0,0x3030ff303030ff30,0x30f030f030f030f0])))))) (IB 121 (IB 60 (IB 30 (IB 15 (IB 7 (IL [0x3130313031303130,0x3232323232323232,0x3300330033003300,0x33003300ffff3300,0x3300f3f03300f3f0,0x3300ff003300ff00,0x3322332233223322]) (IL [0x3330333033303330,0x3330fff03330fff0,0x3333000033330000,0x33330000ff330000,0x33330000ff33ff00,0x3333333333000000,0x3333333333330000,0x3333ff003333ff00])) (IB 7 (IL [0x3333ffff3300ff00,0x3b0a3b0a3b0a3b0a,0x3c3c3c3c3c3c3c3c,0x3f000f003f000f00,0x3f003f003f003f00,0x3f0c3f0c3f0c3f0c,0x3f0f33003f0f3300]) (IL [0x3f2a3f2a3f2a3f2a,0x3f3300003f330000,0x3f330f003f330f00,0x3f3f00003f3f0000,0x3f3f00003f3f3f00,0x3f3f2a2a3f3f2a2a,0x3f3f30303f3f3030,0x3f3f3f003f3f3f00]))) (IB 15 (IB 7 (IL [0x3f3f3f3f2a2a2a2a,0x3f3f3f3f3f003f00,0x4044404440444044,0x4400cc004400cc00,0x4444444444444444,0x444444444444cccc,0x44444444ff44ff44]) (IL [0x44444c4c44444c4c,0x4444cccc4444cccc,0x4444f4f44444f4f4,0x4444ff444444ff44,0x44cc44cc44cc44cc,0x44f444f444f444f4,0x4c0c4c0c4c0c4c0c,0x4c4c0c0c4c4c0c0c])) (IB 7 (IL [0x4c4c4c4c4c4c4c4c,0x4f004f004f004f00,0x4f444f444f444f44,0x5000f0005000f000,0x5050505050505050,0x5050707050507070,0x5050dcdc5050dcdc]) (IL [0x5050f0f05050f0f0,0x5050ff505050ff50,0x50dc50dc50dc50dc,0x50f050f050f050f0,0x5454545454545454,0x54fc54fc54fc54fc,0x5500550055005500,0x550055005500ff00])))) (IB 30 (IB 15 (IB 7 (IL [0x5500550077007700,0x55005f0055005f00,0x5500dd005500dd00,0x5500f5005500f500,0x5500ff005500ff00,0x5500ff005544ffcc,0x5500ff00ddccffcc]) (IL [0x5540ffc05540ffc0,0x5544554455445544,0x5544ffcc5544ffcc,0x5550555055505550,0x5555000055550000,0x5555000055554444,0x55550000ff55ff00,0x5555004455550044])) (IB 7 (IL [0x5555005055550050,0x5555404055554040,0x5555444455554444,0x5555505055555050,0x5555555555550000,0x5555555555554444,0x555555555555ff00]) (IL [0x5555777755550000,0x5555ffff4444cccc,0x5555ffff5500ff00,0x55dd00cc55dd00cc,0x55f055f055f055f0,0x55f500f055f500f0,0x55ff44cc55ff44cc,0x55ff50f055ff50f0]))) (IB 15 (IB 7 (IL [0x55ff55ff44cc44cc,0x55ff55ff55ff0000,0x5700570057005700,0x5d005d005d005d00,0x5d0c5d0c5d0c5d0c,0x5d5d0c0c5d5d0c0c,0x5f000f005f000f00]) (IL [0x5f005f005f005f00,0x5f4c5f4c5f4c5f4c,0x5f505f505f505f50,0x5f550f005f550f00,0x5f5f00005f5f0000,0x5f5f4c4c5f5f4c4c,0x5f5f5f005f5f5f00,0x7030703070307030])) (IB 8 (IL [0x7070707070707070,0x7272727272727272,0x7350735073507350,0x7500750075007500,0x7530753075307530,0x7575000075750000,0x7575303075753030,0x7700770077007700]) (IL [0x7755330077553300,0x7770777077707770,0x7777707077777070,0x7777770077777700,0x7777777777007700,0x7777777777770000,0x8080808080808080,0x8088808880888088]))))) (IB 60 (IB 30 (IB 15 (IB 7 (IL [0x80c080c080c080c0,0x80cc80cc80cc80cc,0x8888888888888888,0x88888888aa88aa88,0x88888888ff88ff88,0x88888888ffff8888,0x8888aaaa8888aaaa]) (IL [0x8888cccc8888cccc,0x88aa88aa88aa88aa,0x88cc00cc88cc00cc,0x88cc80cc88cc80cc,0x88cc88cc88cc88cc,0x88ff888888ff8888,0x8a8a80808a8a8080,0x8a8a8a8a8a8a8a8a])) (IB 7 (IL [0x8acc8acc8acc8acc,0x8c0c8c0c8c0c8c0c,0x8c8c8c8c8c8c8c8c,0x8f008f008f008f00,0x8f888f888f888f88,0xa000a000a000a000,0xa000ff00a000ff00]) (IL [0xa0a0a0a0a0a0a0a0,0xa0a0a0a0aaa0aaa0,0xa0a0a2a2a0a0a2a2,0xa0a0aaaaa0a0aaaa,0xa0a0f0a0a0a0f0a0,0xa0a0f0f0a0a0f0f0,0xa0a0ffa0a0a0ffa0,0xa0aaa0aaa0aaa0aa]))) (IB 15 (IB 7 (IL [0xa0e0a0e0a0e0a0e0,0xa0eca0eca0eca0ec,0xa0f000f0a0f000f0,0xa0f0a0f0a0f0a0f0,0xa0ffa0a0a0ffa0a0,0xa2a2a2a2a2a2a2a2,0xa8a8a8a8a8a8a8a8]) (IL [0xa8a8fcfca8a8fcfc,0xa8fca8fca8fca8fc,0xaa00aa00aa00aa00,0xaa00aa00eecceecc,0xaa00aaaaaa00aaaa,0xaa00ff00aa00ff00,0xaa0aaa0aaa0aaa0a,0xaa222222aa222222])) (IB 7 (IL [0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaa88ffccaa88ffcc,0xaaa0aaa0aaa0aaa0,0xaaa0fff0aaa0fff0,0xaaa2a2a2aaa2a2a2,0xaaaa0000aaaa0000]) (IL [0xaaaa0000aaaa8888,0xaaaa0000aaaaaa00,0xaaaa0000aaaaaa88,0xaaaa0000aaaaff00,0xaaaa0000eeeecccc,0xaaaa0000ffaa0000,0xaaaa0000ffaaff00,0xaaaa0000ffeeffcc])))) (IB 30 (IB 15 (IB 7 (IL [0xaaaa0088aaaa0088,0xaaaa00aaaaaa00aa,0xaaaa0a0aaaaa0a0a,0xaaaa0aaaaaaa0aaa,0xaaaa2222aaaa2222,0xaaaa22aaaaaa22aa,0xaaaa8080aaaa8080]) (IL [0xaaaa8088aaaa8088,0xaaaa8888aaaa8888,0xaaaa88aaaaaa88aa,0xaaaaa0a0aaaaa0a0,0xaaaaa0aaaaaaa0aa,0xaaaaaa00aaaaaa00,0xaaaaaaaa0000aaaa,0xaaaaaaaa00220022])) (IB 7 (IL [0xaaaaaaaa00aa00aa,0xaaaaaaaa00aaaaaa,0xaaaaaaaa0a0a0a0a,0xaaaaaaaa0aaa0aaa,0xaaaaaaaa22222222,0xaaaaaaaa88888888,0xaaaaaaaa88aa88aa]) (IL [0xaaaaaaaaaa000000,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaa00aa,0xaaaaaaaaaaaa2222,0xaaaaaaaaaaaa8888,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaffaa]))) (IB 15 (IB 7 (IL [0xaaaaaaaaffaaffaa,0xaaaaff00aaaaff00,0xaaaaff88aaaaff88,0xaaaaffa0aaaaffa0,0xaaaaffaaaaaaffaa,0xaaaaffff8888cccc,0xaaaaffffaa00ff00]) (IL [0xaaaaffffaaaaffaa,0xaaccaaccaaccaacc,0xaaee00ccaaee00cc,0xaaeea0ecaaeea0ec,0xaaeeaaeeaaee00cc,0xaaeeaaeeaaeeaaee,0xaaf0aaf0aaf0aaf0,0xaafa00f0aafa00f0])) (IB 8 (IL [0xaaff00ffaaee00cc,0xaaffaaff88cc88cc,0xacacacacacacacac,0xae0cae0cae0cae0c,0xaeaeaeaeaeaeaeae,0xaf00af00af00af00,0xaf8caf8caf8caf8c,0xafaaafaaafaaafaa]) (IL [0xafaf8c8cafaf8c8c,0xafafaeaeafafaeae,0xafafafaf8c8c8c8c,0xafafafafaf00af00,0xb0b0b0b0b0b0b0b0,0xb0b0ffb0b0b0ffb0,0xb3a0b3a0b3a0b3a0,0xba30ba30ba30ba30]))))))) (IB 242 (IB 121 (IB 60 (IB 30 (IB 15 (IB 7 (IL [0xbaba3030baba3030,0xbabab0b0babab0b0,0xbabababababababa,0xbb003300bb003300,0xbb00bb00bb00bb00,0xbbaa3300bbaa3300,0xbbaabbaabbaabbaa]) (IL [0xbbb0bbb0bbb0bbb0,0xbbbbb0b0bbbbb0b0,0xbbbbbbbbbb00bb00,0xbbbbbbbbbbbb0000,0xbcbcbcbcbcbcbcbc,0xc000ff00c000ff00,0xc0c000c0c0c000c0,0xc0c0c0c0c0c0c0c0])) (IB 7 (IL [0xc0c0c0c0c0cccccc,0xc0c0c0c0ffffc0c0,0xc0c0ccc0c0c0ccc0,0xc0c0ccccc0c0cccc,0xc0c0f0c0c0c0f0c0,0xc0c0f0f0c0c0f0f0,0xc0c0ffc000000000]) (IL [0xc0c0ffc0c0c0ffc0,0xc0cc0000c0cc0000,0xc0ccc0cc80cc80cc,0xc0ccc0ccc0ccc0cc,0xc0eac0eac0eac0ea,0xc0f0c0f0c0f0c0f0,0xc0ffc0c0c0ffc0c0,0xc4c0c4c0c4c0c4c0]))) (IB 15 (IB 7 (IL [0xc4c4c4c4c4c4c4c4,0xc8c8c8c8c8c8c8c8,0xc8fac8fac8fac8fa,0xcacacacacacacaca,0xcc00cc00cc00cc00,0xcc00cc00cc00ff00,0xcc00cccccc00cccc]) (IL [0xcc00ff00cc00ff00,0xcc08cc08cc08cc08,0xcc0c0c0ccc0c0c0c,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccc0000cccc0000])) (IB 7 (IL [0xcccc0000eeeeaaaa,0xcccc0000ffccff00,0xcccc00c0cccc00c0,0xcccc00cccccc00cc,0xcccc0c0ccccc0c0c,0xcccc4444cccc4444,0xcccc8888cccc8888]) (IL [0xccccc0c0ccccc0c0,0xccccc0ccccccc0cc,0xcccccc00cccccc00,0xcccccccc0000cccc,0xcccccccc00440044,0xcccccccc00880088,0xcccccccc00cc0000,0xcccccccc00cc00cc])))) (IB 30 (IB 15 (IB 7 (IL [0xcccccccc00cccccc,0xcccccccc0ccc0ccc,0xcccccccc44004400,0xcccccccc44440000,0xcccccccc44444444,0xcccccccc44cc44cc,0xcccccccc88888888]) (IL [0xcccccccc88cc88cc,0xcccccccccc000000,0xcccccccccc00cc00,0xcccccccccccc0000,0xcccccccccccc00cc,0xcccccccccccccccc,0xccccccccddccddcc,0xccccccccffcccccc])) (IB 7 (IL [0xccccccccffccffcc,0xcccccfcccccccfcc,0xccccfcfcccccfcfc,0xccccffcc8888ff88,0xccccffccccccffcc,0xcceecceecceeccee,0xccfc00f0ccfc00f0]) (IL [0xccfcccfcccfcccfc,0xccff88aaccff88aa,0xccffc0f0ccffc0f0,0xccffccff88aa88aa,0xccffccffccff0000,0xce00ce00ce00ce00,0xcece0a0acece0a0a,0xcececececececece]))) (IB 15 (IB 7 (IL [0xcf000f00cf000f00,0xcf00cf00cf00cf00,0xcfcc0f00cfcc0f00,0xcfcccfcccfcccfcc,0xcfcccfccdfccdfcc,0xcfcf8a8acfcf8a8a,0xcfcfc0c0cfcfc0c0]) (IL [0xd0d0d0d0d0d0d0d0,0xd500d500d500d500,0xd5c0d5c0d5c0d5c0,0xd5c0ffc0d5c0ffc0,0xd5d5c0c0d5d5c0c0,0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00,0xddccddccddccddcc])) (IB 8 (IL [0xddccdfccddccdfcc,0xddccffccddccffcc,0xdddd0000dddd0000,0xddddd0d0ddddd0d0,0xdddddddddddd0000,0xdfccdfccdfccdfcc,0xe0e0e0e0e0e0e0e0,0xe0e0ffe0e0e0ffe0]) (IL [0xe0eee0eee0eee0ee,0xe0f0c0f0e0f0c0f0,0xeac0eac0eac0eac0,0xeaeac0c0eaeac0c0,0xeaeaeaeaeaeaeaea,0xeaeeeaeeeaeeeaee,0xececa0a0ececa0a0,0xecececececececec]))))) (IB 60 (IB 30 (IB 15 (IB 7 (IL [0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeecceecceecceecc,0xeeee00eeeeee00ee,0xeeeeccccaaee00cc,0xeeeecccceeeecccc,0xeeeee0e0eeeee0e0]) (IL [0xeeeeececeeeeecec,0xeeeeeeee00ee00ee,0xeeeeeeeeeeee0000,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf000f000fffff000,0xf000f0f0f000f0f0,0xf000ff00f000ff00])) (IB 7 (IL [0xf0303030f0303030,0xf030f030f030f030,0xf050f050f050f050,0xf0a0f000f0a0f000,0xf0a0f0a0f0a0f0a0,0xf0aaf0aaf0aaf0aa,0xf0c0f0c0f0c0f0c0]) (IL [0xf0c0ffccf0c0ffcc,0xf0f00000f0f00000,0xf0f00000f0f0f000,0xf0f000c0f0f000c0,0xf0f000f0f0f000f0,0xf0f01010f0f01010,0xf0f03030f0f03030,0xf0f030f0f0f030f0]))) (IB 15 (IB 7 (IL [0xf0f05050f0f05050,0xf0f050f0f0f050f0,0xf0f0a0a0f0f0a0a0,0xf0f0c0c0f0f0c0c0,0xf0f0c0f0f0f0c0f0,0xf0f0f000f0f0f000,0xf0f0f0f00000f0f0]) (IL [0xf0f0f0f0a0a08080,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0a0a0f0a0,0xf0f0f0f0a0b0a0b0,0xf0f0f0f0a0f0a0f0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f000f0])) (IB 7 (IL [0xf0f0f0f0f0f0a0a0,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0fff0,0xf0f0f0f0fff0fff0,0xf0f0f0f0fffcfffc,0xf0f0f3f0f0f0f3f0,0xf0f0faf0f0f0faf0]) (IL [0xf0f0fafaf0f0fafa,0xf0f0fcf0f0f0fcf0,0xf0f0fcfcf0f0fcfc,0xf0f0ffc0f0f0ffc0,0xf0f0fff000000000,0xf0f0fff0a0a0ffa0,0xf0f0fff0f0f0fff0,0xf0f0fffff0f0fff0])))) (IB 30 (IB 15 (IB 7 (IL [0xf0faf0faf0faf0fa,0xf0fc00ccf0fc00cc,0xf0fcf0fcf0fcf0fc,0xf0fcfcfcf0fcfcfc,0xf0ffc0ccf0ffc0cc,0xf0fff000f0fff000,0xf0fff0f0f0fff0f0]) (IL [0xf2f22222f2f22222,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300,0xf3a2f3a2f3a2f3a2,0xf3f03300f3f03300,0xf3f0f3f0f3f0f3f0,0xf3f3f0f0f3f3f0f0,0xf3f3f300f3f3f300])) (IB 7 (IL [0xf444f444f444f444,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500,0xf555f000f555f000,0xf5c4f5c4f5c4f5c4,0xf5f0f5f0f5f0f5f0,0xf5f50000f5f50000]) (IL [0xf5f5c4c4f5f5c4c4,0xf5f5f0f0f5f5f0f0,0xf5f5f500f5f5f500,0xf8f8f8f8f8f8f8f8,0xf8fcf8fcf8fcf8fc,0xfa00fa00fa00fa00,0xfa32fa32fa32fa32,0xfaaaf000faaaf000]))) (IB 15 (IB 7 (IL [0xfaaafaaafaaafaaa,0xfac8fac8fac8fac8,0xfaf0faf0faf0faf0,0xfafa00f0fafa00f0,0xfafa00fafafa00fa,0xfafa0a0afafa0a0a,0xfafa3232fafa3232]) (IL [0xfafac8c8fafac8c8,0xfafaeaeafafaeaea,0xfafaf0f0fafaf0f0,0xfafaf8f8fafaf8f8,0xfafafafa00fa00fa,0xfafafafafafa0000,0xfafafafafafafafa,0xfc00fc00fc00fc00])) (IB 8 (IL [0xfc54fc54fc54fc54,0xfca8fca8fca8fca8,0xfcccf000fcccf000,0xfcccfcccfcccfccc,0xfcf0fcf0fcf0fcf0,0xfcfc00fcfcfc00fc,0xfcfcf0f0fcfcf0f0,0xfcfcfcfc00fc00fc]) (IL [0xfcfcfcfcecececec,0xfcfcfcfcfcfc0000,0xfcfcfcfcfcfcfcfc,0xfdccfdccfdccfdcc,0xfeaafeaafeaafeaa,0xfef0fef0fef0fef0,0xfefefefefefefefe,0xff000000ff000000])))))) (IB 121 (IB 60 (IB 30 (IB 15 (IB 7 (IL [0xff000000ff003300,0xff000000ff00aa00,0xff000000ff00cc00,0xff000000ffaaaaaa,0xff000000ffcccccc,0xff000300ff000300,0xff000a00ff000a00]) (IL [0xff000c00ff000c00,0xff000f00ff000f00,0xff002200ff002200,0xff003000ff003000,0xff003300ff003300,0xff005f00ff005f00,0xff008800ff008800,0xff00a000ff00a000])) (IB 7 (IL [0xff00aa00ff00aa00,0xff00c000ff00c000,0xff00cc00ff00cc00,0xff00f000ff00f000,0xff00ff0000003300,0xff00ff000000ff00,0xff00ff0022002200]) (IL [0xff00ff0033003300,0xff00ff0044004400,0xff00ff0055000000,0xff00ff0055005500,0xff00ff00aa00aa00,0xff00ff00cc000000,0xff00ff00cc00cc00,0xff00ff00ff000000]))) (IB 15 (IB 7 (IL [0xff00ff00ff000f00,0xff00ff00ff003300,0xff00ff00ff00ff00,0xff00ff00ff00ffcc,0xff00ff00ffaaffaa,0xff00ff00ffccffcc,0xff00ff00fff0fff0]) (IL [0xff00ff00ffffff00,0xff00ffaaff00ffaa,0xff00ffccff00ffcc,0xff00fff0ff00fff0,0xff0a0000ff0a0000,0xff0a0a0aff0a0a0a,0xff0aff0aff0aff0a,0xff0c0c0cff0c0c0c])) (IB 7 (IL [0xff0cff0cff0cff0c,0xff0f0000ff0f0000,0xff0ff000ff0ff000,0xff0fff00ff0fff00,0xff0fff0fff0fff00,0xff222222ff222222,0xff22ff22ff22ff22]) (IL [0xff303030ff303030,0xff30ff30ff30ff30,0xff330000ff330000,0xff33f030ff33f030,0xff33ff00ff33ff00,0xff33ff33aa22aa22,0xff33ff33ff330000,0xff33ff33ff33ff00])))) (IB 30 (IB 15 (IB 7 (IL [0xff44ff44ff44ff44,0xff44ffccff44ffcc,0xff50ff50ff50ff50,0xff55ff00ff55ff00,0xff888888ff888888,0xff88ff88ff88ff88,0xffa0a0a0ffa0a0a0]) (IL [0xffa0ffa0ffa0ffa0,0xffaa0000ffaa0000,0xffaa0f0affaa0f0a,0xffaa3322ffaa3322,0xffaaf0a0ffaaf0a0,0xffaaff00ffaaff00,0xffaaffa0ffaaffa0,0xffaaffaaffaa0000])) (IB 7 (IL [0xffaaffaaffaaffaa,0xffbb8888ffbb8888,0xffc0c0c0ffc0c0c0,0xffc0ffc0ffc0ffc0,0xffcc0f0cffcc0f0c,0xffccccccffcccccc,0xffcccfccffcccfcc]) (IL [0xffccf0c0ffccf0c0,0xffccff00ffccff00,0xffccffcc0000ffcc,0xffccffccaa88aa88,0xffccffccddccddcc,0xffccffccffcc0000,0xffccffccffcccccc,0xffccffccffccffcc]))) (IB 15 (IB 7 (IL [0xffd0ffd0ffd0ffd0,0xffeeffeeffeeffee,0xfff00000fff00000,0xfff000f0fff000f0,0xfff00f00fff00f00,0xfff0f0f0fff0f0f0,0xfff0ff00fff0ff00]) (IL [0xfff0fff000000000,0xfff0fff033303330,0xfff0fff055505550,0xfff0fff0aaa0aaa0,0xfff0fff0f0f0fff0,0xfff0fff0ffa0ffa0,0xfff0fff0fff00000,0xfff0fff0fff0fff0])) (IB 8 (IL [0xfff5ff00fff5ff00,0xffff000000330000,0xffff000000ff0000,0xffff000033330000,0xffff0000ffff0000,0xffff0000ffffaaaa,0xffff0000ffffcccc,0xffff0000fffff000]) (IL [0xffff0000ffffff00,0xffff0000ffffffcc,0xffff00ccaaaa0088,0xffff00ccffff00cc,0xffff00f0ffff00f0,0xffff00ffaaaa00aa,0xffff00ffcccc00cc,0xffff0a0affff0a0a]))))) (IB 61 (IB 30 (IB 15 (IB 7 (IL [0xffff0aaaffff0aaa,0xffff0c0cffff0c0c,0xffff0f00ffff0f00,0xffff0f0fcccc0c0c,0xffff0f0fff000f00,0xffff2222ffff2222,0xffff22aaffff22aa]) (IL [0xffff2a2affff2a2a,0xffff3030ffff3030,0xffff30f0ffff30f0,0xffff3300ffff3300,0xffff3333aaaa2222,0xffff3333ff003300,0xffff3f00ffff3f00,0xffff4444ffff4444])) (IB 7 (IL [0xffff5050ffff5050,0xffff50f0ffff50f0,0xffff5f00ffff5f00,0xffff7070ffff7070,0xffff7700ffff7700,0xffff8088ffff8088,0xffff80c0ffff80c0]) (IL [0xffff8888ffff8888,0xffff88aaffff88aa,0xffff8a8affff8a8a,0xffffa000ffffa000,0xffffa0a0ffffa0a0,0xffffaa00ffffaa00,0xffffaaaa00ff00aa,0xffffaaaacccc8888]))) (IB 15 (IB 7 (IL [0xffffaaaaffff00aa,0xffffaaaaffff8888,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffc0ccffffc0cc,0xffffc0f0ffffc0f0,0xffffcc00ffffcc00]) (IL [0xffffcccc00ff00cc,0xffffccccaaaa8888,0xffffccccffff00cc,0xffffccccffffcccc,0xffffd0d0ffffd0d0,0xffffe0e0ffffe0e0,0xfffff000fffff000,0xfffff030fffff030])) (IB 8 (IL [0xfffff0c0fffff0c0,0xfffff0f0f0f3f0f0,0xfffff0f0ffffa0a0,0xfffff0f0ffffc0c0,0xfffff0f0fffff0f0,0xfffff0fcfffff0fc,0xfffff300fffff300,0xfffff500fffff500]) (IL [0xffffff0033333300,0xffffff0055555500,0xffffff00ffff3300,0xffffff00ffff5500,0xffffff00ffffff00,0xffffffff00000000,0xffffffff0000aaaa,0xffffffff0000cccc])))) (IB 30 (IB 15 (IB 7 (IL [0xffffffff0000f0f0,0xffffffff0000ff00,0xffffffff0000ffcc,0xffffffff00aa00aa,0xffffffff00cc00cc,0xffffffff00cccccc,0xffffffff00ff0000]) (IL [0xffffffff22222222,0xffffffff33003300,0xffffffff3300ff00,0xffffffff33330000,0xffffffff3f003f00,0xffffffff3f3f0000,0xffffffff44444444,0xffffffff4444cccc])) (IB 7 (IL [0xffffffff50505050,0xffffffff55005500,0xffffffff5500ff00,0xffffffff55550000,0xffffffff77007700,0xffffffff88888888,0xffffffff8888cccc]) (IL [0xffffffff88cc88cc,0xffffffff8c8c8c8c,0xffffffffaa00aa00,0xffffffffaa00ff00,0xffffffffaaaa0000,0xffffffffaaaa8888,0xffffffffaaaaaa00,0xffffffffaaaaaaaa]))) (IB 15 (IB 7 (IL [0xffffffffaaaaffaa,0xffffffffaaee00cc,0xffffffffaf00af00,0xffffffffbb00bb00,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc0000]) (IL [0xffffffffcccc00cc,0xffffffffcccc0c0c,0xffffffffcccc8888,0xffffffffcccccccc,0xfffffffff000f000,0xfffffffff0f000f0,0xffffffffff000000,0xffffffffff000f00])) (IB 8 (IL [0xffffffffff003300,0xffffffffff00aa00,0xffffffffff00ff00,0xffffffffff330000,0xffffffffff55ff00,0xffffffffff888888,0xffffffffffaaff00,0xffffffffffcccccc]) (IL [0xffffffffffff0000,0xffffffffffff00cc,0xffffffffffff3300,0xffffffffffff5050,0xffffffffffff8888,0xffffffffffffaaaa,0xffffffffffffcccc,0xffffffffffffff00]))))))))
def F0:=F Wd 969
abbrev SD:=List SliceD
theorem zM {R T R' E' G d k vs m fl ss} (b:Bp G R' E') (l:Lo R' G k) (h:hh43 R T R' G d vs m fl=true) (s:hh0 R T ss):hh0 R T ((d,k,vs,fl)::ss):=zCons (mkMap (m:=m) b l h) s
def n0T:=0x1818181818181818
def n0R:=[0,1,2]
def n0E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide+kernel
def n0Z:SD:=[]
theorem n0Z_ok:hh0 n0R n0T n0Z:=zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
theorem n0tp:TabsP true n0R n0T n0t:=mkTabsP (cutsGood n0Z_ok (by decide+kernel)) (by decide+kernel)
theorem n0cfg:Cf n0R n0T n0E n0t 0 2 6 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide+kernel)
def n0w:=(J (J (V 556) (V 651)) (J (J (V 451) (V 969)) (V 985)))
def n0d2:=F0 (Y n0w 985 1024 [0x34b9f95d439e563c19b0c7f699f5b7b13cfb0757448f27f])
def n0x2:=(B n0d2)
def n0d3:=F0 (Y n0w 985 1024 [0xd89de5f4cf86c1607b056dec13bbb04e1ec127f])
def n0x3:=(B n0d3)
def n0d4:=F0 (Y n0w 985 1024 [0xc1])
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 5:=by
 have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
 have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide+kernel))
 have e2:8=n0d2.length:=by decide+kernel
 have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
 have q3:L n0T 3 n0d3:=(f3 n0d3 (U 16 128 [0x2c39738d60]) (by decide+kernel))
 have e3:7=n0d3.length:=by decide+kernel
 have f4:=S n0cfg (nx:=n0x3) q3 e3 rfl
 have q4:L n0T 4 n0d4:=(f4 n0d4 (U 16 128 [0x27db90648153]) (by decide+kernel))
 exact hh4 n0B q4 (by decide+kernel)
def n1T:=0x1a1a1a1a1a1a1a1a
def n1R:=[0,1,2]
def n1E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem n1B:Bp n1T n1R n1E:=by decide+kernel
def n1Z:SD:=[]
theorem n1Z_ok:hh0 n1R n1T n1Z:=zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem n1tp:TabsP true n1R n1T n1t:=mkTabsP (cutsGood n1Z_ok (by decide+kernel)) (by decide+kernel)
theorem n1cfg:Cf n1R n1T n1E n1t 0 3 5 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide+kernel)
def n1d1:=F0 ((U 1024 51 [0x28b967c9781c3]).take 5)
def n1x1:=(B n1d1)
def n1d2:=F0 ((U 1024 51 [0xa2e67f2a8b7c9c3f268b70d14f268b70cee]).take 14)
def n1x2:=(B n1d2)
def n1d3:=F0 ((U 1024 51 [0x28b8b1c3]).take 3)
theorem n1L:Lo n1R n1T 4:=by
 have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
 have q1:L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide+kernel))
 have e1:2=n1d1.length:=by decide+kernel
 have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
 have q2:L n1T 2 n1d2:=(f2 n1d2 (U 4 256 [0x4]) (by decide+kernel))
 have e2:4=n1d2.length:=by decide+kernel
 have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
 have q3:L n1T 3 n1d3:=(f3 n1d3 (U 8 170 [0x8b]) (by decide+kernel))
 exact hh4 n1B q3 (by decide+kernel)
def n2T:=0x1e1e1e1e1e1e1e1e
def n2R:=[0,1,2]
def n2E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem n2B:Bp n2T n2R n2E:=by decide+kernel
def n2Z:SD:=[]
theorem n2Z_ok:hh0 n2R n2T n2Z:=zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
theorem n2tp:TabsP true n2R n2T n2t:=mkTabsP (cutsGood n2Z_ok (by decide+kernel)) (by decide+kernel)
theorem n2cfg:Cf n2R n2T n2E n2t 0 4 4 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide+kernel)
def n2d1:=F0 ((U 1024 51 [0xa2e67]).take 2)
def n2x1:=(B n2d1)
def n2d2:=F0 ((U 1024 51 [0xa2e67f268b99dc3f268b8b0e1]).take 10)
def n2x2:=(B n2d2)
def n2d3:=F0 ((U 1024 51 [0x28b8b1c3]).take 3)
theorem n2L:Lo n2R n2T 4:=by
 have f1:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 0) rfl rfl
 have q1:L n2T 1 n2d1:=(f1 n2d1 (U 2 512 []) (by decide+kernel))
 have e1:1=n2d1.length:=by decide+kernel
 have f2:=S n2cfg (nx:=n2x1) q1 e1 rfl
 have q2:L n2T 2 n2d2:=(f2 n2d2 (U 2 512 [0x0]) (by decide+kernel))
 have e2:3=n2d2.length:=by decide+kernel
 have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
 have q3:L n2T 3 n2d3:=(f3 n2d3 (U 8 170 [0x30a1]) (by decide+kernel))
 exact hh4 n2B q3 (by decide+kernel)
def n3T:=0x1ea01ea01ea01ea
def n3R:=[0,1,2,3]
def n3E:=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n3B:Bp n3T n3R n3E:=by decide+kernel
def n3z0:SD:=[(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x33cc,4,[0,2,1],true)]
def n3Z:SD:=n3z0
theorem n3Z_ok:hh0 n3R n3T n3Z:=(show hh0 n3R n3T n3z0 from (zM (m:=0x6420) n0B n0L (by decide+kernel) (zM (m:=0x6402) n1B n1L (by decide+kernel) (zM (m:=0x6042) n1B n1L (by decide+kernel) (zM (m:=0x7462) n2B n2L (by decide+kernel) zNil)))))
def n3C:=(BC (C 65536 11 2097152 24 [0x28351041c8a900448802384010c2008210021c00004000010000000000]))
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
theorem n3tp:TabsP true n3R n3T n3t:=mkTabsP (cutsGood n3Z_ok (by decide+kernel)) (by decide+kernel)
theorem n3cfg:Cf n3R n3T n3E n3t 11 6 10 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide+kernel)
def n3d3:=F0 ((U 1024 51 [0xbdad2a2e2c]).take 4)
def n3x3:=(B n3d3)
def n3d4:=F0 ((U 1024 51 [0xcfaf6b43cbbdac5a2fcbbda8b9062c70fc9bda8bf2ef6a2e2c70cf9f26f6a2e2c70c9af26f6a2e2c70c8f]).take 34)
def n3x4:=(B n3d4)
def n3d5:=F0 ((U 1024 51 [0xcbef6f32f6b428b8b1c3f26f6a2e2c70cf4]).take 14)
def n3x5:=(B n3d5)
def n3d6:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 7:=by
 have f3:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 2) rfl rfl
 have q3:L n3T 3 n3d3:=(f3 n3d3 (U 16 128 [0xa]) (by decide+kernel))
 have e3:1=n3d3.length:=by decide+kernel
 have f4:=S n3cfg (nx:=n3x3) q3 e3 rfl
 have q4:L n3T 4 n3d4:=(f4 n3d4 (U 16 128 [0x111280b379997]) (by decide+kernel))
 have e4:7=n3d4.length:=by decide+kernel
 have f5:=S n3cfg (nx:=n3x4) q4 e4 rfl
 have q5:L n3T 5 n3d5:=(f5 n3d5 (U 32 102 [0x10d47410c4310c2308421c1403014a12b16380a210870208821084802004409021184e1318260844cb0823018c0]) (by decide+kernel))
 have e5:3=n3d5.length:=by decide+kernel
 have f6:=S n3cfg (nx:=n3x5) q5 e5 rfl
 have q6:L n3T 6 n3d6:=(f6 n3d6 (U 32 102 [0x70a02585a11058100000000000000000000]) (by decide+kernel))
 exact hh4 n3B q6 (by decide+kernel)
def n4T:=0x2e2e2e2e2e2e2e2e
def n4R:=[0,1,2]
def n4E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem n4B:Bp n4T n4R n4E:=by decide+kernel
def n4Z:SD:=[]
theorem n4Z_ok:hh0 n4R n4T n4Z:=zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem n4tp:TabsP true n4R n4T n4t:=mkTabsP (cutsGood n4Z_ok (by decide+kernel)) (by decide+kernel)
theorem n4cfg:Cf n4R n4T n4E n4t 0 4 4 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide+kernel)
def n4d2:=F0 ((U 1024 51 [0x28b8b1c3]).take 3)
theorem n4L:Lo n4R n4T 3:=by
 have f2:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 1) rfl rfl
 have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 []) (by decide+kernel))
 exact hh4 n4B q2 (by decide+kernel)
def n5T:=0x7e207e207e207e2
def n5R:=[0,1,2,3]
def n5E:=[(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
theorem n5B:Bp n5T n5R n5E:=by decide+kernel
def n5z0:SD:=[(0x9999,5,[0,2,3],false),(0xaa55,5,[0,1,2],false),(0x3c3c,5,[0,1,3],false),(0xff0,5,[0,1,2],true),(0x5555,4,[2,1,3],false),(0xcccc,4,[2,0,3],false),(0x5a5a,4,[0,3,1],false),(0x55aa,4,[0,1,2],true)]
def n5z1:SD:=[(0xc3c3,4,[1,0,3],true),(0xcc33,4,[0,2,1],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[1,0,3],true),(0xff,3,[0,1,2],true)]
def n5Z:SD:=(n5z0++n5z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:hh0 n5R n5T n5Z:=(zAppend (show hh0 n5R n5T n5z0 from (zM (m:=0x6422) n0B n0L (by decide+kernel) (zM (m:=0x2652) n0B n0L (by decide+kernel) (zM (m:=0x6452) n0B n0L (by decide+kernel) (zM (m:=0x7642) n0B n0L (by decide+kernel) (zM (m:=0x7350) n1B n1L (by decide+kernel) (zM (m:=0x6214) n1B n1L (by decide+kernel) (zM (m:=0x4362) n1B n1L (by decide+kernel) (zM (m:=0x2753) n1B n1L (by decide+kernel) zNil))))))))) (show hh0 n5R n5T n5z1 from (zM (m:=0x7224) n1B n1L (by decide+kernel) (zM (m:=0x6462) n1B n1L (by decide+kernel) (zM (m:=0x6431) n4B n4L (by decide+kernel) (zM (m:=0x4602) n4B n4L (by decide+kernel) (zM (m:=0x6025) n4B n4L (by decide+kernel) (zM (m:=0x643) n4B n4L (by decide+kernel) zNil))))))))
def n5C:=(IC 9 (BC (C 65536 9 8388608 22 [0x400000700000c000014000020000030000040000040000000000])) (BC (C 65536 9 8388608 22 [0x110044120086640118c8021e80000c0000160000280000480000])))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[]],[1,5,6,7,8,9,10],[0,2,3,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t:=mkTabsP (cutsGood n5Z_ok (by decide+kernel)) (by decide+kernel)
theorem n5cfg:Cf n5R n5T n5E n5t 18 7 9 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide+kernel)
def n5w:=(J (J (V 758) (V 985)) (J (J (V 969) (V 451)) (J (V 651) (V 556))))
def n5d4:=F0 (Y n5w 985 1024 [0x1c523cc8b2a7e93d2f62b2390cfd22a])
def n5x4:=(B n5d4)
def n5d5:=F0 (Y n5w 985 1024 [0xe431e645893fe543f03548fd48e23f4bd88fd2b223f48a88fd1e6])
def n5x5:=(B n5d5)
def n5d6:=F0 (Y n5w 985 1024 [0x8fd])
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 7:=by
 have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
 have q4:L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x699]) (by decide+kernel))
 have e4:4=n5d4.length:=by decide+kernel
 have f5:=S n5cfg (nx:=n5x4) q4 e4 rfl
 have q5:L n5T 5 n5d5:=(f5 n5d5 (U 32 102 [0x40108431027a8484014a02186318e7118c6358848204249bd6510842595a31a042108800106318e1218c63114a209d41294a9594ab29443188a90852000121,0x2119c6c938a028021084212294408c6121046100403008a310c42108a2a4a529448a08a9]) (by decide+kernel))
 have e5:8=n5d5.length:=by decide+kernel
 have f6:=S n5cfg (nx:=n5x5) q5 e5 rfl
 have q6:L n5T 6 n5d6:=(f6 n5d6 (U 32 102 [0xacc632c8b72d04208724b1304000a4]) (by decide+kernel))
 exact hh4 n5B q6 (by decide+kernel)
def n6T:=0x7ea07ea07ea07ea
def n6R:=[0,1,2,3]
def n6E:=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n6B:Bp n6T n6R n6E:=by decide+kernel
def n6z0:SD:=[(0xaa55,5,[0,1,2],false),(0xff0,5,[0,1,2],true),(0x5555,4,[2,1,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0x9999,4,[0,2,3],false),(0xc3c3,4,[1,0,3],true),(0xcc33,4,[0,2,1],false)]
def n6z1:SD:=[(0x3333,3,[0,3,2],false)]
def n6Z:SD:=(n6z0++n6z1)
set_option maxHeartbeats 0 in
theorem n6Z_ok:hh0 n6R n6T n6Z:=(zAppend (show hh0 n6R n6T n6z0 from (zM (m:=0x2652) n0B n0L (by decide+kernel) (zM (m:=0x7642) n0B n0L (by decide+kernel) (zM (m:=0x7350) n1B n1L (by decide+kernel) (zM (m:=0x6412) n2B n2L (by decide+kernel) (zM (m:=0x6053) n1B n1L (by decide+kernel) (zM (m:=0x6422) n1B n1L (by decide+kernel) (zM (m:=0x7224) n1B n1L (by decide+kernel) (zM (m:=0x6462) n1B n1L (by decide+kernel) zNil))))))))) (show hh0 n6R n6T n6z1 from (zM (m:=0x4602) n4B n4L (by decide+kernel) zNil)))
def n6C:=(BC (C 65536 12 8388608 22 [0x14588208b104c8010c00000700000c000014000020000030000040000040000000000]))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t:=mkTabsP (cutsGood n6Z_ok (by decide+kernel)) (by decide+kernel)
theorem n6cfg:Cf n6R n6T n6E n6t 12 8 8 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide+kernel)
def n6w:=(J (J (V 758) (J (V 451) (V 985))) (J (J (V 556) (V 651)) (J (J (J (V 515) (V 189)) (J (V 801) (V 970))) (J (V 969) (J (V 708) (V 972))))))
def n6d3:=F0 (Y n6w 985 1024 [0x5651b8353])
def n6x3:=(B n6d3)
def n6d4:=F0 (Y n6w 985 1024 [0x2b1f4be258f9656f954ef9516a767c7d1eca5d8db2974727594a299c7d479e71e54dc2a6566])
def n6x4:=(B n6d4)
def n6d5:=F0 (Y n6w 985 1024 [0x567c7d3b2981b272948a672953729456672943ce])
def n6x5:=(B n6d5)
def n6d6:=F0 (Y n6w 985 1024 [0x94a])
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 7:=by
 have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
 have q3:L n6T 3 n6d3:=(f3 n6d3 (U 2 512 []) (by decide+kernel))
 have e3:2=n6d3.length:=by decide+kernel
 have f4:=S n6cfg (nx:=n6x3) q3 e3 rfl
 have q4:L n6T 4 n6d4:=(f4 n6d4 (U 16 128 [0xd1401120cb66ad5530051c01]) (by decide+kernel))
 have e4:13=n6d4.length:=by decide+kernel
 have f5:=S n6cfg (nx:=n6x4) q4 e4 rfl
 have q5:L n6T 5 n6d5:=(f5 n6d5 (U 32 102 [0x631a06309ac119d03008021a10313c4218805b8085a904210c21085842342108503198400098440c6319103a042618c641162218c6740c6818c810906701600,0x902419468000000005878801081a41086e1947392089160822084212467]) (by decide+kernel))
 have e5:7=n6d5.length:=by decide+kernel
 have f6:=S n6cfg (nx:=n6x5) q5 e5 rfl
 have q6:L n6T 6 n6d6:=(f6 n6d6 (U 32 102 [0x710211b0701b4640024220a2278862]) (by decide+kernel))
 exact hh4 n6B q6 (by decide+kernel)
def n7T:=0x606060606060606
def n7R:=[0,1,2]
def n7E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem n7B:Bp n7T n7R n7E:=by decide+kernel
def n7Z:SD:=[]
theorem n7Z_ok:hh0 n7R n7T n7Z:=zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
theorem n7tp:TabsP true n7R n7T n7t:=mkTabsP (cutsGood n7Z_ok (by decide+kernel)) (by decide+kernel)
theorem n7cfg:Cf n7R n7T n7E n7t 0 2 6 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide+kernel)
def n7d1:=F0 ((U 1024 51 [0x2d0b13c92b09f]).take 5)
def n7x1:=(B n7d1)
def n7d2:=F0 ((U 1024 51 [0x2d0a2dc3f268b8b09f]).take 7)
def n7x2:=(B n7d2)
def n7d3:=F0 ((U 1024 51 [0x28b8b1c3]).take 3)
theorem n7L:Lo n7R n7T 4:=by
 have f1:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 0) rfl rfl
 have q1:L n7T 1 n7d1:=(f1 n7d1 (U 2 512 []) (by decide+kernel))
 have e1:2=n7d1.length:=by decide+kernel
 have f2:=S n7cfg (nx:=n7x1) q1 e1 rfl
 have q2:L n7T 2 n7d2:=(f2 n7d2 (U 4 256 [0x4]) (by decide+kernel))
 have e2:2=n7d2.length:=by decide+kernel
 have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
 have q3:L n7T 3 n7d3:=(f3 n7d3 (U 8 170 [0x443]) (by decide+kernel))
 exact hh4 n7B q3 (by decide+kernel)
def n8T:=0x3d803d803d803d8
def n8R:=[0,1,2,3]
def n8E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n8B:Bp n8T n8R n8E:=by decide+kernel
def n8z0:SD:=[(0x6666,5,[0,2,3],false),(0xa5a5,5,[0,1,3],false),(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f,4,[1,0,3],false),(0x3c3c,4,[0,1,3],false),(0x33cc,4,[1,0,2],true)]
def n8z1:SD:=[(0xff0,4,[1,0,2],true),(0xff,3,[1,0,2],true)]
def n8Z:SD:=(n8z0++n8z1)
set_option maxHeartbeats 0 in
theorem n8Z_ok:hh0 n8R n8T n8Z:=(zAppend (show hh0 n8R n8T n8z0 from (zM (m:=0x6423) n0B n0L (by decide+kernel) (zM (m:=0x6242) n0B n0L (by decide+kernel) (zM (m:=0x6240) n1B n1L (by decide+kernel) (zM (m:=0x6421) n1B n1L (by decide+kernel) (zM (m:=0x7304) n1B n1L (by decide+kernel) (zM (m:=0x7035) n1B n1L (by decide+kernel) (zM (m:=0x6543) n7B n7L (by decide+kernel) (zM (m:=0x2734) n1B n1L (by decide+kernel) zNil))))))))) (show hh0 n8R n8T n8z1 from (zM (m:=0x7625) n1B n1L (by decide+kernel) (zM (m:=0x635) n4B n4L (by decide+kernel) zNil))))
def n8C:=(IC 9 (BC (C 65536 9 8388608 22 [0x400000700000c000014000020000030000040000040000000000])) (BC (C 65536 9 8388608 22 [0x19004722008e64008488010a9004642008ca4011508022c80000])))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t:=mkTabsP (cutsGood n8Z_ok (by decide+kernel)) (by decide+kernel)
theorem n8cfg:Cf n8R n8T n8E n8t 18 6 10 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide+kernel)
def n8d3:=F0 ((U 1024 51 [0x2f6b1fcbbdac6a2e2c]).take 7)
def n8x3:=(B n8d3)
def n8d4:=F0 ((U 1024 51 [0x2d0a2e2cf272fbdad0a2fcacfaf6b43cbbdaa5a2fcbbda8b9062c70fc9bda8b8b1c33e7c9bda8b8b1c331bc9bda8b8b1c323fc9cfbcdcbef6f32f6b428b8b075,0xcfbcdcbf21bdbcbc86f6]).take 59)
def n8x4:=(B n8d4)
def n8d5:=F0 ((U 1024 51 [0xc86f6a2e2cf273ef372fbdbccbdad0a2e2c70fc9bda8b8b1c33d3c9bda8b8b1c32f7c9bda8b8b075]).take 32)
def n8x5:=(B n8d5)
def n8d6:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 7:=by
 have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
 have q3:L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide+kernel))
 have e3:2=n8d3.length:=by decide+kernel
 have f4:=S n8cfg (nx:=n8x3) q3 e3 rfl
 have q4:L n8T 4 n8d4:=(f4 n8d4 (U 32 102 [0x1cca418a42]) (by decide+kernel))
 have e4:13=n8d4.length:=by decide+kernel
 have f5:=S n8cfg (nx:=n8x4) q4 e4 rfl
 have q5:L n8T 5 n8d5:=(f5 n8d5 (U 32 102 [0x2a649744213652148424b8030020098257b88421c894c084214d9290e212400024452a0a94962529504360810a4631a4296d12964d2d64983108421084210842,0x4210c631a57e48c6318c695752b571452a0a8294b721885d0c230d3c4258a629c8721084d804014fa6]) (by decide+kernel))
 have e5:7=n8d5.length:=by decide+kernel
 have f6:=S n8cfg (nx:=n8x5) q5 e5 rfl
 have q6:L n8T 6 n8d6:=(f6 n8d6 (U 32 102 [0x265b9684b10a4a9072160620846218800]) (by decide+kernel))
 exact hh4 n8B q6 (by decide+kernel)
def n9T:=0x3da03da03da03da
def n9R:=[0,1,2,3]
def n9E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n9B:Bp n9T n9R n9E:=by decide+kernel
def n9z0:SD:=[(0xa5a5,5,[0,1,3],false),(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xff,4,[0,1,2],true),(0x9999,4,[0,2,3],false),(0x6666,4,[0,3,2],false),(0xc3c3,4,[1,0,3],true),(0x3c3c,4,[0,1,3],false)]
def n9z1:SD:=[(0x33cc,4,[1,0,2],true),(0xff0,4,[1,0,2],true),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,3,1],false)]
def n9Z:SD:=(n9z0++n9z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:hh0 n9R n9T n9Z:=(zAppend (show hh0 n9R n9T n9z0 from (zM (m:=0x6242) n0B n0L (by decide+kernel) (zM (m:=0x6240) n1B n1L (by decide+kernel) (zM (m:=0x4602) n2B n2L (by decide+kernel) (zM (m:=0x643) n1B n1L (by decide+kernel) (zM (m:=0x6422) n2B n2L (by decide+kernel) (zM (m:=0x4632) n1B n1L (by decide+kernel) (zM (m:=0x7224) n1B n1L (by decide+kernel) (zM (m:=0x6543) n7B n7L (by decide+kernel) zNil))))))))) (show hh0 n9R n9T n9z1 from (zM (m:=0x2734) n1B n1L (by decide+kernel) (zM (m:=0x7625) n1B n1L (by decide+kernel) (zM (m:=0x6341) n4B n4L (by decide+kernel) (zM (m:=0x4062) n4B n4L (by decide+kernel) zNil))))))
def n9C:=(IC 9 (BC (C 65536 9 8388608 22 [0x400000700000c000014000020000030000040000040000000000])) (BC (C 65536 10 8388608 22 [0x48023822e4132008e0400844801091002222004360000280000480000])))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t:=mkTabsP (cutsGood n9Z_ok (by decide+kernel)) (by decide+kernel)
theorem n9cfg:Cf n9R n9T n9E n9t 19 7 9 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide+kernel)
def n9w:=(J (J (V 758) (J (J (J (V 830) (V 971)) (V 801)) (V 985))) (J (J (V 556) (J (J (J (V 248) (V 238)) (J (V 708) (V 972))) (J (V 970) (V 720)))) (J (V 651) (J (V 451) (V 969)))))
def n9d3:=F0 (Y n9w 985 1024 [0x1ac2f33f584e62f8c53177d3247e])
def n9x3:=(B n9d3)
def n9d4:=F0 (Y n9w 985 1024 [0x68eb6d0e70c7e87076fcbf1d6d11d91d56585e1c871b62fe390cb9f3be86da1968e432e2f8cb9e7be865a235152f2f8cb98dbe865a32e62ef1972f378cb91fbc65c8ede74b915bc65c89de75968cca3ae])
def n9x4:=(B n9d4)
def n9d5:=F0 (Y n9w 985 1024 [0x6867c5e6ecbf79ba8d4eea2ae4399f17f19797c65c8ade323ae])
def n9x5:=(B n9d5)
def n9d6:=F0 (Y n9w 985 1024 [0x1197])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 7:=by
 have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
 have q3:L n9T 3 n9d3:=(f3 n9d3 (U 8 170 [0x4]) (by decide+kernel))
 have e3:4=n9d3.length:=by decide+kernel
 have f4:=S n9cfg (nx:=n9x3) q3 e3 rfl
 have q4:L n9T 4 n9d4:=(f4 n9d4 (U 32 102 [0x98d8a5354c6318c1880e3da1054a8a53195631830c951521052a0a11b0761507350541]) (by decide+kernel))
 have e4:28=n9d4.length:=by decide+kernel
 have f5:=S n9cfg (nx:=n9x4) q4 e4 rfl
 have q5:L n9T 5 n9d5:=(f5 n9d5 (U 64 85 [0x50c064500104128128204204104b7900820860937cb7431a80c20821810000430c90cb5830c32430c21a70810000430c30c30c30d3354343041041041041041,0x10c304168024088a8421422823030c10c10410412812812812810d81c35aa0820ab18218208252e2801403e93820d724300080214276904a00000000004a0d5,0x4105b28ab430c30e48ca2ac3033030c30df32e3090c30c32430e626508708909ea8a0090030c209c1872c3083082082aca045]) (by decide+kernel))
 have e5:10=n9d5.length:=by decide+kernel
 have f6:=S n9cfg (nx:=n9x5) q5 e5 rfl
 have q6:L n9T 6 n9d6:=(f6 n9d6 (U 32 102 [0x74d8c62d0aa2c08730f321002e1106c1]) (by decide+kernel))
 exact hh4 n9B q6 (by decide+kernel)
def n10T:=0x3c203c203c203c2
def n10R:=[0,1,2,3]
def n10E:=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n10B:Bp n10T n10R n10E:=by decide+kernel
def n10z0:SD:=[(0x5555,5,[1,2,3],false)]
def n10Z:SD:=n10z0
theorem n10Z_ok:hh0 n10R n10T n10Z:=(show hh0 n10R n10T n10z0 from (zM (m:=0x6420) n0B n0L (by decide+kernel) zNil))
def n10C:=(BC (C 65536 1 2 512 [0x0]))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[]],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
theorem n10tp:TabsP true n10R n10T n10t:=mkTabsP (cutsGood n10Z_ok (by decide+kernel)) (by decide+kernel)
theorem n10cfg:Cf n10R n10T n10E n10t 1 5 11 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide+kernel)
def n10d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n10L:Lo n10R n10T 6:=by
 have f5:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 4) rfl rfl
 have q5:L n10T 5 n10d5:=(f5 n10d5 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n10B q5 (by decide+kernel)
def n11T:=0x189f1a80189f1a8
def n11R:=[0,1,2,3,4]
def n11E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem n11B:Bp n11T n11R n11E:=by decide+kernel
def n11z0:SD:=[(0xff00ff,7,[1,2,4,0],false),(0x99999999,7,[2,4,3,0],true),(0xa5a5a5a5,7,[1,3,4,0],true),(0x3333cccc,7,[3,0,2,1],false),(0xf0ff0f0,7,[1,3,0,2],true),(0xf0f0f0f,6,[4,0,1,3],false),(0x330033,5,[0,2,4],false),(0xf0f,5,[0,1,3],false)]
def n11z1:SD:=[(0x44114411,5,[1,2,4],false),(0xff00000,5,[0,1,2],false),(0x81818181,5,[0,3,4],true),(0xff0000,4,[0,2,1],false),(0x9090909,4,[0,4,3],true),(0x11111111,3,[2,4,3],true),(0x55005500,3,[1,2,4],false),(0xc0c0c0c0,3,[0,3,4],false)]
def n11z2:SD:=[(0xcccc,3,[0,3,2],true)]
def n11Z:SD:=(n11z0++(n11z1++n11z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:hh0 n11R n11T n11Z:=(zAppend (show hh0 n11R n11T n11z0 from (zM (m:=0x70429) n3B n3L (by decide+kernel) (zM (m:=0x57288) n5B n5L (by decide+kernel) (zM (m:=0x75828) n6B n6L (by decide+kernel) (zM (m:=0x83694) n8B n8L (by decide+kernel) (zM (m:=0x94826) n9B n9L (by decide+kernel) (zM (m:=0x28064) n10B n10L (by decide+kernel) (zM (m:=0x60402) n0B n0L (by decide+kernel) (zM (m:=0x6042) n0B n0L (by decide+kernel) zNil))))))))) (zAppend (show hh0 n11R n11T n11z1 from (zM (m:=0x62420) n0B n0L (by decide+kernel) (zM (m:=0x17653) n0B n0L (by decide+kernel) (zM (m:=0x65333) n0B n0L (by decide+kernel) (zM (m:=0x10472) n1B n1L (by decide+kernel) (zM (m:=0x47022) n1B n1L (by decide+kernel) (zM (m:=0x56200) n4B n4L (by decide+kernel) (zM (m:=0x61430) n4B n4L (by decide+kernel) (zM (m:=0x64112) n4B n4L (by decide+kernel) zNil))))))))) (show hh0 n11R n11T n11z2 from (zM (m:=0x4613) n4B n4L (by decide+kernel) zNil))))
def n11C:=(IC 12 (BC (C 65536 12 8388608 22 [0xd00001800002c0000500000900001000001c000030000030000040000040000000000])) (BC (C 65536 12 16777216 21 [0x225261027221021265023261027121090065010065090061290045800000780000700000])))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[3,5,7,8,12,13,14,15,16,19,23,24],[0,1,2,4,6,9,10,11,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t:=mkTabsP (cutsGood n11Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 24 12 20 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide+kernel)
def n11h:=(J (V 5) (J (J (V 9) (V 13)) (J (J (J (V 6) (J (V 17) (J (V 14) (V 8)))) (V 31)) (V 4))))
def n11d6:=F0 ((U 1024 51 [0x343bdad4a2fcbdbf43bda8b99e2c70fc9d0ef6b428b8b1c363fc9d0ef6f3743bdad0a2e2c70d2af2743bda8b8b1c33cfc9d0ef6a2e2c70cbc]).take 45)
def n11x6:=(B n11d6)
def n11d7:=F0 ((U 1024 51 [0xdbf43bdbccd0ef6b43ccd0ef6b128bf2f43bda8b99e2c70fc9d0ef6a2e2c70c4c]).take 26)
def n11x7:=(B n11d7)
def n11d8:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 9:=by
 have f6:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 5) rfl rfl
 have q6:L n11T 6 n11d6:=(f6 n11d6 (Y n11h 31 32 [0x44b9eef676d9ddb6773bbcec2dc8af1db79baaef76bb5db79de625f9b2fbf7e639fb6da3e676dadd6f9d12f597d6ade7acd776d5dd2d776aeca49af47ed5a7e]) (by decide+kernel))
 have e6:7=n11d6.length:=by decide+kernel
 have f7:=S n11cfg (nx:=n11x6) q6 e6 rfl
 have q7:L n11T 7 n11d7:=(f7 n11d7 (Y n11h 31 32 [0x201ffff83807ffeef563beba3e58785fff8007a9a67bbd30006051d4f377df5df40134c69a6300c21768fffebeeb3fff52ccd33ffffff5c5df5d5ffffffffffc7fb31f6c7ffffbeed1ffff1fff8000124802092406318c5c924f201c921b3c8,0x484f24f2000000ecf24f20492002049212b1f6c6001fffffe0707]) (by decide+kernel))
 have e7:5=n11d7.length:=by decide+kernel
 have f8:=S n11cfg (nx:=n11x7) q7 e7 rfl
 have q8:L n11T 8 n11d8:=(f8 n11d8 (Y n11h 31 32 [0x17058381671dbffdf7662f96e0b05f0af56e1bcdf]) (by decide+kernel))
 exact hh4 n11B q8 (by decide+kernel)
def n12T:=0x7a0e40007a0e4
def n12R:=[0,1,2,3,4]
def n12E:=[(0,2,3),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
theorem n12B:Bp n12T n12R n12E:=by decide+kernel
def n12z0:SD:=[(0xff00ff,7,[0,1,4,2],false)]
def n12Z:SD:=n12z0
set_option maxHeartbeats 0 in
theorem n12Z_ok:hh0 n12R n12T n12Z:=(show hh0 n12R n12T n12z0 from (zM (m:=0x60853) n5B n5L (by decide+kernel) zNil))
def n12C:=(BC (C 65536 1 2 512 [0x0]))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[2,5,6,7,13,15,16,17,18],[0,1,3,4,8,9,10,11,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t:=mkTabsP (cutsGood n12Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 1 9 23 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide+kernel)
def n12d7:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 8:=by
 have f7:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 6) rfl rfl
 have q7:L n12T 7 n12d7:=(f7 n12d7 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n12B q7 (by decide+kernel)
def n13T:=0x1bdcdc001bdcdc
def n13R:=[0,1,2,3,4]
def n13E:=[(0,4,5),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem n13B:Bp n13T n13R n13E:=by decide+kernel
def n13z0:SD:=[(0xff00ff,7,[0,2,4,1],true)]
def n13Z:SD:=n13z0
set_option maxHeartbeats 0 in
theorem n13Z_ok:hh0 n13R n13T n13Z:=(show hh0 n13R n13T n13z0 from (zM (m:=0x70582) n5B n5L (by decide+kernel) zNil))
def n13C:=(BC (C 65536 1 2 512 [0x0]))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[]],[2,3,4,6,7,10,11,12,14,15,16,17,19,20],[0,1,5,8,9,13,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t:=mkTabsP (cutsGood n13Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 1 14 18 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide+kernel)
def n13d7:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 8:=by
 have f7:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 6) rfl rfl
 have q7:L n13T 7 n13d7:=(f7 n13d7 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n13B q7 (by decide+kernel)
def n14T:=0x25a025a025a025a
def n14R:=[0,1,2,3]
def n14E:=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n14B:Bp n14T n14R n14E:=by decide+kernel
def n14z0:SD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xaa55,4,[0,1,2],false),(0xff0,4,[0,1,2],false)]
def n14Z:SD:=n14z0
theorem n14Z_ok:hh0 n14R n14T n14Z:=(show hh0 n14R n14T n14z0 from (zM (m:=0x4602) n1B n1L (by decide+kernel) (zM (m:=0x6412) n7B n7L (by decide+kernel) (zM (m:=0x3743) n1B n1L (by decide+kernel) (zM (m:=0x6743) n1B n1L (by decide+kernel) zNil)))))
def n14C:=(BC (C 65536 8 2097152 24 [0x8023a401182004290041c00004000010000000000]))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
theorem n14tp:TabsP true n14R n14T n14t:=mkTabsP (cutsGood n14Z_ok (by decide+kernel)) (by decide+kernel)
theorem n14cfg:Cf n14R n14T n14E n14t 8 5 11 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide+kernel)
def n14d3:=F0 ((U 1024 51 [0xbda2c48c9f]).take 4)
def n14x3:=(B n14d3)
def n14d4:=F0 ((U 1024 51 [0xc86f6f32f6b128b8b1c3f26f6a2e2c70d92f26f6a2e2c70d81f26f6a2e2c70d23f26f6a2e2c70cbdf26f6a2e2c70c9ff26f6a2e2c70c8a]).take 44)
def n14x4:=(B n14d4)
def n14d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n14L:Lo n14R n14T 6:=by
 have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
 have q3:L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide+kernel))
 have e3:1=n14d3.length:=by decide+kernel
 have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
 have q4:L n14T 4 n14d4:=(f4 n14d4 (U 16 128 [0x10543210103201801108107601]) (by decide+kernel))
 have e4:8=n14d4.length:=by decide+kernel
 have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
 have q5:L n14T 5 n14d5:=(f5 n14d5 (U 32 102 [0x14818c200000000001000427b5697300100000]) (by decide+kernel))
 exact hh4 n14B q5 (by decide+kernel)
def n15T:=0x3ea03ea03ea03ea
def n15R:=[0,1,2,3]
def n15E:=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n15B:Bp n15T n15R n15E:=by decide+kernel
def n15z0:SD:=[(0x5555,5,[1,2,3],false)]
def n15Z:SD:=n15z0
theorem n15Z_ok:hh0 n15R n15T n15Z:=(show hh0 n15R n15T n15z0 from (zM (m:=0x6420) n0B n0L (by decide+kernel) zNil))
def n15C:=(BC (C 65536 1 2 512 [0x0]))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
theorem n15tp:TabsP true n15R n15T n15t:=mkTabsP (cutsGood n15Z_ok (by decide+kernel)) (by decide+kernel)
theorem n15cfg:Cf n15R n15T n15E n15t 1 7 9 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide+kernel)
def n15d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n15L:Lo n15R n15T 6:=by
 have f5:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 4) rfl rfl
 have q5:L n15T 5 n15d5:=(f5 n15d5 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n15B q5 (by decide+kernel)
def n16T:=0xaee0aee0aee0aee
def n16R:=[0,1,2,3]
def n16E:=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n16B:Bp n16T n16R n16E:=by decide+kernel
def n16Z:SD:=[]
theorem n16Z_ok:hh0 n16R n16T n16Z:=zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
theorem n16tp:TabsP true n16R n16T n16t:=mkTabsP (cutsGood n16Z_ok (by decide+kernel)) (by decide+kernel)
theorem n16cfg:Cf n16R n16T n16E n16t 0 8 8 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide+kernel)
def n16d3:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n16L:Lo n16R n16T 4:=by
 have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
 have q3:L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide+kernel))
 exact hh4 n16B q3 (by decide+kernel)
def n17T:=0x2e5c7e002e5c7e
def n17R:=[0,1,2,3,4]
def n17E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n17B:Bp n17T n17R n17E:=by decide+kernel
def n17z0:SD:=[(0x99999999,6,[0,3,2,4],false),(0xa5a5a5a5,6,[0,4,1,3],false),(0x55aa55aa,6,[4,1,2,0],true),(0xaaaa5555,6,[3,1,2,0],true),(0xff,5,[0,1,2],true),(0xaa0055,5,[0,1,2],true),(0xf00f0,5,[0,1,2],true),(0x55aa,5,[0,1,2],true)]
def n17z1:SD:=[(0xcc33,5,[0,1,2],true),(0xcccccccc,4,[2,0,3,4],false),(0xf0f0f0f,4,[1,0,4,3],false),(0x550055,3,[1,2,4],false),(0xaaaa,3,[2,1,3],false),(0x30303030,3,[3,0,4],false),(0x3333,3,[2,0,3],false),(0xf000f0,3,[1,0,4],false)]
def n17Z:SD:=(n17z0++n17z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:hh0 n17R n17T n17Z:=(zAppend (show hh0 n17R n17T n17z0 from (zM (m:=0x84622) n14B n14L (by decide+kernel) (zM (m:=0x48373) n14B n14L (by decide+kernel) (zM (m:=0x29758) n15B n15L (by decide+kernel) (zM (m:=0x92649) n15B n15L (by decide+kernel) (zM (m:=0x653) n0B n0L (by decide+kernel) (zM (m:=0x30653) n0B n0L (by decide+kernel) (zM (m:=0x70653) n0B n0L (by decide+kernel) (zM (m:=0x2653) n0B n0L (by decide+kernel) zNil))))))))) (show hh0 n17R n17T n17z1 from (zM (m:=0x5653) n0B n0L (by decide+kernel) (zM (m:=0x86315) n16B n16L (by decide+kernel) (zM (m:=0x68024) n16B n16L (by decide+kernel) (zM (m:=0x60420) n4B n4L (by decide+kernel) (zM (m:=0x6351) n4B n4L (by decide+kernel) (zM (m:=0x63105) n4B n4L (by decide+kernel) (zM (m:=0x6204) n4B n4L (by decide+kernel) (zM (m:=0x60135) n4B n4L (by decide+kernel) zNil))))))))))
def n17C:=(IC 9 (BC (C 65536 9 8388608 22 [0x500000900001000001c000030000050000080000040000000000])) (BC (C 65536 9 8388608 22 [0x1100683200ca24010c08021780000e00001a0000300000580000])))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[]],[1,2,3,4,5,6,10,11,12,14,17,18,19,21],[0,7,8,9,13,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t:=mkTabsP (cutsGood n17Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 18 14 18 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide+kernel)
def n17d5:=F0 ((U 1024 51 [0xd0ef6a2e678b181]).take 6)
def n17x5:=(B n17d5)
def n17d6:=F0 ((U 1024 51 [0x343bdad0f3343bdac4a2fcbd0ef6a2e678b3cad0ef6a2e2c7c9c3f2743bda8b8b1c3607c9d0ef6a2e2c70d6df2743bda8b8b1c33bbc9d0ef6a2e2c70cac]).take 49)
def n17x6:=(B n17d6)
def n17d7:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 8:=by
 have f5:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 4) rfl rfl
 have q5:L n17T 5 n17d5:=(f5 n17d5 (U 32 102 [0x230]) (by decide+kernel))
 have e5:1=n17d5.length:=by decide+kernel
 have f6:=S n17cfg (nx:=n17x5) q5 e5 rfl
 have q6:L n17T 6 n17d6:=(f6 n17d6 (U 32 102 [0x1294ad694c84c4a4634b1a94b5495a4eb5ad6b5ad6962d8b6ad2b5ad6b5ad2b5ad6b59d6c59d6d5ad6b5a96962d6d5ad6b7adcb62d8b6adab5ad6b0a56b0296b,0x16262d6d5b56b5b56b5ad6b52d693ad6a5b16d5b56b5ad6b5ad6a5ad696294c694aa509aa52d684a54a5496b5a56962d6b5ad8b62c4d5acc65ad6b5ad0b5a54b,0x5908b]) (by decide+kernel))
 have e6:8=n17d6.length:=by decide+kernel
 have f7:=S n17cfg (nx:=n17x6) q6 e6 rfl
 have q7:L n17T 7 n17d7:=(f7 n17d7 (U 32 102 [0x10842108421084210842108429cb36108421084208715002f4]) (by decide+kernel))
 exact hh4 n17B q7 (by decide+kernel)
def n18T:=0x1616161616161616
def n18R:=[0,1,2]
def n18E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem n18B:Bp n18T n18R n18E:=by decide+kernel
def n18Z:SD:=[]
theorem n18Z_ok:hh0 n18R n18T n18Z:=zNil
def n18C:=(BC [])
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[],[0],[1],[0,1],[1,0],[0,1,0]],[1,2,4],[0,3,5,6,7])
theorem n18tp:TabsP true n18R n18T n18t:=mkTabsP (cutsGood n18Z_ok (by decide+kernel)) (by decide+kernel)
theorem n18cfg:Cf n18R n18T n18E n18t 0 3 5 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide+kernel)
def n18w:=(J (J (J (J (J (V 498) (V 601)) (J (V 365) (V 690))) (V 451)) (J (V 985) (J (V 971) (V 970)))) (J (J (V 969) (V 556)) (J (J (J (V 708) (J (V 234) (V 225))) (J (V 720) (V 615))) (V 651))))
def n18d1:=F0 (Y n18w 985 1024 [0xae05ef50a0693])
def n18x1:=(B n18d1)
def n18d2:=F0 (Y n18w 985 1024 [0x158f65702397172e1d86f611d63d1c37da0adab022068fbcb026717bc04b323a702])
def n18x2:=(B n18d2)
def n18d3:=F0 (Y n18w 985 1024 [0x5636c35a8bb7db785ef5d850fb18f47d8bca3f7df6d8f317b107d8b4a3ec3cd1b12347723ef7a0ef62647ef7db7b3bd47788a2ccfb0e047d86e2])
def n18x3:=(B n18d3)
def n18d4:=F0 (Y n18w 985 1024 [0x3f761f620fb33])
def n18x4:=(B n18d4)
def n18d5:=F0 (Y n18w 985 1024 [0x3ec])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 6:=by
 have f1:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 0) rfl rfl
 have q1:L n18T 1 n18d1:=(f1 n18d1 (U 2 512 []) (by decide+kernel))
 have e1:3=n18d1.length:=by decide+kernel
 have f2:=S n18cfg (nx:=n18x1) q1 e1 rfl
 have q2:L n18T 2 n18d2:=(f2 n18d2 (U 16 128 [0xe52e5e002ed45]) (by decide+kernel))
 have e2:17=n18d2.length:=by decide+kernel
 have f3:=S n18cfg (nx:=n18x2) q2 e2 rfl
 have q3:L n18T 3 n18d3:=(f3 n18d3 (U 128 73 [0x61b1440982a7058081a2960c5d16447454e889972584a132098211206482a12b45900df801620108172802e]) (by decide+kernel))
 have e3:25=n18d3.length:=by decide+kernel
 have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
 have q4:L n18T 4 n18d4:=(f4 n18d4 (U 256 64 [0x3d1676514a050438631e1d1e0510280f1c0310280f6d6b6c3317780e0c1d1c040355061b0205038e4b770115050d03]) (by decide+kernel))
 have e4:3=n18d4.length:=by decide+kernel
 have f5:=S n18cfg (nx:=n18x4) q4 e4 rfl
 have q5:L n18T 5 n18d5:=(f5 n18d5 (U 32 102 [0x7a56a6190718041]) (by decide+kernel))
 exact hh4 n18B q5 (by decide+kernel)
def n19T:=0x8e8e8e8e8e8e8e8e
def n19R:=[0,1,2]
def n19E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem n19B:Bp n19T n19R n19E:=by decide+kernel
def n19Z:SD:=[]
theorem n19Z_ok:hh0 n19R n19T n19Z:=zNil
def n19C:=(BC [])
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem n19tp:TabsP true n19R n19T n19t:=mkTabsP (cutsGood n19Z_ok (by decide+kernel)) (by decide+kernel)
theorem n19cfg:Cf n19R n19T n19E n19t 0 4 4 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide+kernel)
def n19d3:=F0 ((U 1024 51 [0x28b8b1c3]).take 3)
theorem n19L:Lo n19R n19T 4:=by
 have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
 have q3:L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide+kernel))
 exact hh4 n19B q3 (by decide+kernel)
def n20T:=0x12e012e012e012e
def n20R:=[0,1,2,3]
def n20E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n20B:Bp n20T n20R n20E:=by decide+kernel
def n20z0:SD:=[(0xa5a5,6,[0,1,3],false),(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x55aa,4,[0,1,2],false),(0xff0,4,[0,2,1],false),(0xff,3,[0,1,2],false)]
def n20Z:SD:=n20z0
set_option maxHeartbeats 0 in
theorem n20Z_ok:hh0 n20R n20T n20Z:=(show hh0 n20R n20T n20z0 from (zM (m:=0x6242) n18B n18L (by decide+kernel) (zM (m:=0x4620) n7B n7L (by decide+kernel) (zM (m:=0x6402) n1B n1L (by decide+kernel) (zM (m:=0x6042) n2B n2L (by decide+kernel) (zM (m:=0x3652) n19B n19L (by decide+kernel) (zM (m:=0x5463) n7B n7L (by decide+kernel) (zM (m:=0x642) n4B n4L (by decide+kernel) zNil))))))))
def n20C:=(IC 9 (BC (C 65536 9 4194304 23 [0x19002104008700000a00002000006000010000020000000000])) (BC (C 65536 10 2097152 24 [0x41c8a2222388023a401192008a90041080218401072004410023])))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t:=mkTabsP (cutsGood n20Z_ok (by decide+kernel)) (by decide+kernel)
theorem n20cfg:Cf n20R n20T n20E n20t 19 5 11 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide+kernel)
def n20w:=(J (J (J (J (J (V 971) (V 720)) (V 451)) (V 556)) (J (V 969) (J (J (J (V 189) (V 972)) (V 830)) (V 815)))) (J (J (V 985) (V 651)) (J (J (J (J (V 225) (V 973)) (V 970)) (V 615)) (V 758))))
def n20d2:=F0 (Y n20w 985 1024 [0x3d699b])
def n20x2:=(B n20d2)
def n20d3:=F0 (Y n20w 985 1024 [0x36eb3ef391b5d6e5d2bdb930af6e412bda66e2b74217b67c95ed9f055bc035ee190577b318aeb632eb73b0dd2449])
def n20x3:=(B n20d3)
def n20d4:=F0 (Y n20w 985 1024 [0xf7b6ad1e6263c84fb73f6e5d3177859f7b73b7802dd37a94d0779c883d93083d904c9fb1ea30bd909b15edc4b0af641f257b20f82ad641e857859dbd81af6e1ba5747e6f6418c57b727d644fd818cbdb85e15ec823caf6e4fd90449])
def n20x4:=(B n20d4)
def n20d5:=F0 (Y n20w 985 1024 [0x7db8ad1f47909f378507b7217b212c2bd907a15ec0d7b206])
def n20x5:=(B n20d5)
def n20d6:=F0 (Y n20w 985 1024 [0x3ec8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 7:=by
 have f2:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 1) rfl rfl
 have q2:L n20T 2 n20d2:=(f2 n20d2 (U 2 512 []) (by decide+kernel))
 have e2:1=n20d2.length:=by decide+kernel
 have f3:=S n20cfg (nx:=n20x2) q2 e2 rfl
 have q3:L n20T 3 n20d3:=(f3 n20d3 (U 32 102 [0x5344d08]) (by decide+kernel))
 have e3:15=n20d3.length:=by decide+kernel
 have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
 have q4:L n20T 4 n20d4:=(f4 n20d4 (U 64 85 [0x1620880856104151f6828485c764264871f0810db20118109b6026e116048305e15d10209e69904a60208a34a3584de58341054809d0d05502110814d4042102,0x82]) (by decide+kernel))
 have e4:32=n20d4.length:=by decide+kernel
 have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
 have q5:L n20T 5 n20d5:=(f5 n20d5 (U 64 85 [0x18c104018b0021a70811068020860820820831a90c21811a505729e2820820820827c20810410410410410420410c31431984033c65d90c30c50869820062c0,0x1082c82b0104c0040210840840440410412c1bc6545183ac2082b4308308208900701f08d0821931060091c00ac2020418c1bc11c11c1081081041041041101,0x648c48754c2e1d61c70820b20822020820820410430c50c50c30e20850a0a83acc00400e3832dec4209b71a0c50e80d8a86086082082b64044]) (by decide+kernel))
 have e5:10=n20d5.length:=by decide+kernel
 have f6:=S n20cfg (nx:=n20x5) q5 e5 rfl
 have q6:L n20T 6 n20d6:=(f6 n20d6 (U 32 102 [0x263d8ea2d0862c0ac1c8400000540f2e1]) (by decide+kernel))
 exact hh4 n20B q6 (by decide+kernel)
def n21T:=0x7f207f207f207f2
def n21R:=[0,1,2,3]
def n21E:=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n21B:Bp n21T n21R n21E:=by decide+kernel
def n21z0:SD:=[(0x3333,4,[2,0,3],true),(0xcccc,4,[2,0,3],false),(0xaa55,4,[0,1,2],false),(0x55aa,4,[0,1,2],true),(0xaaaa,3,[1,2,3],false),(0xf0f,3,[1,0,3],true)]
def n21Z:SD:=n21z0
set_option maxHeartbeats 0 in
theorem n21Z_ok:hh0 n21R n21T n21Z:=(show hh0 n21R n21T n21z0 from (zM (m:=0x7204) n1B n1L (by decide+kernel) (zM (m:=0x6214) n1B n1L (by decide+kernel) (zM (m:=0x3743) n1B n1L (by decide+kernel) (zM (m:=0x2753) n1B n1L (by decide+kernel) (zM (m:=0x6431) n4B n4L (by decide+kernel) (zM (m:=0x6025) n4B n4L (by decide+kernel) zNil)))))))
def n21C:=(BC (C 65536 10 4194304 23 [0x293c8c24d2324008c10023a00002000006000010000020000000000]))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
theorem n21tp:TabsP true n21R n21T n21t:=mkTabsP (cutsGood n21Z_ok (by decide+kernel)) (by decide+kernel)
theorem n21cfg:Cf n21R n21T n21E n21t 10 8 8 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide+kernel)
def n21d3:=F0 ((U 1024 51 [0xc07ccaaa8b8b09f]).take 6)
def n21x3:=(B n21d3)
def n21d4:=F0 ((U 1024 51 [0xbdac4a2e2cf273ebda8b8b1c3f26f6a2e2c70cbdf26f6a2e2cf2af6a2e2c70c9f]).take 26)
def n21x4:=(B n21d4)
def n21d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n21L:Lo n21R n21T 6:=by
 have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
 have q3:L n21T 3 n21d3:=(f3 n21d3 (U 16 128 [0x89]) (by decide+kernel))
 have e3:2=n21d3.length:=by decide+kernel
 have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
 have q4:L n21T 4 n21d4:=(f4 n21d4 (U 16 128 [0x45445555ab44764763210]) (by decide+kernel))
 have e4:5=n21d4.length:=by decide+kernel
 have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
 have q5:L n21T 5 n21d5:=(f5 n21d5 (U 16 128 [0xc5d5000000010022334bae45010000]) (by decide+kernel))
 exact hh4 n21B q5 (by decide+kernel)
def n22T:=0xe334e000e334e
def n22R:=[0,1,2,3,4]
def n22E:=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,6,22)]
theorem n22B:Bp n22T n22R n22E:=by decide+kernel
def n22z0:SD:=[(0xc3c3c3c3,7,[0,3,4,1],false),(0x55555555,6,[1,2,3,4],false),(0xffff,6,[0,2,3,1],false),(0xaa55aa55,6,[0,2,1,4],false),(0x5050505,4,[1,4,3],false),(0x50505050,4,[1,3,4],false),(0xf0f,4,[1,0,3],true),(0xf0f0,4,[1,0,3],false)]
def n22z1:SD:=[(0x555500,4,[1,2,3],false),(0xf0f00,4,[1,0,3],true),(0x22222222,3,[2,3,4],false),(0x3030303,3,[0,3,4],false),(0xff,3,[1,0,2],false)]
def n22Z:SD:=(n22z0++n22z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:hh0 n22R n22T n22Z:=(zAppend (show hh0 n22R n22T n22z0 from (zM (m:=0x64882) n20B n20L (by decide+kernel) (zM (m:=0x86420) n14B n14L (by decide+kernel) (zM (m:=0x6482) n21B n21L (by decide+kernel) (zM (m:=0x83473) n14B n14L (by decide+kernel) (zM (m:=0x46020) n1B n1L (by decide+kernel) (zM (m:=0x64120) n7B n7L (by decide+kernel) (zM (m:=0x7024) n1B n1L (by decide+kernel) (zM (m:=0x7134) n1B n1L (by decide+kernel) zNil))))))))) (show hh0 n22R n22T n22z1 from (zM (m:=0x67430) n1B n1L (by decide+kernel) (zM (m:=0x67024) n1B n1L (by decide+kernel) (zM (m:=0x64301) n4B n4L (by decide+kernel) (zM (m:=0x64002) n4B n4L (by decide+kernel) (zM (m:=0x624) n4B n4L (by decide+kernel) zNil)))))))
def n22C:=(IC 11 (BC (C 16777216 11 2147483648 16 [0x16000000280000004800000080000000e00000018000000280000004000000060000000800000008000000])) (BC (C 16777216 11 2147483648 16 [0xead948410045b2820065211200008624000108880003581000065220000d2240001048800020e0000000])))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[]],[1,2,3,6,8,9,12,13,17,18,19],[0,4,5,7,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t:=mkTabsP (cutsGood n22Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 22 11 21 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide+kernel)
def n22w:=(J (J (J (V 451) (J (V 815) (V 801))) (J (V 651) (V 985))) (J (J (V 835) (V 556)) (J (J (J (V 830) (V 970)) (V 969)) (V 758))))
def n22h:=(J (J (V 30) (J (V 3) (J (V 6) (V 9)))) (J (V 4) (V 11)))
def n22d4:=F0 (Y n22w 985 1024 [0x73aa346])
def n22x4:=(B n22d4)
def n22d5:=F0 (Y n22w 985 1024 [0x123cf3299d5bdcf75459cf6653d0456b23f40f3ad3cedd50346])
def n22x5:=(B n22d5)
def n22d6:=F0 (Y n22w 985 1024 [0x4e756c8ff978a75667ab036167aa0f4d67d0456b3d503ce])
def n22x6:=(B n22d6)
def n22d7:=F0 (Y n22w 985 1024 [0x9ea8])
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 8:=by
 have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
 have q4:L n22T 4 n22d4:=(f4 n22d4 (U 32 102 [0x15]) (by decide+kernel))
 have e4:1=n22d4.length:=by decide+kernel
 have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
 have q5:L n22T 5 n22d5:=(f5 n22d5 (Y n22h 30 32 [0x5fddf996399fffdcfa83f4140e58]) (by decide+kernel))
 have e5:8=n22d5.length:=by decide+kernel
 have f6:=S n22cfg (nx:=n22x5) q5 e5 rfl
 have q6:L n22T 6 n22d6:=(f6 n22d6 (Y n22h 30 32 [0xaba752bd0ba3fcc3eeeefb86956abedb7a9d9b55f03cf5d575e8eabd87171c36e3b94ac8f1c38ffbee7969c3ffe6ff67fe97aff7fddba23effeff9123ffd2f5f69af88efffca14f5193d5e9d0b4a74b55249495183a07ddc4efa06d392af7b9,0xec3bff]) (by decide+kernel))
 have e6:7=n22d6.length:=by decide+kernel
 have f7:=S n22cfg (nx:=n22x6) q6 e6 rfl
 have q7:L n22T 7 n22d7:=(f7 n22d7 (Y n22h 30 32 [0x2c1023294dc5b14c102360b1a32254c80400078005540201]) (by decide+kernel))
 exact hh4 n22B q7 (by decide+kernel)
def n23T:=0x2ef4ee002ef4ee
def n23R:=[0,1,2,3,4]
def n23E:=[(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,6,22)]
theorem n23B:Bp n23T n23R n23E:=by decide+kernel
def n23z0:SD:=[(0xaaaa5555,7,[1,2,3,0],false),(0xffff00,7,[0,1,2,3],true),(0x3c3c3c3c,6,[4,0,1,3],true),(0x44441111,5,[1,2,3],false),(0x3c3c,5,[0,1,3],true),(0xa500a5,4,[0,4,1],true),(0x88888888,3,[3,2,4],false),(0x30303030,3,[0,3,4],false)]
def n23z1:SD:=[(0x3333,3,[0,3,2],true),(0xf000f0,3,[0,1,4],false),(0xf0f,3,[1,0,3],false),(0xff0000,3,[0,1,2],false)]
def n23Z:SD:=(n23z0++n23z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:hh0 n23R n23T n23Z:=(zAppend (show hh0 n23R n23T n23z0 from (zM (m:=0x86428) n6B n6L (by decide+kernel) (zM (m:=0x98643) n5B n5L (by decide+kernel) (zM (m:=0x29764) n15B n15L (by decide+kernel) (zM (m:=0x26520) n0B n0L (by decide+kernel) (zM (m:=0x6453) n0B n0L (by decide+kernel) (zM (m:=0x50363) n1B n1L (by decide+kernel) (zM (m:=0x63411) n4B n4L (by decide+kernel) (zM (m:=0x64102) n4B n4L (by decide+kernel) zNil))))))))) (show hh0 n23R n23T n23z1 from (zM (m:=0x4603) n4B n4L (by decide+kernel) (zM (m:=0x60142) n4B n4L (by decide+kernel) (zM (m:=0x6024) n4B n4L (by decide+kernel) (zM (m:=0x10642) n4B n4L (by decide+kernel) zNil))))))
def n23C:=(BC (C 65536 12 8388608 22 [0x22008b60000280000480000800000e000018000028000040000060000040000000000]))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[]],[1,2,3,5,6,7,10,12,13,14,15,17,18,19,21],[0,4,8,9,11,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t:=mkTabsP (cutsGood n23Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 12 15 17 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide+kernel)
def n23w:=(J (J (V 985) (J (V 969) (V 556))) (J (J (J (J (V 971) (V 973)) (V 451)) (V 651)) (J (V 758) (V 835))))
def n23h:=(J (V 8) (J (V 5) (J (J (J (V 3) (V 9)) (V 6)) (J (V 10) (J (V 2) (V 31))))))
def n23d5:=F0 (Y n23w 985 1024 [0x1eeb72e5ddcf50bbb9d11776497ca3e243a1ee7234aeee92245dd99c91e4])
def n23x5:=(B n23d5)
def n23d6:=F0 (Y n23w 985 1024 [0x1e00f38ddcf1f9f11f9791f908fcc3bb10a1eecd007bb339bca3bba06257774a582eee948c5ddd28a0bbba4f4177749dc2eee92f45ddd2560bbba48a177748f22eee916c])
def n23x6:=(B n23d6)
def n23d7:=F0 (Y n23w 985 1024 [0x1eee9])
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 8:=by
 have f5:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 4) rfl rfl
 have q5:L n23T 5 n23d5:=(f5 n23d5 (U 16 128 [0x885588856985955552]) (by decide+kernel))
 have e5:8=n23d5.length:=by decide+kernel
 have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
 have q6:L n23T 6 n23d6:=(f6 n23d6 (Y n23h 31 32 [0x48f3e7f25d99bf4935ecfaafeaf57daaaa17380b1e88ae70092266ba49f4d551bb5b7aab35d2ffac554239c027a4be84adb69b5a2a9c16b7382c9e47f8093380b3c9c074c0aca76e516cfceded6cb1efb63f6ec71ddeecff9cdc3ba6f6b6f57,0x4e00e12d6936dc8a6aaebaaa0fdc1cc3804b5a3d0fdd4735b1a4efb3bb74245555d9af29aaba1229d30110854e0e70261ae1f]) (by decide+kernel))
 have e6:19=n23d6.length:=by decide+kernel
 have f7:=S n23cfg (nx:=n23x6) q6 e6 rfl
 have q7:L n23T 7 n23d7:=(f7 n23d7 (U 32 102 [0x184231b3c383b9818ba3937768bc6318803a8b42a0b2298ae2]) (by decide+kernel))
 exact hh4 n23B q7 (by decide+kernel)
def n24T:=0x3ae03ae03ae03ae
def n24R:=[0,1,2,3]
def n24E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n24B:Bp n24T n24R n24E:=by decide+kernel
def n24z0:SD:=[(0x5555,4,[1,3,2],false),(0xf0f,4,[1,0,3],true),(0x6666,4,[0,2,3],false),(0x3333,3,[0,3,2],false)]
def n24Z:SD:=n24z0
theorem n24Z_ok:hh0 n24R n24T n24Z:=(show hh0 n24R n24T n24z0 from (zM (m:=0x4620) n7B n7L (by decide+kernel) (zM (m:=0x7024) n1B n1L (by decide+kernel) (zM (m:=0x6532) n19B n19L (by decide+kernel) (zM (m:=0x4602) n4B n4L (by decide+kernel) zNil)))))
def n24C:=(BC (C 65536 5 2097152 24 [0x90045c00004000010000000000]))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
theorem n24tp:TabsP true n24R n24T n24t:=mkTabsP (cutsGood n24Z_ok (by decide+kernel)) (by decide+kernel)
theorem n24cfg:Cf n24R n24T n24E n24t 5 7 9 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide+kernel)
def n24d3:=F0 ((U 1024 51 [0xbda2c70cc6]).take 4)
def n24x3:=(B n24d3)
def n24d4:=F0 ((U 1024 51 [0xc86f6a2e2cf272fbda8b8b1c3f26f6a2e2c70cf4]).take 16)
def n24x4:=(B n24d4)
def n24d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n24L:Lo n24R n24T 6:=by
 have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
 have q3:L n24T 3 n24d3:=(f3 n24d3 (U 2 512 []) (by decide+kernel))
 have e3:1=n24d3.length:=by decide+kernel
 have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
 have q4:L n24T 4 n24d4:=(f4 n24d4 (U 8 170 [0x24a42]) (by decide+kernel))
 have e4:3=n24d4.length:=by decide+kernel
 have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
 have q5:L n24T 5 n24d5:=(f5 n24d5 (U 16 128 [0x1111536311111100070000000000]) (by decide+kernel))
 exact hh4 n24B q5 (by decide+kernel)
def n25T:=0x676067606760676
def n25R:=[0,1,2,3]
def n25E:=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n25B:Bp n25T n25R n25E:=by decide+kernel
def n25z0:SD:=[(0xff,4,[0,2,1],true),(0xff00,4,[0,1,2],false),(0xa5a5,4,[0,3,1],false),(0xc3c3,4,[0,3,1],false),(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false)]
def n25Z:SD:=n25z0
set_option maxHeartbeats 0 in
theorem n25Z_ok:hh0 n25R n25T n25Z:=(show hh0 n25R n25T n25z0 from (zM (m:=0x472) n1B n1L (by decide+kernel) (zM (m:=0x1642) n7B n7L (by decide+kernel) (zM (m:=0x4373) n1B n1L (by decide+kernel) (zM (m:=0x4662) n1B n1L (by decide+kernel) (zM (m:=0x6420) n4B n4L (by decide+kernel) (zM (m:=0x6402) n4B n4L (by decide+kernel) zNil)))))))
def n25C:=(BC (C 65536 7 4194304 23 [0x10021a00002000006000010000020000000000]))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
theorem n25tp:TabsP true n25R n25T n25t:=mkTabsP (cutsGood n25Z_ok (by decide+kernel)) (by decide+kernel)
theorem n25cfg:Cf n25R n25T n25E n25t 7 7 9 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide+kernel)
def n25d4:=F0 ((U 1024 51 [0x2f6b128bf2ef6a2e678b1c3]).take 9)
def n25x4:=(B n25d4)
def n25d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n25L:Lo n25R n25T 6:=by
 have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
 have q4:L n25T 4 n25d4:=(f4 n25d4 (U 8 170 [0x234]) (by decide+kernel))
 have e4:2=n25d4.length:=by decide+kernel
 have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
 have q5:L n25T 5 n25d5:=(f5 n25d5 (U 16 128 [0x10000000033a5000022845474]) (by decide+kernel))
 exact hh4 n25B q5 (by decide+kernel)
def n26T:=0x2e5d2e002e5d2e
def n26R:=[0,1,2,3,4]
def n26E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
theorem n26B:Bp n26T n26R n26E:=by decide+kernel
def n26z0:SD:=[(0xf0f0f0f,6,[4,0,1,3],true),(0xffff,6,[0,3,1,2],true),(0xffff00,6,[0,3,1,2],true),(0x3030c0c0,5,[0,1,3],false),(0x3030303,4,[0,4,3],false),(0xf0f0,4,[0,1,3],false),(0x44441111,4,[1,2,3],false),(0xc0c0303,4,[0,1,3],false)]
def n26z1:SD:=[(0xf0f000,4,[0,1,3],false),(0x44444444,3,[2,3,4],false),(0xaaaa,3,[2,1,3],false),(0xff0000,3,[0,1,2],false)]
def n26Z:SD:=(n26z0++n26z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:hh0 n26R n26T n26Z:=(zAppend (show hh0 n26R n26T n26z0 from (zM (m:=0x29064) n24B n24L (by decide+kernel) (zM (m:=0x4963) n25B n25L (by decide+kernel) (zM (m:=0x54963) n25B n25L (by decide+kernel) (zM (m:=0x46152) n0B n0L (by decide+kernel) (zM (m:=0x46002) n1B n1L (by decide+kernel) (zM (m:=0x7143) n1B n1L (by decide+kernel) (zM (m:=0x37430) n1B n1L (by decide+kernel) (zM (m:=0x46042) n2B n2L (by decide+kernel) zNil))))))))) (show hh0 n26R n26T n26z1 from (zM (m:=0x67143) n1B n1L (by decide+kernel) (zM (m:=0x64310) n4B n4L (by decide+kernel) (zM (m:=0x6351) n4B n4L (by decide+kernel) (zM (m:=0x10642) n4B n4L (by decide+kernel) zNil))))))
def n26C:=(IC 11 (BC (C 65536 11 8388608 22 [0x140000240000400000700000c000014000020000030000040000040000000000])) (BC (C 65536 11 8388608 22 [0x640110522b50a426a0200c684011c4802281006712004404019448021580000])))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[1,2,3,5,8,10,11,12,14,17,18,19,21],[0,4,6,7,9,13,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t:=mkTabsP (cutsGood n26Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 22 13 19 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide+kernel)
def n26w:=(J (J (J (V 835) (V 651)) (J (V 985) (V 556))) (J (J (J (J (V 300) (V 172)) (J (J (V 96) (V 801)) (V 225))) (V 451)) (J (J (V 969) (J (J (V 971) (V 815)) (V 970))) (V 758))))
def n26h:=(J (J (V 4) (J (J (V 17) (J (V 10) (J (V 22) (V 23)))) (V 11))) (J (J (V 5) (V 39)) (V 9)))
def n26d3:=F0 (Y n26w 985 1024 [0x11d50593f4e651])
def n26x3:=(B n26d3)
def n26d4:=F0 (Y n26w 985 1024 [0x23eaa823f3539918c257bb1c3989d7e97ee63b9a91289])
def n26x4:=(B n26d4)
def n26d5:=F0 (Y n26w 985 1024 [0x8f24c5b184af3531e60e4c57cb14fd763ea1d8f73131e6a44a3afce54f9e62f2675e62f23358bf3392aefcd5a85bf35cefeb1df9a8ea89])
def n26x5:=(B n26d5)
def n26d6:=F0 (Y n26w 985 1024 [0x457e6a14f858f2675a98f3564918f35098f353d118f35c98fac4c79a8ea8fcd49])
def n26x6:=(B n26d6)
def n26d7:=F0 (Y n26w 985 1024 [0x8f35])
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 8:=by
 have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
 have q3:L n26T 3 n26d3:=(f3 n26d3 (U 2 512 []) (by decide+kernel))
 have e3:2=n26d3.length:=by decide+kernel
 have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
 have q4:L n26T 4 n26d4:=(f4 n26d4 (U 32 102 [0x2f64dcf6]) (by decide+kernel))
 have e4:7=n26d4.length:=by decide+kernel
 have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
 have q5:L n26T 5 n26d5:=(f5 n26d5 (Y n26h 39 64 [0x1dbff16aecd0f62a973f308a719a6397a4ee9d66ffb57f31a51c12628d4ead624495bd11cdd262f444492495aa]) (by decide+kernel))
 have e5:17=n26d5.length:=by decide+kernel
 have f6:=S n26cfg (nx:=n26x5) q5 e5 rfl
 have q6:L n26T 6 n26d6:=(f6 n26d6 (Y n26h 39 64 [0x4fbd99ffff6869f77b92a8ec7c312701b9af856d8ffcfb30f27fffb14ca7053fccb25cffc9f0eefdcb70f27ff9e89273308ee1cf0de2bf05f3000000c0da3affb7e4f8577ab33fff923b13d71744a54b34edc4491315ca449227166ee66e6ae,0x70eef277aa170e7987fe71d3ffff215cac4a9daaf213322a6ddb6dedcaaf677efb2787ffa959fffedffbf]) (by decide+kernel))
 have e6:10=n26d6.length:=by decide+kernel
 have f7:=S n26cfg (nx:=n26x6) q6 e6 rfl
 have q7:L n26T 7 n26d7:=(f7 n26d7 (Y n26h 39 64 [0x12d0341a0d24210840e8d51fa0c5002841a0d2dde9eae509066bb4]) (by decide+kernel))
 exact hh4 n26B q7 (by decide+kernel)
def n27T:=0x3ca03ca03ca03ca
def n27R:=[0,1,2,3]
def n27E:=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n27B:Bp n27T n27R n27E:=by decide+kernel
def n27z0:SD:=[(0x5555,5,[1,2,3],false)]
def n27Z:SD:=n27z0
theorem n27Z_ok:hh0 n27R n27T n27Z:=(show hh0 n27R n27T n27z0 from (zM (m:=0x6420) n0B n0L (by decide+kernel) zNil))
def n27C:=(BC (C 65536 1 2 512 [0x0]))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
theorem n27tp:TabsP true n27R n27T n27t:=mkTabsP (cutsGood n27Z_ok (by decide+kernel)) (by decide+kernel)
theorem n27cfg:Cf n27R n27T n27E n27t 1 6 10 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide+kernel)
def n27d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n27L:Lo n27R n27T 6:=by
 have f5:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 4) rfl rfl
 have q5:L n27T 5 n27d5:=(f5 n27d5 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n27B q5 (by decide+kernel)
def n28T:=0x24ef2ee024ef2ee
def n28R:=[0,1,2,3,4]
def n28E:=[(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,5,21)]
theorem n28B:Bp n28T n28R n28E:=by decide+kernel
def n28z0:SD:=[(0xaaaa5555,7,[1,3,2,0],false),(0xffff00,7,[0,1,3,2],true),(0x5a5a5a5a,6,[4,1,0,3],true),(0xaa55aa55,6,[2,4,0,1],true),(0xff00ff0,6,[4,1,0,2],false),(0x5a5a,5,[0,1,3],true),(0xff00000,5,[0,1,2],false),(0x88888888,3,[3,2,4],false)]
def n28z1:SD:=[(0x50505050,3,[1,3,4],false),(0xaa00aa00,3,[1,2,4],false),(0x5555,3,[1,3,2],true),(0x33003300,3,[0,2,4],false),(0xf000f0,3,[1,0,4],false),(0xf0f,3,[0,1,3],false),(0xff0000,3,[1,0,2],false)]
def n28Z:SD:=(n28z0++n28z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:hh0 n28R n28T n28Z:=(zAppend (show hh0 n28R n28T n28z0 from (zM (m:=0x84628) n5B n5L (by decide+kernel) (zM (m:=0x76843) n5B n5L (by decide+kernel) (zM (m:=0x29746) n27B n27L (by decide+kernel) (zM (m:=0x57287) n21B n21L (by decide+kernel) (zM (m:=0x38947) n27B n27L (by decide+kernel) (zM (m:=0x6253) n0B n0L (by decide+kernel) (zM (m:=0x17652) n0B n0L (by decide+kernel) (zM (m:=0x63411) n4B n4L (by decide+kernel) zNil))))))))) (show hh0 n28R n28T n28z1 from (zM (m:=0x64120) n4B n4L (by decide+kernel) (zM (m:=0x61431) n4B n4L (by decide+kernel) (zM (m:=0x4630) n4B n4L (by decide+kernel) (zM (m:=0x61402) n4B n4L (by decide+kernel) (zM (m:=0x60124) n4B n4L (by decide+kernel) (zM (m:=0x6042) n4B n4L (by decide+kernel) (zM (m:=0x10624) n4B n4L (by decide+kernel) zNil)))))))))
def n28C:=(IC 8 (BC (C 65536 8 8388608 22 [0xb0000140000240000400000700000c0000140000180000])) (BC (C 65536 9 8388608 22 [0x226064248a822401190803201006122008bc0000340000600000])))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[1,2,3,5,6,7,9,12,13,14,15,17,18,19,22,25],[0,4,8,10,11,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t:=mkTabsP (cutsGood n28Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 17 16 16 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide+kernel)
def n28w:=(J (J (J (J (J (V 815) (V 970)) (J (V 628) (V 971))) (V 451)) (J (V 835) (V 556))) (J (J (V 985) (V 651)) (J (J (J (J (V 121) (V 276)) (J (V 615) (V 801))) (V 969)) (V 758))))
def n28h:=(J (V 4) (J (J (J (J (V 10) (V 2)) (V 9)) (V 7)) (J (V 8) (J (J (V 1) (V 3)) (V 37)))))
def n28d5:=F0 (Y n28w 985 1024 [0x2ac53700f38e7ea30bce071ea13c2b259d2d7b98e37ea348ed7b8e837d1a17a6fd4681d83ce39fbe61f53d21ee91c3e84f987ba062d9])
def n28x5:=(B n28d5)
def n28d6:=F0 (Y n28w 985 1024 [0x281e6959ff30af681b8f5185ea7a0bdd03182f73e465af74648daf745b4daf7448cdaf748ed7ba1e86d7ba1dc6d7ba1c26d7ba17a6d7ba1586d7ba13e6d7ba1146d7ba077ee82d9])
def n28x6:=(B n28d6)
def n28d7:=F0 (Y n28w 985 1024 [0xaf74])
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 8:=by
 have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
 have q5:L n28T 5 n28d5:=(f5 n28d5 (Y n28h 37 64 [0x11b3129466656db777b46cc1b01b01a243e4967949ff2307]) (by decide+kernel))
 have e5:17=n28d5.length:=by decide+kernel
 have f6:=S n28cfg (nx:=n28x5) q5 e5 rfl
 have q6:L n28T 6 n28d6:=(f6 n28d6 (Y n28h 37 64 [0x6b6d8eb3a99559bcdddaed17b817ef729448273d807d02e063c2600f2442315700da81e48846629bf070978de0cc0f2442331570db1d6eba36ebaac77d47d7fa6fbb5b77a2fd9a1b6c95b5b8cda3eb7b92595f12f0e4fca79c859cf3198ca4e,0x581b5c5018f345b93b89e5aff07b9264e7967fc121bcd79df29eefdc37976bb93717c2e67db72fedaa75b6db76585b6c75bb45f6cfb01eee99a59b35daef4ab8185f0be60ab82d2aeb9a8280175d75317513f6bed2aa686bb5c94bd6dd6edeb,0x34366d5be0f54b6ebaddd57b621b4f3457dff3d53df64b6db5b666ed4421e48b21f]) (by decide+kernel))
 have e6:20=n28d6.length:=by decide+kernel
 have f7:=S n28cfg (nx:=n28x6) q6 e6 rfl
 have q7:L n28T 7 n28d7:=(f7 n28d7 (U 64 85 [0x4208105108284159308204208165291f61589e0420810008dd6d404169781c]) (by decide+kernel))
 exact hh4 n28B q7 (by decide+kernel)
def n29T:=0x26e026e026e026e
def n29R:=[0,1,2,3]
def n29E:=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n29B:Bp n29T n29R n29E:=by decide+kernel
def n29z0:SD:=[(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[0,2,1],false),(0xc3c3,4,[0,3,1],false),(0xf0f,3,[0,1,3],false),(0x33cc,3,[1,0,2],false)]
def n29Z:SD:=n29z0
set_option maxHeartbeats 0 in
theorem n29Z_ok:hh0 n29R n29T n29Z:=(show hh0 n29R n29T n29z0 from (zM (m:=0x6531) n19B n19L (by decide+kernel) (zM (m:=0x6142) n7B n7L (by decide+kernel) (zM (m:=0x563) n1B n1L (by decide+kernel) (zM (m:=0x3473) n1B n1L (by decide+kernel) (zM (m:=0x4662) n1B n1L (by decide+kernel) (zM (m:=0x6042) n4B n4L (by decide+kernel) (zM (m:=0x3624) n4B n4L (by decide+kernel) zNil))))))))
def n29C:=(BC (C 65536 13 4194304 23 [0x90041240118900452401091002244008300000a00002000006000010000020000000000]))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t:=mkTabsP (cutsGood n29Z_ok (by decide+kernel)) (by decide+kernel)
theorem n29cfg:Cf n29R n29T n29E n29t 13 6 10 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide+kernel)
def n29w:=(J (J (J (V 969) (V 985)) (J (J (V 970) (J (V 225) (V 815))) (V 651))) (J (J (V 451) (V 556)) (J (J (J (J (V 121) (V 159)) (V 385)) (J (J (V 973) (J (V 117) (V 604))) (J (V 971) (J (V 972) (V 365))))) (V 758))))
def n29d2:=F0 (Y n29w 985 1024 [0xf552284d4444])
def n29x2:=(B n29d2)
def n29d3:=F0 (Y n29w 985 1024 [0x7d59291eb31263d2aa41f539e0d76feb997cdf9a3f143d25241a92a664441394a4bcd418ca6ec61ab])
def n29x3:=(B n29d3)
def n29d4:=F0 (Y n29w 985 1024 [0x9784cf9bd17e728dfdadbfa368dfd1a4a5f583617d60c847d4b3307d4b3107d4b2d068bc66777f5d331f52bcc1af8fb1f525e99a3f07d49d506be25ddfd665f5f6a1af498d06bd318d6a4bd332f8fb2f8a8bd3196a48a818faa8bd8cb521ab,0x72485e330bc5e1785c])
def n29x4:=(B n29d4)
def n29d5:=F0 (Y n29w 985 1024 [0x1d7d4beaf9423bbfa998fa9f63ea4ee83ea543d318fa922a0fa90c7d4ab])
def n29x5:=(B n29d5)
def n29d6:=F0 (Y n29w 985 1024 [0x1fa9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 7:=by
 have f2:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 1) rfl rfl
 have q2:L n29T 2 n29d2:=(f2 n29d2 (U 2 512 []) (by decide+kernel))
 have e2:2=n29d2.length:=by decide+kernel
 have f3:=S n29cfg (nx:=n29x2) q2 e2 rfl
 have q3:L n29T 3 n29d3:=(f3 n29d3 (U 16 128 [0xeedd]) (by decide+kernel))
 have e3:15=n29d3.length:=by decide+kernel
 have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
 have q4:L n29T 4 n29d4:=(f4 n29d4 (U 32 102 [0x1005604b00c0c424cb21008101422160012e8a0be4a5644e1058a505401a040505c027de9600021a842026c3003f40001cf6ac2e1350848005435c0]) (by decide+kernel))
 have e4:38=n29d4.length:=by decide+kernel
 have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
 have q5:L n29T 5 n29d5:=(f5 n29d5 (U 64 85 [0x410410410410010010410900850411410410a712a1640000d008209508b2cd0915124c25450411420a50000cd08000008e2400003c0000141043a03a43002,0x784ac50014df000018000083c02141045000018141041044045084bc204404180000449b3c00006990000006020ee085041100000608456200380000000000,0x2cb4508209508228a0030265a36df045101041085c8204404104501c0051d48c700000001a0000001c58857458450010011411450411400410000190020f1080,0x150815c1101]) (by decide+kernel))
 have e5:11=n29d5.length:=by decide+kernel
 have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
 have q6:L n29T 6 n29d6:=(f6 n29d6 (U 32 102 [0x2f0884eb8a410d80d00810082b404413]) (by decide+kernel))
 exact hh4 n29B q6 (by decide+kernel)
def n30T:=0x25e025e025e025e
def n30R:=[0,1,2,3]
def n30E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n30B:Bp n30T n30R n30E:=by decide+kernel
def n30z0:SD:=[(0x3333,4,[0,3,2],false),(0xff,4,[0,1,2],true),(0xf0f,3,[0,1,3],false)]
def n30Z:SD:=n30z0
theorem n30Z_ok:hh0 n30R n30T n30Z:=(show hh0 n30R n30T n30z0 from (zM (m:=0x4602) n1B n1L (by decide+kernel) (zM (m:=0x742) n1B n1L (by decide+kernel) (zM (m:=0x6042) n4B n4L (by decide+kernel) zNil))))
def n30C:=(BC (C 65536 4 2097152 24 [0x48022c000010000000000]))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
theorem n30tp:TabsP true n30R n30T n30t:=mkTabsP (cutsGood n30Z_ok (by decide+kernel)) (by decide+kernel)
theorem n30cfg:Cf n30R n30T n30E n30t 4 6 10 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide+kernel)
def n30d3:=F0 ((U 1024 51 [0x2f6b41c327fc9b428b70c8f]).take 9)
def n30x3:=(B n30d3)
def n30d4:=F0 ((U 1024 51 [0x2f6b428bf2af6b128b8b1c3f26f6a2e2c70c9f]).take 15)
def n30x4:=(B n30d4)
def n30d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n30L:Lo n30R n30T 6:=by
 have f3:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 2) rfl rfl
 have q3:L n30T 3 n30d3:=(f3 n30d3 (U 2 512 []) (by decide+kernel))
 have e3:2=n30d3.length:=by decide+kernel
 have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
 have q4:L n30T 4 n30d4:=(f4 n30d4 (U 8 170 [0x4698155]) (by decide+kernel))
 have e4:3=n30d4.length:=by decide+kernel
 have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
 have q5:L n30T 5 n30d5:=(f5 n30d5 (U 8 170 [0x924000018024952a000]) (by decide+kernel))
 exact hh4 n30B q5 (by decide+kernel)
def n31T:=0x24e024e024e024e
def n31R:=[0,1,2,3]
def n31E:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n31B:Bp n31T n31R n31E:=by decide+kernel
def n31z0:SD:=[(0xff0,5,[0,1,2],false)]
def n31Z:SD:=n31z0
theorem n31Z_ok:hh0 n31R n31T n31Z:=(show hh0 n31R n31T n31z0 from (zM (m:=0x7652) n0B n0L (by decide+kernel) zNil))
def n31C:=(BC (C 65536 1 2 512 [0x0]))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
theorem n31tp:TabsP true n31R n31T n31t:=mkTabsP (cutsGood n31Z_ok (by decide+kernel)) (by decide+kernel)
theorem n31cfg:Cf n31R n31T n31E n31t 1 5 11 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide+kernel)
def n31d4:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n31L:Lo n31R n31T 5:=by
 have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
 have q4:L n31T 4 n31d4:=(f4 n31d4 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n31B q4 (by decide+kernel)
def n32T:=0xe72fe000e72fe
def n32R:=[0,1,2,3,4]
def n32E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n32B:Bp n32T n32R n32E:=by decide+kernel
def n32z0:SD:=[(0xc3c3c3c3,7,[0,1,3,4],false),(0xffff00,7,[0,1,3,2],false),(0xaa55aa55,6,[1,2,0,4],false),(0xf00ff00f,6,[4,0,1,2],true),(0xffff,5,[0,1,2,3],true),(0xf00f,5,[0,1,2],true),(0x33cc00,5,[0,1,2],false),(0xff000,5,[0,1,2],true)]
def n32z1:SD:=[(0x82828282,4,[1,3,4],false),(0x44441111,4,[1,3,2],false),(0xc3c3,4,[0,3,1],true),(0x44444444,3,[3,2,4],false),(0x550055,3,[1,2,4],false),(0x330033,3,[0,2,4],false),(0xf0f,3,[0,1,3],false),(0xff00,3,[1,0,2],true)]
def n32Z:SD:=(n32z0++n32z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:hh0 n32R n32T n32Z:=(zAppend (show hh0 n32R n32T n32z0 from (zM (m:=0x86442) n29B n29L (by decide+kernel) (zM (m:=0x67842) n5B n5L (by decide+kernel) (zM (m:=0x86426) n30B n30L (by decide+kernel) (zM (m:=0x29964) n15B n15L (by decide+kernel) (zM (m:=0x9643) n31B n31L (by decide+kernel) (zM (m:=0x6653) n0B n0L (by decide+kernel) (zM (m:=0x45652) n0B n0L (by decide+kernel) (zM (m:=0x76653) n0B n0L (by decide+kernel) zNil))))))))) (show hh0 n32R n32T n32z1 from (zM (m:=0x65331) n19B n19L (by decide+kernel) (zM (m:=0x34730) n1B n1L (by decide+kernel) (zM (m:=0x5663) n1B n1L (by decide+kernel) (zM (m:=0x63410) n4B n4L (by decide+kernel) (zM (m:=0x60420) n4B n4L (by decide+kernel) (zM (m:=0x60402) n4B n4L (by decide+kernel) (zM (m:=0x6042) n4B n4L (by decide+kernel) (zM (m:=0x1625) n4B n4L (by decide+kernel) zNil))))))))))
def n32C:=(IC 13 (BC (C 65536 13 8388608 22 [0x700000d00001800002c0000500000900001000001c000030000050000040000040000000000])) (BC (C 65536 13 8388608 22 [0xa446814d688440114480340100661200880401104802181002042008264019408011780000])))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[[]],[1,2,3,4,5,6,7,9,12,13,14,17,18,19],[0,8,10,11,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t:=mkTabsP (cutsGood n32Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 26 14 18 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide+kernel)
def n32w:=(J (J (J (V 451) (V 969)) (J (V 556) (V 651))) (J (J (V 758) (J (J (J (V 291) (V 973)) (J (V 970) (V 708))) (J (J (V 974) (V 830)) (J (V 971) (J (V 91) (V 879)))))) (J (V 985) (V 835))))
def n32h:=(J (V 9) (J (J (V 10) (V 50)) (J (J (V 12) (V 11)) (J (J (V 6) (J (J (V 17) (V 5)) (V 3))) (V 13)))))
def n32d4:=F0 (Y n32w 985 1024 [0x3ce4ae3])
def n32x4:=(B n32d4)
def n32d5:=F0 (Y n32w 985 1024 [0x3ce4e8b9ed3abbcd22ddd959baa3374e7cf98f9a45e7799eda57db940cc4e75c95f6e4192739d725b5ce504a5cf694059f79c95e7214e1739c819ee7de7227dcf90225ce69c80bae6eece41ece75c953907a263])
def n32x5:=(B n32d5)
def n32d6:=F0 (Y n32w 985 1024 [0x78066eeecdfbe5f6cbf2f72fc859f31f3ae779d343779d33b4af3940cc4e720c939ce4181739c82dae7390167390451ce7207a39ce40e1739c813ee73901e5ce720f6739014dce720263])
def n32x6:=(B n32d6)
def n32d7:=F0 (Y n32w 985 1024 [0xf390])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 8:=by
 have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
 have q4:L n32T 4 n32d4:=(f4 n32d4 (U 2 512 []) (by decide+kernel))
 have e4:1=n32d4.length:=by decide+kernel
 have f5:=S n32cfg (nx:=n32x4) q4 e4 rfl
 have q5:L n32T 5 n32d5:=(f5 n32d5 (Y n32h 50 64 [0x6fc9f1b42d72f6bd73d726618c55e9af4daa13b0cc9b6af9e13ebabd7af5d9b7e67]) (by decide+kernel))
 have e5:24=n32d5.length:=by decide+kernel
 have f6:=S n32cfg (nx:=n32x5) q5 e5 rfl
 have q6:L n32T 6 n32d6:=(f6 n32d6 (Y n32h 50 64 [0x3e67e1527fbf990bd98b8ece7611c16b58ad60458f29446dc011c8e94541eb6888c7020a460f59444701f77f7e4213f7f61d97b242abbc69ecb53f33fff372b54cccff9ffb2c67797776adb1e86ec9d97bbb58f4d5dfc09ba1c455532fb5d00,0x15aecbb0101e7c87fcac4f9245eed7a9cfbf9cff942a14fb8516b6e9cf4533318f35249f9324f9589107af3f7c0a90ea31e841ec700a5269a2569df225219dcd9092233d02514f25452d337dc0031e3111802b26a1eba888c5c06672531a2a7,0x133f3e7ffcfcffd6b31cb52bc528914372ee1ef11401e7cc34ce6b5fffbdff053c74fea5fffdffffffffc93e4d6bfa69def9ec970ab]) (by decide+kernel))
 have e6:22=n32d6.length:=by decide+kernel
 have f7:=S n32cfg (nx:=n32x6) q6 e6 rfl
 have q7:L n32T 7 n32d7:=(f7 n32d7 (U 64 85 [0xc15030dcbc30c3b280dbb8381dae64510000dab43082aa589ea6485f9e3]) (by decide+kernel))
 exact hh4 n32B q7 (by decide+kernel)
def n33T:=0x2adcfa002adcfa
def n33R:=[0,1,2,3,4]
def n33E:=[(0,0,1),(1,8,10),(2,0,4),(3,1,9),(4,4,20)]
theorem n33B:Bp n33T n33R n33E:=by decide+kernel
def n33z0:SD:=[(0xaaaa5555,7,[2,1,3,0],false),(0xffff00,7,[0,2,1,3],true),(0xffff,5,[0,3,2,1],true),(0x3c3c,5,[0,1,3],true),(0xa0a00505,5,[0,1,3],false),(0xaa5500,5,[0,1,2],true),(0xcc3300,5,[0,1,2],false),(0x88881111,4,[0,3,2],false)]
def n33z1:SD:=[(0xf00f00,4,[1,0,2],false),(0xa0a0a0a0,3,[3,1,4],false),(0xc0c0c0c,3,[0,3,4],false),(0x30303030,3,[3,0,4],false),(0xcc00cc,3,[0,2,4],false),(0x3333,3,[2,0,3],false),(0xf0f,3,[0,3,1],true)]
def n33Z:SD:=(n33z0++n33z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:hh0 n33R n33T n33Z:=(zAppend (show hh0 n33R n33T n33z0 from (zM (m:=0x86248) n6B n6L (by decide+kernel) (zM (m:=0x98463) n6B n6L (by decide+kernel) (zM (m:=0x4683) n31B n31L (by decide+kernel) (zM (m:=0x6543) n0B n0L (by decide+kernel) (zM (m:=0x26252) n0B n0L (by decide+kernel) (zM (m:=0x32653) n0B n0L (by decide+kernel) (zM (m:=0x45642) n0B n0L (by decide+kernel) (zM (m:=0x34733) n1B n1L (by decide+kernel) zNil))))))))) (show hh0 n33R n33T n33z1 from (zM (m:=0x67625) n1B n1L (by decide+kernel) (zM (m:=0x63141) n4B n4L (by decide+kernel) (zM (m:=0x64012) n4B n4L (by decide+kernel) (zM (m:=0x63105) n4B n4L (by decide+kernel) (zM (m:=0x60412) n4B n4L (by decide+kernel) (zM (m:=0x6204) n4B n4L (by decide+kernel) (zM (m:=0x4063) n4B n4L (by decide+kernel) zNil)))))))))
def n33C:=(IC 10 (BC (C 65536 10 8388608 22 [0x280000480000800000e000018000028000040000060000040000000000])) (BC (C 65536 10 8388608 22 [0x480320100662200cc24018808035910041e00001a0000300000580000])))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[]],[1,3,4,5,6,7,10,11,12,14,15,17,19,21],[0,2,8,9,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t:=mkTabsP (cutsGood n33Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 20 14 18 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide+kernel)
def n33w:=(J (J (V 985) (J (V 451) (V 556))) (J (J (V 651) (V 758)) (J (J (J (V 970) (J (V 971) (V 973))) (V 969)) (V 835))))
def n33h:=(J (V 8) (J (V 11) (J (J (J (J (V 13) (V 19)) (J (V 18) (V 2))) (V 9)) (J (J (V 12) (V 10)) (V 52)))))
def n33d5:=F0 (Y n33w 985 1024 [0x7143cc3e2e67f1433f8919fc04a53e65d13f64530fd30783f4c1c0f9cec8afd393325fa72658bf4e620bf4e4b997ee49497e947c17e94b687a17e9c3f4e47417e9c8a72fd3911c5fb62191145f391125f3a0610fd398107e9c9183e721e41d4,0x3e9978d7e9ced97e99281fb6509fb5c89f])
def n33x5:=(B n33d5)
def n33d6:=F0 (Y n33w 985 1024 [0x7803ce3773e7f3e33f9799fc84be61ed8814fd33409fa66730fd3a0615fa72648bf4e4c097e9c96d2fd392585fa7248cbf4e48a17e9c8f42fd391dc5fa72384bf4e45e97e9c8ac2fd3913e5fa72228bf4e43c97e9c8752fd390b65fa7214c])
def n33x6:=(B n33d6)
def n33d7:=F0 (Y n33w 985 1024 [0xfa72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 8:=by
 have f5:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 4) rfl rfl
 have q5:L n33T 5 n33d5:=(f5 n33d5 (Y n33h 52 64 [0x8204a50280486c354add9d774170925510a]) (by decide+kernel))
 have e5:32=n33d5.length:=by decide+kernel
 have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
 have q6:L n33T 6 n33d6:=(f6 n33d6 (Y n33h 52 64 [0x14d5568fb5994ba850e8c84a2f1978b102d6562c01f82c7265578b9161a2b6cf9ec3b16d6e3f2eeaaa9eb76ea96a9743c4f14f5fc4f3fd157d6f5387e99cb2eeb758c339763fdddd87f6371b776b69977675bdc5fbdce98df756f1b65dee997,0x937556e74eae76b0f2aafeb73beb9f9fa513c528ea6907dabfcaaa7fb65bc0b5ac8565cef7dc28f73ddbdbed962a0e13c8121765abe03834be977d9e19d98fa0838e55f82e1b51f556d7bce8bead8ac3e2b7549bb7556d2e237aa2dda399d53,0x561881c192eb80dd54ad54eab6474e8e3333963f816649fd7bb400c69d4adb17d555293d18e3fc1ff24deb89e04207e39af23bd9f0975c0b147434b554df926398f4a7d0140]) (by decide+kernel))
 have e6:26=n33d6.length:=by decide+kernel
 have f7:=S n33cfg (nx:=n33x6) q6 e6 rfl
 have q7:L n33T 7 n33d7:=(f7 n33d7 (U 64 85 [0x814c2095b426d8ae7094b02797aa575a082092002856a64819a237dc9a2]) (by decide+kernel))
 exact hh4 n33B q7 (by decide+kernel)
def n34T:=0x2edcfe002edcfe
def n34R:=[0,1,2,3,4]
def n34E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n34B:Bp n34T n34R n34E:=by decide+kernel
def n34z0:SD:=[(0xffff00,7,[0,2,3,1],true),(0xa5a5a5a5,6,[4,0,3,1],false),(0xaaaa5555,6,[3,1,2,0],true),(0xcccc3333,6,[2,0,1,3],false),(0xf00ff00f,6,[4,0,1,2],true),(0xff00ff,5,[1,2,0,4],true),(0xaa0055,5,[0,1,2],true),(0xaa5500,5,[0,1,2],true)]
def n34z1:SD:=[(0xf0f0f0f,4,[1,0,4,3],false),(0x44441111,4,[1,3,2],false),(0x30033003,4,[0,4,2],false),(0xa500a5,4,[0,4,1],true),(0xa0a0a0a0,3,[3,1,4],false),(0x550055,3,[1,2,4],false),(0x30303030,3,[3,0,4],false),(0x3333,3,[2,0,3],false)]
def n34z2:SD:=[(0xff0000,3,[0,1,2],false)]
def n34Z:SD:=(n34z0++(n34z1++n34z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:hh0 n34R n34T n34Z:=(zAppend (show hh0 n34R n34T n34z0 from (zM (m:=0x76583) n9B n9L (by decide+kernel) (zM (m:=0x36595) n24B n24L (by decide+kernel) (zM (m:=0x92649) n15B n15L (by decide+kernel) (zM (m:=0x68264) n30B n30L (by decide+kernel) (zM (m:=0x29964) n24B n24L (by decide+kernel) (zM (m:=0x90436) n31B n31L (by decide+kernel) (zM (m:=0x30653) n0B n0L (by decide+kernel) (zM (m:=0x32653) n0B n0L (by decide+kernel) zNil))))))))) (zAppend (show hh0 n34R n34T n34z1 from (zM (m:=0x68024) n16B n16L (by decide+kernel) (zM (m:=0x34730) n1B n1L (by decide+kernel) (zM (m:=0x46602) n1B n1L (by decide+kernel) (zM (m:=0x50363) n1B n1L (by decide+kernel) (zM (m:=0x63141) n4B n4L (by decide+kernel) (zM (m:=0x60420) n4B n4L (by decide+kernel) (zM (m:=0x63105) n4B n4L (by decide+kernel) (zM (m:=0x6204) n4B n4L (by decide+kernel) zNil))))))))) (show hh0 n34R n34T n34z2 from (zM (m:=0x10642) n4B n4L (by decide+kernel) zNil))))
def n34C:=(IC 12 (BC (C 65536 12 8388608 22 [0xd00001800002c0000500000900001000001c000030000040000060000040000000000])) (BC (C 65536 13 16777216 21 [0x28a62010046010069010042210065010061090066110065290041010062800000780000700000])))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,14,15,17,18,19,21],[0,8,9,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t:=mkTabsP (cutsGood n34Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 25 16 16 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide+kernel)
def n34w:=(J (J (J (J (J (V 225) (V 973)) (V 451)) (V 556)) (J (J (J (J (V 852) (V 720)) (V 615)) (J (J (J (V 172) (V 972)) (J (V 815) (V 974))) (V 971))) (V 985))) (J (J (V 651) (V 758)) (J (J (J (J (V 581) (J (V 879) (V 137))) (V 970)) (V 969)) (V 835))))
def n34h:=(J (V 12) (J (J (V 11) (V 62)) (J (V 10) (J (J (J (V 4) (J (V 16) (V 8))) (J (V 14) (J (J (V 26) (V 27)) (J (V 15) (V 6))))) (V 13)))))
def n34d3:=F0 (Y n34w 985 1024 [0x8549d7afe61a4ac0bf3c6d70e63])
def n34x3:=(B n34d3)
def n34d4:=F0 (Y n34w 985 1024 [0x1f678d29fb20e5856233b1193f4fd8b5ec95839fa631d3f9860e4fd275e05854ebd0c02af980c77ccc62be])
def n34x4:=(B n34d4)
def n34d5:=F0 (Y n34w 985 1024 [0x1a75ed89a74daf43d7a634daf4c63a4d1d3210d17e98cc6bf4c3ab5fa61cbafd88cfd329fb50ed05047a82f0eaa9d7a65aa64fdaf657a4380bf48055fa6411dafc3d3293f0f4c8c77e9949f32079c3aeba640bdafd3293f4c00b7afd3282be,0x1eaa994f994bba5fa63b1afd31d1d7f12d0f81e])
def n34x5:=(B n34d5)
def n34d6:=F0 (Y n34w 985 1024 [0x7d3297c06d5bbed48fc3e7da1d543e43acaf6295ed898ebd33a6d7a6527e990869fa63e5a2fd3219ed7e990c0ebf4c85b75fa64229afd320eed7e993f4c805fa64193afd32055fa640f3afd32075d7e9902de])
def n34x6:=(B n34d6)
def n34d7:=F0 (Y n34w 985 1024 [0x1f4c8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 8:=by
 have f3:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 2) rfl rfl
 have q3:L n34T 3 n34d3:=(f3 n34d3 (U 2 512 []) (by decide+kernel))
 have e3:4=n34d3.length:=by decide+kernel
 have f4:=S n34cfg (nx:=n34x3) q3 e3 rfl
 have q4:L n34T 4 n34d4:=(f4 n34d4 (U 32 102 [0xd651b66f8ce173a]) (by decide+kernel))
 have e4:13=n34d4.length:=by decide+kernel
 have f5:=S n34cfg (nx:=n34x4) q4 e4 rfl
 have q5:L n34T 5 n34d5:=(f5 n34d5 (Y n34h 62 64 [0x29db4ecb66361f77ee49192b17bf49011e481f9c4563a95434d84960489b14b963bfe4928d2ee7ddcf9b9f46c95f1527cf92f5b782924925273dbc34957bdcb6e1da66b6d9bb4e9c5adb3762d62d16b83de7eb365a]) (by decide+kernel))
 have e5:37=n34d5.length:=by decide+kernel
 have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
 have q6:L n34T 6 n34d6:=(f6 n34d6 (Y n34h 62 64 [0xc957d27be6cb55f2499acb56d14edd68adf9aef924a542775a2b057c91d73e493b5f7206896cf031e25e8066f03494cf78b8a006b3bac790ed1cf787019527558ad2dbb495cb649a4bd7cafedfb8475a2575fcf5d73fcdedc39d73fe5f4a2d9,0xf83e1df5fcfff7bdf7acbfff63d7ee0afd6c72d8d968d7edead3b18bad15987bc4b501f9d18511cde0f78720743a07b863441a67feffdb3e7fdcf7f8f96c65b2fd965b1600fde2201dc8cf78b9a013acfce00bbd9c40c7cbbf8ddece3ef1534,0xf953b1fbc9ded05d5de8a5d70879700c61e57f2effff7bd765fffb2eed76c764cc7a61ee75b6fdaeebaceeb8bdf33ae0200636d8f5d7fff19dee2eb9244cb34df6b2fd933262db6cb6cb395702be6717e70031df4c2ef4745bd52800c317bef,0x3e9d3beb77b393b66bf71586b]) (by decide+kernel))
 have e6:25=n34d6.length:=by decide+kernel
 have f7:=S n34cfg (nx:=n34x6) q6 e6 rfl
 have q7:L n34T 7 n34d7:=(f7 n34d7 (U 64 85 [0x43c4759c28103b44082be611bb0481caa5104ba411aac4041a6385f7b19e2]) (by decide+kernel))
 exact hh4 n34B q7 (by decide+kernel)
def n35T:=0x2dcfe0002dcfe
def n35R:=[0,1,2,3,4]
def n35E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n35B:Bp n35T n35R n35E:=by decide+kernel
def n35z0:SD:=[(0xffff00,7,[1,0,2,3],false)]
def n35Z:SD:=n35z0
set_option maxHeartbeats 0 in
theorem n35Z_ok:hh0 n35R n35T n35Z:=(show hh0 n35R n35T n35z0 from (zM (m:=0x89625) n3B n3L (by decide+kernel) zNil))
def n35C:=(BC (C 65536 1 2 512 [0x0]))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,14,15,17],[0,8,9,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t:=mkTabsP (cutsGood n35Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 1 13 19 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide+kernel)
def n35d6:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 7:=by
 have f6:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 5) rfl rfl
 have q6:L n35T 6 n35d6:=(f6 n35d6 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n35B q6 (by decide+kernel)
def n36T:=0x2ae02ae02ae02ae
def n36R:=[0,1,2,3]
def n36E:=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n36B:Bp n36T n36R n36E:=by decide+kernel
def n36z0:SD:=[(0xf0f,3,[0,1,3],false)]
def n36Z:SD:=n36z0
theorem n36Z_ok:hh0 n36R n36T n36Z:=(show hh0 n36R n36T n36z0 from (zM (m:=0x6042) n4B n4L (by decide+kernel) zNil))
def n36C:=(BC (C 65536 1 2 512 [0x0]))
def n36X:=cutIndex n36Z n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
theorem n36tp:TabsP true n36R n36T n36t:=mkTabsP (cutsGood n36Z_ok (by decide+kernel)) (by decide+kernel)
theorem n36cfg:Cf n36R n36T n36E n36t 1 6 10 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide+kernel)
def n36d4:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n36L:Lo n36R n36T 5:=by
 have f4:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 3) rfl rfl
 have q4:L n36T 4 n36d4:=(f4 n36d4 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n36B q4 (by decide+kernel)
def n37T:=0xebafe000ebafe
def n37R:=[0,1,2,3,4]
def n37E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n37B:Bp n37T n37R n37E:=by decide+kernel
def n37z0:SD:=[(0xf00ff00f,6,[4,1,0,2],true),(0xf0ff0f0,5,[2,1,0,3],true),(0x555500,5,[1,2,3],false),(0x48484848,4,[0,3,4],false),(0x3030c0c,4,[0,1,3],false),(0x5555,3,[2,1,3],false),(0x330033,3,[0,2,4],false)]
def n37Z:SD:=n37z0
set_option maxHeartbeats 0 in
theorem n37Z_ok:hh0 n37R n37T n37Z:=(show hh0 n37R n37T n37z0 from (zM (m:=0x29946) n24B n24L (by decide+kernel) (zM (m:=0x29346) n36B n36L (by decide+kernel) (zM (m:=0x76520) n0B n0L (by decide+kernel) (zM (m:=0x65312) n19B n19L (by decide+kernel) (zM (m:=0x56042) n19B n19L (by decide+kernel) (zM (m:=0x6240) n4B n4L (by decide+kernel) (zM (m:=0x60402) n4B n4L (by decide+kernel) zNil))))))))
def n37C:=(BC (C 65536 7 4194304 23 [0x300000a00002000006000010000020000000000]))
def n37X:=cutIndex n37Z n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[]],[1,2,3,4,5,6,7,9,11,12,13,15,17,18,19],[0,8,10,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t:=mkTabsP (cutsGood n37Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 7 15 17 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide+kernel)
def n37d6:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 7:=by
 have f6:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 5) rfl rfl
 have q6:L n37T 6 n37d6:=(f6 n37d6 (U 8 170 [0x124ac3741ae9b6da6792492492492492]) (by decide+kernel))
 exact hh4 n37B q6 (by decide+kernel)
def n38T:=0xa72fa000a72fa
def n38R:=[0,1,2,3,4]
def n38E:=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
theorem n38B:Bp n38T n38R n38E:=by decide+kernel
def n38z0:SD:=[(0xc3c3c3c3,7,[0,1,3,4],false)]
def n38Z:SD:=n38z0
set_option maxHeartbeats 0 in
theorem n38Z_ok:hh0 n38R n38T n38Z:=(show hh0 n38R n38T n38z0 from (zM (m:=0x86442) n29B n29L (by decide+kernel) zNil))
def n38C:=(BC (C 65536 1 2 512 [0x0]))
def n38X:=cutIndex n38Z n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[1,3,4,5,6,7,9,12,13,14,17,19],[0,2,8,10,11,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t:=mkTabsP (cutsGood n38Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 1 12 20 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide+kernel)
def n38d6:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 7:=by
 have f6:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 5) rfl rfl
 have q6:L n38T 6 n38d6:=(f6 n38d6 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n38B q6 (by decide+kernel)
def n39T:=0x2ebfae002ebfae
def n39R:=[0,1,2,3,4]
def n39E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,7,23)]
theorem n39B:Bp n39T n39R n39E:=by decide+kernel
def n39z0:SD:=[(0xf0f0f0f0,5,[0,3,1,4],false),(0x44884488,4,[0,2,4],false),(0x5050505,3,[1,3,4],false),(0x5555,3,[2,1,3],true),(0x3030303,3,[0,3,4],false),(0x30303030,3,[0,3,4],false),(0xff0000,3,[0,1,2],false)]
def n39Z:SD:=n39z0
set_option maxHeartbeats 0 in
theorem n39Z_ok:hh0 n39R n39T n39Z:=(show hh0 n39R n39T n39z0 from (zM (m:=0x84162) n36B n36L (by decide+kernel) (zM (m:=0x63512) n19B n19L (by decide+kernel) (zM (m:=0x64020) n4B n4L (by decide+kernel) (zM (m:=0x6250) n4B n4L (by decide+kernel) (zM (m:=0x64002) n4B n4L (by decide+kernel) (zM (m:=0x64102) n4B n4L (by decide+kernel) (zM (m:=0x10642) n4B n4L (by decide+kernel) zNil))))))))
def n39C:=(BC (C 65536 7 4194304 23 [0x300000a00002000006000010000020000000000]))
def n39X:=cutIndex n39Z n39C
def n39t:Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[[]],[1,2,3,5,7,8,9,10,11,12,13,15,17,18,19,21],[0,4,6,14,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n39tp:TabsP true n39R n39T n39t:=mkTabsP (cutsGood n39Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n39cfg:Cf n39R n39T n39E n39t 7 16 16 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide+kernel)
def n39d5:=F0 ((U 1024 51 [0x343bda2c7c9c3]).take 5)
def n39x5:=(B n39d5)
def n39d6:=F0 ((U 1024 51 [0x343bda8b8b1c3]).take 5)
set_option maxHeartbeats 0 in
theorem n39L:Lo n39R n39T 7:=by
 have f5:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 4) rfl rfl
 have q5:L n39T 5 n39d5:=(f5 n39d5 (U 8 170 [0x864922]) (by decide+kernel))
 have e5:1=n39d5.length:=by decide+kernel
 have f6:=S n39cfg (nx:=n39x5) q5 e5 rfl
 have q6:L n39T 6 n39d6:=(f6 n39d6 (U 16 128 [0x366354545454346464144044743232621245544214]) (by decide+kernel))
 exact hh4 n39B q6 (by decide+kernel)
def n40T:=0x188018801880188
def n40R:=[0,1,2,3]
def n40E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n40B:Bp n40T n40R n40E:=by decide+kernel
def n40z0:SD:=[(0xf0f,5,[0,1,3],false)]
def n40Z:SD:=n40z0
theorem n40Z_ok:hh0 n40R n40T n40Z:=(show hh0 n40R n40T n40z0 from (zM (m:=0x6042) n0B n0L (by decide+kernel) zNil))
def n40C:=(BC (C 65536 1 2 512 [0x0]))
def n40X:=cutIndex n40Z n40C
def n40t:Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
theorem n40tp:TabsP true n40R n40T n40t:=mkTabsP (cutsGood n40Z_ok (by decide+kernel)) (by decide+kernel)
theorem n40cfg:Cf n40R n40T n40E n40t 1 3 13 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide+kernel)
def n40d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n40L:Lo n40R n40T 6:=by
 have f5:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 4) rfl rfl
 have q5:L n40T 5 n40d5:=(f5 n40d5 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n40B q5 (by decide+kernel)
def n41T:=0x7ae07ae07ae07ae
def n41R:=[0,1,2,3]
def n41E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n41B:Bp n41T n41R n41E:=by decide+kernel
def n41z0:SD:=[(0xf0f,5,[0,1,3],true)]
def n41Z:SD:=n41z0
theorem n41Z_ok:hh0 n41R n41T n41Z:=(show hh0 n41R n41T n41z0 from (zM (m:=0x6053) n0B n0L (by decide+kernel) zNil))
def n41C:=(BC (C 65536 1 2 512 [0x0]))
def n41X:=cutIndex n41Z n41C
def n41t:Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[]],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
theorem n41tp:TabsP true n41R n41T n41t:=mkTabsP (cutsGood n41Z_ok (by decide+kernel)) (by decide+kernel)
theorem n41cfg:Cf n41R n41T n41E n41t 1 8 8 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide+kernel)
def n41d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n41L:Lo n41R n41T 6:=by
 have f5:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 4) rfl rfl
 have q5:L n41T 5 n41d5:=(f5 n41d5 (U 2 512 [0x0]) (by decide+kernel))
 exact hh4 n41B q5 (by decide+kernel)
def n42T:=0x2de02de02de02de
def n42R:=[0,1,2,3]
def n42E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n42B:Bp n42T n42R n42E:=by decide+kernel
def n42z0:SD:=[(0x3333,4,[0,3,2],false),(0xff,4,[0,2,1],true),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,1,3],false)]
def n42Z:SD:=n42z0
theorem n42Z_ok:hh0 n42R n42T n42Z:=(show hh0 n42R n42T n42z0 from (zM (m:=0x4602) n1B n1L (by decide+kernel) (zM (m:=0x463) n7B n7L (by decide+kernel) (zM (m:=0x6341) n4B n4L (by decide+kernel) (zM (m:=0x6042) n4B n4L (by decide+kernel) zNil)))))
def n42C:=(BC (C 65536 4 2097152 24 [0xc00004000010000000000]))
def n42X:=cutIndex n42Z n42C
def n42t:Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
theorem n42tp:TabsP true n42R n42T n42t:=mkTabsP (cutsGood n42Z_ok (by decide+kernel)) (by decide+kernel)
theorem n42cfg:Cf n42R n42T n42E n42t 4 7 9 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide+kernel)
def n42d4:=F0 ((U 1024 51 [0x2f6a2e2c70c9f]).take 5)
def n42x4:=(B n42d4)
def n42d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n42L:Lo n42R n42T 6:=by
 have f4:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 3) rfl rfl
 have q4:L n42T 4 n42d4:=(f4 n42d4 (U 4 256 [0x2]) (by decide+kernel))
 have e4:1=n42d4.length:=by decide+kernel
 have f5:=S n42cfg (nx:=n42x4) q4 e4 rfl
 have q5:L n42T 5 n42d5:=(f5 n42d5 (U 8 170 [0x2490000000092544c0000]) (by decide+kernel))
 exact hh4 n42B q5 (by decide+kernel)
def n43T:=0x22e022e022e022e
def n43R:=[0,1,2,3]
def n43E:=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n43B:Bp n43T n43R n43E:=by decide+kernel
def n43z0:SD:=[(0xaaaa,4,[1,2,3],false),(0x6666,4,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false)]
def n43Z:SD:=n43z0
theorem n43Z_ok:hh0 n43R n43T n43Z:=(show hh0 n43R n43T n43z0 from (zM (m:=0x6531) n19B n19L (by decide+kernel) (zM (m:=0x6532) n19B n19L (by decide+kernel) (zM (m:=0x6042) n4B n4L (by decide+kernel) (zM (m:=0x642) n4B n4L (by decide+kernel) zNil)))))
def n43C:=(BC (C 65536 4 2097152 24 [0xc00004000010000000000]))
def n43X:=cutIndex n43Z n43C
def n43t:Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
theorem n43tp:TabsP true n43R n43T n43t:=mkTabsP (cutsGood n43Z_ok (by decide+kernel)) (by decide+kernel)
theorem n43cfg:Cf n43R n43T n43E n43t 4 5 11 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide+kernel)
def n43d2:=F0 ((U 1024 51 [0x2f6384c6]).take 3)
def n43x2:=(B n43d2)
def n43d3:=F0 ((U 1024 51 [0xbdad0a2ce1f26f68b1c331bc9bda8b384ac]).take 14)
def n43x3:=(B n43d3)
def n43d4:=F0 ((U 1024 51 [0x33ebdbccbdad0a2e2c70fc9bda8b8b0e1f26f6a2e2c70cac]).take 19)
def n43x4:=(B n43d4)
def n43d5:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n43L:Lo n43R n43T 6:=by
 have f2:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 1) rfl rfl
 have q2:L n43T 2 n43d2:=(f2 n43d2 (U 2 512 []) (by decide+kernel))
 have e2:1=n43d2.length:=by decide+kernel
 have f3:=S n43cfg (nx:=n43x2) q2 e2 rfl
 have q3:L n43T 3 n43d3:=(f3 n43d3 (U 8 170 [0x2c]) (by decide+kernel))
 have e3:3=n43d3.length:=by decide+kernel
 have f4:=S n43cfg (nx:=n43x3) q3 e3 rfl
 have q4:L n43T 4 n43d4:=(f4 n43d4 (U 16 128 [0x2836794600410]) (by decide+kernel))
 have e4:4=n43d4.length:=by decide+kernel
 have f5:=S n43cfg (nx:=n43x4) q4 e4 rfl
 have q5:L n43T 5 n43d5:=(f5 n43d5 (U 16 128 [0x327238a3246200000000050000]) (by decide+kernel))
 exact hh4 n43B q5 (by decide+kernel)
def n44T:=0x2ea02ea02ea02ea
def n44R:=[0,1,2,3]
def n44E:=[(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem n44B:Bp n44T n44R n44E:=by decide+kernel
def n44Z:SD:=[]
theorem n44Z_ok:hh0 n44R n44T n44Z:=zNil
def n44C:=(BC [])
def n44X:=cutIndex n44Z n44C
def n44t:Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
theorem n44tp:TabsP true n44R n44T n44t:=mkTabsP (cutsGood n44Z_ok (by decide+kernel)) (by decide+kernel)
theorem n44cfg:Cf n44R n44T n44E n44t 0 6 10 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide+kernel)
def n44d4:=F0 ((U 1024 51 [0xbda8b8b1c3]).take 4)
theorem n44L:Lo n44R n44T 5:=by
 have f4:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 3) rfl rfl
 have q4:L n44T 4 n44d4:=(f4 n44d4 (U 2 512 []) (by decide+kernel))
 exact hh4 n44B q4 (by decide+kernel)
def n45T:=0xa0e000c0a4e7f4c
def n45R:=[0,1,2,3,4,5]
def n45E:=[(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,1,17),(5,6,38)]
theorem n45B:Bp n45T n45R n45E:=by decide+kernel
def n45z0:SD:=[(0xf0f0f0ff0f0f0f0,9,[2,4,3,0,1],false),(0xc3c3c3c3c3c3c3c3,8,[4,3,0,5,1],false),(0xf0ff0f00f0ff0f0,8,[1,0,3,5,2],false),(0x6666666666666666,8,[4,0,3,2,5],false),(0xcccc3333cccc3333,8,[0,3,2,1,5],false),(0xffff00000000ffff,8,[3,1,0,4,2],false),(0xaaaaaaaa55555555,8,[4,3,1,0,2],false),(0xffffffff,8,[1,3,0,4,2],false)]
def n45z1:SD:=[(0xffff0000ffff00,8,[1,0,3,2,5],false),(0xff00ffff00ff00,8,[3,0,1,4,2],false),(0x33cc33cc33cc33cc,8,[4,1,0,5,2],false),(0xaaaaaaaaaaaaaaaa,7,[3,4,1,5,2],false),(0xcccccccccccccccc,7,[3,4,0,5,2],false),(0xffff0000ffff,7,[1,0,3,2,5],false),(0x3333cccc3333cccc,7,[1,3,0,5,2],false),(0x5a5a5a5a5a5a5a5a,7,[5,3,1,4,0],true)]
def n45z2:SD:=[(0xa0a0a0aa0a0a0a0,7,[4,1,3,2],false),(0xc3c3c3c3,7,[3,4,0,1],false),(0xf0ff0f0,7,[1,3,2,0],true),(0xf0f00000000f0f0,7,[1,3,2,0],true),(0xf00ff00f,7,[1,0,4,2],false),(0x8282828241414141,7,[3,1,4,0],false),(0xc0c0303c0c03030,7,[0,2,3,1],false),(0xf00f00000000f00f,7,[1,0,4,2],false)]
def n45z3:SD:=[(0xf00f00f00f000,7,[0,1,3,2],false),(0xf000ff000f000,7,[1,0,4,2],false),(0xcc003300cc00330,7,[0,1,5,2],false),(0xaa550000aa55,7,[1,0,2,5],false),(0x2211884422118844,7,[1,0,5,2],false),(0x55aa000055aa00,7,[1,0,2,5],false),(0xc30000c3c30000c3,6,[0,1,5,3],false),(0x30c30c0030c30c0,6,[5,0,1,2],true)]
def n45z4:SD:=[(0x4242424242424242,6,[0,3,5,4],false),(0xc003c003c003c003,6,[0,1,5,4],false),(0xff000000ff000,6,[5,0,1,2],true),(0x8888888822222222,6,[1,4,3,2],false),(0xa0a0a0a05050505,6,[0,4,3,1],true),(0xc0c0c0c03030303,6,[1,3,4,0],true),(0x8888888844444444,6,[2,4,3,0],true),(0x1144228811442288,6,[2,0,5,1],false)]
def n45z5:SD:=[(0xcc00cc00cc00cc0,6,[0,4,2,5],false),(0x3c003c003c003c0,6,[0,4,1,5],false),(0xcccc3333,6,[0,2,1,3],true),(0x5050050550500505,6,[1,3,2,5],false),(0x666666660000,6,[3,0,2,4],false),(0xaa55aa550000,6,[1,0,2,4],false),(0x4444111144441111,6,[1,2,3,5],false),(0x6600006666000066,6,[0,5,3,2],false)]
def n45z6:SD:=[(0x4444222244442222,6,[0,2,3,5],false),(0xaaaa0000aaaa,5,[1,3,2,5],false),(0xcc00cc00cc00cc00,5,[0,4,2,5],false),(0x4848484848484848,5,[0,4,3,5],true),(0x4444888844448888,5,[2,0,5,3],false),(0xcccccccc0000,5,[2,0,4,3],false),(0x9900990099009900,5,[0,4,2,5],false),(0x3300cc003300cc00,5,[0,1,2,5],false)]
def n45z7:SD:=[(0xff0000000000ff,5,[1,0,4,2],false),(0xa5a50000a5a5,5,[1,3,0,5],false),(0x55550000aaaa,5,[1,3,2,0],false),(0xcc33cc33,5,[0,4,2,1],false),(0x33cc33cc,5,[0,1,2,4],true),(0xff0000ff,5,[0,3,2,1],false),(0xffff00,5,[0,1,2,3],true),(0x55550000aaaa00,5,[0,1,3,2],false)]
def n45z8:SD:=[(0xa0a0000a0a0,5,[1,2,3],false),(0xc000c00c000c000,5,[0,2,4],false),(0x6060606,5,[0,3,4],true),(0x5050a0a0,5,[0,1,3],false),(0x66006600660066,4,[0,4,5,2],false),(0x5a005a005a005a,4,[0,4,5,1],true),(0x2002200220022002,4,[2,5,4],false),(0x4040040440400404,4,[2,3,5],false)]
def n45z9:SD:=[(0x202020220202020,4,[2,3,4],false),(0x404010104040101,4,[1,5,3],false),(0x4040101040401010,4,[1,3,5],false),(0xa000a00a000a000,4,[2,1,4],false),(0x444400001111,4,[1,2,3],false),(0x888800002222,4,[1,2,3],false),(0xa00a0000a00a,4,[1,5,2],false),(0xa00aa00a,4,[1,4,2],false)]
def n45z10:SD:=[(0x202020201010101,4,[0,3,4],false),(0x808080804040404,4,[0,4,3],true),(0x2200220011001100,4,[0,2,4],false),(0x8800880044004400,4,[0,2,4],false),(0xc00c0000c00c000,4,[0,5,2],false),(0x884400008844,4,[0,2,5],false),(0xcc000000cc00000,4,[0,5,2],false),(0x11221122,4,[0,2,4],false)]
def n45z11:SD:=[(0x30033003,4,[2,0,4],false),(0xc0cc0c0,4,[0,3,2],true),(0xa0500000a050,4,[0,1,5],false),(0x50a050a,4,[0,1,4],true),(0xa050a050,4,[0,4,1],false),(0xc0c03030,4,[1,0,3],false),(0xc3000000c30000,4,[0,5,1],false),(0xc300c3,4,[0,4,1],false)]
def n45z12:SD:=[(0xf00f000,4,[0,1,2],true),(0xaa55,4,[0,2,1],true),(0xc3c30000,4,[0,3,1],false),(0xf00f,4,[1,0,2],true),(0xff00000,4,[0,1,2],false),(0x2200220022002200,3,[2,4,5],false),(0x22222222,3,[2,4,3],true),(0x50500000505,3,[1,3,5],false)]
def n45z13:SD:=[(0xa0a00000a0a,3,[1,3,5],false),(0x5050505,3,[1,3,4],false),(0x50505050,3,[1,3,4],false),(0xaaaa,3,[2,1,3],true),(0x300030003000300,3,[0,4,5],false),(0xc000c000c000c00,3,[0,4,5],false),(0x3030303,3,[0,4,3],true),(0xcc00cc00,3,[2,0,4],false)]
def n45z14:SD:=[(0xcccc0000,3,[2,0,3],false),(0xf0f0,3,[0,1,3],true),(0xff0000,3,[1,0,2],false),(0x228800002288,3,[2,1,5],false),(0xaa0000aa00,3,[2,1,3],true),(0xc0003000c000300,3,[0,1,5],false),(0xf00000f00000000,3,[0,3,1],true)]
def n45Z:SD:=(((n45z0++(n45z1++n45z2))++((n45z3++n45z4)++(n45z5++n45z6)))++(((n45z7++n45z8)++(n45z9++n45z10))++((n45z11++n45z12)++(n45z13++n45z14))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok:hh0 n45R n45T n45Z:=(zAppend (zAppend (zAppend (show hh0 n45R n45T n45z0 from (zM (m:=0x2473b9) n11B n11L (by decide+kernel) (zM (m:=0x824aa6) n12B n12L (by decide+kernel) (zM (m:=0x8b7a34) n13B n13L (by decide+kernel) (zM (m:=0xa26845) n17B n17L (by decide+kernel) (zM (m:=0xa95692) n22B n22L (by decide+kernel) (zM (m:=0x882a46) n23B n23L (by decide+kernel) (zM (m:=0x835a78) n26B n26L (by decide+kernel) (zM (m:=0x84a26) n28B n28L (by decide+kernel) zNil))))))))) (zAppend (show hh0 n45R n45T n45z1 from (zM (m:=0xa76824) n32B n32L (by decide+kernel) (zM (m:=0x382a64) n33B n33L (by decide+kernel) (zM (m:=0x835a46) n34B n34L (by decide+kernel) (zM (m:=0x842a61) n35B n35L (by decide+kernel) (zM (m:=0x853a16) n37B n37L (by decide+kernel) (zM (m:=0xa06824) n38B n38L (by decide+kernel) (zM (m:=0x834a26) n38B n38L (by decide+kernel) (zM (m:=0x285b6a) n39B n39L (by decide+kernel) zNil))))))))) (show hh0 n45R n45T n45z2 from (zM (m:=0x927841) n3B n3L (by decide+kernel) (zM (m:=0x42886) n5B n5L (by decide+kernel) (zM (m:=0x64738) n5B n5L (by decide+kernel) (zM (m:=0x664738) n5B n5L (by decide+kernel) (zM (m:=0x68824) n6B n6L (by decide+kernel) (zM (m:=0x873448) n8B n8L (by decide+kernel) (zM (m:=0x497592) n8B n8L (by decide+kernel) (zM (m:=0x668824) n6B n6L (by decide+kernel) zNil))))))))))) (zAppend (zAppend (show hh0 n45R n45T n45z3 from (zM (m:=0x697842) n6B n6L (by decide+kernel) (zM (m:=0x968824) n6B n6L (by decide+kernel) (zM (m:=0x659852) n20B n20L (by decide+kernel) (zM (m:=0x804624) n29B n29L (by decide+kernel) (zM (m:=0x634824) n29B n29L (by decide+kernel) (zM (m:=0x854624) n29B n29L (by decide+kernel) (zM (m:=0x699552) n40B n40L (by decide+kernel) (zM (m:=0x287964) n15B n15L (by decide+kernel) zNil))))))))) (show hh0 n45R n45T n45z4 from (zM (m:=0x695332) n41B n41L (by decide+kernel) (zM (m:=0x695552) n40B n40L (by decide+kernel) (zM (m:=0x289964) n15B n15L (by decide+kernel) (zM (m:=0x347831) n42B n42L (by decide+kernel) (zM (m:=0x247082) n25B n25L (by decide+kernel) (zM (m:=0x265028) n25B n25L (by decide+kernel) (zM (m:=0x957219) n24B n24L (by decide+kernel) (zM (m:=0x648395) n24B n24L (by decide+kernel) zNil)))))))))) (zAppend (show hh0 n45R n45T n45z5 from (zM (m:=0x857612) n30B n30L (by decide+kernel) (zM (m:=0x857662) n30B n30L (by decide+kernel) (zM (m:=0x78572) n21B n21L (by decide+kernel) (zM (m:=0x864620) n43B n43L (by decide+kernel) (zM (m:=0x893654) n43B n43L (by decide+kernel) (zM (m:=0x894624) n43B n43L (by decide+kernel) (zM (m:=0x826420) n14B n14L (by decide+kernel) (zM (m:=0x466823) n14B n14L (by decide+kernel) zNil))))))))) (show hh0 n45R n45T n45z6 from (zM (m:=0x826423) n14B n14L (by decide+kernel) (zM (m:=0x804621) n31B n31L (by decide+kernel) (zM (m:=0x851612) n31B n31L (by decide+kernel) (zM (m:=0x957213) n36B n36L (by decide+kernel) (zM (m:=0x648315) n36B n36L (by decide+kernel) (zM (m:=0x678315) n36B n36L (by decide+kernel) (zM (m:=0x851622) n31B n31L (by decide+kernel) (zM (m:=0x851642) n31B n31L (by decide+kernel) zNil)))))))))))) (zAppend (zAppend (zAppend (show hh0 n45R n45T n45z7 from (zM (m:=0x660824) n44B n44L (by decide+kernel) (zM (m:=0x804626) n31B n31L (by decide+kernel) (zM (m:=0x804629) n31B n31L (by decide+kernel) (zM (m:=0x59692) n31B n31L (by decide+kernel) (zM (m:=0x94752) n31B n31L (by decide+kernel) (zM (m:=0x55692) n31B n31L (by decide+kernel) (zM (m:=0x98752) n31B n31L (by decide+kernel) (zM (m:=0x367842) n44B n44L (by decide+kernel) zNil))))))))) (show hh0 n45R n45T n45z8 from (zM (m:=0x406521) n0B n0L (by decide+kernel) (zM (m:=0x561413) n0B n0L (by decide+kernel) (zM (m:=0x65032) n0B n0L (by decide+kernel) (zM (m:=0x26143) n0B n0L (by decide+kernel) (zM (m:=0x640823) n16B n16L (by decide+kernel) (zM (m:=0x750283) n16B n16L (by decide+kernel) (zM (m:=0x473301) n1B n1L (by decide+kernel) (zM (m:=0x635310) n19B n19L (by decide+kernel) zNil)))))))))) (zAppend (show hh0 n45R n45T n45z9 from (zM (m:=0x275301) n1B n1L (by decide+kernel) (zM (m:=0x426020) n1B n1L (by decide+kernel) (zM (m:=0x624120) n7B n7L (by decide+kernel) (zM (m:=0x271341) n1B n1L (by decide+kernel) (zM (m:=0x307430) n1B n1L (by decide+kernel) (zM (m:=0x307431) n1B n1L (by decide+kernel) (zM (m:=0x406621) n1B n1L (by decide+kernel) (zM (m:=0x46621) n2B n2L (by decide+kernel) zNil))))))))) (show hh0 n45R n45T n45z10 from (zM (m:=0x275002) n1B n1L (by decide+kernel) (zM (m:=0x247012) n7B n7L (by decide+kernel) (zM (m:=0x361403) n1B n1L (by decide+kernel) (zM (m:=0x361413) n1B n1L (by decide+kernel) (zM (m:=0x471612) n1B n1L (by decide+kernel) (zM (m:=0x603513) n19B n19L (by decide+kernel) (zM (m:=0x417612) n1B n1L (by decide+kernel) (zM (m:=0x62403) n1B n1L (by decide+kernel) zNil))))))))))) (zAppend (zAppend (show hh0 n45R n45T n45z11 from (zM (m:=0x62205) n1B n1L (by decide+kernel) (zM (m:=0x65712) n1B n1L (by decide+kernel) (zM (m:=0x602142) n7B n7L (by decide+kernel) (zM (m:=0x72043) n1B n1L (by decide+kernel) (zM (m:=0x43173) n1B n1L (by decide+kernel) (zM (m:=0x37134) n1B n1L (by decide+kernel) (zM (m:=0x410662) n1B n1L (by decide+kernel) (zM (m:=0x50773) n1B n1L (by decide+kernel) zNil))))))))) (show hh0 n45R n45T n45z12 from (zM (m:=0x71653) n1B n1L (by decide+kernel) (zM (m:=0x3563) n1B n1L (by decide+kernel) (zM (m:=0x14662) n1B n1L (by decide+kernel) (zM (m:=0x6635) n1B n1L (by decide+kernel) (zM (m:=0x17652) n1B n1L (by decide+kernel) (zM (m:=0x651301) n4B n4L (by decide+kernel) (zM (m:=0x56201) n4B n4L (by decide+kernel) (zM (m:=0x604020) n4B n4L (by decide+kernel) zNil)))))))))) (zAppend (show hh0 n45R n45T n45z13 from (zM (m:=0x604021) n4B n4L (by decide+kernel) (zM (m:=0x64020) n4B n4L (by decide+kernel) (zM (m:=0x64120) n4B n4L (by decide+kernel) (zM (m:=0x6251) n4B n4L (by decide+kernel) (zM (m:=0x651002) n4B n4L (by decide+kernel) (zM (m:=0x651012) n4B n4L (by decide+kernel) (zM (m:=0x56003) n4B n4L (by decide+kernel) (zM (m:=0x61315) n4B n4L (by decide+kernel) zNil))))))))) (show hh0 n45R n45T n45z14 from (zM (m:=0x16315) n4B n4L (by decide+kernel) (zM (m:=0x6152) n4B n4L (by decide+kernel) (zM (m:=0x10624) n4B n4L (by decide+kernel) (zM (m:=0x604351) n4B n4L (by decide+kernel) (zM (m:=0x706251) n4B n4L (by decide+kernel) (zM (m:=0x651052) n4B n4L (by decide+kernel) (zM (m:=0x155063) n4B n4L (by decide+kernel) zNil))))))))))))
def n45C:=(IC 144 (IC 72 (IC 36 (IC 18 (IC 9 (BC (C 16777216 9 2147483648 16 [0x60000000a0000001200000020000000380000006000000080000000c00000000000000])) (BC (C 16777216 9 4294967296 16 [0xb8000000b0000000a8000000a00000009800000090000000880000008000000078000000]))) (IC 9 (BC (C 16777216 9 8589934592 15 [0x1000000007c0000003c0000001d0000000e00000006c00000034000000190000000c0000000])) (BC (C 16777216 9 8589934592 15 [0x148000000a00000004e00000026000000128000000900000004600000022000000108000000])))) (IC 18 (IC 9 (BC (C 16777216 9 8589934592 15 [0x1a0000000cc000000600000002f000000170000000b4000000580000002b000000150000000])) (BC (C 16777216 9 8589934592 15 [0x1e8000000f0000000760000003a0000001c8000000e00000006e000000360000001a8000000]))) (IC 9 (BC (C 16777216 9 17179869184 15 [0x2300000008a00000022000000086000000210000000820000002000000007e0000001f0000000])) (BC (C 16777216 9 17179869184 15 [0x2780000009c000000268000000980000002580000009400000024800000090000000238000000]))))) (IC 36 (IC 18 (IC 9 (BC (C 16777216 9 17179869184 15 [0x2c0000000ae0000002b0000000aa0000002a0000000a6000000290000000a2000000280000000])) (BC (C 16777216 9 17179869184 15 [0x308000000c00000002f8000000bc0000002e8000000b80000002d8000000b40000002c8000000]))) (IC 9 (BC (C 16777216 9 17179869184 15 [0x350000000d2000000340000000ce000000330000000ca000000320000000c6000000310000000])) (BC (C 16777216 9 17179869184 15 [0x398000000e4000000388000000e0000000378000000dc000000368000000d8000000358000000])))) (IC 18 (IC 9 (BC (C 16777216 9 17179869184 15 [0x390000450e40001103900008a0e4000220390000420e400010fb0000000ea0000003a0000000])) (BC (C 16777216 9 1073741824 17 [0x39000060e400008f9000022e40000879000020e40001af900006ae400011b9000047]))) (IC 9 (BC (C 16777216 9 4294967296 16 [0x19000022d90000200900008b390000670100004739000066390000653900006439000061])) (BC (C 16777216 9 8589934592 15 [0xd900004420800033144000229b200004491000062ac8000235640000883200008c19000045])))))) (IC 72 (IC 36 (IC 18 (IC 9 (BC (C 16777216 9 4294967296 16 [0x810000683a008866310000233a0065883a0061883a0088233a0021888900006869000060])) (BC (C 16777216 9 8589934592 15 [0x3a00618ac88000210e8008e2ae20000843a00218ab8800020a840001980200004401000040]))) (IC 9 (BC (C 16777216 9 8589934592 15 [0x3a0017461d003a22b64000109b200008e490000861d0045335c400010c7400cb148900006a])) (BC (C 16777216 9 17179869184 15 [0xa100006422400018c010000804c4000198890000463a40001997100006112400019219000040])))) (IC 18 (IC 9 (BC (C 16777216 9 8589934592 15 [0x590000899480002088400019c420000cad9000066c4800033244000111b20000ca91000068])) (BC (C 16777216 9 4294967296 16 [0x3a00546141000040490000623a007722a100006151000065510000215100008289000064]))) (IC 9 (BC (C 16777216 9 8589934592 15 [0x410000691d000bb248400010c820000d0a100006b408000352440001188200008611000080])) (BC (C 16777216 9 17179869184 15 [0x6a00204284400008851000022144000118310000621240001844900006000802891c0200a147]))))) (IC 36 (IC 18 (IC 9 (BC (C 16777216 9 17179869184 15 [0x5100002386400008c6a0017643a40000895a0022465e4000105710000403a400008179000040])) (BC (C 16777216 9 4294967296 16 [0x8a00616a0200354002005422790000478200536382001168820070436a00604251000066]))) (IC 9 (BC (C 16777216 9 17179869184 15 [0x9200684462400010a71000047128019188520040213a4000194c90000673a400011c8a006a63])) (BC (C 16777216 9 17179869184 15 [0x520082218240001180200228042400019dd10000640c400018431000066368019598da005065])))) (IC 18 (IC 9 (BC (C 16777216 9 4294967296 16 [0x2900006551000020e1000020e1000022310000474100004152003661c9000068b9000061])) (BC (C 16777216 9 8589934592 15 [0xea00506525000bb272400019b92000084ea002022b1003210a64000101720000d64a008e62]))) (IC 9 (BC (C 16777216 9 17179869184 15 [0x4a006282a8400011c4200416036d51959892004668128018998533940210e801ae20ea006665])) (BC (C 16777216 9 4294967296 16 [0x5358812243416069eb546566990000622a00546572009520da0071203200476642004169])))))))
def n45X:=cutIndex n45Z n45C
def n45t:Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[2,3,6,8,9,10,11,12,13,14,17,18,19,22,25,27,34,35,49,50,51,57,59],[0,1,4,5,7,15,16,20,21,23,24,26,28,29,30,31,32,33,38,39,40,41,42,43,44,45,46,48,53,54,55,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp:TabsP true n45R n45T n45t:=mkTabsP (cutsGood n45Z_ok (by decide+kernel)) (by decide+kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg:Cf n45R n45T n45E n45t 288 23 32 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide+kernel)
def n45w:=(J (J (J (V 651) (J (J (J (J (J (J (J (J (V 916) (V 794)) (J (V 396) (V 102))) (J (J (V 748) (V 782)) (V 704))) (V 96)) (V 937)) (J (J (V 385) (V 201)) (V 498))) (J (J (J (J (J (V 528) (J (V 320) (V 416))) (J (V 631) (J (V 41) (V 511)))) (J (J (J (V 647) (V 563)) (J (V 798) (V 145))) (V 47))) (V 414)) (V 961))) (J (J (J (V 815) (J (J (J (V 306) (V 880)) (J (V 402) (V 879))) (V 951))) (V 975)) (V 969)))) (J (V 758) (J (J (V 971) (J (J (J (J (V 462) (J (V 238) (J (V 667) (V 967)))) (J (J (J (V 143) (V 83)) (J (V 638) (V 837))) (J (J (V 869) (V 138)) (J (V 615) (V 577))))) (J (J (J (J (J (V 645) (V 7)) (J (V 448) (V 22))) (J (J (V 600) (V 112)) (J (V 43) (V 58)))) (J (J (J (V 443) (V 515)) (J (V 633) (V 857))) (J (J (V 151) (V 626)) (J (V 208) (V 921))))) (J (J (J (J (V 465) (V 793)) (J (V 104) (V 283))) (J (J (V 167) (V 408)) (J (V 411) (V 207)))) (V 928)))) (J (J (J (V 708) (J (V 431) (V 543))) (J (J (V 912) (J (J (V 425) (V 751)) (V 123))) (V 663))) (J (J (V 948) (J (J (V 828) (V 287)) (J (V 280) (V 688)))) (V 643))))) (V 451)))) (J (J (V 835) (V 905)) (J (J (J (J (J (J (V 842) (J (J (J (V 873) (V 746)) (V 76)) (J (V 313) (V 172)))) (J (V 955) (J (V 365) (V 896)))) (J (J (J (V 904) (J (J (V 347) (V 133)) (J (V 761) (V 374)))) (J (J (J (V 300) (V 843)) (J (J (V 3) (V 122)) (J (V 26) (V 894)))) (J (J (J (V 784) (V 885)) (J (V 206) (V 137))) (J (J (V 234) (V 427)) (J (V 855) (V 480)))))) (J (J (J (J (J (V 186) (V 435)) (J (V 968) (V 438))) (J (J (V 447) (V 918)) (J (V 521) (V 911)))) (V 780)) (J (V 839) (V 159))))) (J (J (J (J (V 909) (J (J (J (V 890) (V 682)) (V 32)) (V 433))) (J (J (V 956) (V 801)) (J (J (V 380) (V 388)) (J (V 962) (V 532))))) (J (V 121) (J (J (J (V 131) (J (V 117) (V 418))) (V 291)) (V 887)))) (V 974))) (V 556)) (J (J (J (J (J (J (J (V 720) (V 509)) (J (J (V 56) (V 457)) (J (V 657) (V 189)))) (J (J (J (V 225) (V 685)) (J (J (V 69) (V 415)) (J (V 814) (V 915)))) (J (J (J (V 559) (V 743)) (J (V 923) (V 267))) (J (J (V 371) (V 514)) (J (V 575) (V 754)))))) (J (V 518) (J (J (J (J (V 779) (V 548)) (J (V 553) (V 943))) (J (J (V 261) (V 595)) (J (V 914) (V 91)))) (J (J (J (V 734) (V 251)) (V 934)) (V 550))))) (V 973)) (J (V 972) (J (J (J (J (V 244) (V 616)) (V 755)) (V 976)) (J (J (V 725) (J (J (V 377) (V 804)) (V 276))) (J (J (J (V 628) (J (V 935) (V 429))) (J (J (V 840) (V 506)) (J (V 926) (V 524)))) (V 830)))))) (J (V 970) (V 985))))))
def n45h_6:=(J (J (J (J (J (J (V 86) (J (V 481) (V 476))) (V 59)) (J (J (V 99) (V 220)) (J (V 464) (J (V 478) (V 472))))) (J (J (V 104) (V 100)) (J (J (V 98) (V 102)) (J (J (V 63) (V 108)) (V 95))))) (J (J (J (J (V 463) (V 93)) (J (V 226) (J (V 471) (V 466)))) (J (J (V 101) (J (V 469) (J (V 483) (V 267)))) (J (J (J (V 107) (V 489)) (J (V 486) (V 219))) (V 461)))) (J (J (J (V 105) (V 462)) (J (J (J (V 492) (V 70)) (V 94)) (J (V 468) (V 465)))) (V 458)))) (J (J (J (J (V 460) (J (V 183) (J (J (V 58) (V 76)) (V 171)))) (J (J (V 77) (J (V 215) (J (V 250) (V 477)))) (V 57))) (J (J (V 106) (V 459)) (J (J (V 103) (V 56)) (J (J (J (V 484) (V 473)) (V 467)) (J (J (V 74) (V 470)) (J (V 475) (V 474))))))) (V 494)))
def n45g_6:=(IB 18 (IB 9 (IB 4 (IL [(106,106),(57,57),(100,100),(104,104)]) (IL [(59,59),(106,57),(57,106),(101,101),(106,104)])) (IB 4 (IL [(93,100),(56,56),(57,100),(100,57)]) (IL [(95,95),(86,86),(104,106),(106,56),(57,104)]))) (IB 9 (IB 4 (IL [(105,105),(104,57),(95,106),(106,105)]) (IL [(104,103),(220,106),(56,57),(105,106),(103,104)])) (IB 4 (IL [(106,100),(100,93),(56,95),(106,95)]) (IL [(93,93),(100,106),(106,220),(76,106),(106,76)]))))
def n45h_7:=(J (J (J (V 1181) (J (J (J (V 1081) (J (J (V 1113) (J (V 1135) (V 1126))) (J (J (J (V 1166) (V 182)) (J (V 1167) (V 1165))) (V 1118)))) (V 1076)) (J (J (J (V 103) (J (V 101) (V 1103))) (V 1083)) (J (J (J (J (V 1138) (J (V 168) (V 88))) (V 1105)) (J (J (V 1125) (V 1132)) (J (J (V 214) (V 69)) (J (V 1168) (V 1162))))) (V 1082))))) (J (J (V 1073) (J (J (V 1084) (J (V 1094) (J (V 86) (J (V 78) (J (V 1149) (V 1154)))))) (J (J (V 1090) (J (V 94) (V 63))) (J (V 59) (J (J (J (V 152) (V 1176)) (V 143)) (V 184)))))) (V 1071))) (J (J (J (J (J (J (V 93) (J (V 1114) (J (J (V 1172) (V 1152)) (V 1130)))) (J (J (V 99) (V 1108)) (J (V 1106) (V 1109)))) (J (V 57) (J (V 1087) (J (V 1110) (J (V 1139) (V 1144)))))) (V 1072)) (J (J (J (J (J (J (V 1133) (J (V 223) (V 1157))) (V 1107)) (V 1089)) (J (J (V 1101) (J (V 1128) (J (V 1174) (V 1160)))) (J (V 1112) (V 58)))) (J (J (V 104) (J (J (V 79) (V 1127)) (V 140))) (V 1079))) (J (J (J (V 1088) (J (V 1100) (J (V 1120) (V 1129)))) (J (J (J (V 158) (J (V 1153) (V 1150))) (J (V 1121) (V 191))) (V 1086))) (J (V 106) (V 1080))))) (J (J (J (V 1074) (J (J (V 56) (J (J (J (V 1155) (V 21)) (J (V 1169) (V 1145))) (V 1104))) (J (V 1085) (J (V 68) (J (V 1117) (V 1124)))))) (J (V 1075) (J (J (J (J (J (V 1179) (V 1171)) (J (V 1140) (V 1175))) (V 250)) (J (V 105) (J (V 181) (V 1123)))) (J (J (V 1097) (V 96)) (J (J (J (V 1146) (V 1163)) (J (V 62) (V 219))) (V 1099)))))) (J (J (J (J (J (V 171) (V 1102)) (V 100)) (J (J (J (V 133) (V 65)) (J (J (V 226) (V 1143)) (V 1119))) (J (V 77) (J (J (V 1156) (V 1137)) (J (V 1151) (V 1142)))))) (J (J (J (V 98) (V 1098)) (J (V 1096) (J (J (V 1131) (J (V 75) (V 1173))) (V 102)))) (J (J (V 74) (V 1093)) (J (J (J (V 1147) (V 1134)) (J (V 66) (J (V 1159) (V 32)))) (J (V 1116) (V 1111)))))) (J (J (V 1078) (J (J (V 1095) (J (V 40) (J (V 1141) (J (V 1148) (V 1161))))) (J (V 1092) (J (V 1115) (V 183))))) (J (J (J (V 95) (J (J (J (V 195) (V 1158)) (V 138)) (V 1122))) (J (V 1091) (J (J (V 1136) (J (V 70) (V 1164))) (V 76)))) (V 1077)))))))
def n45g_7:=(IB 55 (IB 27 (IB 13 (IB 6 (IL [(57,57),(100,100),(106,106),(100,57),(57,100),(57,106)]) (IB 3 (IL [(93,93),(106,57),(100,106)]) (IL [(106,100),(100,93),(93,100),(59,59)]))) (IB 7 (IB 3 (IL [(56,56),(93,57),(57,93)]) (IL [(106,93),(93,106),(106,56),(56,106)])) (IB 3 (IL [(100,59),(106,59),(59,106)]) (IL [(104,104),(59,100),(56,57),(106,95)])))) (IB 14 (IB 7 (IB 3 (IL [(95,106),(57,59),(57,56)]) (IL [(59,93),(59,57),(100,56),(95,95)])) (IB 3 (IL [(93,95),(57,104),(93,59)]) (IL [(56,100),(101,100),(104,57),(106,104)]))) (IB 7 (IB 3 (IL [(86,86),(100,101),(95,93)]) (IL [(104,106),(95,57),(56,95),(95,56)])) (IB 3 (IL [(102,100),(95,100),(59,95)]) (IL [(57,102),(101,101),(57,86),(93,56)]))))) (IB 27 (IB 13 (IB 6 (IL [(57,95),(86,57),(101,57),(95,59),(100,102),(57,101)]) (IB 3 (IL [(56,93),(86,100),(56,59)]) (IL [(105,106),(102,57),(100,86),(104,100)]))) (IB 7 (IB 3 (IL [(105,105),(59,56),(106,105)]) (IL [(101,106),(86,106),(58,100),(100,95)])) (IB 3 (IL [(106,101),(63,63),(100,63)]) (IL [(100,104),(100,58),(102,102),(59,86)])))) (IB 14 (IB 7 (IB 3 (IL [(57,105),(93,104),(94,93)]) (IL [(93,94),(104,56),(56,104),(106,102)])) (IB 3 (IL [(63,106),(86,95),(93,86)]) (IL [(77,106),(104,93),(106,63),(105,57)]))) (IB 7 (IB 3 (IL [(102,106),(106,96),(57,96)]) (IL [(106,77),(63,100),(95,86),(100,105)])) (IB 3 (IL [(59,101),(63,93),(98,98)]) (IL [(96,106),(86,93),(98,106),(106,133)]))))))
def n45h_8:=(J (J (J (J (J (J (J (J (V 2533) (V 2532)) (V 105)) (J (J (V 2535) (V 74)) (J (V 2525) (J (V 2567) (V 32))))) (V 2489)) (J (J (V 2494) (J (J (J (V 2563) (V 2566)) (V 68)) (V 103))) (J (J (J (J (V 2565) (V 123)) (J (V 2570) (V 129))) (J (J (V 2580) (V 2582)) (V 2539))) (J (V 2511) (V 2514))))) (J (J (J (V 59) (J (V 94) (J (J (V 2555) (V 2561)) (J (V 2581) (J (V 2583) (V 2588)))))) (J (J (V 104) (V 2512)) (V 93))) (J (J (J (J (J (V 2562) (V 2578)) (V 2518)) (J (V 2529) (V 2524))) (J (J (J (V 34) (V 2556)) (V 58)) (V 2508))) (J (J (V 2510) (J (V 140) (J (V 2550) (V 2542)))) (J (V 2505) (J (V 86) (J (V 99) (V 2576)))))))) (J (J (J (J (J (V 95) (V 2509)) (J (J (J (J (V 143) (V 2591)) (V 2559)) (V 2531)) (V 2502))) (J (J (J (V 10) (J (J (V 2594) (V 65)) (V 2560))) (J (J (V 184) (V 2549)) (J (J (V 181) (V 36)) (V 2546)))) (V 2493))) (J (J (J (V 2504) (J (V 21) (J (V 2552) (V 2551)))) (J (V 96) (V 2507))) (J (J (J (V 2522) (V 2530)) (V 2500)) (J (V 2503) (J (J (V 2568) (V 2548)) (V 2526)))))) (V 2595))) (J (J (J (J (V 2487) (J (J (V 2498) (J (J (V 2564) (V 2553)) (V 2519))) (J (J (J (V 2543) (J (V 2573) (V 29))) (V 2523)) (V 2501)))) (J (J (J (J (V 102) (J (V 78) (V 2554))) (J (V 2527) (J (V 11) (V 7)))) (V 2492)) (V 2488))) (V 2485)) (J (J (J (J (V 2491) (J (J (J (J (V 2577) (V 2592)) (V 12)) (V 101)) (J (J (J (V 2572) (V 2571)) (V 2541)) (V 40)))) (J (V 106) (V 100))) (J (J (J (J (J (J (V 2586) (V 8)) (V 133)) (J (V 2547) (V 152))) (V 2497)) (J (J (J (V 76) (J (V 37) (V 2575))) (V 2521)) (V 2495))) (J (J (J (J (V 191) (V 2545)) (V 2520)) (J (J (J (V 5) (V 2569)) (V 77)) (V 2515))) (J (V 63) (J (J (J (V 2579) (V 2584)) (V 31)) (V 2517)))))) (J (J (J (J (V 2499) (V 2496)) (J (J (J (J (V 2593) (V 2)) (V 14)) (V 2516)) (J (J (V 2534) (V 2538)) (J (V 2528) (J (V 2587) (V 2557)))))) (V 2486)) (J (J (V 2490) (J (J (V 98) (J (V 2536) (J (V 2585) (V 2590)))) (J (J (J (V 62) (V 2544)) (V 2537)) (V 2513)))) (J (V 57) (J (J (J (J (V 171) (V 2558)) (V 2540)) (V 2506)) (V 56))))))))
def n45g_8:=(IB 55 (IB 27 (IB 13 (IB 6 (IL [(57,57),(59,59),(100,100),(106,106),(57,100),(100,57)]) (IB 3 (IL [(93,93),(56,56),(57,106)]) (IL [(106,57),(59,100),(100,59),(106,59)]))) (IB 7 (IB 3 (IL [(59,57),(100,58),(93,57)]) (IL [(106,56),(56,106),(57,93),(57,59)])) (IB 3 (IL [(59,106),(56,57),(100,56)]) (IL [(57,56),(100,93),(93,59),(56,59)])))) (IB 14 (IB 7 (IB 3 (IL [(100,106),(106,100),(59,56)]) (IL [(59,93),(56,100),(93,100),(58,100)])) (IB 3 (IL [(58,57),(93,56),(93,106)]) (IL [(59,95),(100,101),(106,93),(56,95)]))) (IB 7 (IB 3 (IL [(101,100),(95,59),(56,93)]) (IL [(57,58),(95,56),(104,104),(95,95)])) (IB 3 (IL [(21,57),(93,95),(57,104)]) (IL [(95,93),(95,106),(58,58),(56,21)]))))) (IB 27 (IB 13 (IB 6 (IL [(106,104),(95,57),(104,106),(58,59),(58,95),(86,86)]) (IB 3 (IL [(106,95),(57,95),(104,57)]) (IL [(58,56),(95,100),(101,101),(106,58)]))) (IB 7 (IB 3 (IL [(95,58),(8,57),(57,21)]) (IL [(58,106),(58,93),(106,21),(100,95)])) (IB 3 (IL [(21,56),(21,106),(57,8)]) (IL [(56,58),(57,102),(59,58),(57,86)])))) (IB 14 (IB 7 (IB 3 (IL [(86,57),(95,40),(21,21)]) (IL [(93,58),(106,40),(59,86),(57,101)])) (IB 3 (IL [(94,93),(56,104),(93,94)]) (IL [(100,104),(40,100),(102,57),(101,57)]))) (IB 7 (IB 3 (IL [(40,57),(106,14),(104,100)]) (IL [(86,59),(40,56),(40,93),(59,14)])) (IB 3 (IL [(104,56),(56,40),(102,100)]) (IL [(14,57),(93,104),(86,100),(59,101)]))))))
def n45h_9:=(J (V 1245) (J (J (J (J (J (J (V 12) (V 1203)) (J (J (V 3) (V 0)) (V 4))) (J (V 10) (V 1190))) (J (J (J (V 1192) (V 1193)) (V 1187)) (V 57))) (J (J (V 1183) (J (J (J (V 1200) (V 1218)) (V 1197)) (J (V 1202) (V 1195)))) (J (J (J (J (V 2) (J (V 1234) (V 1235))) (V 31)) (J (J (J (V 1236) (V 1208)) (J (V 123) (V 1215))) (J (J (V 1230) (V 1231)) (J (V 121) (V 1244))))) (J (V 59) (V 40))))) (J (J (J (J (V 1182) (J (J (V 32) (V 7)) (V 1196))) (J (J (J (V 1210) (V 1206)) (J (J (V 1211) (V 1239)) (J (V 1233) (V 1240)))) (J (J (J (V 1219) (V 191)) (V 30)) (J (V 5) (V 1212))))) (J (J (J (V 14) (J (J (V 1216) (V 1224)) (V 1199))) (V 58)) (J (V 1184) (V 56)))) (J (J (J (J (J (V 37) (V 1194)) (J (V 34) (J (V 1209) (V 1225)))) (J (J (J (V 36) (V 129)) (J (V 1198) (V 1220))) (V 1186))) (J (V 1185) (J (J (V 1191) (V 29)) (J (V 1188) (V 1201))))) (J (J (J (J (J (V 1) (V 6)) (J (V 1213) (V 1214))) (J (J (V 1207) (V 1204)) (J (V 1226) (V 1217)))) (J (J (J (V 1228) (V 1205)) (V 11)) (V 1189))) (J (V 8) (V 21)))))))
def n45g_9:=(IB 31 (IB 15 (IB 7 (IB 3 (IL [(21,21),(56,21),(57,57)]) (IL [(57,8),(21,56),(56,10),(8,57)])) (IB 4 (IL [(59,59),(57,21),(10,10),(10,56)]) (IL [(56,56),(8,8),(14,14),(58,58)]))) (IB 8 (IB 4 (IL [(59,21),(21,57),(40,10),(10,40)]) (IL [(14,4),(57,10),(59,10),(10,59)])) (IB 4 (IL [(21,59),(59,14),(10,58),(10,57)]) (IL [(21,8),(58,14),(4,4),(57,14)])))) (IB 16 (IB 8 (IB 4 (IL [(11,11),(58,10),(21,14),(59,56)]) (IL [(21,58),(4,14),(14,59),(56,59)])) (IB 4 (IL [(12,12),(14,58),(58,57),(58,56)]) (IL [(58,21),(8,21),(14,57),(57,58)]))) (IB 8 (IB 4 (IL [(40,56),(57,56),(56,58),(21,10)]) (IL [(58,8),(59,11),(21,12),(21,40)])) (IB 4 (IL [(10,8),(14,10),(59,8),(59,12)]) (IL [(56,40),(56,57),(8,10),(57,59)])))))
def n45d3:=F0 (Y n45w 985 1024 [0x7dacc3c7a9adb9ed6162a3])
def n45x3:=(B n45d3)
def n45d4:=F0 (Y n45w 985 1024 [0x745ed616e68bdaf34f9d619370f1937f6b78c9b8f1ea726fed75037e1f6b311e3f3e20ba8fb93a935b72fb5859f72058921387dac2d94e2056ba802ff9105859ebdaf34debdaf0a3cbb7b59bdad1ea3fdad71e3d453780b75132a3])
def n45x4:=(B n45d4)
def n45d5_0:=F0 (Y n45w 985 1024 [0xdf3d0ba808fc05ff09769fa8f371af6b31f6b47351616e795ed68acf8885e69be2217851fa66bdacc85f8e6882d1ea3cfb5ae478fc6882ea1ae4ea4537af6ba908f5ed75328fb18e5c7545c75229d13791ca6d46f23aa8cc73b18e538562a3,0xbd7b5d484ca708bed6cc53845f098117f80634681b4402dcf2876b6791dad94df405ba11e07630b9016e311dadb2944f8e32394da8f94585a1315b858b0be7917dad9e464e311cc35378be53a0de4729d13023fc2394c08fc2b70a0565caf6,0x26b8205e80b30cd4542466b93968cd44a4f78a75229c27280b74208ffe7588e53287e140acb95ed662878f51e50a864c83f0e4ea4530d7fc8845859e7d9fcff3caf6bc28f25dbdacc7dad1ea3e68c8e344cd3dc84d8dd62173ed6b91e3d453,0x1a02dc1bbe80b722cfb3473dafbe17a09597ac1f22f43c9fe3519313344cd3decf46d3db07f3ddb05e8a0ebd0e3fd36350bd1933dcd45439bad42f7dad7a3c7a86b93ac99ae4a8486a2a193])
def n45d5_1:=F0 (Y n45w 985 1024 [0x1d17b59b443c7a8fd10e709d15186fd10e709dc9d48a7cb93a914e95b972752298cffe44a2c2cf71af6b3516e7fcc76a17a3205b9f45b9ffc4df4bb7b59afb5a3d47d1616247d0bd1789aebf7d161661be8b0b5a6fa11ea5767d08f89a2ff84,0x5fa0c40ca6e2fc77e8bdad1ea7295902c49ca326e2a30f866fed7cf89370be8bdaea06fca326f93a939a2f6ba8577f94edb27523e1276317c3f7f849e7999c4339279db18b3523273e8bea8fa2fa935b73ace320ce33ed667191e3f3f4eb206,0x7dac2dceb119370f727a4fd0317b940ac67192ecbb93cf4039cbdca5c8c9fa8d4dfdade464dc78ef719f6b477e887384e8b0b773310bcf7e69110b784d0becd3e38caf6bc29cd3ac3107c4193f594dc1b8b693e85da7d0625d4dd7d159dff6b,0x3a4440d4a])
def n45d5:=(n45d5_0++n45d5_1)
def n45x5:=(I 96 (B n45d5_0) (B n45d5_1))
def n45d6_0:=F0 (Y n45w 985 1024 [0x4e649d96c62d7a464e3517d50d45f5229bca17c31fde57b5f1a22175211e57b5f1a22175328f2b6d3b8d09caa27f3948a5ae45a3f188be533217d41b14794336e3217d50c85f5218e650e53311ca794a26f285f351bca17c04fde50be8562a3,0xf521077942f98a3ca17c13fde50be047e02ff911c79e99f282fa5854e50f6b3142fc734422d1f9f10a168acfa85f669bea17d851fa59110b304d0b5e8b47ea8fa85f5937d42ea6eef09a16bd168ebd5793a91f10a17e37d23aa8de49d999644,0xdf3ca17c41c15ff0bdca17cf285d43142fc641c11ff2e3917ca6f22f84ca26087f850be7942fa100eff0a17d0806ff96c22f94de45f29c2011fe66118818a9b8be7e854e54dc7551bc93b330e649d8d0e53856e44285f3ea17d48f42faa190b,0x91d48b91de353311ca70862394e83ca3c8e53ca32b513e142ebdf81cff342310338ca9ca9b8be7e850e537d2394e11e4729e51a8f850be20e0cff813285f02ffe52ab1f8b7d285859f50b71be6a2d1ea1a8ba8a7098adca50])
def n45d6_1:=F0 (Y n45w 985 1024 [0x742a72a6e3aa8dee333b93b3403cdc9d849d9987323479e96127635395371c6d10ea86d10ea43523a91988e1fbea6f2d8e76c6397a3aa2f475229c23d4dc5f1b44394e83791ca650ef22f84c311c258c079819ccd963cc9dc72e475453ca513,0x683629c2f7285f04ffe5b0e650be13023ff0adb0b3142e83f3d0bea8642fa921021ff3308c9e81d8d2e46665a1d4dc188d1a166a500b73f442ea1dfa0c41753717d51f4a1c9bfdf48c0bd224eff098fd0620ba9b8bea47e850e12cfa50ea46f,0x1b5c8f1f8d485e91c9b1a211750d48a8c335393a90d108bf1a9bcaf6be34442ea423e91db47259e4729887f781d845f29877fca70adb5f0b1f0abfc39efd2ee4ecd00f32f72a72326e2cce322d1f9e66e2f8377b8c8be537b8d0be847a9b8be,0x7ac50b60de1342fa91e7daf8bffbcaf6b34422d1fc6fa45f6b67f5b3e87ce274ccfd6282e49d99965c7b0276715f3992763139f6])
def n45d6_2:=F0 (Y n45w 985 1024 [0x3d48f23272986bfe5b0a1cdd832ff3ac46206eb14061cc73afce738fcf40ec73cd1d9a67ca9e219870b92ed3f51d8e32bdacc50187f1cdd62866c63ed68e6a4585b9f12c4f7285a6cf8850bc28feb14172bdacc50bf1cd108b47304d0bea994,0x10bdb0a0565caf6b3143c731421bff3ca16d0fdf10a166d10bea8f2a8efdf123ed850e326f28592306fb61cca17c263ca1752d37db0a1cdd9fa217d48f8850b315477efbc6f42faa190bea4847a3b8bea0c83f0b43a9b83153717c1bff855e4,0x3cf03f999e61db3ccfbe798314f9880717cfa85f5237e8879927666217c6a2fa91a9be8c9ca70941f28ea8bd1d48a70823ff9d6282e57b5f3e2142fc6fa464e3523986a650fc2d80d0be0effca85e7bf2b71bdec587b37df95395824e5776,0x1a471d19a8be5a331da89ee75674676f272f4706ebd1c8b521adf527066a6f8a3f9af4c4f4e4e5e90c3f19a8be207ea6fa2f94c74fc27294265ff3e943916fc96])
def n45d6_3:=F0 (Y n45w 985 1024 [0x2470ab1a8b5e8bec4cd485e91cd87cd67a42f73a4726c6a475d19a2516b9da89e8c9d50d45f5933539397a2ea121a91c64cd485e91c5dcd48e387352360bde1e740c72f73a84f45d4619a91c48cd45d4b4cd464ed87351d5037351d51165384,0xc993d32d3dd569ebd1cf74b4fd6a67bd31b4f7a7b60bd204a2f4cf489ffebd33d214b2f485565e9122fd7b826758389e9f6b5e91e3af489565e9170ebd238a2f487d7ebd2c5a7a76d3de1e764cce81e74e76c627a514c8bd16165ef4c507e35,0x45a3d4dddf50be43befa840fc84fdf55d07e7567d0c7cefc389ea1293d56ad3d0f0f6bd57c517aadf7faf4629ea9293d5e4e7b68f93a91f55f593e0df7a686efe37d17d50d45f521ab3e919384b3eaba849659f48c9d48df48e203ef897a73d,0x1a2f134bfefa85e266a2d1ea5a6fa423f1aa1752bb3ea1789a2ff7d5820b3542f1335])
def n45d6_4:=F0 (Y n45w 985 1024 [0xbea166a85e4cf77d42fb34df50ba877f5acf56a82f57b59aa17e39aa1718e68945a39aa17f466a18f9df8713d0f0f7d51f45a3af55e4eb26fa85b8df35168ebd5792a123ea1750c9beac1059a8c42a30df48e245b3efa85f2cbf7d42ea12384,0xaf65eac11145ea04ad66a479383be6b826758389e9f6b47354c1ef21aa16f67cd50b793e6a85ba7f3503161ac6b9d42c2dcfb8ffc59a8b473542f21aa1741cd50b723e6a2d1fb137c4b13dea9ea1b4f5583f9eadb0b3542e839aa16e3fd36,0x6fb5b29f09342f94c74ff28b475eabc9d48fa464e35239866a2fa914e95b94af6be1a7fca98385e95ed7cfa85e269adca85f6c3beabc9d48fa464e5319ffca50be187fcb8efe7a20e35a7b3479c471a9eaafbf3d55d7e7aab6f85e92ed3dea3,0xd2872cbf7d2872c3f7d28177583efa50a848df4a05dcd4a048d837d03ce9593968df4a128be887984e8b5e95c51743a67a6bbcfa5ce81ac9d48fa530ca3fbe95938a2fbe9502ffbc6fa464e352398748df48])
def n45d6_5:=F0 (Y n45w 985 1024 [0xe4c4df12c4f7a52f4a1b2f4ab07e1367d281a943267bbe942a1dfd6a503691105e95ed66a50f1cda21e613a2faa3e9593ac9be9592a123e942a1937d2b045e95dd81a9402c6d10f309dceb8cce49d9987324ec6a7a6418e321d33e950a8c353,0x942faa8f9d6a232be9d6cf4e87cecd199e9c8bf3d38b7e7a65b3b917ec697a557df5e9557fc1a94365e955ffd4b1a940958c5b04f388e33384ed8c2fa15ed66d0a1e39a94c1d7d10f309dceb8cce49d9987324ec6a7a6418c86a50793fcfa50,0x40d0be2a3fca073d032af8a3ff2238ca16fa55d7bf3e95defbbbe956577fc7ca58b4f4ed859a943273e943986fa45f707a47ca50677efa502eefa5029be34f940d0be207fcb6317c3f7f94cf4a9e99b8bed6dcd10caf9867a5a1d03688667cc,0x1d10b4c736887984e8b473694625f443cc2773a06a7aa6f7939f66e2f837a4e66142f818f9a1417d0af6be7d2bdaea15dfe6850be2b7fccc2af89383e5])
def n45d6_6:=F0 (Y n45w 985 1024 [0x942f9f4a08f52bb72a3b8b352823e268bff9a21e613a85d4ddf94a17c867f99867b0105f163f2219b85f42bdacd4a016e7e91105e95ed66b3717d5037e52805b916e52af8d1ff281abc9cb47c285f19bfe6998f9e80133d191a9e8c9b8bea4,0xcdc5d461f295c8116cff2918872cbfe52310a848f94a169b289fe5285f287fe5294b5a7dfe75a91883e918812360f94a193937ff2942f935ff2942f933ff29aef3d2c8c2f4cadf5e91247ecd48c0bd224efe4e7d22f934f899ca50b0b5a7ccc,0x942c2cfd10cfdd7cc3f7566a55d7bf3e9aeeacd4abef7a849ca462150c9f294397aff330a165df94abc8bc7f9764fa1cfa502efc8f94a06a50bc4d75ff348850b387e52316086a462eec1f4a16167e611897a464dc73f4a31036887984ea9ea,0x171942f0a7291883ea3b8ba87e75a91883f8b69127d3ad3e910625e229b83693d25da7a4625e95677fdadf48c40da217e3bf48882f4af6b477e998f9e80133d191a9e8c9b8b36885a639b443cc2745a3f54e50357cc4ff9a21e613a85f593e5,0xd2310c99efc285f34dfe44285b4bfe6950becd3e44])
def n45d6_7:=F0 (Y n45w 985 1024 [0x76d7f46fa50b753efa50b743efa50b73fef3b528190e99f4b9d0342cd4a1902ddca57b5c31f29424dfbe9558f6fa462191f4a16e7ff13e689ee52e9ef51dc1a95ec6a5505fb7d2866cfa5081d36e5281a942e076bbfca4620fd2a5ea3b8bcf7,0x250b8afefd08c40ce32a72a6e2fc77927666142f367e611703fdf11c642fa15ed68efbb1fe7b011081df4af67f3efa50baf77942ebddf9fbe95b6b7dfefcc285be7f7d2316d8d48c4c1cd98464f40ec697a464dc1a95b692991f4a16f0fdf4a,0x7ad674395370609d2a84f9b4ea39e81ce8c76716d33a079b8ccfa1fbcfa12ed3e84625ca9bafa1403afa15677d7a552df5dc654e54dc7b1a95b69ffe6a5529f52c6a50987e6a50953e6a56d97a54a9fac73528491f368508e7e6a508cbf6fcc,0x1efbf999f57fb8f9e9d1ff3cceb67d66c7cee396d9f6df09e7df7eceaff73885ef9f51fb3ace333e873afcfa1caff3d031a39dc992799265b66e4ed8d2f986f5faf996442327])
def n45d6_8:=F0 (Y n45w 985 1024 [0xd285bcbfe44a50b0b734eb118be616875e9198b7d07d23102567d2bda42fbf324c9f3041cf98f4739279b93b3489992740e7a07a4fd0be])
def n45d6:=(((n45d6_0++n45d6_1)++(n45d6_2++n45d6_3))++((n45d6_4++n45d6_5)++(n45d6_6++(n45d6_7++n45d6_8))))
def n45x6:=(I 384 (I 192 (I 96 (B n45d6_0) (B n45d6_1)) (I 96 (B n45d6_2) (B n45d6_3))) (I 192 (I 96 (B n45d6_4) (B n45d6_5)) (I 96 (B n45d6_6) (I 96 (B n45d6_7) (B n45d6_8)))))
def n45d7_0:=F0 (Y n45w 985 1024 [0x6942f891f4a17ca0fdf4a17d69be942fb777d285f1abf7e96f50bea47d285f78df4e74a17ca6fa693ce2142f8d50bea86a85f52423ea17d41be2142f8d50bea86a85f521a917ca7947e96e50be3142fa10c50beca3147942f8c50beca5132a3,0x34a17cf285f107017fca50be7d42fb02009fe571e7996696f12c099ce9a4d4f4cde7a50da7a56da7a5519f0bd28513f5e94114b35285e6c6a45a39a942f21a942e839a942dc5f9a942dc4ff3e942f9159f4a17c4c6fa50bec637e96f50bea8f,0xa1741cd48b47e3542ea1a942fc66a45f29c262b71bdede942f814ff2942f812ff2db942f883823fe5c7b2942f9f48be13010ff2e3942f9f4a1cdd80cff2942f80bff22142fb28057f99850be027fcccb332942f9f4a1c34e15b99850be01bfc,0x17942fb28cad44f9cc650be07ffca63b2942cd48b663e07bfca63285f037fe5231036850be7d28729be942fa11e50beca351f2942f818ff2942fa1017ff288ca1b0b7e61ced8d0be7d285a3d47d11942fc6fa50e1a6fa50ba8a6fa50d859a9,0x1285f50794])
def n45d7_1:=F0 (Y n45w 985 1024 [0x153d28ee17d0a17c6a50ea86a50ea43528778d4df50bea86a85f521a9ce94394e11fa217c6a50e53a0de50be2877918a728070b94061d73f7ccb23cc904cca3b8b5ca19b2e45a3f18a17d50c50bea43142fbc6639942722f94cc50be84ca513,0xb8ce76c6a7d2dca9b8b368508abe6a50f266d0a168fcfa50ba877d23105f442faa3e9ce942f84c7d28766b3e9439bb3f4285f1abf7d23105f442fa91f48c43bc6fd0a17c4c7df4a1c259f4a1c34df44667a591cf40f3d2c2daca0673b65363,0x245a3f18a17d8c66285f298622f94cc50be843142fa83ca3ca17d94656629c09d285f3e942fa1028ff2db942f88384ffe6850be7942fb2812ff94a17c127f850be84087fcd08c4bd2311dd7d0a01c1a95293d03cf4d2d9e65971ec6c7b398ec,0xd285f26b3e95b69f4284f4a452d7a45a3f1a917ca708fd0a17d259fa217c6a85f42506f285f143bca17c41dee3361d07eb328ee2d7])
def n45d7_2:=F0 (Y n45w 985 1024 [0x50be0b7fca50be0b3fca50bcdb9f48be53ca32b70adb0be840abfca726fa06d0fdd2f4d049e81e68c76fc5b4b332ca63b1b1ecd047669d3b281d8e339e846676c6a72a6e2cd48b66336850b47e7d285a6cfd0a17c1bbe943869bf4285f29b14,0x4ee2d7a73a50c9c6a45f543539d28730cd48e10e6a45f521a917de3537d285f0eff7d42fb023e9a4f38850be3542faa1aa17d486a45f29c23e2142fbb1df4a0e5b8d4a1dbb9a91ca7259f50be137efa45f29d06f285f087fca72942f82eff29,0x78d4a1753777d22f8b1df4a17c746fa50be397efa50be38befa45a3af4abc9d48fa55f179f7d285f031be942f8b59f10a166a45a3af4abc9c6a50bddfc6fa45f129f7d22f84b3e917db46fa505e942f869bef4c85e81e712ca0673b65363ce9,0x6942fb91be942f8e1df4a17cb97df4a17cb8fdf4a17cb77df48c417a501875e94336e35285d461be917ca9fdf4a169ffdf4a16486a50b61b06fa45f098fa50beaecfa50becd67d282f4a17cdd9f7a6505e9fb8b])
def n45d7_3:=F0 (Y n45w 985 1024 [0x285f373f7d285f36ff7c4285e31be942fa18df4a166a50be4d9f4a17d746fa85f349f7d285f6147c42859a9168fd51f4a17cdacfa50be667efa50bead67d2af9023e942fac9be942f982fbe9fbcf4fdd4f4aa37f7c48fa50be326fa50ee4794,0x15e912efd7a4497f5e214061ecd4a1715fcd4a0bd285c4ff3142fc735285c4bf35285c43f35282f4a17107cd4a170bfcd4a170b7cd4a170afcd4a17e4cd48b66334422d1cd48c417a501875e94336c86a45bb3fe7d285f22b3e942f9bcfbe9,0x117c18ff85b5285f061fe53937d035284c5f3528499f352845df352845bf3443f79e95293d34127a709fcf40f3ccb2e3d9d27eceb59ce7eca63b00259d0f604ece2bf644e9d911c673b0133b6353d330f3d238f3c428070bd2a86fae54e50f6,0x250be247db7285f306fb6e50be146fb6e50beb4df6dca17d48fb6e50bef1bca17d08f285f763bca17d41bca17dcac41f850be20e1b7f850bc9c1aff94a17d081a7f94a9417c19ff94d04])
def n45d7_4:=F0 (Y n45w 985 1024 [0x5f4a17d5d9f4a17c0c6fa50be12cfa0685af4a1938d4a1cc335287087537d42f94e83e56e142f9b59e7eeaf891e50be1abe1cff9a5912cd32c2f7399d03ea7b6e51de7b6e50da72a8ef8be7942f9b5fbedb942faa3edb942f94c7d285f12107,0xbe942fbc6fa45f29943f2942f844ff34285f3e94394c43ff2942f842ff2942f841ff34285f081fe5285f07ffe5285f07dfe5285f07bfe5285f079fe503ce942f9f40eca50be530effca2279d9333a06859a918864e7d3f757c48fa4621cc3,0xd42e839aaceadb09ea08a5af45a3af50bc9c6a85f59635b2a17ca70941f281d94a17ca625ff94a166a50bc9c247f94adb0be7d42faa1aa17d486a4729c208ffe696442a7a50d859a9168e6a50bc9cfa50be247d285f30df4a17d69be942fb77,0xd188ef3d47701c59a942f3635282f4a17039a918864e7e950b507efa55f3ab3e942f8d59f4a17c259e76a505d0e9cf4b6503b29b2d8d6751dc5af4a19394df50bea567d42f86afbea17c9acf])
def n45d7_5:=F0 (Y n45w 985 1024 [0xe6c6a5081f9f4a16851f4a1db46f43b9d1199ed8d0e537d42fb023e91ca70925b950bec08297f9651a17c28ff94d262f8d50bea484143fca5081f84fff2942f94c4eff2943cb1b443cf333ccb027732da953d5379ea90739dad97ee8ee2fa83,0x45f29bea17d082eff94a17c2e7f94e4ff40d4a1e58d40d0b352840fcfa50e20befa85f604ec7e542fb020b5fe50342f859ff295b65e95b617c2c7f9a542f9f50be8415ffca50be15bfca50be157fca50be153fca712fa06b28d05e95ed66a50,0x69427a45e45e9161acbd22e83f1ad950bea86a45f56b1a917ca61a917c486a73a509e917cc33522fad33522fb773523837352391635238439ad950bea43522fb839a917dc19a917de33522fa91a9bea17c377df4a17c31fe1394a17c2fff94a,0xd42fbc7a51f48be12cfa50be237efa85f54352af890d50bea4352afbc7659f48beda37d39d285f5237de9ce76b9de990bde1e740f3896e5b5bd39db1e748db3a58b674ed84f48452d7a73])
def n45d7_6:=F0 (Y n45w 985 1024 [0xa3af56750bc9c6a85f06e6a85f22d48fa50be317efa54f4a17c5e7df4d262f8d4abe243557d49c1be942f8b59f4a17c50fdf12942cd4fdd4f4adb4f7a765284f4a452d7a45a3af4abc9c6a50b2435285b0cd4a17bb9a957dc1f8df48be35684,0xf66b3e942f91afbef4d05ef0d0b5e9168fc6a85d4dddf50bc9db0efa85f201f7d5b617d38efa85f540ddf50bea88b3e942f8e8df50be35befb9d2a7b65285f3ab3e942fbb59e876e76b709db28c427a82293d42379ea1252d7a85f935ed950b,0x2fa50b35285f1777d285f1c3bea17cb8fdf4a1b0b3523105ef0d0b5e9168fc6a85d461be917cb17df4a17c48df50be2455fefa45f1a917c48a9fdf4a16851f4a169ffdf4a17c94fdf4a17c93fdf78685af48b47e3542ea5a6fa50beaecfa50b,0xdb2a168ebd42f27547d42f994fbe942f98ffbe942f98efbe942f988fbe942f985fbea17d64df4a1741cd4fdd4f4adb4f4c6b677876510765284f4a452d7a45a3af4abc9c6a85d4247d285f193])
def n45d7_7:=F0 (Y n45w 985 1024 [0xd285f0ab3e942f9b8fbe942fb18df4a166a50be6cbefb9d2859ad94a17d89be942cd4a17cd87df73a50b35b2942f9367d285f359f7d285f5d1be942f9aafbe942f8ad9f12a16643b73b5b84ed946213d41149ea11bcf509296bd42fc9f5484,0x250b95635285dc39a942f8a1a9417a50b81cd4a175ee6a50b7dfe6a50b7d7e6a4629e940385e9424a2f4adb4f78765932ca509e948a5af4a1e4d7a45a3e435285be3f35285fd19af0ecbd342d7a45a3d073542dc6ff3e942f9159f4a17c4c6f,0x54f4a0a597a509f7ebd284f9f5e9427afaf4a0aacbd9476528228bd285ab2f4a1387d7a54f4a158ebd224bfaf4a122fd7a43c3d9a942fc735285c639a942f363528433f353498bf266a45c1df35224a2f7879c4a73a46d9d3b613d2114b4735,0xd349e77a7652b6d395b6a57f3d2a93fcf4aa4bf3d4c1e7a5521f9e9547fc2f4a144fd7a50128bd2a7a50f65e953d284fff5e9])
def n45d7_8:=F0 (Y n45w 985 1024 [0x6ea3fceea1fceb8f3ba5b3edbf6fd6b7587b7f56b72dad974cf953d3379e9f879e9ab69e9ba3f3d330f3d370fe7a471e7a6c5fcf7a686d3d5824f4aaeff3d2ab9fcf4aacbf3d32273d2aa9fcf554df9e9552fe7a5543f9eaa7ff3d298b0be84,0xf78d35b94a1793867ff34a82f508decd50bc9d81394a17c4832ff950bef18c9fe5285f0c5fe5285bcdf7d4262f9a943cb1a94230f9a9547fd7bc3cc274d273d5293da093d218f3d113ce25e9e764cce883ce996ceebdfceebbfceeab675e8f3,0x34a17de37d22f94e95b94a1ca637ff94a17ca6377f94a17c36ff94a17c367f94a17c35ff94a17939f4a17cdacfa7eea7a50be247d285f30df4a17c9c7df4a17d69be942fb771abfcbc3ce252a7a50d85f3e942f891f4a17d69bea17d48fa50b,0xd285f298effe5285f0edfe52840fc9a7ca6cb6342f94c74ff29438698e7fe52873761cbfca50e1a638ff94a1b4f4aa63e2cd48b4735285e435285b99fe7d285f123e942f986fa50beb4df4a17dbbbea17d48f])
def n45d7_9:=F0 (Y n45w 985 1024 [0x6942cc76b65e99417a508f7eba1db288ce740eca6cb6342d7a50b875e953d2864e352830cd4a1c1b9a943916f1be942f89efbec685f10df7d22fa91bed8d0e1a6fa50be207efa50be1ffefa45f0fdf53e52870d31e3fc43a50b35285a3f0eff,0x17d2871d1bf4a50e10efa50be363efa50beed67d03b2942f968de76a505d0e9cf4b650342d7a54f4a13d2af271a9438373528722d48fa45f187f7d287167f7d2afa93837d285f151f7d285f16b3e942f8a5fbe953d285f147f7d285f145f7c4,0x50e3877d2872e5f7d286c0d4a01ac643b9d1199e81e7a5b2f0eca0673b6536353d28ee38d4a0bd285d461be943891be942d0a3e942c90d4a0c360df4e74a17c263e942ea5a6fa50e6ecfa50c9db0efa50ea81bbe94361c6a50ea86a50e60d16,0x34a1c9b3e943ae8df4a17c56cfa0685f34ff7c4a50b31da941743a73d2d940d0b5e94327547d22f995fbe957c811f4abe627efa50beb26fa564e35285d4247d2871937d281a9438bbbe9])
def n45d7_10:=F0 (Y n45w 985 1024 [0x694217f9a942558d4a170e6a50e286a507dbe6a53165d0ee744667a6bbcf40f3d2ded978765932ca0673b6536353d28ee17a50f75e9536ff21a942c2dcfa50be2637d2870ab3e9439bafbe942f9b8fbe942f9b4fbe942cd4a17d89be9413653,0x124ecccb348965c7b1c9db9276f996f71edc276fc57ed9441d94cb5975efd975dfd974ef9ce91a3cc93b34b724ed8d4f4a9bcf4e74a9073d2b049e95dda7a54879e952273d2b6d3d298385e95ecbd39d284d7fb352878e6a5086fe6a50863e6,0x794a17c3fff94a17c3eff94aab61c3e7f9a5297a54dc1b4a54f4a9b8beaa3e75ace87b38bfdce25e9e764cce996ceeab675e8f3baa7f3ba58a5ef4ca1b0352809435297a5052c6a50556352848bf352a43afa21e613b9d7199dc9dbe940f3,0x69417a50bef1be943acb0d3e52871c7105f])
def n45d7_11:=F0 (Y n45w 985 1024 [0xb06fa73a50be131f4abeed67d2af77f1d96e694a17db47ca50bef190ffe5285f523e5285f109fe21d876b391fd33d3f74bd28075e954e7c1a9426cf9a94237352864e7d28732ff7d287123e943986fa50e459f4a1c21df4a1dc1df4a1dc18d3,0x1e6850be25bfca50bef1929fe5285f127fe5285f125fe75a953d241059a94207e7d22f8b1f4a72942f890ff34a50b352864e12dcd2942f88eff2957de3233fca50be22ffca57765e9554fef9f4a1789be9575091f4a1dc8df4a16851f4ab24,0x5f7a650353f74be94a166a55e4dddf4a17c58efa50be3dfef894a161bbe957c78fdf4a17c61fdf4a17c0c6fa55eefc1be957c54ffc7ca50bef193bfe52a44c5f3e942fbc64e7f94a1dc8c9bff2942f899ff2942faa3e942fa91f4a17de3356,0x67bd34770bd2a88faf4a128bd2a81faf4ab565e941e1d7a508eff66a50b4c735285e6c6a55c1ff352a7a50bef735285c15f35285c11f321db288c8b47352ae05f9a957c50d48c4bd23105f4b7a55e4e7d2859937d2310353f756c37d285d76,0x69646a7a57c3cf4a2093d2a41cf4a987])
def n45d7_12:=F0 (Y n45w 985 1024 [0xf06517f94a17c507f9a44cfd5ae71288f3897a6678948c40d4af6b7d285c63be25285a3be252af23e9aef3d381fd2fa21d9996663db804b72dadc276cbaad65719ce9cfff9d39b7f3a729fe74d77ced8f3a431f3b827f3b7fff3a6fbfa17de3,0xcf7f5e948a2f4a9c3f66a50837fcfa55f2047d2af986fbe957d64df4a3bdf123e943b91be95648c1f07ca45b31f157fe5285f155fe5285f153fe5285f151fe44b9dd30a16fd2dd0ed944650b35285a3f3e942f772d6e5285a39a957939f4abe,0x2fa50bea4063e5285f173fe5285f171fe5285f16ffe5285f16dfe5285f16bfe5285f169fe52310e2cffca50be2cbfca50be2c7fca50be2c3fca50be2bffca505e95ed7c577f94a17c56ff9651e740f3cc39d8099db1e7704fa0bd2a80faf4a,0x69c9be81a9424cf9a9c5ff3d34127a6fdfcf40f3b0133b6353d370fe7a461dc2f4a52cbd2ab1ecd48b663e7d285a6cfa50b2eefa50ee46fa45f2c5fe0fcd2957c5e7f94a17c5dff94a3b8be7d285f54])
def n45d7_13:=F0 (Y n45w 985 1024 [0xafa5cd0e9ce9aeead7a55a3e4e7d285af4abc9c58efd2a17c1bd272942f8c7ff2943def9f4abe2431bfca55e4e317fca6820be313fca45a3f187fe5285f185fe5285f183fe5282f4a52d7c607f94a0bd2bdaf8bfff2942f8beff2942de6ff07,0x4a17c667f94a17c65ff95c650be32bfcd10f3463b7e2da5813b9d03cf31edc025b96d4e7a5199d35df3a431f3a591a9ea9bcf4af879e944102f4a128bd2ad597a50787b35285a639a942f3635285f7b990e9cf4a85a39a957c50d48c4bd2310,0x9bdfe5285f1b7fe5285f1b5fe5285f1b1fe5285f1affe688650b3694abc9c6aff99850be353fce63285f1a7fe52af271a5fe54775ea3b8b352adddff3e957ca63e957cc1fdf4abe247d2afad3756e5285a39a95793bb5b940f3a0650be5a3e5,0x2859a943c9f3e942f137d2877237d285a147d22f84c45b94a17c76ff94a17c767f912942df48c40da5285f1d1f294207e3a7fcd2942f8e8ff2942f8e4ff2942f8e3ff332ccca54f4a9b8b352866c6a5081f843f29417a5563df1bffe522f84c,0x34a90f7c797f94a17c787f94a90ebe61])
def n45d7_14:=F0 (Y n45w 985 1024 [0xf294207e9c7e5285f1f5fe5285f1edfe5285f1ebfe52a43af9966912c6f7b7587a54f4cde7a56093d2bbb4f4a90f3d2b6d3d298385e95ed7cfa50bc4df12942cda542faa3e942d0a3e942c91837d22f84c7d285d4b4df4a1d5d9f4a1cdd837,0x1e535dd0b352310c9db0fca50be42bfca505e942e07e427fca50be423fca50be41ffca50c9c837f8874cf4d273d27717cfa50bea8fa45f0a37d285f6c3963f2942f904ff2942f902ff2942f901ff330a17c7f7f94a17c7eff94a179b71f9f,0x6c09db281d95c654f4adb0b352877b9a94207e7d285931be942e18df4a1789be941367d28595b3f4b9a1d2859a942d1ea3e942d96feefca45f098fa50e6ec89ff94a103f225fe5285f223fe5285f221fe5285f21ffe5285f21dfe5285f21bf,0x2c1d76e5285f23dfe5285f3e957c8111dff2942f91cff0ed73bd3281b4b65e1942fb35b94a17c8d7f94a17c8cff88761dace6bf4cf48c9e9c4fe81a9411cd4a0f3ff9bb72942f1345ffca50be45bfcd2942f915ff295820b7d9479d03cf443,0x34a1751f4a17cabfdf4a166a50b24])
def n45d7_15:=F0 (Y n45w 985 1024 [0x1e5285f24ffe5285f24bfe5285a6c927f94a1e58d40f3d10ec09db281d95c650b352840fcfa50b8637d285e26fa50b4d9f48c42cd4a168f52d3e522f84c48bfca50be487fca50be483fc3b5cef4ca06d2d97876510654f4a3b8b352823f576,0x39d23105e911baf4e74a1277ecd48b473539d285e4e7d39d285f317f7d39d285f2e9f13394a17c98ff94a17c987f94a17cfa50bc4d2fff2942f92eff2942f92dff2943cb1a9aee2cd4a103f3e942d8efbe942cbb8a3e5285f257fe5285f251f,0xa75fe75a942df4a1718efa50f2c6b2667651e740d4f4ab17e2cd4a103f3e942c559f4a16c7fdf4a16c77df4fdd2e876e76a73a4620bd284b9fb35285a39a9579091f4a165ddf48c4186fa50b246c1f2942f937ff10ec3b59cefe99e91939da9,0x34a17ca47f94a17ca3ff94a17ca37f94a17ca2ff9a5285a85fe68876716a50be507fcbd333d2310352846f6fa50b477d285e4429cd2942d3fff2c9850b7d285e44fbfcb28d0be4f7fca079d03285f279fe5285f277fe5d2c50b])
def n45d7_16:=F0 (Y n45w 985 1024 [0x3ca50be55bfca7ee97a50be7d2af89155ff2942f954ff294252f990ee744667a50be7d2af9023e94396cfaa7fe5285f2a5fe5285f2a3fe5285f2a1fe5285f29ffe5285f29dfe5285f29bfe5285f299fe5285f297fe5285f295fe5285f293f,0x794a17cb3ff94a17cb37f94a17cb2ff94a17cb27f94a17cb1ff944667a7ee2f962ff2942f961ff2942cbbac1fe5285f2bffe5285f3e942cbbabdfe5285f2bbfe52310e7d285d4247ca50ee46ad7f94a17cacff94a17cac7f94fdd5f122aff,0x794a17cb87f94a17cb7ff948c4360fa5608bd2bbb0b7e96cbc32312f48c47706d10ecccb332ddb1edc276cae339db1a9e95379e9520c59a94336352840fcfa46206d2e6874a175187ca50e245b3fca50ee46b5ff94a103f2d5fe5285f2d1f,0x285f12301fe5285f2fdfe5285f2fbfe1da99e91881b4a50be7d285d4327ca50be5effcbc3cee999dd9fe52f4a3b8b2efca50be5dffc43b0ed6745fa67a7ee97a500ebd2ab3f8352846e6a50c9dc8f91294bd286c2dfa5285f1c3f2918872e5f,0x6942073523164e7d285a39a95792a3e942f987f92729])
def n45d7_17:=F0 (Y n45w 985 1024 [0xabe61bfcd2e6874a166a50b47352af27593e5284a5f3528796321d3f75f4b7a7ef39fbe6ff9e9fbe65f9e9aef3d381fd2f4fdd1dd7a5595f5e9552fd7a56d97d10ecccb332ddb1edc276cae339db1a9e95379e9520c59a95707fcd4abef7e24,0xa1d39e950b47352310c9d5394a17cce7f8737fa17cdadca50be66bfca50d85b33fe44a50bad6e1da953d2807166a45a3f32bfe5285f327fe528796352840fca672942f991ff2942f990ff2942f98dff10e9566a55a3f204e5285f315fe53f7,0x4a17d853973ba58a1750fcd224fd6b3d5a99e252310352bdadf4a17e3be942e31df12942d1df4a17f46fd10f3e2da5813b9e63db804b72da9cf4a333a6bbe74863e74b2353d5379e95f0f3d288205e941e1ecd4a1698e6a50bcd8d4a17dee6,0x53dee77879d32c52f51dd7a50d97a5583f16fd2953d47717c9b72e764c285be942f267bf225285be91881b4a50beba3e511942cd4a168fc56dca50be697fca50be68ffcae3])
def n45d7_18:=F0 (Y n45w 985 1024 [0x5c1ff3443b118ed944650b35285a3f131f330a17cdeff948c439baff288ca166a50b47e6e3fc894a170c7ca23cef4ccf48c9e9a4e7a71ffa5ea3b8352846e6a5072c6a50993f6fa50b477d285e47d11953d477166a50b47ec4f9a5912942d36,0x1a50b77fefa50b77befa50b773efa50b76bef43a45bb3f7d285baff7d285badf7d285babf7d285ba7f7d285ba5f7d03ce81953d298b0b0d67d285859f4a16e6fdf4a16e5fdf4a16e57de13a505e9424a5d07ee694a16fd2942f9c2ff34a50be,0x732ce63f6665bb63db84ed940ecae339d8099db1a9e95379e9520c2f4a135fd7a5489fb3528793352ae05f9a942ebdf23e942f23e1f7d285bddf7d285bdbf7d285bd9f7d285bd7f7d285bd3f7d285bc9f7d285bc7f7d285bc5f7d3f757f46f,0x34a3b835280f7352839635284b5f35dc7e54f4a3b8b352802903be942077efefa50baf77d23107dbefa50b7d3efd2d9787659308c4bd2311dc1a91887b9a95dd97a54875e95b65e94c1d7a54a4f40f3d10ec])
def n45d7_19:=F0 (Y n45w 985 1024 [0xbe9521d7d10f309dceb8ccf9966912cb8f65c7a54f4c839e95824f4aeed3d2a43cf4adb4f4a60e17a57b2f489aff68efa50b817efa50b813efa46212acfbd333d2310b877d2a43dc03f7d285c01f7d285bfdf7d11e77a79ddc7e67a6934207e,0x311fdf4a17117df7a65035ddbe54f4a3b8bcd9f4a170f7dfcc650b877efa50b873efa46210dfdf48c4218fbe918842ff79da94215fbced4a06a56d85f937d94685c27f7d285c25f7d285c23f7d94685828fd2942e0efbe942e0bfbf4a45c0ff,0x779f9558e6a50947e6a50943e6a50927e6a5091fe6a5091be6a5090fe6a50903e6a508fbe6a508f3e6a508ebe6a508e7e6a508e3e6a508dfe6a508d7e6a56d8494b7f16a503688650b8abefd0a1698efccb2942e28fbe91881b4285f8efa50b,0x34aa97ebd2aa1faf40d01ee6a509cfe6a509c7e6a54a09bfe6a079db1a136fcd4a134fcd4a949f32c6f7a73b0133b634237352b6c1cb1a94266f9a94265f9a94263f9a94260f9a9425bf9a940958d4a12bfcd4a12afcd7879d])
def n45d7_20:=F0 (Y n45w 985 1024 [0x4e76c698b2f4aa6beb84ed97a673a46674d26b6cbd23130706d295457cda14288f9b4ce88f3bd479de999e9fbcf49769e91897a500ebd2acefafa143d8d64ccee9852f4a1b2f4aaffea58c13a54f4adb0450d40f3a06509dbe6ae3284ebfbe,0x6955f7d7a557bf5e955e7d7a5577f5ef4caae7ebd2ab8faf4aadbebd2ab5faf4aac7ebd2317765e9557fd7a46290ebd2aacfaf4aaafebd1199e918a7a55a3f9135e95547d7a554ff5e95527d7a5547f5e95507d7a553df5e954efd7a079d03,0x6d8faf4ab5febd2ad6faf4d779e96473d9333a20f3a65b3af479dd43f9dd2d9f5adcb6a54f49043baf9966910a01d7a559ff5e9566fd7a5597f5e95647d7b28f3a079e887604ed9773fd940ecae32a7a54c38d97a5587f5e95617d7a462c117,0x69571fd7a55c5f5e95707d7a55bff5d0e99e9438ebd2addfaf4ab73ebd2adbfaf4ab6bebd2ad9faf4a])
def n45d7_21:=F0 (Y n45w 985 1024 [0x67a708fcfa5383fe7a705fcf4e05f9e9c03f3e86fafcfa164697d29bd7ebd2af4fafa2199e9193e65910e748cce96875375e9578fd7a23356cbd2aeefaf4abb7ebd2aebfaf4e77f520d7a55d3f5e252a61d7a55cdf5ced4ab97ebd2ae4f8be,0x2737fe65f9f32cd2259996edef6eb0f48c9e9cb7f3d395fe7a72afcf4e51f9e9c97f3d391fe709d349cf4e41f9e9c77f3d38e7e7a71bfcf44198d69e9c63f3d38b7e7d29c4bf3e94e23f9e91a39e9c3ff3d386fe72dae740f32da9b1cf4e15f,0x39dda3f9dd9ff9dd9bf9dd8bf9dd87f9dd83f9dd7ff9dd73f9dd6ff9dd6bf9dd63f9dd5bf9dd57f9dd4ff9dd4bf9dd3ff9dd37f9dd33f9c4b72da81e74bdf388e3cee8df33e659a443f79e9cf7f3d39d7e7a739fcf4e71f9e9cd3f3d399fe7,0x1bbc7f3587bd3cecd1e7774fe712ee7fceee5fceeddfceedbfceed9fceed7f])
def n45d7_22:=F0 (Y n45w 985 1024 [0xd9dc7ecf03f996767fb3b2fd9d8feceb7f6759fb3a5fd9d1fece8bf6743fb39ffd9defdbdece77f672ffb395fd9c8fec7265b59c77eceabe13b9f5add61e88f3bc3ff3bc37f3bc2ff3bc27f3bc1ff3bc17f3bbfff3bbe7f3bbdff3a22650be,0x74c9ef4c41cf78665a7d2ebdf9f4baefe7727669644b0b6b9de07f9de181cfe07f333d3b5fe79876cd0fb0fe7a663e68c76fc5b4899f7ffb10ee3e7a749fcf4eb6686def9e80133d3a1f3d0279e9c5ff3f17f6789fb3c3fd8e4eceebf6773f,0xd286c2e31f978650b79bfceb59c5fee764cce996cee962317d2968746a5a1d4dcd4e59f556c6a727fa1c70fa4620aacfa51dc1a9407bf967d231487368867eebe94e23f5f4a6f7fafa51139f4b264f64c])
def n45d7:=((((n45d7_0++n45d7_1)++(n45d7_2++(n45d7_3++n45d7_4)))++((n45d7_5++(n45d7_6++n45d7_7))++(n45d7_8++(n45d7_9++n45d7_10))))++(((n45d7_11++(n45d7_12++n45d7_13))++(n45d7_14++(n45d7_15++n45d7_16)))++((n45d7_17++(n45d7_18++n45d7_19))++(n45d7_20++(n45d7_21++n45d7_22)))))
def n45x7:=(I 1056 (I 480 (I 192 (I 96 (B n45d7_0) (B n45d7_1)) (I 96 (B n45d7_2) (I 96 (B n45d7_3) (B n45d7_4)))) (I 288 (I 96 (B n45d7_5) (I 96 (B n45d7_6) (B n45d7_7))) (I 96 (B n45d7_8) (I 96 (B n45d7_9) (B n45d7_10))))) (I 576 (I 288 (I 96 (B n45d7_11) (I 96 (B n45d7_12) (B n45d7_13))) (I 96 (B n45d7_14) (I 96 (B n45d7_15) (B n45d7_16)))) (I 288 (I 96 (B n45d7_17) (I 96 (B n45d7_18) (B n45d7_19))) (I 96 (B n45d7_20) (I 96 (B n45d7_21) (B n45d7_22))))))
def n45d8_0:=F0 (Y n45w 985 1024 [0x116fa2339d3f753d28ee2cd4a160a1a942d1f9f4a1751f4a16c1be942fc6fa50bed28fa50be537d285f4262b72942fb2809ff94a17d9403ffca50beca015fe696f4a17cfa50be847d285f650a8f9a5bd285f005fe694a17c00ff9a5285f001f,0xdd2c73a742fe74fdf3a591a9e944127a51dc59a942c1435285a3f3e942faa3e942f94c7d285f30df4a17d48fa50bef1be942fb4a3e9417a50be537d285f269be942fa11f4a17d259f4a17d41bca17d94a27ca50beca03bfe5285f351f29436,0x2be96511d97a673a4629e9477166a50b050d4a168fcfa50be531f4a17d38efa50be0ddf4a17c21df4a17da51f4a17ca6fa50be4d37d285f423e942fa4b3e942fa837942fb28c5394a17cfa50beca04dfe5285f04bfe52312f4a01c1b4b288ec,0x6a3e942f94c7d285f123e942f986fa50be60df4a17c28df4a17d69be942fb777d285f4e3be942f8377d285f0877d285f523e942fbc6fa50bed28fa73a50be537d285f269be942fa11f4a17dd8efa50be92cfa50bea0f29ca50beca32b729fba,0x34a16e2ff9f4a17d8c6fa50be])
def n45d8_1:=F0 (Y n45w 985 1024 [0x1ef1be942f94df50bea0f95b87ee85f073fe5b0a17c41f94a17c1a7f94fde7896511d97a765d32cae339d3a0ff3a7ef9d2333a69353d28ef3d28079e94369e9546fc2f4a11baf4a0e597a50187b35285e6c6a50b050d4e74a168e6a50bc9d94,0x250beb2cfa50be537db2942fa1283e5285f3e942fa104aff2942f849ff2942fa1047ff2942fa1046ff2942f8a1f94a17c21ff94a17c207f94fdf3a4629e940385e94237b35285a39a942f273e942f891f4a17cc37d285f06efa50be10efa50b,0x7b777d285f7077d285f706fa50beb2cfa505e942f94df4a17d08fa50beec792dca50be84143fcd2e7a5ba1db9daded944765e1d97a673a7ef9d2314f51de7a500e17a508decd4a168e6a50bc9cfa50be0ddf4a17c8b3e942fb83be942fb837d,0x6942f9f4a17d082c7f94a17c2bff948c40d4a0e58da5ba1dbc4b6511d978765d30e74d26a7a50d859a942d1cd4a17939f4a17d69be9417a50b])
def n45d8_2:=F0 (Y n45w 985 1024 [0x2fa73a50be5384e5285f0bdfe5285f0bbfe696e876e76b7896f6ca23b2f4ecba61ce9fbe748cce9a4f3a6fefa9e9438f3d28079e94360bd28463fb35285c2bf35285a3f3e942fb777d285f06efa50bee0efa50bee0df4a17ca6fa50be84ec7,0x942375e941cb2f4a1252cd4a17e4cd4e74a168e6a50bc86a50ba0fcfa85f547d285f298fa50be247d285f30df4a17d69be942fb777d42fa71df4a17c1bbe942f9167d285f0877d42fa91f4a17dc1df4a17dc1be942fbc6fa85f6947d285f596,0x1b35285e4e7d285f7077d285f7069a7ca50bea56e5285f0dffe5285f0ddfe539d3f742f86aff2942f935b973a50bec09ca6939ef0f3bd3cf4b743b73b5bc4b709dbdb2f0ecbd3b2e9873a7ef9d2333a69353d28079e94369e95b60bd28228bd,0x34a17cc37d285f306fa50be146fa50beb4df4a17dbbbe9438377d28722cfa50e10efa50bea47d285f7077d285f706fa50bef1a9f2942f877ff294237])
def n45d8_3:=F0 (Y n45w 985 1024 [0x3ca5035285f0d3e1dae77a650321dce88ccf40f3d2de25b96d6f6cbc3b2e99650339db29b1a9e94779e94369e94c582f4a03dd7a509b7ebd2846f66a50b050d4a0bd285e43528586b73e942faa3e942fab59f4a17ca63e942f891f4a1cc353,0x34a17cc37d285f7077d285f706fa50bef1e94e5285f096e5285f11dfe5285f119fe5e1d974c2a7a51de7a50d859a942c14e7d285f547d285f298fa55f123e942f9837d285f0a37d285f6eefa50bea47d285f706fa54f4a17de3b2dca50beda3,0x81eebd2846ebd2847bfb352858286a50b4735285dc39a953d285e4e7d285923e942d86fa50bb4df4a17bbbe942f8377d285f22cfa55f707e3e696f4a17c4c7f94a17c6adca50be25bfca50be257fca50be253fca508decd4a17939f4a17c48f,0x6957d49c1f29417a508def8b5b94a17c517f912942df4fdd2fa5ba1db9daded944765e9d974ef9ce9199d380fd4f4a3bcf4aabbf3d2a44c2f4a])
def n45d8_4:=F0 (Y n45w 985 1024 [0x34a17d38efa50be0ddf4a17c8b3e942f843f07e5297a50be2f3fca50be063e5285f167fe5119ce9a4d4f4a3b85e953d280f75e94237b352858286a50b47e7d285f298fa54f4a17c48fa50be61be942f9837d285f0a37d285f5a6fa50beddf83,0x1352a7a50bc9cfa50be0ddf4a17c8b5272942f8c6ff2942f8c5ff2942f8c3ff288ecbd339d2333a69353d28ee17a501eebd28396b352858286a50b4735285e4e7d285f298fa50be247d285f30df4a17cc1be942f851be942fad37d285f6eef,0xd285f547d285f298fa50be60df4a17c28d16e52859a942f271d1f2942f8e8ff2942f8e5ff34b65e1953d28ee17a501ef7c21f94a11bdf1b3fe694a17c6aff94a17c697f94a5e942f9d5b94a17ddadcd2e6876e76a73a4620bd2846f66a50b47,0x1a50bc9db0fca50b35285e4e2c7e694a17c7fff94a17c7bff9a5bc4b65e1d974c2a7a51de7a50d82f4a03def9f4a17d51f4a17ca63e942f891f4a17cc1be942f851be942fad30df94a17c78ff94a17c77ff978765d30a9e94779e943617cf])
def n45d8_5:=F0 (Y n45w 985 1024 [0x54c4a7fca50be49bfcd2dd0edced6ca23b2f0ecbd339d3f7ce918a7a500e2cd4a168fcfa50ba969f2942f9f4a17c495db94a17cfa50be53335b94a06a50be6edcbd3281b4b743b6511d978673a7ee82f4a11bd9a942d1cd4a17939f4a175377,0x922a7fe694a17ca0ff94a1685394a169fff8876e76a73a7ef9d2314f4a01c2f4a11bd9a942d1cd4a17939f4a1648fa50b61b07ca7ee85f271fe533d285f099c43b73b539d3f7ce918a7a500e17a508decd4a168e6a50bc9c28f94a17cfa50be,0x1e5285f2fffe5285f193e5285be942f8bbf2940d4a17dc8f94a17c70fca50be5cbfca50be5c7fca50d85be91881b4b743b6511d978673a7eea7a51dc59a942c1435285a3f3e942ea30f94a17cb17f94a17c48f94a17c48abff94a17cfa50be,0x50edced6f6ca23b2f0ecbd3b288339d3f7ce9199d31aca7a51de7a500e17a50973f66a50b050d4a168e6a55e4e7d285d424])
def n45d8_6:=F0 (Y n45w 985 1024 [0x8be653fca69342dfa5ba1db9dadfa4fdbdb288ecbc3b2f4ecbb57ce74fdf3a4629e9403cf4aae7e17a508dd7a5097ff66a50b4735285e4e53394a17cc7ff94a17cc77f94a5e942f90272942f988ff2942f986ff2942fac9f29fba5f4a50be24,0x50be6e3fca50bec63e5285f369fe5285f431f2942df4a17d89f2942df4a17c9b72942fae8f94a17c56dc894a16fd2e6876e76a73a4620bd2846f66a50b4735285e4ea9ca73a7ee85f36b72942f999ff2942fab5b94a17ccb7f94a17ccaff94a,0x2fa50b7dbefa4625e940383696e876f12ded944765e1d964cb2e9873a7ef9d35df3a69353d28ef3d286c17a50f75e94259fd9a942c1435285a3e47d285bd1f7d285fd1be942dd9ff734b7a50be263e5285f37dfe5285f0ab72942f9baff29,0x344667d2de25b2f0ecba6153d28ef3d286c17a501eebd2846f66a50b0511df4a172acfa50bb877d285f147d281a942e077d285bf1f])
def n45d8_7:=F0 (Y n45w 985 1024 [0xdbd285c55f7d285a63be942fc77d285c63be942f367d285c37f7d285c35f7d285c31f7d285c2ff7d285c2df7d285c2bf7d285f937a1d39d3f7417a508dec147d285c1ff7d285c1df7d285c1bf7d285f7bbe99e942d98df4a17047de8748b47e,0x4d4fdf3a4629e940381ee6a50b5635284e1f35284ddf35284dbf35284d7f35284d5f3696e876f12ded944765e1d9444ecba61ce9a4d4f4a3bcf4a1b4f4aadfe2373696cbc32839635284bbf35297a50ac73528497f352848bf35283c3dbf4,0xaf4aacbebd2bbb2f4a90ebd2a44d7a5553f5e95537d7a554bf5e95517d7a5543f5e954ffd7a53165e954cfd7a56d97a5527f5e94c1c1a94288f9a9404a1a94bd287b1a94281f9a94280f9a94bd2829635284fbf35284f7f35282ab1a94114,0x1a4623bafa5bc4a54f4a3b80ebd2accfaf4ab2bebd2ac5fafa5ba1db9dad944765e99ce91886cbd2b045e955cfd7a5569f])
def n45d8_8:=F0 (Y n45w 985 1024 [0xcf4e13f9e9c1bf3dc13f3d381fe7a701fcf4dfdf9e9bf7f3d37e7e7a6fbfcf4df5f9e96473d37c7d2fa5bd2a6ebd2be1d7a55e1f5e9556cbd28822f4a906bd2ae8faf4a9875e9572fd7a55c3f5e9438ebde1e77a79a1db9da9ce9fba3b8be,0x1ceea3fceea1fcee9dfceca3ce81e75c79dd2d9dd13e67d2de25bd3f79cfdf37fcf4e6df9e9cd7f3d3f7ccbf3e96f12d978765d308c9e9ca7f3d35de7d2d97866939e95293d8093d31ad3d38bfe7a715fcf4e29f9e9c4bf3d34127b639e90c7,0x79cfd8b0f67ab594c76004b3a1ec6c7b0b6b398ec09d9c67ece2ff6715fb9e96f1288f3a23e1e7444f3d2de25b2f0fa79ddcff9d9333d2dd0edced6cbd3d333bb57f3a20f3a65b3baf7f3baeff3baad9d7a3ceea9f])
def n45d8_9:=F0 (Y n45w 985 1024 [0x1a50b79bfca726fa0fa5098befa50933efa50f2cfa5487321d3f75e88cd26bd2a517a6822f651cf40e7d10f3cccf4899dc7ce98f3e63cd18edf8b5bf8dfd2cccb3b5fd9d87eccc7b3aefd971ece93f675ac6f7a50be])
def n45d8:=(((n45d8_0++n45d8_1)++(n45d8_2++(n45d8_3++n45d8_4)))++((n45d8_5++n45d8_6)++(n45d8_7++(n45d8_8++n45d8_9))))
def n45x8:=(I 480 (I 192 (I 96 (B n45d8_0) (B n45d8_1)) (I 96 (B n45d8_2) (I 96 (B n45d8_3) (B n45d8_4)))) (I 192 (I 96 (B n45d8_5) (B n45d8_6)) (I 96 (B n45d8_7) (I 96 (B n45d8_8) (B n45d8_9)))))
def n45d9:=F0 (Y n45w 985 1024 [0x6fb77e5285f4e3f2942f837e5285f22dca50be10fca50bea4e5285f707e5285f707ca50bef1f2942fb4a72942facb72942f94f94a17c9a7ca50be84e5285f763f2942fa4b72942fa83e5285f72b72942fb29ca50be629ca50bea27ca50bec56,0x1d2c43b0ed644b9d11e77879de9e774c33d3f79e9193d349a5e94775e9403af4a1b035280f7352846e6a5072d6fa50b051f4a168efa50bc9dca50bea9ca50be53394a17c49ca50be61f2942f983e5285f0a3e5285f5a7ca50])
def n45x9:=(B n45d9)
def n45d10:=F0 (Y n45w 985 1024 [0x1a50be])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q3:L n45T 3 n45d3:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 2) rfl rfl n45d3 (U 2 512 []) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n45e3:3=n45d3.length:=by decide+kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q4:L n45T 4 n45d4:=S n45cfg (nx:=n45x3) n45q3 n45e3 rfl n45d4 (U 512 56 [0x24108914864521914864120904824521]) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n45e4:22=n45d4.length:=by decide+kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q5_0:L n45T 5 (n45d5_0++n45d5_1):=let f:=S n45cfg (nx:=n45x4) n45q4 n45e4 rfl;(A (f n45d5_0 (U 512 56 [0x361362a6b2699cce6c94476512479496472093aae4d2534cd1e1249148d56ab55bc956ab349a5572690c8e452f90cba452193cb658691b9a4d520341a0d86a,0x2e930d46a6e19db86a351a8ba6735422572290ca89b1e6e175b9288eca64e6432175e06432190c8f078190c9259248cc86532c22532290aae4068901a2406b,0x7239350e4ca381c99632393546872381c934a46a6e131b86a351a8d46a]) (by decide+kernel)) (f n45d5_1 (U 512 56 [0x559a66132349a4d2692f1a4d312349a6633191caa1133984c2612c6f9aa5f2e96cb0d52d844b2112234914773590cae4f2a35492472a351a8d46a35174d51f,0x49e6b3594cadb7338e97e5f32894ba626a351a8be6a2f97cbf3492cce5b3298ccc765f1d178766992474d332]) (by decide+kernel)))
theorem n45q5:L n45T 5 n45d5:=n45q5_0
set_option maxHeartbeats 0 in
theorem n45e5:170=n45d5.length:=by decide+kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q6_0:L n45T 6 ((n45d6_0++n45d6_1)++(n45d6_2++n45d6_3)):=let f:=S n45cfg (nx:=n45x5) n45q5 n45e5 rfl;(A (A (f n45d6_0 (G 458 n45g_6 (Y n45h_6 494 512 [0x1e2335710d522dabbb9fdc873745c87d0f2ce57cabd0720cdcff26f3dca791e5cef25e55c239a79ce49ca7cde6328e27a38dc884a3186fc9f9b643338a4f9a318e647d3be2492e8924996b2493ea4bc9beba91fd52725695928bc8ff1721c9,0x321cd1a43f4833469d70efc9ce4b84b959cf3bcf66dcc78108bdf98695fcfa337de1ce396735d1465fa28f5228cdb20899e8a2f2da78f51657cbb9af2de67f1997b8e638d30f73f1e32fd1e28cbb9572dfb8f1e3c78f1c1c665ee396e8ca7ea,0x649e4dc9b13abcf83ebaa0544da647c8f2d6f647d13cb5bcd555687d0fa335b2738bce7257faee13d3d393dc9e892c64924d039f64933fc96969a164b4926933cc941da492468bc492458c49164dc69])) (by decide+kernel)) (f n45d6_1 (G 458 n45g_6 (Y n45h_6 494 512 [0x48fb71a483a3bd7544c94cc94cc83a3729da6726cb26cd1ba92f4bcd9266cf71de9f7a6b5e99373b48e4bd04927d3ef4bedeb15bd395bd23ec2b7b5a3f555175d35bdad1febaa3f26cd1df2f47f37b26cdc9b4373555d3650dcd1b92e7a6d0d,0x68d6f2154fcd6a171b9eaa718ea3d43ad72acda97984729c3354fe27c58de08d3f378d6bc15552a2c734d52af92af0cc29dd1318f4f5f6bd3cba8f854ac849297d1ba4701debc1984ac42266913ebcf06cb88990625c20de6a8106b9e0fa746,0xd623ef0c21ace10bc3787423f0a042146177abaa90a428b97906b54bb2cb2cb2cdacd7635bad7ae9aae52cbaa6d6e86d0213747d0aa5da8e15a0842196799ca0a4ba5da86108657e63])) (by decide+kernel))) (A (f n45d6_2 (G 458 n45g_6 (Y n45h_6 494 512 [0xd9644b576134535536282aaaa5aaaaa3e5ea955eb1540ddabf74338f89d0c625a709bf15639b74b2810ddab619afbde8550aa375ae699554f2554fc913ac7e4c7f2152db1d3f46678757ea3d5b9a84cb4e697e8c9f4519a6a872eeadcb734d,0x3fb11cb11ebe7edb3ef37acb61e8a221aa28a0d583bd0dd4428a215560f3ce1c32ee898ad9e95a0ddafe19dfc5e810ddaf619d7c1e976bb8477a386f47095eebbc3b25cb491573ba10d730dc251557a88e427a6b7d6f093baad2d56b5a86c,0x12d93cc5fb1e925e2d5a490129f2384924903362e89502fd2ca831e76d19306929af8b])) (by decide+kernel)) (f n45d6_3 (G 458 n45g_6 (Y n45h_6 494 512 [0x12a8bae566b5f175ab6cfafb96c40b53ca4be2d8b676bf1dcaba317da7a12bdf8aed5e5b5a74ad3d04c3768d078a2a03ed7c50828a6841d02d4a95367e8b6f65e8cb0a72a54a9b36da11e4f9a2459924e49ae0fb2ec5a3c16920a5ffa2f3dfb,0xcb32daf95fd62d84922e93485fde34adfd932c5348a9003245ad9b8864e45ddcbcb6a3a02f193d78b627275c85baa2dc67ebd057aa1205550897ddb29545d32b35ad6b542f5ee28b73cbebee3b102f3dca78a53ca735afeb01407cf12fbbe5,0x3edfbbbb03e07c07edc02d45fe7cb8563ec5a441d2492cc0624ba4ca35c359ad6fbe4abbf6f75c34163dc2dd56368adba0396ed42415e0badda034bc696dbed66f9dd70ae7c6bb1e5f5e832131541c9725909808378493144ed9fcdeb2ad9b6,0xf617c265e])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q6_1:L n45T 6 (n45d6_4++n45d6_5):=let f:=S n45cfg (nx:=n45x5) n45q5 n45e5 rfl;(A (f n45d6_4 (G 458 n45g_6 (Y n45h_6 494 512 [0x7af1f7b762a55dfc9576eebdd30ae7dcb2f8bb8e5f1615c32f2e4562c8af97777456fc6fe771dbb2f2e45653515f2eee8adbb63a7fc65b11db3c3f6b66cf2db4bfe328f8f16d34d5af97787e5b819ad6b6af0396d3da3b3ea7241ca594b2d97,0x4b09cb90eb0b668a1bceb87917216eec7f8fd8715f2c6c6b7df38dd15df3f179c4738fc79737e9e8ef7e7b0fcd72af58579ea8cca4d23c5f7ef15c4346743f1de0bc368ce8c1f44d3ddf61e21cd5ff8879b1b1e2c658d958d8f2c06416eee,0x1c819b2e0640b27dfec9f7fb1f9c9650f23d8b0b21e4badf8fe53e4b4aca0f30d940a8308424d8d038a6d5c980f3fe05d272499ec9e7fcfe721e43])) (by decide+kernel)) (f n45d6_5 (G 458 n45g_6 (Y n45h_6 494 512 [0xe4a8cf75ee9f75c32f727b88a2dede76c53ddbf2765eeb765ee4f7171a6f0ea7bcbf52edbcabcb795c622f0e4f96ea3db38117b483c391e57a876bf2993fde793f77dabb4fabed1d9f02cda9ca793f35954daa4aa6d52584f94f308f29e5f,0x936a83933df27f64a56526f49a1dfd92e17b9abb07735760e1aa7ab273c356f583dacbe4aaf7dd56d65b59782b36826d77cf35bde14333e6324b3cb64117b785f9f95f95ef5e4bec8e5a269457192e4a2b8c916f3de32d53bbf92ad62a7ddb,0xf992f23f9a6de3b7f8576bc7d2f0af4bb7f6ff822bb9ad355ab2d5d21777a91850c68518c2ba04aa1410bc76ff42a853eb57a17d46bd264f12c3578b60502066b50281086dbd268fabed6cad9359b2b9ec9d34ec99bc9d75c067726832673,0x12e9b])) (by decide+kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q6_2:L n45T 6 (n45d6_6++(n45d6_7++n45d6_8)):=let f:=S n45cfg (nx:=n45x5) n45q5 n45e5 rfl;(A (f n45d6_6 (G 458 n45g_6 (Y n45h_6 494 512 [0x7cbdd2840cd43dd85fb8a5f1cc2673f5c0183c9dad57c7f55edbb729e4fb755ed32f97087cbf007bc7a5866539d4dca7305b7bc0f1cf01f9fbe8dc73255e5156a7d47a9f4fdffa27bd47a7ccb74fea3bf7078fdbb4dd877aebaeb97337e9b,0xf83117d9e369fcb7b1f59f9a5f5ff90fe134d34d32d39a69a6d976cd6d5fc47b1ebdc21bdbaff5dd77977adf2bebb64dab366c65bfb6cb7d67aceade1f2fedcb6e673dafaacb1016e1bd5f0b6040d3795cd8af9e3c7864078f1e3c65e197a3,0x93c1f5d0e9869b046634d7069b36e72cc7dbe59dee53bc72229ce46f46feeee70e22f196db8190307b3cc6b363da6c9b65fdb75ab14c30c30c30c87635a66d7d8faef0711b06c3206235bea3daf83b056c18304bf986f3f618d34d2de6cb])) (by decide+kernel)) (A (f n45d6_7 (G 458 n45g_6 (Y n45h_6 494 512 [0x69e5f17b77de659a7bce97f27466c62b9b57b6a043760b41eeb40f189e0016df0cc94dbb76eddbb450ed694cbb76eddbb76eccbb78566a11136cc56ac15fbdddc645c61861677b94ef1c88a7082ddddde8f9756e30a6184edd7dddce1c45e32,0x12271ecb9d64703d8e411031448237fea7e06410311b0c6206221afed84d11bd4522258ddfc20837e42abebef199df7aef31efbd6fdfc92b56f79afacca1ba5bb586ad91af465564b567b281960843765a8154c7ece92563bfe77d365312e33,0xc67a1948cf9af07f335f90b61318d3969cd33a58c585227dc44ee6871ad07c0f7ded7e3f4da794616cdfdff09ad9a65a70b66b387d2e9070a297edf1e7d96f9ff367c08bd9c2e2f2220f36d1818e3745e1f13ccfbdd1dbe8a3d48da442d])) (by decide+kernel)) (f n45d6_8 (G 458 n45g_6 (Y n45h_6 494 512 [0xda078e4f5af1df232f1fdb6497bfb5052d2c11f72d4f2f6f776eb71fbc8fcb6fef38b06c0c8f78df0f56e7a670b333671b3d])) (by decide+kernel))))
theorem n45q6:L n45T 6 n45d6:=(A n45q6_0 (A n45q6_1 n45q6_2))
set_option maxHeartbeats 0 in
theorem n45e6:783=n45d6.length:=by decide+kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_0:L n45T 7 (n45d7_0++n45d7_1):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_0 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x7e840056ab41c1e6c2e0254095825201c1c1e6c2e020ae0910f7fbc40025c1e24b461ce0830470e704b012f041813406e02dfd92e1361704dba96d6b24c0a9250490155415c2a24e154daa2440bde55507f0ab2ace248c152500acd950fe16b,0x9240536efd3a367c3e8605904cc13205407bc7a0f7ca6b6010ba26401a82a0e5142dab600e5042de3844a43bdde5ef7481fe888bf22522620980fa9b2a23dff404847a8024c00ef03061e00b64c8281830ef05b2648c4d9523a40f3b416e64,0x2efd4b880dc72843deefd3a6e07d75e5f5f51daf6de380e414038392600e4d41400d44fc03fbfebe88a18fa6d9410f19c731c1c609f07473877e95adea992a0549a82a4941555f7a9c9b82a4e81526c0aef736549c02a4a951e7b3f0ba82a9b,0xbbf5ef1702536efd7bcefdeefd7be5d894a05f4efd3a347b82fafa63f4e8c74d79470eb6dde0071de01c1c9380726c0a2007fa28c01fde0e0e5080d81f5f5f5f5f40ff5f44db28a1e3ffd149025c03ba38c7d17d17ab7d5ff7bbf4eb8500fef,0x177bbcbdee945079114dbbf4164135ed7fdc9e877ee442eb5e542778e705f5efd2311ce1dfa25e1de521ce1dfa74738d4f25a1d20c1dfa2592c04183bf44b2501d9b778d9c95874a007793bc8a5874a20748b163c9f826e091077eb518f7bef,0xba5203b422222421dfa75484803a4ec17bddfa206c088ee2bef0ec9207717e884a78f78f7051c4a64c4000b209fbfdf3737eff794e1ef29a3df327bca602740a582f7fbca30f7fbc9f0f7ca62ff5ef1ff7951042423e5287bc7c883074a08,0x94f32a29a972174a28847c847c888aa074ab877bbc8ac074570748a9896358e7189550a951560a954daa2a61de54815543440d105738bd5a7436076faa226f6ffb9ab722a1eb1ac70ac49bfee688addbca87ac6b1c2b12225c1d0777bbc8a88,0x81289085b351790a28a8a3203af3975b252352d8f94575dcc9002bc1cc8389ee4902b40af878b9b9b3b394e6e9040eb99381a1d737313f36e6efaf26772e51dfb4678aefebb9cb9c7d6666782548ba0eaf5b1d60d0232b91049e43514afa,0x3f44ecb2c371dcdde7c844df6e6ee954bde443496358e718b796605ef22b72aba444dede55e965cd15bb99bbab0ddd1b9bbab0dc99bb9933737373775659cd295ae72bf332bf98e73333e7933321c1a22c8fd74e66fff3833088f511d687a8,0xbbf567d0fd9f48ad72da09a6ef6890ad3acff1e868a6358fd016245ae9ccdfc8b2df5bbebe916ba87ddab3dbf51ba14089b88ce7e5a4168004a902d43fdbffb381fab6b342623edc221111f6e13f370361bbab2c377459c0300efbdd1b93fa,0x95f44f90a345318a6a5c85d28a211f211f228a28b88253cff28a5a45eeb1ac7c85b83a5c43a578bf9ae42969e7fc53543d7984cd5a8e5b41393ba2e005bd7fa56fd1d916e04e85b416e1f5f5f5f5f40ff5f5f40e57d16f051090930756029f,0x14ddb2ba61335f6d95d309a61b85e46d97bd1ec25848817703e40fd85d8179162b55f15a7c937a7615d72ec0ba0cfe2ea36d963a2f335c38cba82441d17ae2eab704759741b2c9102f021d6bd87e6c3f04f48b5d399badcb90a4bb7f37906b1,0x12f81ea1854bd818f538b3ac639ec3cbda98c8fb6c3104ce392dd867bd157549ac3b67b95a4d43f63fde89e4ba6d9effd36c58ff7a279536da5cd1a])) (by decide+kernel)) (f n45d7_1 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0xe39e17c004c008e5f808608183089850610225f0ebdbb46125048c19c030bd8c3238cfcdcc780f4060c8e323e19741e785e301c23ec0200c597d089810b1ed67b0c920186f87a088c58f0f0c631ac787952f65b0e9da3db17d11dc5d3d4311,0x21ec6df6a9c46c38fc3fbc366be559f308af69da387d966fac63cb01c2667ec39873e389810b1854647188c87b031ac94019a7d2358d6b0f632a5e5eda70f6ec60018708ac93837183d4719b45fc3a24c111888cda025f80114417cbb45fc47,0x2a8c58546301531c0c682a4942a558c802bbee9ec3ac25d415deddeeffb97d0c249075ccf87488386282a3120ad855d157565853995d322a4fe0a62417c1f7d4c40470dc5847874da76ec1ec65ad539a231c46bd8c30d963550eb58f618211,0x130433f8c68473f8d68d963183d84c30823a732a3ae660183063422c26b447191d4860475ccb855a8c758551aa055cd87eee6648180063075cdcab8d4816c718e8c882fe0c58cfaf7863a2fc008ea0b18e8c60c49c13a7f0531602d024c305,0x3b6c3dee132a0100ae71db61b0ad9acdf3360c28cfe61a635a11c367bd1ec2604806f39250549202a64c2a32231c3120c905b32c0cc85b32a0cd05566183154d9760efeb99901ec67f18e06fed963db4e66475ccd030818584d68f7d590ca0,0x1cc738f333220925f25f659f63e439953442c617124c0d087899106885960bb1caeac7374539b6116585580b43a2b60e911dc5507f0552d548d9a006183ace233f6d963db4ee71c39ecce1ad5e45d07675b1d60d00d63f3c995f93101872a71,0x23e69c3a2a6e6942269023b41c24e0d3078992069c596596e39ad3ab2cb0aba29cdd48b2c29cc9b9d80b43a2ae9cedf64b0b3074553461d6d13246ec16f9728ecaade03a61c3a2a9a406ebe7955be820e7c5ce759d3bd91892be5ee73ace95f,0xba2aa8d081900a99306b03099d089ab08bc4c5034c060c2b363444db095e136885705dc110909554f12aa96cad8556d52a77aa9d647a74eb2395ff03983d871732aa8d40543150c77fdc6151754e7b7dcc63995543e47633efebca9dcbb995,0x7efebc99dcb94ad2a6eebee1cdcdec8787fb9dcddcc99b9b9b9bbab2ce694ad2bb0f2f6579db4edf61d963db6d4c647db618822a7430a8cc6700c2aa82d02aa862a2f00bde57aee79870d797b3064706607b6dbcf038b654cf02ab655ccaaa,0x3f7779790ef35c0cf820e58556dd153401d59659953a2aeac73db0f2f660c5edb79e0718765ac63ce3eaf6dbcf0bd50cb150c2a16815546a0157354a862a732732ae9507f0e632050f32e0d7078b9b9a34736744d0c748207461377b989f9b,0xc190db74830e5270fb6c54c1b61b6678ef56db6daf16e382909361675c4d4d572a4fb99529de572e71616167b7f6c3dbb7f888fdb6d4d8e7135e187389b00ce8e714c2a6c8266db454d882aa952a54a9ccaaa546b0150f60d102b61534e1171,0xd88dd84a4226b610204004761d361eddb62a80de8db33c77ab6db6d78bdb12e03060c7508009a5eb06c04085ffb1ec4ac1bb196bd97bcd0e306bfb5631e1e2540dc8472c3d0d8ba01f9978bcdc0742040fec9488f60810b588104d64183ab,0x9540e99c8bfd25e17c948204737ed5a4b072baa6a4ac232702b92a1aac25d42bab494836e1d7259659659c8df6ef3])) (by decide+kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_1:L n45T 7 (n45d7_2++(n45d7_3++n45d7_4)):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_2 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x4ac9bb65eccccdb6d9823c6c10216de33696a5a969ba06f03c4db85b78cda5af13d485dc10ad934ddb657235f6d95d309a612b0ad7bf3749b6d95f2b91afb6cf74c1f4c37407fed5a54e66bb2f666ab1ecc12649505b176099be089761cd,0xd820435f8d69ad934da147951464075e72eb64a46a5b1f28ab36db6cae984cd7db6574c26d2fdedb6d99b6f040874b70ef3e6f361d5a2ec75cdf05f5fd7563ea4b8081161b800d8583061b906ec58306105a05e07bfde5502d9bc08f34bc8,0x74e66fe4417047f5bbebee2d750fbb59c62fa83d4e25ec153a833ea9341c680747041a4ddb657235f6d95d309a65961c00b6e82e05b74adfb876f349bb61e57a15edb2bf9a737e36c15447d82a88faedb693c71040810239bcd37dd2b55ba4,0x1dab603af79c618f0026309fd1de04c613fa2fa11faeb9d207b0ac8f50f004a21c508bc22be8b82ffcddcb3775a2cf9eef222fedca145377f2fc9bdbd8fd4300b1222f83ae74422efa1c408e3f6ccd8d0b6db6d48fd8fd9eff8d630ac48b5,0x1eb9d31d7c7a0136055191d98a67283cef39d90f393cfb3cef3ac9b7b60c3aeb22c86e63ac1d2d4dcdfe3b016913f3f9fdb6554712fe0e48cfe7c9a84462d17e0b472075f3f9f6ff79dc5c7ea6df963f6d86016245f43099c707181f00047a0,0x9c21d73082943e4152aeb9d018c10cfecf9bff9bf9fc7c8226fec4e00cc6fb40088ceb9d5060c67f3e7c8138030a8c2bd73a80c08cfbbfae55672475cba0ebacfa3314faeb5d7cf3b5583d7a9ecebe26e191044df590dcc796370c003960e50,0x3956fdc68792d49fcfd1bf43c8a8aecdff59ee56dde72c7ebd4710531fb0b208b773ae31cd089cc1b6d8f23ce18ebe30a33fa86ffe6fd31f21b3f96b2ac7b88873c0821ce007c3ae0590fff3960e4003feddbf92fffe2741948066008cfc3d0,0x103e36b43edfed0fb0593f0fb0cfc5f6f71e3d87a75ee2e5a44d9e97cee01e8bc94964e403b63fe575ef75f8b8f93e0d345810c583169d1db0ec39ce26c01c6c089b11d058f43b7f4d8fd8b1f8c30fbd0ffd3687d956d0fb1c50cf6f2d343e,0x4bde456eddc889bdbcabd2cb9a226f2d3acf243c7ece97797caf97c289a7e0d0fd7d13b0bd7e71061b75f2f3c9f0dbaff464705c098ce54163fc7ec7a28409ae7fded2c2a1f492f18af1cfb71bd26dfe718b3a4e333e85007d8c39209f81f,0xc7d3eab58fd7a8198623d42d8fab51f82cfe8cf7de3e68904679cab21f60ddf4e7d47ab21ea14d4e503c8111b009b9baf9f42381fa478c00ddca4bdd7e71f25af1fa9b7f888fdb6623008430e821856ad1df0059dbcc38])) (by decide+kernel)) (A (f n45d7_3 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x1187843a0c067e8510378cfdee83f8d4141fc6fef741fca75d38d13dcb7d22d7e766ffa9af4218286099dc567479b33ece574be5fd7024b672bae574be5fcb969bbbcba978430efbae7cd7d4d7a7b8b53c2a0ffe9d96ef888b660541feb3dc7,0x5d3ce0170747a845cd13b8a7631d5afd8c3e3738c4e714c7a18b63008a6738c1e860119f5f433e860114d687ca9c183107f79fd0c267940da1481a63215bff9e8e30f7d878c0f4eac1e8f103960f082fecb2c171f28c3de4c07bfdf658ef43a,0x17d00083400407018073eb26cfebb834d32b9237c6893ead7f8f5007e88ed883303d4011ea1cd123b107a02f7172d26df781f791db1182e3d0f42e3060c2f7bab060f8c19fffb672158e3f6a639a11c79e600b823888fd9e30469b1d8c74e60,0x63b9ffae9f5dacf71cf1c9ce11e56b99f0f109f3c2981f688f969eb088f5c4ba4d35178f9d7ddafa71a27a45a9a99ed9bfeba7d76b3dae9a70e7af54faf52e949d57a5debdb163fde89e54db6a6c771443d200cf9bf85fff3c20ed8038a58,0x44f04f794e04c440207b07bf97972d08607a8fc2483d7e3d7be38b411c5988f33387333323d2f9dc11c7af16b594d0fe8475f08607a5ed8b667b4f2db7fb1f4db7f8a98fcf7f9c09b8101c0f5806807ae25d3d9d7d0a823e9c689e916a6a67b,0x38dffa4725bbeb33daaff431373fb67bffa4d43f6c79ef18a98fda75f8bb491801d6ee43c0496a31fa49e00e11cf9d7dcb74e344f48b5353f3b37fd4e388feff7c73da239dd127b847e1e1939e24f488f323d011e809e303d01910ee01e87a,0x3c98797819847335ec47af66785d1c7602399edd9538eddfd0f93bc082e093a406b13c011a1e44543e6de4e8877f23f114b8d3e2009ef09803000b075c013ce113d8009e503061511ef1833e91cb5f48e4b77d667b55fe8626ad6db4e208cfa,0xbb2481dc5fb879b24e980603f8787fb9dfebe89d96586e3b9b8f953984f44f3fdbb5993163ff2ecb7e3cb27641d61d73ec3aff9df079072f2a3ca88c14882839797972d3d40fa8669ded7d3795a771f98917f4cc2326ccf6edb0593ee3b6cf3,0x2447edb1dc5c7ea6dfe223f6d860163f9f41f88212cfff92d9fed67ca336ea687d99ed57fa184e1f6da71071fb7dea6ff60b27dc76da71071fb7dedfe54e3b4cb1e7ea6dfd3111fb6c300b1a1f3f4ea924ea01ac7e8f3e8440d83a447715f50,0x9fa11cfc8d8780908eea8fb6189e08bd968688465d6a9bef43eccf6abfd0c270fb6d38839c764b77d23bfd82c9f71db69c41ebc513e54dfdb531e7fbd13ca9b533dcd537de87db43fbf6c164fc3edb3cf931fa9b7f888fdb619fd350fd8ff7e,0x4b40da6161ce27f830e713fe19d1ce21c02623edb4076faa54a9ea997a81109c399d0df8b610e1fd0abeadbffb3a2e21c024274365552a54cea9533955599d6342023d0f0e7e6e54985de7b8b3aa54ce5552a5599d634200399c439f9baa,0x75a8eddb2d3337fa868602282c617467c40a3c975ef52c728284e1f8b2e606ce80830b895704fed84ff0677a9ea1dc779756da2af5686c0e3655433b0ed22d906d3089d010c6d2010c2e2ade4fb54ff1dfff0496755b404c6dafd6390861000,0x6665048da9f19e3bd40884e1cce86e50604421818b0007ea4323f9c2d80affb7fffd048038d81dacfc42a2779f8b0004b582bb56bea37020880c100d022ccdfea674476047666ce07ea6608847fc09802604])) (by decide+kernel)) (f n45d7_4 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0xedfdbffb3a0d1b48381537eee550404502044570295bddcaba3fe19c77dbff52051b43bfe81c2061b48e1de1b42c23a0310da39d7aa2ac19cb48da2bddf6bbbbbe1b454dc09bedf1ac76ddb7f1b670d815ece3f9b89211c610c22088225eae3,0x8d56360552a54c2a99c4f95068118a789ffbb8ece2cfdf1fa1175eea5edad674763fa19f1bc6c60c2ae227d9c4f8130ce559f6b8849082cd9ce7d4cfb59e36076ae6441038cd98490a956db6db7f1b4001060db2a54a8622e2e210c22b19b95,0x38d9541a114d61c170593ee6547cee4fe0bfb3a3b76ed5a12026d5a11007cfff41c100802cd9b3372b020b003ffd5fb0edc6fc5afcfffdbfb7ff54c2c230a8c024116118d5777fabea41e0aed2a54a862a36c1de5a82a5431118e2c285c223,0x1f18db91d916d74ef7f3792417cae85a08ecfea0bc3c3aad4b48ac2af4c147b56853931e08ac6b87581047d61666a4f8dfb87dace17ef0e157b4392febf3e42ccf9f12f2f5fd66b36c5ebfb4292d9658558585846882a3440c68081518d56df,0x1fc8a87ac6b18d41223b229722f8ba543d6358c6a094bbca687d0f58d631a82452ffd0fa1eb1ac635048882a8273748b6ba77bf9b91139939ba54c543d6358c6a09c30ea1b0e6547b5687083ae6e74615abd09be5c88a4adc8890d074ec8b59,0x1db2c218a17c38d0e0751008f2484e171cc37a8430878515b4a2ac62015c7e43a00ed43836d95671c5b52db6d86a0913996227346879114bbbe291c40ee3f6d874a63cdf16da96db6c3504b6da96db6c35049bc6b126ffb2624456f2f14bf97,0x75578f8d85203621d6f8c0fedd5fc0742ee9110c27a7c1c4e5c44204f4f8389f3110824443163cf4fa289d827508e4b612d0472811a8543e7eb50e0d63f48d0f2229777c51b8443e00cf9fffef43c36ed67eff781fc6ed1b4da5b6dfe2d90e8,0x1db9de445fd0f5c436d0dc7fdcd14528ac7ee68886b1a1e6b45db8d522b79a0e145222259c113f1f2706446166075345a075355352230546e0229512a4481526f089e7eac9f93e8c413c48a0634e23e36820a8fd2849de526450f92c4df0fee,0x244358917f43fd5ff56f97eba4d4bde0efa56eef29dc98dbb7915b911150f613dbdbc7b93f434e314f4d6177a27140e227062410bae6eb1c153467b410e31467a6a261f71bdd351282ac269118d59287438445f950f07cdb1b8f221ac75be6f,0x13fa1d4541140472291a28fdcc2])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_2:L n45T 7 (n45d7_5++(n45d7_6++n45d7_7)):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_5 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0xdbb9ba89c3a46888addbc88d459745609cd168244a115075951483b288a34514545222343201a8b16295148888a27345806b128989114444ef1ac481db668d1a592dc7488d111b70e98a05f7221fc86a91af222fb9afc88d4545822a2b02d06,0xed2264dd3eae7f551a6d3e1e91326ac63c7fabc395f9e2f6daa5aaeea914599ca99390752a8235aaee2cb5ed75da646209b0f2f5d76d32310413a2ce3ec33a66baccf9ad35d6c7590308cae644124fd1668f226f2222dadb8735b91a22223b,0xcb77a0e87d0f3fed639c6395f6ddb96261e5ebaedb61cafcf2873286667ccc925d3f0cccccfc40c972759de7ba66733cf7d958d8fab1ac8181ccccafc8820dffffc68d1bfff390bffff9c50aecd5f6da366b591f4db2c741f8b3f1ada999fa3,0x75a6ab1cae57c4d75d66675d759995bf266669e8f4ce2ff3d5e99f47458e5635f135d6474d563958e4f1c43821d222eff7dde0dba39c3bef7dd22b7a388d629b43c8addbf508fdfd31ad176d99b163b7084abdbb7e26c458ff57cfd9eff910c,0x2a99600c3b559fef86a8fb9aa1e6b452221ac599f9349a075e97dc863bb5f687dbb7c3fbb5579d92b177c519e9bf734456ffd0f35a2edd26413b8445a8db3558e704d6474d56358e76badfb2bf4f9d338bcbfd95fb87ead63958e4f1c4d7599,0x1db554aea5546e05437022c3a89c423bda395f2ad47131611e846e11b047811d047206e01b83575556aa3b55288d5138fb056aba89a85ea11081f6259d9d1c01f611d8455da99c7ad476bb4508d823db4c616fb68d023308c815d54d6114d,0xef6ea7e0eef69106f7b7b49037b281e03456aef6c1c6def7bdedddedd5d637b45230222a81d5a30c91423aa54a5771d54c486354aa4e0ae9babaa577b2715c7691c024820fc9f451350452584762c7e3d1b8654801c727c144c61149a1260,0xa5205b4254090c24f1aa37024709140dc1ababaa9c06aa3b55509c7702b5755638d54c009b061e11101dc3f6767482077048c115758c19d1decaeaa32e9bb4d33814c4a01278d561dec9a6ba86e049206b81b812381ae06e04641250ded3d0,0xbdd1e029d1d04cc0a72ea114841d4fe1d4ca32230948233094023f1bda620990352680eeb49b86463261099c01b0e81b0eaec0a08228ec3a5aaf7ab4708e46d52a3ee206c38eaa350ea47541e026b202297c23aa8ef6577b4d28c604a61200,0x1289d0a18e0886e0559d950d52ac27ec98c15d5477b269bb2baad8f71d5d5d57518d1b5764c41180d5477b610dc1161d225bb489a4e032808edbda2ce57553c84536049409ea95dad4d016da4871d5714f0114d213385b6900aeaa953086a,0x77df27708f430a5e055298db1eab38d088fc9d0229cc6abbf3e4b0114ac354b5745db45a6a677eaaa61716a4cc1525d0552e02a92401803fdf2a3e452aca8bbe551f02ac27ec99015d545240c176590156c78ff08aad5453704536850012a0,0xfde93f43f28308abac90b6a0c3b382d0291484d853714ae9bb2baadbf57672aa8f2041daaa820559caef6ce54a67c453393c1585c5a40fbfdf6213eeea50fdb6db1eb5d400a6c9642295c2951a04f20d7db6d95f116c3da780eeaba97c50810,0x6823803aad94202a0e56db056187])) (by decide+kernel)) (A (f n45d7_6 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x6aa16832cf6ca2bdc5ca2b79aa4990e97ddc0620993e0eaeecbb14a25c52829720746829f50e1107a7ce4e6a8ad6f7709bca4e0574660480c6c0b4c0eaeef43b2ed190138c5e1b1f13a8719882ed5da388e36e91c50a185c54304dcaeab671,0x6eeec480120332aa9024013f0d6869a8a0a2c4a3a0d573a3802751c01e51b851e149812029f26a581a1d934c9b95cace28daafbc9b95ff46d31a5c14d2658d2fcea4473b60e8e0b812fe10b402d046c1951c0b411cf9d55440470480f9d11c,0xada38efce687b6f6f92e4b35521050a1429204d48847a02d028201cff007d56a5201460472ef4efc77577e3c9af00faa4da94680d61458470fb0a286a93d555123547d8284e272d9550139400d740fb01ac1523ec2391e047611c8518144865,0xe1389c9ca401955855a29f2965047e1d8af717c6c7ffd66857b0e538f9929bb6db1eb5e64751cdb6db6d94a0e980ee9511c476471d5281d07f9c8a991ca6d91c2471d529238458fd85dd6f6f1ef6db6c1482941c1cd7d94a0e320f60ee83c7,0x4a07072bf4c53814d84ca6abda643627ceb354a43607d75e0bc16306b6bb605c15d354384d4dcafb2bea940bc2980b2c3b172970889e94e97554b826514a6426e295982957026272651420dc415fa4202406b2b663da778afb3883508815208,0x1e11fbb8e0dc70a4253bd3acd90a43e720a435f4b5aea74a853eebf38f9117fa1480520eaa203d4e46b18b17ef162917e476dec7ea625cc7c5da29e458f1edbf6625c8b39eaf9640686a7853f1d4e813fce90c29d04ca281c9940f7a26a9413,0xecaf2993a113a4a03e202b1bdaa30527da03aa4914faa105df3e53dec4e8c9c143c4e91c24609142a30271389c4e2713aa4027c27a7d5a06713aa014f934da09d11b01c58285201b03f6713b3d0f92424d452a1606e3933488bfd4881500274,0xdeaf57abd03deaf57a07261485e8a53629fbd3b325ea9f07072a9f07bd2a81624e0a940f7c22e07d24d55a7dab24d08ed55a7da9c5a8ab56aa8145e3abd1f9edebeeda92606aa7fe66a92747d7ddb51dbb892c09e68b9cf57f2683a6abeaa93,0x15520a07269aae6b1450c3a2054a64e86f4ec991cd212e01e5c5c089700eeea2ee8af529ada0eb3669f8bdf8f4fc55b423b366f51685eadf57e9f74b9b77aaa7127029c07a9528054c048019239e03e22f60e4d4180749e15380754c2f57a,0xea8ee05b82af0a742a70a5c09ca1389c4eb3c09d1c2713a384e45103a503b806b057e3b86c9482a604e9f44480575a2361bb1e34683c5a2b7d5f076af9e8d2ce2601637a9a17ab7d5f8b42ff57d2885541440])) (by decide+kernel)) (f n45d7_7 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x16679457b8b94562515ef60d35f47180394ac8130726ac42540abc3a68a281cafca30072641b60e4cb9b4641de14305581298274fe06a0a94507fc03ea9394d518da4f4fc75a409ad6098aeb54226c003ea930d609ca63606c3b86a9314836,0x17417847693815c822a613d24e0f9f64b03613949c0ae79537ce0dbaaf469b1dc9c095c238f5aeafc3a2757d94b4fabd0980b82bed4fec0e0e4f6cae0bc232702ba0eca75c4ac04e427a458ba4e89dc53b135a4af4c6d8a6ed4aa29155f1b1f,0x34fa980aa9fa7d1d4f9394f14c93215df992f4eac20eca75cbd15e8d1aa2b4edbcec4c7c9c192d8471f2701e54df3836eabd1a6c7727025a0e89e943493a2762734357b6db6c9646db63d6babe0e9021b2969f578130170d8f2a09d11ed5d8,0x12efba895125d1df2ab103aca556187664991d53e1defac51df754f0bd03d3ea682aa7dd991d990af57a77bfdf76640777eff7bd3ab0411115e8af45dffbbbfef7a2bd3b7a2222ef8f9585f7fb9db7a5c0b003b324c8ede8d77fbf154f00707,0xb362d3e696101aa5025f088a4144d5740d6d13d08b9fe660e0716f1ffeaa07fab95cfca537629e68691546f6297853ee9bef75a3b94ca2bdec932286a915bc8af4ef7795e9d5be4445df3bb76f77bbe5edcaf4eadf8f15efcdb73437d220707,0x53482630da16f8c2298c28c0ec9e3bdf1aa840d4b2f5161318f9ded08e42402671aaf6f68109009982960b0c2224026504d5b846644804c62297afd7c62389009843b0fc3aa8a098c3baaf68eaa2426312701e06426be31168ab80dec0f5ec8,0x24b103ab003b168791109d159a15782962289c99e273daf13a9536027a82b1e82b0054d6229e5f0dfaebd4704d409eabdafddae543c1dd5beea950eeb481dd5be45896fc72b35f46a88e2e058ed69aa17ac7ebaf3d375351a09eaf847af8c47,0x31c5e38371d6a3c535363d55874fa0fdda993688aac414c196f77f5f808e2e056bc53d5808fd2c3604f8ba67b8fafa0eef77903bab7c8a4bbf1cacd7d7a85c0b1d545680473cfbfb2be29369968047481ac3bb6502113c3584750f13ea1ff7,0x29cc7a31847f40708eb8a5feafab4d14dbb35dc4dd6eabfbe14d4e416bba3c26b50734797a9004f501c3d01c23c5180e1eca71f5549fcf5549b538b5156ad5502bf311f62e49a04daa2815fa08febf511c4f4d4d8f9380fa1fb531dd3f15388,0x94e025c133025c72ba12e24a2f7f623f0920f304c798ae570a1e422d01c18844a68745ebfeafab71f4fbb93b0471f4fd08b1febf811c178469b1dbb94fbb153a8f5fc08feafaf1e2403b93a0471e240508b1febf711c178469b1dbb824045,0xa5a429bdf3c1d1074f015d85dcf4dd481dd3f94937587573d7f7ae24de167046aab30145140e0e4f30a63e3796603ea5ff3db926eabfb52222a770897fa0444759471c09704e4a5a616fad41db4dc16682959028a06211b])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_3:L n45T 7 (n45d7_8++(n45d7_9++n45d7_10)):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_8 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x25a98ffbcb5c03a790af4173149c02cf181c1ca077664079901c1c1e9f53215200707296b002b4803a25cfe718c5f57c89dc27735aec9914226f2b797354d6de7ef6daab554c074caaa670b5483927a5ff383a60162d2edb6a7fbec53fd5f2f,0x7efad77ee442eb5f1488a9477e3d490a6d8f5581d3e87ed4c4442e910bbad775ae910ba42e9e456e5d28f950a5e5dde47714a9426fc789e9b1e27a16a63f61cf74573453d9a2dae3d77f751fad78f7ad77ee4d7c5d7d5afdd7e7c783d31e0f4,0x67da1e7ea29481dd35e83221ee4a879b8069df47125b01da7dd18e95287950f8b93d877912b50ed3ee8c7694197bafe79fcb06427a0ad072badb74148e5ebf77175a07740d836e8f5663afd2f4a4cdf9ed641a2253572a005c091e4d7b5ff7,0x244ae03b4fbaee52832f75f75fe87c5df72991d991d8b4a0cbdd7e73b2a1e0eee4fc1de543cf2a2d283206fdd4eca87c5df7234688fdeebefe58d51c48a2c5a50652358e1ce4fa11c3ff6c7af63e2e4f811c7d3f42db6bee1e5e1c83bab58fd,0x7725df7db68edb6db6d999b81188e18389b0c06a01a818ae3ef83c7da53fe53476db6db6cccdc0b0e18a400579c5530a68701a88fb4a6076feaaa931f3d5555a1aaaac3ae759f8d51c4a9f93208fdeea4b5b214b322800afc01a1e68b27f0ef,0xeaa93f9eaa936a716a2ad5aaa05415795fff9edb6db6db6575ae4e4feca5072699b654a95d4a541d33694c9e0b8f07a63c1e8458ff57f61775bf1e0f4c783d08b1e3db7ec2eeb7e3c1e98f07a1163c7b6fd85dd6f296d81f29355fbe55d932,0x8ef8b0ee55c3395efb3d2fcdbddc5bc16e85be285ebf5f188e479e431b78c7f7624a68f3cf222b35db65ec3bb0324bcbdb6dbc9fe57cd17b797d9eaf83ddfff83ddf824d0fa1ffac737776ee3b8a861554aadc18ee6177a68e87d57ed639c41,0x488bfa1ffd0f3fed63579d92b1b75bd57c6a42ffe161588b40ea16cb7b3d5f176fa4e7abf6142b185b2dc4b75a0ab7d281f76bee9687fdc97007764a5065eeb3da2b840ed02e0589580e85c0cf63fff4b248515beaf8eb1b52e20371c776ada,0x57281b21b6ece7adb8e0edb97101b58dd0dbe940faebd7205d01a97386da39b78b0170dbfa6d93cc9f5b6deee2a5c80ab09fb2e60546e845728d956c7e2a536f71fa56a8e3147b4d1e44358ed6de73346c2913bca87cd0f3fed63578f8d852,0x9e9aba4230127798dee9b995c9999135e09522e83ab58e6449e0eac7d3e999117f8254abd5f1e667cf240a05f278333eabd0b548ba0ead63968804a1127d6dce313db68ea44ba05363c6c82db2e70b9836dd2ff40905b6e5d883b6dda2b7d5f,0x49c9c7d356f37161d86cf6db335db6d84105d1679bf01302fbee996b5af6a3004e4e3e9a3])) (by decide+kernel)) (A (f n45d7_9 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x2cfb2ec089033a2bac161058833b3b3a3b66761c3fc15cd2422e26feae7f551d3e1e9133f9f02e3551cb5eddab462350b4114615ea9ac63c30e6137c0edcfecab38e616800aed9698753d4c49999d73e548ba0eaf5b1d608c23322092543d63,0x55311727ff4976cd727255f39d19803f9cf25394e057688fe7fffe2482e04bc146423f0674f33235c0b7c5e16cccccddc71062340116ff2f793ff77aa33ae30675de779d6baf37d779de779c120d5eb8ceb8fbce3ef3bcf91e779d9fbe6406,0xaa673a351f9ce2807ff9cfe2ef11ff1403c8539cafda7869c3fffffff85bb022800195abaef760617ed535dc1743279d2269c8124a07413578125bb5a79e1d1a011205acb8229b76045b1e4eebec45c288b4dbb032affc9d16a019cabc9fffb,0xb2b0e05394ebc00ef6094ed48e847cfaf755b051c8da7bb590e9a91c05e829418be08dc14e22467fe60bc4f0fb249c1c31e9c9e64ccd0cdcf73f0e999134ed53332250ca360538c8cbee78bbb6a00092cbde4e3f77a4bb672f7938141bbfb,0xabaefffdfcd1f05f233eea18c8d4bbaee8fcd1f05f03af9d4319177b07efe68f42f719fcfba915c817b05e6028037c70e4d42f606442f11d75b0aa1cec6ad55e033eea1abaee8fcca75e20e485e611e029d1d829ca721f0179029ca7929ca7,0xf20ee438a3ba430c301393ba6ee383ab39f1ccf85fa7a1957abe3cccf9e4cafca4211f3e06c2253a2a44821d37a0b515b6b008402e03982401d70903e62d458e845b38f9afb08afe073a3f004e79c37fd3ffffb0cdb366a1d5f37522bd5b044,0x949146d22af2726e407052208ebe82fc11c5b1e783acac6b999939fea14d8ffffb9f8d39cafc0b81bfc9a04bffffff5c5781ae2bce71ae008a6c7f5f4008b7ffd850fffffffcaa5576a72a8b4aa553747508aa5574a2abaaf74aa4d979a4f3,0xb0319fded98d711e782cc00f4e1b411db6ecc37d828ded1ded98d70045b1d9888eccc0da04faec106f635c6acc849dd1ae1800394180848e06b848c06b81ae05a2dfc5a2d16b0b02d62805a42d6716afc02d4682d446b8168ee2d168b5848,0xc89333339f078198d70bbc793a75cedb68cdf5ca0df61000b01123da7f676db643836f68b31ae23cb3708ac7aaf6ccf2baf3e9203316ce9fd1e9c36823b6dc05c2f7b45840026ec007acd83a9240116aff11cb7b45240662d022df7d1b4164,0x333224e60145906acf8b208ec9346db0890055e37c2401643aebf4328b51c3168e60bdb6db6d85904526037c2401643aebec328b51c3168e611cdc5902d3b6db03308a4b0cc5a88e4198f74edb6e0eace7c732b5799912867829287835c09a7,0xbd0004e7a9fffc53dbb6d70b9ffffffc17547e1f66449d782548170eccc8824cf05d51f87866449cb78254ba40d53322093294430e08d0c9de7f34de0a5013e30d1253c7c24ccccca4f0c340b7be4e4ee95ae84705270f1860f2787d999da79,0x1fb54f545bd7372a8def276793a2f4422c4c1cb09503120c4475dd5b84d5eea1684a605bd737d6b9573d403743100c04154df375fdbd304d831006483130c0075d6c56873b1e90d516f5cdcaa35793a2f442294830d02deb9b955129e5958fb,0x4e60452b84ac31eb5d8d8746b8216a394a2d632130dc8008f416e9db6c9b95d34e74aa009ce364e7dfccffffffff2af27])) (by decide+kernel)) (f n45d7_10 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x193fdaa638b44dc731cc73be97415ef95efe39df749554ec7077c5aef7f1c76f44fbeeabddef9354d5609dcbf7de581f4b83be2d46864ef3e4d23d507950e684764b212c0db6c22411af8f5aec683a35c10b4808d94a2d6301336db6db613e,0x31cdf64213104531844a78e53cf7c0af702df5d9004c60a7d7bf27778253c729e67d95ad6bb84799999f9fcee75e13658d30044aa8ad848d57a2368108746e6e551abc9fedeb0473e97822f3ad0b5e7d391bfa76db1cff51cf86ffa7ffff957,0x2209b6d9f4c8115f223ef47b0823dc08ecbdad5b326e1164806bc42cbb02cfa630894eb1d1799f8bd87a1d699814e0bc016381d036114ca0a71faea02c583a98c2299022be0475e023fbebdc0b231f19f4c41129d63ef8f61047b811d9786a8,0x2b1eb2b66b1ccc97cf9c14d623ef667092af6a9992f9133e9a82397a08fb7bb0826db707557872b674333325f3e67d34044a78ebc26cb19beb981bec902f30b5e1d19f8bdb0f43ad0e8c98c629e3e1ef70826db1f919fcb7422bc82c6ea1e,0x3d792a603080623ccccfc40c972765edd4ed4ebdd0f752f652f6ea2760ba97b74d45a50f4bd764c0e70e0ca6d13c1d667c622274f06667327cf4bd9a0e67c92999a19f382f577e3ef667093acccafe9c393c1d667c058111fb325f3e705360,0x66dd6bd52adaaabee5aa763c0aea956041515aa57059240d45a50cf69c00fbec2c1393e93ec7fb0a04d771f8767b40b5c5ddaa1eaa4bf8ddce537dd435ed6d77f9fdd829bc0d92827276a8737d93839e38329b8492124cf8c4847f3e2ea40f8,0xc55e929166d19b6132c1736f18221def3939137ab37ab8e159137ab3736cecf3736c7c2e91ab36c0c2db9c100b70906acdb3b38fbc47e6e6de7c9d7270119b5995096c0e08b9adac84e0227404dacca09b4b6070191ce0785b84226ca9930b,0x336b33216dcdd81c1d37d84ea89b5998136b678c8e627d6c9c210c27504daccb89b75c4f7313eec52aa274c1bacdd6bfdc1710e6f0684eeaf713a40654673c6886dba74423eab9f6e4561f7be3e7abbbdc461c7b9eaeef5d70f5777b8ad69b4,0x66f566f571c2b426ca7b67a9d90044a3566d82075cc4fba54dba05c3b364d9d9d956c7c9e7c86e4e83270c983130436e13e52708836c996706faa6e6eb5cdd6b9b9b9b9b84806eb5cddd1bc1e0e8a373757abcdc99b9bab79a6e6ef3e461,0x254b2a546e4153380aaa55bef53b220559482ac180c2a30a8c2a4c336b33620889b7607045866d666841108d26cd75e6c9e09bd59bd5c70ad89bd59b9b67679b9b6421130d59b60a16dcc4fad9537370906acd9367671f788fcdcdbcf909d8,0x63edb6e0a7211fdd3e9916c7999cfa710888911f7bb0826db1cfaa045363fffee7e34e72bf02e1dffff7217ffff9b9b79e6e6d7b0c71d22a9d92044e18809b61016e6e6d6ca6e6ec1255952f51f7ceffbbbd9182ac3c1560e0ab3956541940,0xea6a4f9fed99e292224f608b13150e8b7f18e8c75de9e422cbc32d0c6413cfa7708e5ee23ef47b2d475a8fb65e5f3ca82c823b2741b6c22447d40d8d8f090059074a7211211c311219605edb6db6d9f4e611d8448f57b0e8bc311219688e2d,0x56479de7eeef3e7cf14d9a8c7602d2398779fedb4e2222295a279c9859a03ae1400528b20c6c158a48893f8748b535d498b8745bff7ddefbaef2292224fc08a444876879e42d1aa1d6621d7795aea2f27d14d3e6d88b5327c0ee1cfa2ddb0d,0x4b6beab6a41a35af21526d7d4ae85217dc8b526761d2f489e826bdafd56fd215201376257029087f03d9d07a99c8dafa99e0ebbf6be73344ce01533a087f0759d08e5783ad7bbc7eac8cd83776ee76475ceb079d3d066e25e7cb5d75a6281e7,0xcafddc7d261e1299f2b01714c366cf693fd9d75d759999f27595c916a916aa247d3150f58d631a82b4b4426eb4b4b442b4738a6b4afb629aa1eb1ad691d6c75a773796ac48888df53774dfc14dd14fd5a25a3d69d222d49e8206c1df499e02,0x9328b88399ffaae68a2e1a2508b7f9d4eee38b40893a87f])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_4:L n45T 7 (n45d7_11++(n45d7_12++n45d7_13)):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_11 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x44f2706b32e612727cffff3cae50cd0e64b1a157f674d0cccccd0f999ee9e8645d0d674cac787e4ce64fce99ff9d365b431a457dbb0d742cd9b367b0d98f667b58fab5ac7aebaac626a39d6c822120502f8b5702c8ba1ace5b3f27823999cc9,0x5353693db3935f938765ee9de767ebe7cac33450f574b5d48ec3c3dacc4cb1ad846318f61ac7a7c395bf5742b9d33393c199902fba7aa9f3a65a108ef3f266667d9deacff65639c91cb359bead5e45d07675b1d608c23384f045e9992f9a141,0x7e33c39932d2c4ccddc7619b4b68e7aaa7fd1537171ccfdf68a1133e113f6d9a3845019d168c1d13e27d9d9dd4f68edb67102afec9acf3883d70e4c926b2ba1c3f56b1ac6b5eb6397f8b2c54c79e3d2cf099797ee4dce2afbcda42f57a1d7fd,0x499d8250ebcec2652a3ef3d3b14181fb3fb2cb2cd3e6d9a7639c03f6734a54f0f094cf9580b87765eddab5d84bffe3614afc0b81bfb1ffffff41086272161617ffffae7f6736cb76f28ec12875e64cbb5a652b5be2d9bff06ffb27fffec44bb,0xe674a65d294cb5ad7b76eab3e8bccd6c32bc3d7336db0e5795c6be230cd9a0096d26dd8bf6a1022bcbdb0c696d0ede72514536727ff88214bd97af076db0e5799f8b664bf92f84b5c2e7ffc2fffe9117e6667cb3be3f6736ddbf4f9b6edf7a,0xcd332e7d563910e00acb932c3a9b67f579dbf3fb61d8bcae6fce20a861d7372a8d5c0b8fb7ae1150a33eea570aa3efe7ffdaa6309cdcd931728a5b9b9b748d95a737ca69727fe94db6d75db6d8410bf23f69150f58d63a43d29cb06c6ab3e8b,0x19914023ca0b33399771f8730a2b32ee73267e333376a9e926ef87f5ff4fc3589f3acfff8a002800fddcd9ffffe299fe735a7a27eb58f4f0dce9e72d99996775faee392657b2ec7ecffffff56fe6a4c81fdb2640dd59cddffaee3dcf7389a79,0x81fe59f6b1b95f905c0992ddddba8525fff25127f66fdb35f9249f8cf0ccc95e70f0cc9b93326e4ccb3ed5dc7f179d7fc72dcb6667e333322f1c5e72d17e59924249f8cf0ccc8de1b5e70f0ca8704cadabbbb1401e655ded14576e4648cb505,0x232f46ec85fc961442f9de775f2f85fd06efc1274f7fa671bd9e9725a2cffd63fc45ac70bfc2fffc2cf8212c8a7fc2fff9ced2c47ffcfeec0ddca08923ccd5f5ac723c5eb5da36acfffb2ef4ff9cfd061497ffd0449fd6f79cdacf53f3fff1b,0x76bfe454eaa30422ad6fc34966943d5a6a4c8a3b8ad8b9482d79bdfe7cd1e9d590b0b0a4b0a22f3310be1453da744a4abffcadefcdfb])) (by decide+kernel)) (A (f n45d7_12 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x1a5d936eee3978e40d343a3a03b96ff4eaa67aa7faa67aa6a9d555314c1d20d735354cf54ca28a2bf2bf7995e0929aae51577a704d3e7ff33fe651457ffbccaf0494d5728a54deffac72514515f95fbccaf0494d5728a54deffac73faa70f4,0x186e7e33324243e709db11eee16cbb02279ffc4097c2ffffe4b770b0a4b0a26c0141ffffc0f003ffffcdd81bb0324bf92fffc2ff30a4b3c8deee4ee569bc74ca28a799d9468640973454bbb855d8fddb57273687f36687f35680e854e1f3fcd,0x59edb2cb09f05b9dec06211bb2ee77e575768da368dd962fe9e87e24f95058f3a7e526984eeca290f05fbbb05da5bbbb9dc5d008745f771c96c0621d2f9dc0e8bd7c1888e8d979797ccf0f0f0f0cccb4a11fe25f64ef65964cef6709265b3f1,0xcddc77731a28ba965ded134ed33b9322ec87ae5bbf8ddf827a56f63122d7c13d3b29322dcf6f771bcb49903f779bdeeea8f3a66efe3eccc953b87b6b1aee1b4eb9b76ad99956ed39b2cb2655a98d2fd8f85a5b1bf1a991d770abba1f0fb563,0xc8824f0afe10909267c9b1440472cb17f58ad4c695a88e178f0dcf7389a799d9973eab1e10e00c89339924b0b0b0bffe2f001a63f622dad469b1e3d8f65fd0f22a1f0fb5635c3c292d85ecd9a1f14d50f878566b1adef7777fddddfe1205dc7,0xd4e4ea776a7759548d5ebfd7936a5a788c923dbc5e52f0af6de79a7788c923dbc5e52f0af6de79f15bdb5f2d78626c4849b618825cebc27bb0ee7e1ccabfecc925cf3c385e3f0fb33249b5d784db0fc179dbc935f0f61386e718c4d49093599,0xf0ef47a74f9e7c5aa891e224909267c415a50f24419ae49aac798b1cf9be2d5048f112484933e3530d284713ce1e1e1e19999f3cf8b52196bc3107b126bb6c3104b9d78626c49aed8620973af0c4d8935db0c4111c6a5b6578b532b2bc5a88,0x3b0822c626c49aedb0c4116bc31ec49aedb0c413b615c2676fb7b499554c52ef76ba770819342786466b9ae358d6358c90402431c99b9e7c935c733e4924f93b7854ba74e9f3c9249f3dc9dbc2a5f674e9f3c9cbca5f57b6de781c55249af8b,0xe0281478058457b0140baea31cef7df6779eeb63c82213ecccac96399d7e328dd93bd8e2323a9b476edf744a4b3bd982a62961ecfb3d78ff57b6d99f9f16ac06a52e166f29b9546a5e166f2a2bedb50c6ea8eb58f624d76d8620984d8935db6,0x5e2326d3b61add08f3e508af6f19ab6f119369db0d6e84786a81ec310ee6563594fc674c8fd03f034508c8d514db6f7d1e016115edefbf3db0140a3c02c22bdbc02d30f622dad469b2f61ec7ba6c7ea0ba3b111f9e28469b0f63dfcf0f6f9e,0x698fd888058457b1f87b1ee98fd888fc02c0f6528163ca88f0bc71e1a80799a96e1af60e508f6b515ede33683da8f10303d4d70f6f7d1ed68f6188a4])) (by decide+kernel)) (f n45d7_13 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x2bd47b59d2bd3e7b43f0f6a6defa3db438f6f3da1f8606c6d4dbdf4780581ec3d4bd9999a6a3d75a19d3ad8ebd2b3f956f9dd196cadf8f332bdadf66cd09797d0ccbe411e61409911bf5178fd87ad17a1c7b79efcf0f60281478058457b7805,0x23ed6c2f307e83a5bc07fd7ed2f20a2414fb4dbcf3f4b8f80eb69ab874d8872b7cf0ccd556baaac6b1ac7e016e7dc397f5999e1b17f65f2f9991276c3f0bf6f12dd86bdb072847b5a3d8626a7253323dac7a70f59e13d6b3d6358e70e44299,0x1d39ccbb4d478754a50f6be28b181f04d77cfad6365e5456b1ae80d7852850035e0e9b1897e551c07d7a0d92a7e6e7bc962d3676b80771dd46067da29c994779651dc0a6e5555a4fc3580e9ad81761d2f10d702b5aac1bbe5756328610e9738,0x2ea9f27a7ca880e089eea457726a4c72a3f33fe6d846d0ce04dcd8409846aab6f10d816c994b7f4b6f1dafb5cd085b6ae1b0078b53580b642f178f2f2910ada920ea94a1ee63f65287d8a440f92f71b4cb67de5f02fcdefcde552007f5d6c1,0xb5e0d4d6c15cae8070b76f27461d7d7d00e0eb9bae5742eddca08fa28ef00795ea1ae80b41ad06dc76db6c9d106db985504f300ad640240eaee8e5ddd9a1e4b1c9ff93b63143e8d883b895c2a8cfc3e7cab85b4041d3600d5ca68835c054090,0x15dd770481d5dd1cbbbb343c96393ff2722a4e5ddd583060cb2c18e860c75ef756f863a78c770ca1f0f458e7106c05a1d1518e8a8c7454615756156ffb71a7a7ea378f334b9f52bc7ca83ba43a02b9050536d6c8285b0d82cb2c736be17b0,0x23ddbd0f35d4b634a99db695335311111fb6b74cf9da5fb6961c87bdf3e69531a54cedb4bdbedf6da5fb6961c87bdf3e697b6bf3e2601edf6da5fb6961c87bdf3e697b6d2a676d5ab1fe358ffffe5fa4d0f02a80aa01d6c2a85dddf7da9db28,0xe936c3d7ef6db0c47994ddbb7d07c874bcd14534511111457c01d92422c5db4f48bdc605203fb6da71076f70cbf6f3647091c7688e6db64711c7ad71e2298f4711c776db65226532956d316de2326db7ceb6a4d94af135c66be528ff6e1cd7,0x76cbdb86bea3e048dbb77ecd9e5ed5ad667fb366cf61b36633f65e1eb45edbed7b79efcf0f60281478058457b7805d9088889be01f2b0b64579d9a8a52642a7b6872fbdb6db7883fd0ff4a87c3ed58fc41d56a65965776abccaeea378f017f,0xefb5e188c72d9ec3d68bd0e3dbcf106eeec0fff1127ffff1a4b0bffe6e07f9c37fff48b8fdded259322dd6bf14c49ffc66346c2e1215989e333edc2ffffcfdbb4fdacd6358fcff6635cdb6dbcff926d9ca2b925edc7629a9794ddd3f5e5726d,0x15b6a73207d94a65da5c4fcb5abe4fa1d95959594c13bb06a776a77596dec16a578fb2c2e03ecbf3d334cffce9b2dcb054d5f68eaacb26831b06a776a777f1a4ad45c6501207fdc65656576c1a9cac1b05a95e3eca532bacaead2397b7a5fb6,0x5a9964d06360d4eed4eefe3495a8048bbf70b8cbb54e569b61dbaf3dff656502fb60d4eed4eefe3495a8048bbf70b8cbebd959594c1a9c2b834caec250eb2bacaefaf])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_5:L n45T 7 (n45d7_14++(n45d7_15++n45d7_16)):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_14 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x15ad7b74b5ab44986d823ccccf8da4479242424249999118917dcbbfb45488888edbfee77b236a0da40364ff6d01b50b775405c9fffb162c58fec58fffffffe217a4452f6fd2cb9145adbea685f1b918c909267c110246386cbe1ba1999f3c9,0x3bcf353d67ad6358d63f3c2993d6b3d6358d63f3cfff62c58b1fd8b1fc4e25704633d94dcf653d911111db5f2481dc5376da1b606d41f8826e4c133d6bfc4e4d6b23741d6ae1dfbeb5df7d6da1d6d0088bd57ebf7d46f72e2d7fbcd6b62c64f,0xfe279e728166d29296d0b2f0f5a2f438f6189afc40acff685631ad635b3dbdf76da676f3c6be7b2521113e90e907f0e9456be4903b8b9c764b7530cf7ed8649ac3b6db4e20cadf582a33d2dc4df80885bcbd6a3b5a8e59af4fbdb80beedb4ce,0x2a542dcebafede968110b6d7ceb5d4b75a8b5e5ff32852599fb7522b1d361ea9bb6d86209333b5d999723d2249a13b339da3da8545b3cbd0e3cb48e6dc3483cceee38d7e136f058ee76b75d65fff75f797523b377470ef3f7d6237c13c130d,0x3e4eb9fdafaac6b99136136f7ddb6dbcf2ed53ccf6e6637ef6db6de7fb49b6ddbda1db6dbcf2c52c07e4178dab0687ad5e87c3d1639c41ff69fed736b387dab1f9f8121cab7c7272a2f8c227ba866e23b47a5b86bdbda11edb438f6f0bde2f1,0x9450ba2f7171f171f28a57ed3d3799451456c5149ba86b93be3ecc92145081090b72055b842b4514520a4e29a2884986104c5c994374136e41152e11cbae4e1fc748f16a5b211111db7955d3b8a5c113c7995fe0e62be667cf274f2b7c0adf9,0x3ac9e3eb8dfbfa5f57cbb4050575ebef602fb3bb6963c9c3f8e995ec6fcadf02b7e7c9d783b5f558e664be56ae5170a4d5721765f93054d1b32e0d6375f41ad6ae22c29804caae158d6c914d1aefbbebe7779dd9452682e088ba20b8269456,0x2547ca8f9ada34517bfdf77d7cefa6aa517018f3fe3364c3074251752c11e66e5217e60dccd1a4154c82e145149aae82c2e03e57215c998ceee3af7bf166fabc395ac63dbc57ce1ebc193fabc395ad5db908adb75b88d5d7b6e8bc6c0abf53,0x97f938ad6ff570ebfa727b44e1bd3ba2ff2715b617e9f69d2fa0308104d92cf433322790da23999f24fb83f026c967a199913c86f4ccc89c113c75fe0e62be6667f9d23d30d97c374333227933222c08b0a683740e7b5271ddb981f9c1dd05,0x66768f86e7991352424d666441275cb7335da676d874c37b9e5aca0f6dca3caf7bbdcb65b9ed7d5cdd8a3c6f53d4a1dc99517bbf771ddd74a4f7aaeae680abeb1a69f43ae6666ab1ccac7f632f6dca36db8f25f333e489333a727b44e1bd3ba,0xa0a82a9b037839ed49c776ea34c77038d8ee828ee5115a7b455307f6b871bedfdf0f8738de005071bfd05feb8c4b9ffffa0bfadc92122f854bece9d3e78059249f17c2a5f6750ce])) (by decide+kernel)) (A (f n45d7_15 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x55d7ed0ac6b1ce1ce2f66657a8f5d68674eb670e76ba7ed92708fad6d76fb631ece649c3dbedfc493b6af4c1f1bc36bb7db24ccd82008fc2e604dd0524d629263698be1e1c6c9063df2b76099c23780f7a927054e09242499f1ba88fe4e9c3,0x6724e2f1f55de3ea83ef06cf2ff17c49f4be1fd9d323f27c859917f74c89629e04e7725b277b76f6fb7342eecee2ed527ecedf6c95307fb64d314a2e8c5f9e87f6cd7528fa62050e8758262e4dcd853a09bc8889bcaaeec87714a7857bda924,0xec3defc4bfd5e1caf6c6fc922f4f0fece9d397e2b9514b28179e9d037f63a1feafac65c633e6bc1fb1ac732b188276fb7a6983fdb1f4c528ba317e7a1fdb35d4a3ed2afafacbe1fd9d338bfc93f923cfaefece99de50cef6e5360fa8bc76d8d,0xb12a6b6f427edb115b95495e764348697abeb1e90fa63c8888f04423959ab9a08d36da8cff14e719f2f820230cf61a37f66cc68d1a37f16623ff609ad8fff2febaaedaafff92a60110e23ff205db38b50570d4cacb55cb594048bbb9dcb0aae,0x12aba5155d57ba5526cbcd279f2154df561be97a5d90d115764d4f2e6911131d46d9aac7a418d1bffff8d1b467ff8bfe667e6f4a5c97b74ec88b5626bdb7d75bee3cbdbf11129f04477d2cb9111115e87cac272a1ca0279c0a977e847ed8b5,0x1346364a9dbc82e4e4da1dcabb26c86cc115768b53c8888edbcaa4f32a1f88fc5cd65b2ddbe29a6565e6f2722b4aade41db7b0e955bd0976fc1d2f5fafc847b08c1e6dbb794760943af3265dad3295b6f6ede68ac22f2a955da9caa2d2aba55,0xed13cc88897e1b6f8a8db5585d2dbd9c9c85577642aec844456115764978a4456e6e481c20803bbae9629a65e69a41b2154ede872726d0ee55f7d2abbb21576b3e7e7d03074aa45547d222b722aec92f149bcadc88da036a07775d2c534cbcd,0x185fe17ffff41ae42ff0abec3381417725ffdbe3e2bc69fafd73e9ce02fb9ffee0c31fdc10c6ff7223f5f41c10028210017ffe9e9e9982024699a51b4cfb43b82103bb811b5b2777eefb46eeba54d674da87e940abebda8786c7f1111158455,0x19fe73f41fc685b083fe110677829fffabff1a73c9c0ed67e2ef3bc623c5ff92b1fff85624a4bfe10967ff0536714dd979c415ad3d3da7fd844bfd966b214692ff0bf92cfff8c90e897ffc96157b8585e692ab7902005a4122c9c5ec7ffe441,0x2cff1e860114ce718300d19b7dbd0f87fb58e7189117ec58937c9905c1bf92bdd73fff25a2320ef85ad35a08000fe29b830b45569685d69685c09ce435c625cfc87f417ffecb7b7b17b5eeddbeca1e5ebebda232169ff39fabe7107f14e73f9,0x67217ffffe6fffc28d852e0dffff73fffffc8888f3c8f52b7b7b367f7851b15bc88bf62c4adc9c20972972e0dfc95f2fff37ffe146c29706ffffb9ffffff3837ffd07f1a16c20ff84419de0a6c7ffff57fe34e79381dacfc5de778c58a0c9d1,0x6cebd9d7da75637e9ecb74d6743cbd7d7f6bfcdc44454a1528d2dbd36edfb7635cb7346adedeec08d3127221bf8d2b7b7218c25cd0d1a4af34c5beb85c0243ea251ac6b9ffb883b7d8fffffee7fffe34948888bf1bf50d9c1a37ffc68d1a37f,0x3b6fc69b92b1db87fd826db2d7ffabc0b114c976eff6b3f17d6367b48138222b72a9115b9519d28dfadbce66eb7])) (by decide+kernel)) (f n45d7_16 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x81fff6698a563feae7984f333f37ac7fff6b13d8ff5cf309ad8fb709b4743fdf7df479933423db666c58b163fe118ce5fe7fc409706ede2fedb7ff8d1ba8ddacfcd56387ff6edc7b163eedc362bdb6d39fa0fe342d825dbbfdacfc5f58d9ed,0x641109d3ad959feea533ece58c70899d7d9966cfb238047959feccccd351ebad0ce9d6c75e959faeb3eccfbefbecb8911e41108f3e7b3aeb33eccfbefbecb891333e7a3f7d9995ea3d75a19d3ad9c3912dd33f6698a5f7fc269de7e054c03db,0xccccc3afd2f58d6358d70e98d2a676fb7676da5874c1fadfb5c6bf0ac66ba961d3395d12cc3afd2f58d6358fcf657e497c5f99f17e66c2f9875fa5eb1ce958d67e5abdba95f2f9912678786657b75fc2bcc1eb99a74af4aeabaeb333e9ebf7d,0x3b6d8f3f6c44454d7fb354da6db6f9fcf6d552ad415c3532b2d572d650122eee772c2abb61f82fe4a957ef0ac6b1ac6cd7332e0838711dd7c9b9eccce97b8baa003ebf038702fa7a7a7a7a7a62e5a6569e9dcf333ae7ee7d563972c2ee4b8b,0x598bf93be3efa5fb4cedb4c9b88cf1f5cbfa6672c4d4d76db2687b6e5a5079989968e56bf8338141bb65d3bb1f970802df37ed49672defffcf4d7e8676ad3bb6af5fa6f3c147c5781fd3f9d559ba9ac6cbf3df3daa737a9cbe787fd8d54355,0xc7126675cf952e5c3b3ad8eb046073e339d3cf82f33e37c80f1d75d92f983b3ad8eb1a81195cc89658e6eac2f6ff6de8797b54e5fe7d0f1ec3d75d69872bdb6d86cfefa5fb4cedb2a103ebfc38803fa7a7772fcaecdbd0f2fb9d638741dba4,0xafce6771a0771dd51867da168ee071b1dc77724369dc0d93a51ddc38da469b489436038a02ee303cdcc5d80071a169685e7a9ea7a9e9d06e7a76c27a9e8a06c6c826e3030108f055108fc190a402909f35e085211f59990a423ccccccddc7bb,0x4d4bca6efafd32b904fac1811e5e0e07467bec1b0c1c38b1ab6e3b06004ee0a0678fafd1a28799e64e37f4f4342bc395ad5dc705b8a0ec0a0e8591a81611d810589c7d8ca7aca6b66e733e4f07d999cc59beb662f1e658e9cbfd958d4039999,0xea128ba9608f2ff1cf8ce064dc8fe4b345d5201fae14530b0e4822f7171fd34cd3d328a5a2657ffb0a0e4422cd045c0481fd3d3d379a6b8e004ddc68f6160c6dc40f4dc71e1a3067d615026c2038c0ecdf23040e3c142729e7c854bc1f0ec5,0x664290f5743ece99673c199f677ab3fd958c2908f779824cddc7bbf56afecac1181ad9cfeb1cccafca0a08bb931ffecf6d66c497ffb67a9f92b18b893282e4c0bbaf7d1ec23ce6792cfa66711452234516ba950f2fd56367b79797972dd3b77,0x772956573202b86af9e305959abd9a18f9ed8c1307d7d3662bd75d75da676d8fa1e5b528b1af6b366b18c7457d99d5f79b3e54875ff62a6d27b6726bf19b772f74ecfd7cf958648a1eae1502214823b0f0f6b311635852088c631ec358f4e3,0x1d6e0137174cf7d83a098baa504e7a6181cd81f79972b850b953d16994d44f86644f066b926ab1ac723dbf37bfaf9aad5594c1b9ee718d9594048305955e60faf304c165aad5753b9c6365fcc165304c165aad5753b9fd78c6caca60b298355,0x675fb5fd56395cafccce372cf1e6708a9c2b5ba876c54c07d868da75cd73a2cb3fb2cb15b66995cd5fb1bef4eca65ead3d7e57b178f26be5a3d57f4e95e966bd664f5fbecac7386b10733e0a62e98b5dbeded90504162667c73604f2787d999,0x15f5f99b27c])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_6:L n45T 7 (n45d7_17++(n45d7_18++n45d7_19)):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_17 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0xde8ae428d452a2c260ebce5e5374a6ec1a99c7f917ca6be87d28d5bc8e8aebe0faafb6c9b63903a3b1c81d1fe8c26550ce649250e64eda157a19d33a868484bf85af1ca1afd42188e5f7a26529ba5fa79e199f17c49f24938667c7383cf2644,0x1745f33e42cafcf922d047212f95f99e12513c92f910857fe2ebe33a9ccf8e740824c885f3c3324a24c8842e9cf81683856d7c9266cf0be6657f86649442f5f99c259cae97e4be16c256f2b7175ec5ece47401d1a6d94d932b4dcf86a207ca,0xfc57e857e6442f99111b286085d3a31639d8184593bd965bc5b7b00b826e8c50f55423e668610aa40fb0e1b562b74f53c60d86e47990a41d7caf63eee88521ece99d0d97cc97afcfd97c3fb3a6717cd8e804e6497cf8bf3e490f2ba004abff1,0xd736b3aaed58c7b6988888ff57f6c376b362c58b1ffd13c1305208af2f5ccccd7699cc5e571ed3aaffd8d639958c7b759921d35d56358d63a0fdd7d299d66644f26675d6675d75d667c126782ea992424999e15d0abfb3a46af2b5eb6397e9,0x174c1d3ab0eb43a3b9b86ee0422de823b530a401fe146e85c20d9cbfe1f666cecdb0f0bfe624a4ac76f7fcb76eccfffcb6063b61f6b30288b1b3da839074e4cca0f2b6d167ffc449fff1a4b0ac4e7cb233d77bffffb1dacf7f99aafffda7b1,0x1876fa06323c43605b2652dfd2dbc4d305b6d01d4078bc5da05b2102f102f1217141e2f15a5b78bc495606f5af4a1f9f73e6c537a6bead5586f5af4a1eb74e1d377463d432773eb9b9551597bf611dce0bbe537f9ad631b21d3074f375aca20,0x2e2c36c0b6db6db6db6c1db6db27561dc4b5e99f75407e2c91bba35715a2dcebba82e1d75e0d02aa39f15c16d06874ea01a70ed4131771a0a8ac0e80b8e4e473a394ddc00461dbf0456bb9355a394dfe755f9add48da02e09b9f215376fe11,0x90a0a42424255d683c215787580d0610ab815c882ed0f94456d0f9451453cca6a270b80f943bc14db5b1de16c360b2cb1cdd386201d3022ac6e41c600f01d02716edf6596139ba0c21d0bbb71cab4e9451f451e000ec3c3a51f83b6c1c1db88,0x12b658ecc3a46ec3c61d593bab2051565965962df1f76407ecb0a29b486241d8875807da9876007ecb2c46ecb2cb2c1682cb2cb0a75c05c99e202eac4139e988875e07c5e28363ef328b95c285ca344242ac0109090c9c84a22b4c8487f2121,0x1b1d982765962ddb8edc2d9453ae04db506261da875a2cb03c0b11bb2cb2cb2cb2cb39a773d3b3d3b602e4641e402ead01191a73d14e62ec503b800dcf4b4b53d4f53d138a68855982b90876884994514520a53b504c5d070743b4137621d78,0x47ca9480eec3a50543118e8c50e8c50e9112b504ee43b2e2ee9dcbcbba8954b91db15031dd0fbb2951f57cbabc5dd579dabe5d5f2eaf18ee9e9abf687d5e54ec8888881b2d32fbfdc9cdbdcdcc863995b2c5b28c0a386dbb40b64ca46ecb2c,0x2775c2e7ff1127ffd892c2ffffe6e046fffc9b81c5cffffc49f6b8359b7db962a70f458ecb063a1832cb063a1832c77a1d7bdd5be18eb118e9431dfbcdf0ff6b18d41b0168745463a2a32c2ae8615b2cfd537fdb88df62ea583fbcbfafd4af,0x2ae013c00ecb8bba772f2eea2552e476c5c77de10fbb2951f57cbabc5dd579dabe5d5f2eafefbba7a6afda1f57951f222222297204a25ca5cee5e5ca5dbf4cb4f4c30856e07f4d8b077e1a8c12b2e1843a772f2eeaa9d94c19cd3d3d3d3d39c,0x3b6c27db697792298fd3f9f4d3137657a09d0f8a6a87f231900ac23f3d317edb359b4398af00fd0f8a6a87e9b1800ac23f3d3174ced8fa60fa0a3fa7165cd0368dfade3d83a9dd35355cf79d31e57cef34c26afb6a1d34dd8f4341d7821d222,0x74cd1a177940f3cf301757c1e48445d135de38174c9e914d1773176343bb94bcb91902f3d4f543c88f3c8d17ce7bdc804897257cb9df211111e791dfce767bde5c8d14bf26c2729382827476dbe71fa6])) (by decide+kernel)) (A (f n45d7_18 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x165b2ddbe29a97753acacbcdd3e4d3991be5cd7dbde8500d0320139909952f165e29a8bc9c9c9c9a84ac4b004bc55ac6444479e447a947c1b74f71fbbbc9c3023b79401bc1790d1a28f3cf381757e13534d7790099ae9a2ec6c7772225b0a,0x3165fbeecb9d95a6dd00ff7cec889bc888adc9d4548ef4cd2a8b27cd145ef93a9ec46de681f28a79ddc70e2aefbb27cd145ef95a9ec2ae9e681f54a9577f4f4caed151f2a3e44b101113bc88888edbfbeeb731df97efbb62c303fcd6381e60,0xed0f951fdaef95da278e3b8e1334df16f44caef95c93bf34a95df22c731c771c2669bfbeede89f7f1cefac517aeff7fbfa73bf374caf7caf7fbfdf2979722bd3b7a740681902f45325e9d978b2eb65a64e7df2eff7caf57abd77dd655b1f97,0x2468d11111458b6e3b24845ffffabfc37fff4aa70f456ac68234adffe23cf024fff8d25fe1488a6422226f972a4aadc8efbee9111115bdb90250e9dc52fbdbdb92be5f6ba555f70240aaa6f93eb803bf7579355df2bdf65e6aa2277bbda9e60,0x58ed3f6b3f4458c6ffb76ffd76711bbfdc3d0f2f5f58de7dbb505897204db626c44ee3d29a22700194c14822223cf23d4a3e0dba7b8fdc869823b1ec01b1a608ec7b006c0fade3d85b8db706b36fb71d9dca6edc1dc283727f48c3d0de8b1c5,0xabac808b366375408dd569c1a86b3890a5f33aaf481e80f4c2c71aab186aea9a90f506aeab6b03b8210d9c3d00e9bc170376e7a209b7eaedad6c904211dab1cb8085a3f6ee1d08d516b9002d3deececd9edf9b811a35370fdc5e576799edfb1,0x56358ff5ede19919ae49aac6b5cac7617caf6b3ea1becf4e689370ec5e5737f6b16481fb2ddbffcf746edf3797afac767f6736ef494d26665c1a35370c6d73cdb7fb2d22b203367b6fce71a35e88470da785dff7483cd80b84453fd9d11af6d,0x76d8907a9269d3bc75eb589f1e5f8ccce5b3e20a27927afdf56358d63136afb6335c7bb7a1eb1ac6b42e98b5db02cd4bdb35c5d307eb7ed71afc2b194984fb64fb6059a94648b178e3d57f4e9de0bc713c18cb595e1f9e76c0d576b193436b3,0x251517d3543cbdaa750a6d3ec7aebad30e57b65711616582651a8b26a8797b54ea1e4e428f8756d0fbed0ed33b6373b699986fd5abce1cc97ce9370236762ca03ec746d3537d83745dad85e5f97ec65b2ec7eaaebddef26831632686de89b6,0xa2bdb0c4f04d3d26a6bc3db666a606c0f6dbc9fd9ad603db0b2ee1484ea18c4805b1e11d5e8b2f5ee39eeaa00e08faf65ccb996c165657300c129e38f4cae759d2bfe79e20e91992a0893b49e7806c23f6be781b0ebaa1d67be308ed2d93cc,0x2d6c324076db29b12034f4d9007ba1a8c167979b74a3b84e1d79b6f0ee981113676cacba7a7c9c9b4f3df6dc8f3db3df4f939048018e5e6cd105b1b6a35a0c8c0c6db757dac88ebdafaaef1f5fb6440bc075b80469a7a4d4d787b6ccd4db70,0xed0fc77e0dc7ba1a38924357547986e67d95ad6ebf9bfe852e7f0bfc2febffffff37f67f63614b837fffdcfc4fffb17d7b7be2abf761132b2f367ab16601f5f64a1ef0c4cacbcdd3cbfb0f6d99a9ed86278236511c787b65dfd5edbc91fecd,0x56ffe73ccf9e7d8c7399e3c30e8088c3540c714839a7f74eb1e999f6657e7c13833aeb9fdaeb1ae67c134c0d80321dc5e822def88268e879ff6b1ddddb4c0e78019cd4e73257872b67e7b4d8ff69b6d9ef383748f6c0dae059790e8ee05e60,0x91f46f20221d2c4d7eabeb643543badd55eeeb63a90958afceb3afdafac7332392f116b2d1e78c9b43a6601617b7d98ff39c534468d5b03b6d9f80b11ff])) (by decide+kernel)) (f n45d7_19 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x2c496b8c7ffe4d0ffff3fda7af63fd5edb61feb1ecafeaf6db33673fae942d8f1e5ce5f9bfd4a7bb68752e0161158f7487679e28445d322d0b5f6942b7b73c058767d6bfdf6dc68d78801bfd6fadf45691a37e7ca12d5a456fa396358d6cf33,0x90c64b3822bd3be707a47065668999e1e1e1e19999f1d608f3faf623cbee94753a6817005c2161687c53543e1e159ac7617b36659bdc7eea1f672e4799bfcb31ccac7acad9f8b1c816c1b0594c165ccaaf6ad20c0b32b1eb2b1fe5f7607f25,0x24e981626ba299c49d28c446ec3be87d1c49f40229380a7b222223b6be6c84f2f14dca587ce26c9bad00c01b89cdcdcdcdcddd1bad79dcdd5e4cdcdd5bcd3737e4e4a03006e8acbcdd6bba2d2701f4223cf712139a59e063a2d9b0a31dd92ed,0xb88d7b5dd15817ed678717b0e573fcccfaeffbe591fa9608f79fce3ccafb971647ed6c9de573306fd9e1c5ec395cfeb5fb3773f0c8cd71d16358e44f0422223d4ab6a4a5155284a426bc8548346fff8d1a346ff760617ffff2226bc1d22b79b,0x7c10a7d1d35d56358e598e83db01f08ac616cf1822e64f30799a77d4115c5d5ea5af6ccd76d87e08302c8c3db5357c7db61f822d7b666bb6c31f8212100ecceb341ccf9e4fb21c958f595b39f665ead667cfa963f750e2616d874c33cb6b0df,0x4889cdd613d4915af226be1d22223b73274e0d1135e53d91111456bdcc9af7996b3eae62ac7458d639f04371f704220dc9999eef1f599f1d7812772932981f6027cac983ee0b6e91be59b1f79940c814eb815ca545cce0ad8d3733558d639,0xabacf5ac6b1fa35afc96ff657aed473a57ad918c4f4d453e943cbc42bf18e4964741d16358c63f04177e22462f0fece9d2b5f82f1e598fdf72fd1e5c8d6b9ffdf57e8f4ccad7e6accf0e2f6db4cedbc11c4d907496adf186a7c2110da1ed0,0x16a02ad743ee7b8f34351367f6ce9b59ac631fff89fe9d198e9b59b3fbfc6385ffff104ef12fbfeda4acf6ad9bfab7ffc4feeddcd5c63fedbfd9b7ffeef688cc7fb318da331a37f664b0acf688cc7fb31dbb5508fdac2817dcdab02b2eddbf3,0x55f6c9bed732beb983a2c733373c8c65178962d10ad3bc37d8ba967dbdd9588521d7dafc38ecfece6ea6355fa7763fb4f635cdaccfda31fffaf6f2ed95fd5edb65ecbe31ab02e2ae75fcd95949b57cd743ee7b8f3435136ac55cebf9b2b293,0x47b666887652e451480e0229726ac19c8ede7459784303fa63db2bb356b1ec39c66e98f6caecd5ac7b0e716c3f72774fd02ba69f4a1eb1943195e92e0bb4535b6c8bc6ccc41ba4e5c164f9543c74a1f0e8de2935743e92ab791dff7db62f5f,0xbb364ccae1fdb7ed922e1d326479f5de74cad732703eeda87e9534743cffb5ed7b457e4e693657f57b6db0c6ac7b65766ad7b61ce0157b557d5edb61c9c4d3d20176d99a9ed97b666885b6a5b6db3141cbdb3353])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q7_7:L n45T 7 (n45d7_20++(n45d7_21++n45d7_22)):=let f:=S n45cfg (nx:=n45x6) n45q6 n45e6 rfl;(A (f n45d7_20 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0xc59dcaa1e5279e52faea31c938412e40944b9d9111e7ea7a9d8c652e52f43cee5e87e9b2d00ac22b66ddcb359b343cee5e87e9b2c00ac22b66ddc79d4f53f7d59f06436dd1a032defba0e7e9e7591e7d778eb1cc8c727993819d6dd77cbb7,0xa12024847f8ba95c223e64cccc92124ccf8ec401913c2f7fa24909090926678666ce1033f17f82490909092667878666645e07603844924b0a687f20a28a9dc5a0273badf1f80207d1b291be6cd93e41221fe81f6aa07d1b2ac9dc1889de77,0x2be4849db270b0a2d03a46ecb2c4cb71a52a7b7c3c3db6cc3b7c3ca49dbed926676fb64d300a601790130995db26d2c01142bff17522d04746e6657e667c859104f8c0014399f1752b8c509ee196cad413396cccccf8ec809e79e48920ffc47,0x1e52884a7029e20287fc08499451451501c14b7c7e0001f21b720202128a6d819387fe1f381f6a81fe01f28a0640a28a7660a28a281882651456621f025447f8baa1cccc99a1999999a1f25e78f2b824d965901c4ef27b43a2f66ad304e775f,0x18f8639cd3af4f0ebd2b1c8c7c231ccb344d70d00eb6dd23fec70e3183a170261d38b5601c1a80701bdf0e92d5a75a5346c0700241d2e204fe6f73046f783a445aea56fe97dbfcfe872dc68d6f6f8b6f6e44de56e51488d11db520edbe99a,0x231dd8c6f71ea7b6f7876db6c278a55ad4ab18c7323189e6def0edb6d84f14bb76a976b318ff18e7ff04db6baedb6dbd129b6d75db6db2f6875fa22f3fb2ef1f5d9778fb2f6d6c7c31c9c45fd5778faafac8b79f4b76cc5b5e1adecb5ed86a8,0xbaf9bdf9a3ae4e391143d7ede87f2dddd8a0177b7ed5365c36915c3777caa9ddbdd4bc377769977ca04c3a6ad76d5fdd8fdca1f14d50fff6fdb28c6f71ddbb9adfd6fc37f87cb66dd92089a7763e444dec665f0130eaf7b659d12d43ece99,0x67f9f04b76f636f43ec5f1063b2496665c308776c3d0fe45f5f18de657b5c29e7c9b5efcd41da7b1ae6d67f3da31af6ff62d507786fb17ef37d9f7f631d85ea0d9763fb4f635cdacfef68c738bdb3343dbede87ffb7ec63fcb88bb7b8e650a8,0x49b607484db03a706ce0d938e80eb141f781c6895bd8dbd0fb17d7c63b277f496c9df9369f14d50fb3efec6325853defcd42c1d01704fe6f71f21572416b88b86fadfa5fefef48cbc02b031bcc919bdd4a4d30a2b91058ed87dacd7c4fc639c,0x12daabfd737716b5df7d7302c4a345166daf78b2bc5a994c16745216f939277e57fa1d0fec7458e4632f18e4bc4db335d97b2f61b344d5eadb6c3999db618e73dcbf47a463a2e673cc346ce6ff48b66892209e61a364e077f2718ce79f3c9e4,0x2e7f9f4284e0a48d14e217435d49e0097ff1426052516712bfe72bd1a6fdca4524772f885d077df7522958a1282c7c59d8fc7e90fd7da50ff9f0ba1aeb2e7d088202928b885d0d75277225ffe5760c077960e0ebabc8c8ebbbd6413f9ff752,0xfdc630eae235b2a8282537955ca11fadcbe856915d09451706f362db9621d0a9f647ae9e4e15b90d23e85aaf9d8c72f6e82c4fa3797b4d88f2f5edb45d9058e3f69811016c0fe7be9ce046349b4ffd3558fca84f95734739b995c0d039e71,0x195eb6463f467d08b63e9aafecaf4cce70998da6cc7c5ec5cdbf13ff7529d33a47088f3efabd76a3995ae57ad8eb5f924542de9ff3d17e9afad7574f1300911508f972f17add4f1cb88c69efbb0e6672baf613d5430aba77efb8e943fe7f6ef,0x12221d08ef55f23d74f67199feaf5da8e56b])) (by decide+kernel)) (A (f n45d7_21 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x24446ee8e01aebfcbe623499d708f2252522ae9e315a475aeae9e3139e148a9e9e4548aba4fb9fd6baba79b7ecb666369b76d0bb6d13f8ab2d4c7eb4a6db6cdfb510589ef0ccf52c52d4f4f2873e9a9e34163b4fcf9110e85aaf8f631dba0b1,0x4d35e578140c0eb3b0eb3810ac4f6442a4978a4243364242426e4243610fbc848485ff0217f2084640217d81b6881608485d5210bb40b642ad788d10ef6767c0d607567ec3aef678e6ac130b3a0efba90e84b11faad73eb0eb753c7f92b122,0x47ced52a7520ab726c888bdf49778fa8bb0e8550eff4384346c9ddb71d15a1df57aed4732b5caf5b23189e9111135f6ecf03ace412906882aabeeef81819f82acf41bc055b002aa951102303f80700af6c158160aba8055c7022222226bdaf,0x19ca6d93765f132bedd99ffe7fa9166cd0c936e9bf5268f7ef8f9e7cfdd2c18d0506aa99bdd4a9d33b631ad9ae48a51f6c0a649a0b63d95497a2b9479fc8be20c65084b658b6ea770b816dd2b5becb26ec46d52a5452a1a20acd9554e6d8415,0x1d21be4e07027d781e36c1b823b6db67d0507febb9c0e1d70481dd5d58482108d5771f208abb0ecc3b6d7daebbc7b9cd6844fdb0171aa8edb3dc00672724e064e88da1d72703813ebc55904f86e089bf538570eedf3db55fcaff3daaace73dc,0x5798ae3664215028adbb5e651e3209fa10a346be6cd388c8566d6e6f38c84ca4b4f6ef9e2f19b2ac3f7190f78bc4635b35416dafa6b56fd1aa5b21215b25257bed624bcbb76ed5f9ca8afc66f7c71dd49a3dc0c01fef8fe929a97d54fa2fc9c,0x128a4d3d6a8aeb7364d36868a5b18edc4b574251706cef8e3ba934575b609f7ca3cf9fbfb18c68de6b7eab51e9b64dda672baf667226ccdaac79831c8c631885e7ab9a7bada1df35147428f3f55fed8c65144a4af39783029eaba6d0d7af2f,0x237354a88f5b087084aad92928bc120f7ff7e36176eddabf05d15f9f8bedda2ec68543e879e7c9203190c7f79ed058d0f1d0f3f4fe7f6431a0a0abacf58c6f548c7c3e8d6b9f25bf53dd4973b87d73bdc7df751828283a6f73c68826d935a4d,0x616c21744f89f67670fe27b26582c0c0cf36cf8e32ad8f8fc13657c33914f73db53dd08a833f27233b8f06e560109382420587fe1f7076a1113e8909f924152cd706744b6045690c8fb5a5ed1747950c074b54af27f30938cda3452155b2a3,0x28c2ed66c494fa085fd9b3b36acb9e6d5f9fc2b38785fd992eb0acfba5bfdad2fed6bf097efeedec5a74c3b6f684f9875b6db6cbfb6589e090eb3d6be31c8c7231885f2eea776db6cf73b2f5ed9ef3939a6adfb3eca43ed0ff6797ae1f68785,0xc021ef7f43defb43290fa017bc7d5eeec0ffbfded347bddc5aae856e78d6bf069d94b64c3f8524534f178e9bc4a5e5d956e6e6e6d1585be4e45b73e277212704c401163a9d43ba9d6fb287b26cf3ce00b2cb063757dacbc85d42c2d842ea098,0x929111e7af88763188832fafdf6d97d7f6c82820d8fca73d3a533873e005d1a5b97ad7e0d2a2fe2eeadc77fd55a84411806008b81579a591cdbbeabaddf5088888f3c8de8b73dc68b0e14160e868d57cb8b8f9511ef1831d00e0b607bfdfef,0x15ad6b6f22d5742b7f656b2f1a365ff3d7ead796cfab5ad733e4ff3a9536a61ccedb667224e1a4ddbf7b497c5afcffcfd891536d0fecaf6ccc6ce0d1b4da4be2d7e7fe7ff8da6d0fe2f6ccfcff6ea790f2d6b95afc9a709e7ea517426bafc4c,0x13ca708a94b7f59b45fb3834ee70bc8fd4b72f5af4e576edb369e4479ff7418ff6282445279e4bfac8c63db141972223cf5f10ec6321accf3c8ecb55d2dfd66d17e96ddb4297f7df46399918e646cc88a4f3c97f5918c9bd8b13ba6a3a2e56b,0x1a1e5279e56e79e7fab5fb6e346abdd9cda2e8d9cae85dee2e895e5b9f102e79eb64268ba2be5178e31b341dddd2dbb45d1285ca4dc32a6db6ccc6e9368ba9408bd0f293cf2b73cf3fd5ae7db71a355f2ffb12223cf5fd4ec6321accf])) (by decide+kernel)) (f n45d7_22 (G 1071 n45g_7 (Y n45h_7 1181 2048 [0x1d46318e644f0467f76f6e79e318c7fc39fb2ad6876cc3b6db09e6da1e4479e5f7418cf7bacff46395ac63913ca1e5279e56e79e7fab5cfb6e346abe5cee87949e795b9e79fead65e346abe5e87949e797dd2463628343ca4f3cbee9231b141,0x12218edc6337a69287c9536db6d99c894595172b5ad73e488b4d4da517e8d5fafefba76779c0ce3cdcdcd6423cf23cf18e49018fee82c67b1f2e43deeb6c68081000d19d1e54403959b85a17445d1b05d123e942a2d6bf4dcf873d7ead6af99,0x75f4863918c639dabf75f4863918c63dab62ccf266cff18c63ff6edfe7e7b7e583a0f3fb631f6c639ededdab42e9849ec54da517e8d5fafefba76779f6ed98787ebb3a34a2d6b9d3b3eddbeebe92d796cfab5cad732b5b1fa4569da5088f872,0x268bdf56b57c8c631cc89e1111e790c62ec3a1545161c1a34eedc74568634da4cd9fe318c7b76ffffb4592d6af8f3ead72b5cccf92210cfa2e56b995afc9d5cd12d7d3f528b5ae74ff533875ff4fd4a2d6b9f130966943cf918e46394141ffd,0x3cbf970b9146fe29feadffffff63a844444476d8851c4bee515d504d87715582ba2b024159bd3172bbeecd4151f3bc145dda11111111db6ddeef28adbd4f2222979ecbda1228b248115294a2f95df8d161c22dbb6840dba54a5165f45ae94b7,0x1266e4cdd1b9b7561bd965961b9b9b9b9b9b93799dd965b83006edb266e6e4cac6f6fb2cb0dcdcdcdcdcdf93909bc8888a5c1b75cdd97340de659cbcbcbca4f95d029102872cdf2f2e9f2f2c94cd842c00980f82603e688c81776c08c817e5,0x336cef1e4e445a2490a122222293b6fb7751456f738ece4d64346a6e7b34d5c8ce3206ba94db3bc79391160679cccc8bace9e6667cf684888888edb18765cc8a2bab1ef26db37102202826db6d931ec369689ddc0404c7b076e0ddd03006edb,0x6de8b0e0d1b277611006c5377f84016a118476ffb76ae03002b5f9fb1fd5eafda7eaac886c67f6db6d999cfd702c716aba112eeefaba2d5fa8170346abdd93d0f293cfd4225dddf5745ea05c0d1aaf764ecee668d4dcf669ab919c8a829ee7b,0x94fdcbf93209e0806c6f9caefec46f93e7ec7f63afc5d222f7d1efdf488ecd0f65afc4888d6bac914b9145a9e4445a97dbbbcbf28a4de45e44444dedf3f71ac4d15b91111e790c66fc3a1545161c1a364eec230e8ad0e95294223cf218cdf0,0x40b3b1fffffdcffffc2e05bb02e05bb16dd5bc56f6fb1bea79b7563a00a952a54e232159b2ab631ad955b6173d4f1b99555f71bf52d95212ab6444479e4318bb0e85514587068d93bb6e3a2b43a4b2222293b6ffbc9900dba4b22222d753bb7,0x911130942b0ed0fa6b59d025229286b910bad79090bab4444b47d08b5ab454e574d7a12d2d5394fd7593d67af5b1e6656bf67599d64dcd332ebcfcde40441532908bd780b0a6ca4b75ef5f565f0f3a656b9b3c0260608fdbff1a5c9343fbb,0x1f721706a27246e42c1ddfbbf77eee47d81b8f3c9b86e637da7061dc0370dc9c5f7fb97de4de87ea1c2fbfdc9de5a9aea4f0874a05896a1c2fbfdc9dfac365a85d2958a7eeef77917df13ba1d2fe44447b8fdcf3c8f52ada91484d790a90fe0,0x4090819cb4840c972640b8ab9d7f3656526d4055ae87dc])) (by decide+kernel))))
theorem n45q7:L n45T 7 n45d7:=(A (A (A n45q7_0 n45q7_1) (A n45q7_2 n45q7_3)) (A (A n45q7_4 n45q7_5) (A n45q7_6 n45q7_7)))
set_option maxHeartbeats 0 in
theorem n45e7:2197=n45d7.length:=by decide+kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q8_0:L n45T 8 (n45d8_0++n45d8_1):=let f:=S n45cfg (nx:=n45x7) n45q7 n45e7 rfl;(A (f n45d8_0 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0xc7fab1a5e4b911d084653ea89f33cf0f78f487ce739efefc8216cea05de4c15727509cfe6379335757492608b930adcfe661b641fb6644b2799a3c9e5952e7eff393e39ce739ce65e2e94b9ff727e1a7b13c798b32ef9e2f339cf1973f9fcb,0x39129c989460c3d9035d914fc9e721959305cc98a1e4e7e2779313fc993c6ce41ff65325934e7c8257c9e2f16739ce7bfbf323798aa74a5d1f7bc98b32f88acf1799ce78cfe7f2f8e73dfdfdfdf523df5d4086a58d8d408421b7f1e2f2a77eb,0x53080c29f9307fc293a5828b9f7828d995c92845ea63e313dc26213ed31e739123c9895eee773b9912dc989664c4bb663229793ce7228993147c9cfe7e524c50327943bd9433d9416cf84164c8083ddd89e6739122c9893ec82e6120c98936,0xa62759fccc3ec8406ce5952e7f3f059c9f1ce73190c3c9e739124d98cc6613132c524c2db26524c32b2272243a8b31dcccfc4c3097e28285938d94141d984f30299b3099484ab644e71493290a564c4db098e148c27184d751014ecc0a5e,0x732b7a02a6054c9cde49f36739073d926fd5993cf9268c4cfb2286cfe7427c79a45ca819e7e902b3ae7245a06788b7427a1327ad965903cea982a92b67f16fdef2ce739035c9e4527672269b216d849726267939ff727f3f137d913cc98a6e,0x34148d24a476ed21e8a42097f169c0a9e3890c726fc7cc8fc4f60416096c801a814e4de3c96c14b6938edf9c8666c97d02609fb38bce739e917a7409bb4cf59a0a04c9fb6739076d94c964cb9f23462cd5e662f20a9b4a0ec9861e739549f1,0x82464812184a416bc0919224482244820b7efe91271f1a4ff409069252243d24fe25fd219e83b5024a0496833a1a91f087d9a40909a938d20253ac912560a0a0fe11582db025e04bc2cb85a362e25208ac2cf8a4115a9166c2d584cc6604a0,0xdee03d84bdee920919d82760919d8246bdc07b097bdee5212f7bdef7bdf8c4bdcf5c635c77bdd6d702469bea37b8909c6238a0a6af3296070fc129a0fe34e127fa0ff4f80f8e2c8881f03f35afb7ab4e4d1645224165d409122404bd4091224,0x6f7bdef7bdefe2f7bddf809f80af7bbe267e027e1eaf779f8eee205ca40f19c148a5e2f71af03434912384852fe161920586480ae34e12097b94bf94bf8d5dc24fe93fd349486ae90124054dc4813856480926620af7bdee922cd85b70d5ef7,0x69f01d34a47ec70d503f535f350c1bf8d6b9a48905a3502449409044891c24a1dd40906925224abcc482dd812324fec067a0ed9a0c8881f03c379a47ec75207e93cbdef7702cf8a4522978bdef7bdeee29277fdd8b5e762ddaf7bdef729097,0xdef7a01282e90e6ddfc24dee5e1def27584494511e349a0b419d15419d06775b8a681e7a45c33f3c5398a4686a904bdfc5b37f4943b9dffc5c6929534f860a78e2c88e2d7cd47aefe34f3652fcbd2c54a470904a683fd07f1a7093fcdabe960,0x1bdef7bdeee12024efe09392024e4825ef7bf8bdd202483418bdef3699202b38d0406a0128331fe9a0ff4092934092812505055e614a83f8d71d0022914a916dc2e383967d4092a2c8f1d002e38a4272740fda0a9437bde0909779ef2371749,0x210c0c984e43b9ce6e8cef79e406988d01e573907cd9b2f427a13d09dd149177d58285d356688a175cf8d408eb0d8421080bb67c5e33f638afb339c339cb08e06c2cd0789c16ae4c2e8c2de18e7a7f9f5def7702d585c77fbdef7b9484bdef7,0x603019f189c30bb391e72780c667e1080c1e182c3039f18fcf8c3eac9cc63b3ff62ffb4186da584309a140fd024384830dc6d02fda4f27d17466311a146371fa03a0d19e8cc62b428c5e3e9e2e9b393c9fef179e2f485c4803682f477da8468,0xf1b95e85d727dca40a71976ee5ec23451d45c75288391e407843f750206f65036078421850aec06630c0fa10c2851e9c2959c30344325a885ff51547727e3238a5ca077a2103045cfdeb5c781f72995e78d414b7be24e5826b8fb94d3fc8ca,0x5d5d19e8cc0cf1f6db7efee16f67c9df85d15169f616abcf46e768b50f905842d75756885b6fdfdc2decf47ecfc2d10c0628417a195c532228ca6193c528815f510cb6045c08b84121c5289e7296a0a6b8e367b3200604750194bb13f43addc,0x1d064768333b4b0865f69ae305119fc12286770ce67c6870cf6c4c1678a8f6ad5ba02eb66a57b46606780cf4068b3e1bce9e2edb34e5da7d843ecc506f393c624f98f63358607146905a79e7c174194f3e07bcf6f61346df5451bec52d842ba,0x3fe92a8feb3baa167f54051612a2f7ba4deffd3d475def71c30402b454520b4fb079e8dd6d16a1fb085ae9d5d55159f1f6db7efee16f67ab567e163013181a0d18288c1e8c0c16d1187e3051194c327868f3e3378273a331b3058c1bf7fc09,0x842980a6031e9c2259c606e35184a8185c20caea808e3ddd8833186a75ef7b79c5058e12e193be46f03ea03bbbfe085aa3fb106a8623d5025ee9348d5ef71d8c30850891a8184c25c3bbb1065f0d3e10e1cbfdc208abd40850493d390a875bb,0xe248bc9777fe92a8fef6baa1ee354097ba4d351fcf55025ef71df3b085048e09faa34cca1865fa50e83438536c3d7086b366e8190ad9bab756a978618605877b84f4b834c46546719421fba80c2d022e1037bac0d46611c0f08436eaa8ce07d,0x1bd940d81e1087ee15a4313940c0fa10c786064e1d5f7f7d78d96187c51a414fb614fa79e7d3cf8c581f746750367db6dd67db6f67c28571afc2540c361065b545dd8833386c35efb672e08baa1e7b8dde12e18d761adc286ff3f7d71c6af6b,0xc1799e1850bee84752f6fc2f79c2d086142a8a8189c0ffaf440f3d4540de607fd5025a2a80c8d1e3e44519bc3839f1a4d519c17507c0815151a546dda74271d593d1fe39f26411e1af58bb97ba8ce3db5465752cd65826a8824079e4010bce1,0x2c135440a91a44be16384af3d20a818cc2ada7d3e9e468ab60ead42ba3344e72738fb6decfb6d3e142a2c4904442af57a18bc416f5607d3c8d0651a2d6c1d5a7542308c1f31f6decfb4f850a8862b14084829f278ef23c810dc8f033c10c441,0x369f0a13ce5082f42510deea20e82020d05340a8fdc9f9e78741405ac533188e231b1c52a03a2f928b8ea5eca77e829dc7c29509f72a0a5451016ea279ca6268840e8a2d0fe8bd4715454413cfd05204461d46dd15ec23caf503f62945a0a68,0xb25923818a05de045d455150325a886bf54022ea8045d5008baa011754022ea2a896e0b284195e5605ba886f765744187aa244f14a86494a8282efaa24f272995d47c950f8c86208885515eada4103e9f68d1eb60ead3ab2cd8fb6decfd552d,0x3a7df835dc703082863b08445104010f2308406973e288c08eb0dd71ef7bdc15352f81fae3dbd3c81bac3d3e384611c9e4e5069b090ea21b5c36daa28aa06ab5148c6a354149194a893c9d1289a87e8af4369a8a8a886830cd61c2c506cb14,0xe8dbf6bca0995d48a5a38993291295818296deca0995d2d7d603d6a21c2d44262482f6241640404031fb43e0f588080707417187c23a3539e4d70141bf741a447118d86d287610d3e856f4173b39aec11c160f9b30de7408f674f178d9bf9e,0xc7a44f3cf3cfb4f3edeaadf9976a5c361788793fc9eabc28b2174618c14f37f7da8458fd7e717739cda0b9a5c0fe92a4e919799a4c99f20957278b4ee8e5638d8a6c1c5d59a24041f2265fd154aa65ea90106cb5305152a72ba69b5152a96c,0x6e1baef7cf11acbc18c6bc78794ebbb2a039b9f1d2c26bd70a2a1080e76a3a39f3cfc58e66be2e8e7ed71e078e9e124c24587a70ea61cbd7154884ce8f03c74362f1619984d7ae14542b273a2e9b5e2f3c5c7b44801b091f39208208a963d4,0x43fffe049366048f662f98b4871dcc25c77b6703c6926ec07e985b64c3fff911415f5175c7b5a9096d2c62393b5997e1195d78ececfbe16fe843e3afcec0f0843228f755481f607d259c28f1818f181b8ec670399841d7dc6f6fbdef7bb8b22,0x1b6dbffb854cd67d1ec7830e7628d1dacfdb610b4f3ef6f613479f7fa3e587ab5b08545ecab9982c685b6d176c7a726ce15d13c542c05b6dfdbd01ec5f4522ec216a2eea915b6d9142ba278a85cc0eee1cdd98ff78e6287e1fda3b5876f0ebe,0x37a3dda0580f2e7e8f9ea796291bfb7f47fd31b6dbfa3ff47744f1498d07cc3c5adb6d84210a1ec7b610b5bcea5b6d77f70a99acfb6345db6dd847448d8ed3cb14fb7f460931b6db18747744f1498da6ecb6dbd1edd01fbfa79f691bfb7fdf0,0x1a69a43aad3f65c37b09ce07d08421710bfa70d81f75843eb0eaa7fbebc7930e8e28d1dbcfdb6d3cf3cfb4fa7d81f6179d4b6da2a16e89efe3b3850039f8bedf6ecbf492f11246a90e3579140fb78e2c88aead19d5f2c6308e0c6a536db765,0x5f60a44b16d4ca7cd1db6d7747fe8c1eb0f467c75703d6b7a3bfafedb607d842da7ecb19f6b6f26b3eda990b6da2f18f779c2a474b40bfd97a47bf40f1731c765fa2c88a35f8851e1da87d77f3e9f1e2d3c432326c19112c63a9c38a9603f63,0x11e0c3d1879302bb00d381d8de2f3535e1266a6a5bba2dc5371a71e24e0a45308c1e19220d0bbe1aa7c22c75b04067c88a080c3d99fcc5b765b03edb4558f65150b744fd552db6bf96fb803f6220fd87af3f0b6da44b153216dfd22468f1e,0x47e3275b4fa5c4a0367398ca64b263c4c5b2287cfe4953278b4f309bcb8fa6bdb110ab6db6db6db6db7bdef6db6d23ae02adb6df5d06bbc0124c24b87c70f3681fc7770f66fe135ae8b71e126fe24e087d324c00bbc3e1a07f1d9c3d7bf8f16,0x29e2d3b9ce68216ccc63679032a525a6671f78fcec98e6cf1f7e739c8e664de0bfe4c7f767169e2f358c93be4f39c88654b260d5e672255b38b39e94b2fdc9cffa5c78f3c71678f39c8e5e4ca59802fd931f7d90b7c994b3c7206db39e971,0x14f372ca964bd9f20a49e2d3b1fe50ef279cd05cc99ffe7c83d9d89e678d933984f21a9df2f31fafc9016ce59271d9889fcb2897f3e44bc5a61ce73df1fbec7a5c4fbfcc9f21f36a100b9839103ff9309c8640188076737221952ca49927e,0x6827e7c83765743f49cf14a940e4ed940aa4919fc5bf74097ed0b8f946db4364680e801eb3fa1fba297db69d14ad628036d14a445d1236916fca5a3668b6d33abc1d33fa32232207373e409b20b9860327480f6481b2640b93207d58c93c6,0x84a41fdc9083f049056481212419a90760910a23d894853109e7c85f10ae1ec42251079c1819f48fa4b740986126ca43b40fbeba024a20679fa1818274244809f920f03d6d16d28901e7c84b5050cf8f6305b43f72033cfd0c0cfd210da5076,0x170565c29b7f131cb53bfdc26f0813784bdd64b3b77500a91abc9e5ade61343e2a9195b95a1e596572cadcb2b9c916da67cc080c404c6230121239d8a3482f0482c6288c1e8c0c0e098c3f18288ffe09218c3d85967ca242382630129085b24,0x11082f11367c225c205beac0a099c24b0c6446592fb8091b098bb8096fe2658a424f8a5494af7bb0de76eea015235793cb631c2687c55c29b097c589709bc25c6130841588830843fae44384c5898bb90f6acc5a628267092ca49bcc88bb25f,0xe87ed22e540cf5a1d6293d64ee5903cea982a91f67f16fdce48b40cf3f95ba03cadec893bf95b7aa5efd20ccfdb4eb176b149e768a527f226bcfd282cfd4c15532fc995dead64acfe8b6c61a2ee62432767f43f6f7012c21026295de3cb8c2e,0x4803116e09090f16457887b62dfc5becac5e2f3070d8ba852c9493b2c18ece996fc4d7350eff67baa07bb0e83568f03b4daa73bd1ffbedead80fdcadd016fab149ef68a527c9773f4a0f3f5325148f33f8bb7f45b082db63a51745ef10cf59f,0x9158c93e64f39ce491f5665e7c920623fd914467f36e739bc5d5a054d31b9f31e6671e64f99b7818fae3f5e121e2ef8b11958b0e987cb9612c696444fb2ace483a8623d389b66d0de23dc3ca6e068b80b9e6549eb347fef4cd18028622cc1,0xffb3d0eea1b3238cf8308e737039be3058b329d835668acef39b78b043c21ca0edfc2962f17998b798b234d8b233c99481e3277c880c0c48f75292756e72914bc24dccf5bade86757cde8163c524dc3714b47fccc88ce2c8054da5076ab7452,0x31faf09091d67c591a618df1758b3e2eb130a49bc236d2c889f6559c8c750c47a7138cf0bbfdc3860484242d9fd58b04d1f7fc44ab345677a668c2ce120ec41b8248eb048646788df59d3346b16727dd58ca29665d963e0c716996fc0a73aa6,0x4514267e5dee45f88bb0a289c465bc0acdfc4e71484a314a9295ef77b2ceddd402a46ae2bda5be7e134092f22073f105e1827eabcca09fab1984fd93ccce72ca964619f22dce734bd37568f55609fb31e666ec999c798fac3e2c38c4913121e,0x14f468d1a0743682fd1a3468d1a34129ed18bce2d3d0f8036d1a132926f3220302b43fa39d1a0109ded00b468045fa0168d1a3402a6054c9e83d62d1a2f70acc2102e295ee30d8420fc497ae49984c5cb79722bc46fab1727fc24b290846593,0x7f941db17a011f68d283b24c5d5e8b99a07fb27a1324ec52d19104463a2e8d3462f46666adce27fb47f4891552ab4d1a00bd1a347fcca0a0])) (by decide+kernel)) (f n45d8_1 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0xa6913b6e596445ca8606b69148208a41143c88c88b9c91686c8b48916dbd91a34cc1446044bab2e1211c42182496f14463205d307b4a49cb08ab4b2227d95636190feb3914ec5a658c5074116057b1ef7992ce7c184b5a16c4559a2b3bcceaf,0x18d8c7219488a362c4bf2657457540fd5a056b4fe18714d1aade1f4b391d1c51a44db251187c51079c9903db807b14459641045e11180c0cf83ce4d212e6489a4c925e09220c9024a23de4452050b270b1b374261818a340d33ef32c4c44468,0x48ef3e473ae8a2addead8c3fa2d034c468ade876511ee00a1b40c46d19e8efc8486064c25f09675ba24f50a59d09c61f28cb098ddc87a08e368227d8bacba050f681f8c121374660679fcaf79e5740740417a840819c323d84a65207dc9dc88,0xa6445b169dce73682e612a5b6b12cef81fd2559520d1a38bab2d62e4527c86f3f49b33f4893095929948075b69d62ee8df932bbd5b11f9fd16d1c4c45ba03776f543075006da2d62e4527e31622ae0d118dda1fb95034cfd25ad741356c5d,0xe2c4db0c5f178b4c39c52346d6ff78d7c268b4476c07b08f2e700af015e5786356580361055239294b142a584ce10511792ee8134687e51a04c5e2ee48b84242cfdf82e6d1e055b41734bd17468a4bf2221911ac66dce65e47f5f9111e7f38b,0x3910d64c8671456cb216f932926413b169de39036d9cbcce63358c59bc61b35b7e2ca8a099c25ac5c8a4f90e6b115a29c031d84b6d22449c362dfd1ba28a0118e3cfe8b6dec8b6dd00a5b417881cb099c20aac5f2524ebcbdce507648e0d1db,0x6d9468860e7c63f68a45b692de0f1749273e475ae8a2adc61fd0f905b6811e2340740fdd0fdc88232749d314ad4840f9fb4568823eb6db4eb2a09f9fbf14ada3f83ae7f43e92db74074191046558c94064f3723a59f296604b258c4e4e9096,0xa7a13d09cff427a13ce59ce7392081d3cf32468d1965a34642df684de640d767164203673d2e3a13d16fc59003612d62e4527ed140b99f80fdb4814288db6d0f17492b02a6a5e2121eba112898159a246db6dd01d03e00db45ac5c8a56f518,0x24ed88d73f8ba4a39f250c45b9fb2b988b68fde233922d86ecfe56e8c59ce721e593c7999671d644c39255e614b2f03956d938f3307eb6739ccb97991199f33246739c904647533c2195a3465968d19275c52c926e0d2d9e3914fd9036d9ce8,0x7178bd316186958b006d8b7405e2c2df0a66129d28189d705be93c9e4e087810f62f17a0ace26ac05929ec5e98b02f164104522dca8ad1cadb43295252d95083c467245b6e80f21fcd94459114821dd69396b6c8c8d64e8e56dc88633f48,0x8a237b9226108b354cba01736880206291be8ba3402a6d05f8b0f178b7c3b58b0c81b6816fb178bc5864ddb164dbb1616f880b48c2df49e4fa142ed317a62c3266da05bed09db0642d8325cda3274270da62f17a62f4c5e8499b17a061910e,0x89095bf053c0b1bf823ea0a79fcc523e0e9923e91fd96a47d25292949fe9a6827efe25fc4bfd48fda45473f0449ffc247ec45a1fa4525609434e496ded20893fd2d7a412f72229e7b91237156f7b8a18cc211140b99f8046b268abdca175ef7,0x1295839184296deca71e562c3be4e3f03e5299f2a9c52f8a4f0096012c027a8b31389c4d066271253b8a4b156e2a3c537a950e299c52b8a9f14fe06624aaf0a962acc521804f5006d4a9b0e3e06624a970b06f078127f7e7fba2a47ca3b5fa4,0x36d39b60f58a148e2855f8a03d629401b68a02788080aab03d6283ab81eb5a531a88163060ea2c7f124189297abd6268331389f014f0780abb03d607ac50a7b51152629cd4a8b14d6296c5518a834174197e4153c5250714f90420b11687e91,0xa84e296f4b903d3fb6795a89c783a0b8973fa9de484c9de39cdf2359a2c959e296fbf4a9cd38af4d3e32f339c52ef8b13cb83bee2605b38b32f8f1e34cbbcba561adfdb6c78e46da2adb6db6ddbdbd9695967edd670ac7676def277c55a2ad,0x1d32237f17b8d24deee2f34f25f878f2ef152775422a13c38bace6feb41bfacbe13c5ee0abbfbbff7bdf138918995c257170263118a25c058d188c67b93f0b2c56d8acf2e15a62b5c9d44613a57132bec995beff4434939609a8c2e0484a856,0x1a6174b04d536f6571796f8fc692699a1452ea39fbf848a07cdb9c3e2a5d870279af39ade67f9ada79ce736f79dcb7e2ce736a50def0e82e2ef675d9e446574cd15a6294d3356f9ff1796f8fc692699acae920bf4c4b0ead4db9ee273b27e,0xd0248d04861a492b6c57b815ca5bd954f48aff26c16fac405c6a026a6aa3781ecfd8e11e0787cafe0d774b54d077a5c78492bcc123983c5fc38c5c69e32ef6f8fe92bac08a02b8a2ef05b3a70fe12b1357d58d370f8a9bbcd628a668ad715de,0x5e40e82e525dde67895c611e5ef71ab9411c5c68a5ca58123cf2237153c0f81f7be732f2f339e392c0d9cdbf2573a7ef2dfc739c888540f91112f93c5df03edef339ce6169e7b99ce739e94b5ccc2edfc739853c9e57303e07da5df72235643,0x32c8cbbcb2245ec497e25f189744cbf1793bc978ae937be5e3c2976488e2e345798444de4626446e2700b9ac081f03ce6d94a29f948e294558caf3f22e56ca24a4949fe733fa22bdc52b7353450aef515149769fdd847c9f25adc0f868ddf48,0x53b95eae591016667c19416b6253a8045c9d466a322011754022ea8045d6a1fb2e6307ec9f1904c9da3f7b2a4659512edbd94e3c5512f8ea04c964e4f39ce737799977cdf1678a428f2f779e1e5f3796c0f2ee1806a5cb98e5f1964103f593,0x8eb6080cfd29641632772190c40101b2c880b3f52d6d416b3e5ab8203261018b6304064ca592964416962d0c5af8b53168ea5a79fb2f3098406c4f32b116548cb00c35a49db7b29c788a52f8c0c303f6c966e4f21fcd903f6cb2c83f6b519a8,0xd20b73659cd228d32ddc9817e22d76980b64f2c90ff6485faa096411d513320beb4f4b1e8e7c0363932ce43fee77321fa608db39ce4562b4ef99fcfcbd3979650f7650c365077267fd8a6489b9fc9ec63d7c9d938cb32061b25b393c88b9659,0x3c78b8d465a4b2b92508bd32a5b059cc7f3f9fd9316739cf48bfb9dcb274ac9c739017c9e2ca06e4d063772d91e6739efefefefa91e3d4086a58d8d408421b7f108b8bc961a970f2b5cb29f2d72e3fb421194faa27842335de905b793a5b59f,0x3ff39c5965c7105b64d0677fc445fd9362590242dffce739c59e38b8e29fe2b262c59ce73d2973f9fec669ce739e396ccf1e3b08e32f2238d9339ce739cdbf8f1c56f44e68b1678827e9fc6ca02b7f1e38b8b0719a9a9a9a9731801e7964,0x14e632f2dfe8a36939609a09a0515c121ae504fd98ad40f06e4175bbd7172e48b8362485dfee7391d7dff25c99139a2c971e2e2c50b9b271b285cb9308adff15929c4115bf8456ff9584564c4ab2660b93c5c4b9f265d1939fcfe5b1311756,0x42718e7b0dd63184fc7478a8df23dbc187172680061cf2599f6e02de0c393a7a495a6c17cc6ca02609a4954206a9fb1eb8f03ef725d29ad84159e2f3c3fb8bd3171e285c58a177e191c5ebb3dc9fbe17765c0d7027b04f64ea0c132749786,0x67ef997c4e376f7c9ecf51ba6373daa7c8dca1c198c61bae50e0e37cc4f9282339cbccbcce739ce6597e62fbd9309d3fb7e2ce739b51e06eb799e3cf177cb791b8d8c73dc6e3618c65e9be4b7ccbe271b4e7b04f809f3fbe4f73d8728702ea6,0x13f564459677c2ede0c38b9702802eec5f59f063296f061c9f1c56f44a71b8d99f6e026a69255081aa7ec61c6a0b3092281fa9afe94d54bbef9cf73357999ce739e94b9ff4b8e721e4477b356ce07bbc88e3cf177db7c6e371b8dc6c146d37c,0xe20c8c9d3888bfc54dca17f64eef33c4bdb4b7c18e7b8d8c652f7f0937bdc14b5cae9ee4443d4b86eb979ce65e739cdbf289299e9666360c59ce736a3ca7efe3cf19677c0f979c9736ce73dcce739cf4a5978e4eaf32dfc7390f223be13b670,0xa795975e4e7f4d117fe285e3a3693459cf73b8f85f58a06526a68a3ba2a20fe4d845c94feb6fde9e48b5c1b905ceef765339e3c4c1f1836ff92e9dc7171b79806cd39a8301d92efc5ff93c54f18d97f6058b8e2e3c69e34d34d39ce59669,0xbcccb966739cf8cdf3c78cbce739ce725f19e652b4fa5c73c7162cf1e2c59a739e39116599ce4451e2c5c69189e4bf17077c9dcbb33cc5e2e89300c20d4bccb9ec6344881b8b8d1789738e7717222952c14b544eb8f03ee527e5258a5103be,0x41df279ce4ba7278b37799e2359a2c59e25e3a7ef831f4a9c54cbbe2e3e1c534cb98f8cbbe2cb2b262f0f0638b66552797ce725d3b39ce65dbca668b162cc7fc43cf1ce2cdc888feadcf9a454c41b4f9ce739ce732f293960c59e3c4f339cf1,0x65f1e32dc678f32de678e78e739cf197c78cbc976e4f38b39308c9e739ce46b32ea27e5e993b7f1abcce39116c99ce43c88ef8f03e5d162c5445efbb9dc301d3da4e7b9dc2f5c52f35345125fe4d845a914794425eb6fdea8ef46417a125f1,0x28199341ac9cfcf3362cad3912ad9303c983bec98464de6788ec611c6418709dcccfc64b5103bec979e9fbe0c60c38be77fe32efc4be9c97ffc572fff95978949ffe65cb719e32f39f0f25f1e37979cf1ce739ce5e669799f933458b34e2ccb,0x73de085a199e40ca949079ce550bb2790b6fe502f2683793e2797b1656e27331f787bc210f1ef203430cce00859f0d259c2a952a0421c2ef308645a8f22182f38c0e4418664e86d39fe42932661bb39b9ef042d0ccf20d5c45241e739542ed9,0x6fcc4b2e3e175b16260b3cfb5b26c80bad9a9964e1792175a01759f0de6a4db3085d6cd37b69f6175b3d81bcd2b9295028901e7da7833136c037bc7b00d8e4ca9e7db5687bebf3bc97e168427c2855c87992172223fc88310ddccd931539cd,0x31c27cfaf7ca10dfb0ba1ef3a49f3386540d81ff7f7afafcec0f0bdd98638430a1478c0a567ac34fb4fb0a191476298d6ca9f6dab447afceda109f0a15721eabf8fa46721ffc998a67f2310c9989e22a55cef0dfbfe55d5ae696104f6d3bc7b,0x8434f3613d7d3d0ee084216be14dead5a92b259f5fd7d3b93604210fdea839ed77f5f9d25aa195034210c347afcec0f0842003b40cd87546052831fbe10efa108df7bfbfbc34c5f6700607efbea54abefb382fde7c21084bf38f1e181607c1,0x39a2cf09f0a9410b6a86540d81ff61841ebebf3b03c385939843ab5852821fefee9c21fbd508399d7dff7868437ef5f5f9d884210853019b0ea8605b5f063d3d3a880375f9eaa69e9e9c21fb9ba5cee79b0c2a1dd374f4f4f4d3d21d4637b3,0x3b61ba48fe4623b200d9b2c0fa7dfdd96dab6a0933499d927cfc2d721f68427c28541d9fabab9ba1d253618679e92106139fee11cfe4d861c6a6d36e11cf9e119ce061879654fb4f3e9f4fa79e175ac207d4a9436fc2d084fd90b5c87c2855b,0x6d3cc4f5aead3a854a80c85ae43e863e7e168427c28592321208ce2a952924cf7254ee67262daaeae63a4a9ce60b4de542346a67391582cdf3c7a52f333332d5a042d9c2a4b43dc90aac30c30eac3abab82f4db856b4615586199ce0605983,0xd4208d4ac6661b279ce72ca97c5f4b27c48c88cdb940f85b4f314d6bab5094dcfc2d721f52a5b4213e142a0ed56e7a6d5a0c04368085a0633b48429c30c30f3036bf40e53369b70a6fe78473f936186ab4381bea6d039b0c8208b7281e0cae4,0x6e242e7661bce811ece6a76610b9d9be9ed3ec2e753d3b08075eafefe9b4d237d54feca6feff618ae7f65a6fe6e6e6e6e6e87374cdc4651d575695694968d7e9361cde739c9046410b6678ece4e3f055d9426379333fcd5d5d258ac94c179e3,0xa64041e564f8cbcf1320c9e596463f93bfc8a239e37220c88bb2d942ac5c6978f3223c38d97f2f8f13ccaf1b63fa65dd954db1fde5d3c739c494c4a7b32f908208220b0bacfd4b5bef0d0dfba0d2aeaeb7fdd6c0ec209cda7785cece6c754,0xe73dfdfdfdf503d4632a04352c6c6a04210dbd527d2b7d4ef6e48beac6587651f2c19951f5ab23038b333cf0e7a8f341ea7784564e8fb9908ac9aace4390f9322c64393efb1e92a4f392236ca16eca04e])) (by decide+kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q8_1:L n45T 8 (n45d8_2++(n45d8_3++n45d8_4)):=let f:=S n45cfg (nx:=n45x7) n45q7 n45e7 rfl;(A (f n45d8_2 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0xebd6e0ce0785460c0f8f0979367d7e611bb086c6a043f5dfd7e7b01328c9842108645a8f288ac3421b00bac14ddd9c2b181550d9c0fa9df64cd1a73fb262ce4390f9918953bec7a5c73905b6ca16e4f216dfcf12020f2727c65e47c8d39654,0x1a70d40faaa0421086c756cd503c303da677f0cd8754605acb67ac350210f7f7f7f784210f7f79f95416670a10c0f779c2b181676d9c0fa950210f7f7f7f784264fb30994ecc3dfdf532a903c303e3c716f309c21b10ebeffafaef08421fafa,0x6068af8d3c92e15f03439b61186a58d8d408421faef087eac4f2008e078627cc363030338198461faef0d4b1b1a8108421fab108c2308c210a8c10e10f00c0ce154a950210d4a952a04210fd589f95481e181e1bce07d8c0be86ce16a0d3d21,0x3aa177f7f7f7d4a81a8108421086a779f9548fad986c604303e07df7f786a54a953bc2108421326c132ad986a77d4a8191aa07087804210c0ce06752c6c6a0431c21fa0843f56278a8f03e2708607c78ef25cbc553beee2f636370eba70def7,0x3995026b478ca9df4f1c3ae384210843a9b91cf151e4e3661a10dd7f61293c11c654efa708461087ebbc210875372c4f2008e4b36703ec604581a78436017382efec20a7b3a864b930a56ad41d4108421ef0d39fb354936ce07d8c0c0f0c0f,0x87ef08421a70f4a1df116703ec606a00e6ce142181efa3b3859c87bfbf3234e8fbd95df469e68d3efef9662ca569b0519193253c8fb2ca99c88a34e27a3cae5da7c739cf7f7bb4e3cb2a3ccd8d4c59799cc8f2735e632bbf21bcabee6dcbdb,0x68d251cd62794f7f79016ac09adfe38c75787163639c58bc5ef7853752d4e3c5c11b06abfcdaaf069739374e73dfdfdfdf523f8be2087bfebebbc21087bd83166586a5c3cad72ca7cb5cb8fad084653ea89f33cf0f78f487efefef086a48c21,0x18f8aa749e66c6a4ff8bcc4f2b12ca8465524f9c59799ce78cfe7f2f8f7d4efc8435021a8108421a9df291b381f63027e5523ef069e10dd7f61efa3c5dfdf47f4f251f2b352a72b95ff940a51f72ac0b159625828468d312c72a19772a96092,0x3616c3bc12348d3809bcc88d71e07cbbdd3bc858f7d9da029a9f5eb8ca78500d77a78159dfc6469e73932cc9e2cdde4b97c46b3458b3c4cb74fe36938b8d2f1e62e3e1c534cb4af13c792f890447f4cbbb2a922fd957974f1ce739efefcc8d3,0x96d67e86ca2e14344c5121f1abe331cf901e7c82d5c335c2b334d512327ae54ce73f436fd347c5c58d0b2e5340cf99eec90d73fb145b4ed942106a017e3d897e516c51ab998dea09a1686c85c0c13f2a8e7cd5b279cb2cb2cc08c7961b0840f,0x26a58a2e3e3298a1aa6bd5310c50d571a9e7ef46719f333cf9a46346c505971a8628b85c7a88d0f2e19de332c6998cff19d6337d4cfb19e62034fcfec1a6e5c7cd4714d8897cd2f3e1b0dbe683bfdf9a2ebd098628a458a105349c50d2b1420,0x2657955915255f2b6db6db6daa0d32a79afe856db6d421d6da779ad23396cef035d0a01a6600be7c05f3f6c74d6b0adf046d6d2e4c6b9953e6b38d6f641959fd8a2de548b402fc886560cac25b1eb8f699d5f237cd7714a2a21dad4cdb2e14,0x2f91f11afe08edfc2977f0fc3f359c6d782931b4e332c6cd8d871b2e166c6d9822b07f4818ea4d931b16363d90416c416d930fd3d80fd09b26a9f322a4e93f4cfb80ec31b26104c72d5e1023b0476a52b046cf84b9b5605c6eddd24349374a,0x69f963f1d922767f277393e39cdc8236cf37a903cbde3cc87b266f3328701b7e7c0fe360af815f5333d1bb1b0fdf0dc71b0e370d415f591f28d343cc9d1be64453e7cf87759f3fbe4f60af9f2c6d74f04e31cf79c0f2f0c6309c59469af2ea3,0x87e1f9bc6377dfc22b7f0fffe4a9d80fff8456fe115bf845696f25b064d9b016da5b326cd83b7dfe9d80fc4cb095e62bc70183fa6a46fd83f0feb022b1bde2dbc6f98c3325532d9c464ace4407f902362299a6c87e98236b98ffbd0f727df9,0xbe2a94531dc432f67e516df8456294cdf3f6f4115b65fdc88365caa0267e992a01e7d08b3f40a73f45456fe8ca17d1f1deadb1868ba63d88321050fc8131c160fc3f0fe90fcd6b07e6fb83f195c70383f376c66d8cd71bfe37ac6f38dd71b7e,0x4e373f48376c9d339cfd20e2f659651fd43fc9d0dd3f3cfa11e7e9d467f667348ef66bd9f25fcad77a665721064cad701bae7ca6719fae0ae038acf845e801f2a1f64ea0167ea23e7e9f3e7e9d563a9d51437fb3d947cae009e3b2de705b63,0xd349b16ff7f7f890db27b1c5103274e2bfbfc47c59f10977f029db3444d7351e4cbfd437b506ce07ae7f5cd26e9d592e2d67bf9c9e8f95b6db6db6df825eff95da580a4dfe8edb6da8919fb6a1267ed3a7cfdb45457e5828719931b402920,0x2f8300a7667a85e825a014e041d2805b014eb2014e4a0f88349cc6e519de397d49cb6a69031dfe9c486f9fd8e288393a7220ec37f3abd69f026d9b4b081a75c7fab10a7dfc29f69374eac9716d8dfce6747c569391d7e725b619d6390d49c7e,0x13b4d9fd589e822104bf9db6041d2af6477bc9559dfb2fc22b1d26a67d8cf719e63a5c747a161158e8b42c22b526c78e9b7fbc40a721c64f600a72688593029dfce87260539f32014e4ce833e213e029dff668814e755c997fa8bcbe199814e,0xdce6e7a45e9bab4940aad2b31e64e5934b26755384befe1158ecb1ade3b5dca33fc75d8dc31d6e08822b1d6608822b7fa4d9301eee212db66c1cfe4d10f26763bf9cf64ce773e643b3c9d272ba814e368c6c984138cf0d840d21cebf08f1784,0x7f9d6608ac71fbf8456fe745822b4b792d896efd1273f2de4b610ab6c4b77e89f80360ba76c07e27384b33dfe3c5c1fffa4f0f07e1f84563c0c5b98f0705264a70e25b3dec959111fd340c9d932bfce63fcc017d578b273593428c99ca67c8,0x1fe771bfd029c2d3bf9756c58b8d388edb7f029c9bc140cffb840e955755a00b67fcda6c6c1cb2710fc8171e3e0fc3f0fe90fcd7307e78583f196c78d83f38bc6878d0b1e263bfc77d8e2b07e1f9deefe2cf822b1e46fe1fd3b192396dfc3f,0x48175d760e3b26889933e8dff222c6cb971dee54a8d971d6efe713bf814e10507412612c0073e6c2416e10fab67037b33e5cf830faf661cf8f16fe2dec9c1be819c7e183dbc3600e93e1dfcf831a263dfc98b96ff885b4f66c538afeff11b6e,0x2721a9d1eff96cc8a164e16727953f6c99fbe4c36414fef3f8b20000221699efe4c822d20de766e5436fdb96572b95cb220efb64464467348ef84fd986dfcadd995ae42217a6622ec66f182431bbe3e9c121a9a46347c68d8fb71f26701f66,0x437dc7c3e5ddc9fda2df7389a76bd5ff723650f8f27dc3c0cb87fb8a014ef93254545570a3c90c7b302fc4393beb9039fe723b7a9bd685a67f59385be41911482507c98823611789041a760d902d18fe7270b2e6d93bfd0b397c6cd8fe31d76,0x4dcb5406c80baecb6d3b2fedfd1515bfa329123a8e2373e41680116cdb9ede8df3100e1e297309db95d869d9fa64b283efc52e569fde7e9f5e7ef4783ab77f4c8053a8a8adea8ca43c6a3e4dead0d5c43b28ff98a105e8def14a2200bf65dc,0x4f9b3f283e3c5cf8f0f2a546cf8ebf64b2558289a293560600562b4e28f0779147907767ca6e2a540b220df766a27363fca2364f39b5139225fc9e164d5266ddb8e73721f2f3d4d4f331fcb3be07f49565692020c8c7f277629ac67e9929b9e,0x3938cc83d8d2b1fbe7e507dd9f0fab17460fc14b20fec9648dab1da61051f45ce1033b06768102b228f204e8a3c24b322c64393863c5bba1e302162fb97c89b83b983431bf64c5698ad3c8e4e439cfec1bf67c5b4d02b7fc88cf28d271fb67c,0x21f1082cfe232cc9f1d8e37107ffcda37f42bc6998fe33f283f5c2d5bfd34d3481eea4e9b08291a377081d31a5bfa14e38f1cfb16fb99c0af015ed26dcf000d706768098416082c3ed9fcc26839b603f4e87fff22077b067e0fd30b6c987f9,0x18b7d0b408f10ec32028ecfe42da7762903e7df8fdbb2fc566e9aa03e046d555b6da48d9b2fd20a5692ac92990c9a86f8b6d0b7e1eca404195caec35ecfd42cd43f28e020b6d3ecd7a0fc14b5fd3bbc251096f51c5af56d014c46b8f697df2b,0x43cf4a5e644695c76f332082c0b9ae632a45bf05cd6a26d0fd12fe55136da890ff60002967cdaf1dae11120b984b26f9f44be89d71ed2f0d12f94a6297319522dfdbd1a76a6ff8a3e5408c4045b6d3edc50f136c00add3a5d4545627bd5e9e4,0xe722b059be67f3fe94b208ce4816ed42fd6806470d9f384d50433e81f92b3476dc8d4f5a737afe9e7e7cf3747f64cb66722dbf95ae42291469c5c64c0bf3f95aed3e39c974ecc7e40066af30e0f6503b7122f5c67f8b38b16731fbcccb4019,0x3c42db27c6e441911761a76a1bb283e7c9e63fe22e9c9d929cb662368dfcec37fa053a5e613cc3ccad32c409c23c41dccae494b66396e5d31fe48ce722de5921864f398ff392b2645645ea7fdc9f9ce6c593d5c99e9e8fec98b39ac3cc91a39,0x4d431fcece2c549e46a6936cdfe5137f434c73139f61e0a66cc096ecc3cf980e955755a783c1a1a5fcd273b9f8e72ce596739c8e4e20e036441dcee6763278b9344ad2f2297b398ce73149938b9c9cfe7e6926ffb93ce482365bfce61f00,0xa7993e691df1ed34b4ccbd657e6c1ad432d6de815f5415c7038a5b95354d682bebfa7b78a1e36adbf28baf56db49f794425bd51de8e1933e416bb11265798330dff15929a482081b6626dce105bf8416d8829bfa09efe16d9fd8803bfa22e,0x6d2c1b4e42bd467259fb73916df16eda00584d07b6405fadb1f9f064f39ce40d7659219ece739082c9df8eeeb265951773b98b27b9b1593149f398c9047358ccc3e4f39cb2a5cfe7f1ff12322336e548c88382d9b6d22e4f1f640ff9fc861e,0x63650fa72616d82db2616d82db05b6c9eb60b6c7a982db47e2b44bc2b4ce6307e1f9d96391d44749930b6c985b6cc9c2db0b7921952dcb0562b4c2db07eca9fcfe3f3e1c9db6db6da70f9f385d6db6db4d575b6d2012f222ecad3d0cf9e7600,0x6997765536cc77974f1a69bfbfd9480534ecbfa512f7fa6ec045cfbf2ecbfbfa7f9a9b8e7d57fa69a69a69a69d97efc12ec8959f96ff615023641fca8ff7530dd4d34e739c85b67f2405b6c87e1fa72dc7e2b44e68b29f913f352c2b287f593,0xd66220a0164ad898ab695910467ee288d455cfe62f8ab4522a6104bfb8a25fee25fe89082a1bfb8a2dffb9926ff4c3f5e997c515b272c8228b69de2f2dcc97272e9c88bd114c47657fb2d942ac5c69e32ef911e1c6cbf962a3b13ccaf1b63f,0x60256456184b23cada89156db9148db6e8c3aa32e111935ef76225fa7de148872f3965911723bfaa2ceada68bd93ade445e88b95eb13418e0c4a7e045dc9d6cbaf6405f56f22116b22c645cc8b781989962a79396dc9cbb7f95009656c4795b,0x1a2c59e28d5a7ef831aac5c69e32ef8b8f8714d32e63e32ef8b2cac98bc3c18e2d99549e5e589534e7396591172288cb97013b910644520b6508cd9391c8d3805d9b37c88460d7463c8bfaa31697234f8cbb7f9500c5025dd9513905723cbe2,0x44788ed9951390572590d2131239e4acda49da49e596596426d6f213911892989c88a408d7b135c03da6912269335bc8809055c9024a23dcb98ed279958f2c9db694b02447812caf92d8ff8d2098925667883be4f39c99864f166ef33c55099,0xd3ed5856d8d8db4f850af403f17d1528b082e8e7e832ba8f6af4685200c327984f2cb222e73151bb1a4985b64cd24ee4419114811b35475d6508e993cc6613348bb76405f1a59108e191b723be472c8dfaa38e97984f309cbb7f9500960096,0x3e1c53e0538d9b3254f8b8c69d9b2a5e2f0b6ea911f6db1d6e4265501ec0c3aa2f2b0844de85b948a9f6dd522b69f6ac2fb8418a03d8187545a2ec21687b6113676ba2fb605efda797d39f51f73f0b7edb92e809e2fa2b2b085b93216817e70,0x11ed7056a2197141751bc34fad9a47e7ea4ae0eba85acc22d26fe921a92e3e3492dfddbb057db09bc6708dc11b9826ae9139f54fae3e5493d8891a6e413920738a7c5efe3c0d0d543b129a5da3fe7690186925c78a7c5e9a763c5dc534df8e9,0x357eb276c214bdf1bdf1640a26679f49fd9c216d3e11f6d8d88b1f85b53c71f0a10a28aebe81576b4a2b833b1ed74ea3da2cced20ac9298ccb249e48903197c92f827b24b648bcedd846e48ada247648dda0246498d986109ec919b309ec51,0xa52e4a4c11382274602571fab8121501ca01971fab8378ac569f1b35c7eae669a5835c12a189f094ae021662acb894fbfbb7634930b0becc13575c7d71f643cb895d9f140a19f334d684fb6c214f1bf31bcfbc93ed3e10df902867d7e340,0xd4cec99b9fb6db6db68ab6d4856992bf247c8333f699beb6d089d462b4c6dafe7f027b6813d9fb6827b6898d533cfdaa59adb54973f6843eb6db6db6ecb5712a3105e4a9c66d970cd72e2e3bcc5798cc64aacb8b89479dbb0bec945927f2536,0xd842800ed2cddd56f26148ce40679fb4ce75b6a51eef85b541a55d5a5a67e9e917b485033cfdaa5d9fb53e73f6a666b6db6db6da1bae00b2cf8510b2cfda671adb528b04f0a3d82460b2c12963a369659fa7a4564b3d0a1659fb54b75b6a78e,0xdb7248fd3405f276ca014b3f5d3a001da0f7999de0d8d8843f696fbec308f28ae66a25b381e14cfc1a7fdebebf3a42da99b4704210853019b0ea841b676708144ceb1e7db7ed73385ebfafcd733511d9f25f85a10843e3ea61469ad4b9a8b5,0xb938ed842a62893ad18500cedfe2e07fc5c0c34b1da7f17030d2ef069758309d3f8b9a26aed1d50fed41f66997b375610673f9486e0d97030cce7030c39b74e9c7b68e9d247d71f74eadb56d5a09d3f8b9a2e6969353661a926506d0b92fba,0x12899e6b0842189b61f697db30da3df5f9ae66a27b3e4bf0b4213ea6145d4f6c])) (by decide+kernel)) (A (f n45d8_3 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0x944cfb19ee4c7cfa60609ce844ecd31306fdff0252eb6813db44bfc13db4b0923304f64cada75e10fb3534c139843e0bad9a97e087d9f2421f4021f3e1bcd2f7661087d0a5128a6164c1cfa6364c3d890642010f9cf7e9939d06e9c004b930,0x413f6809f9f8437e90b4376ae409f9fd8b31db282f7eba75001b41ef333fdd7e61fafa08429a382977934307eec4f28ae66a2983421b0087c1491dafafcde136a8671e610848e0c6043510897f087841e7704f1ecad7262e28907620dc9919f,0xe6b8fd5cccbc72e0950f7984a57292e3e34d7dfddbb1a4985810e609abae3eb8fc00e5c4e8cf8a48f9a0e7dd3ab6d7f286843e7c3fe04e85c1b45c7e9e913b485a1bb553120022dc9c76a2cbdfb6d5bf7409f9f340d6ad5b43b43a0d0274,0x1a1a993ad548fa47e9b009a00f5aa9f802d4034b56d5c4d8c41f93671a1e5c342cb8b8333936b2e2e25a676ec08725964d6c2d7936f68b8b9a25be4d0cb813d92ff25f609ed18095ca051bca2f9702434b9c971971fab809fb35c508d9a5b6,0x17d3cf2776c48313a76b229efa01bd71132793074e8a268d9f4a4d99e79e7d065a7db573315e60379f85b4f8503fee10a28c1060560ab411eb43d64c2e8c2c459dae9d247cd175ab56d0ff813a1856d171fa7a4de49ac1a69ecdd5bc9b5fc,0x69b1394b610baade4c2dab43d95b64f2c51211c42193db3e51348c68f93d73e9d78273a94d9297669e193ab06f5e2eda152d705d6cd4c3277ecc06f00de827a67c379db5fc09d0bbb689adb4b0923b246ed1347052c30610fb3289453b72766,0x73840322d45144bf6d5ccc579db610b6a74eceda1bccf49cd08f4c28c4c60562673e5b4fa461516a9f28a25f85b573315c2079f6d85a1bccf49dd08fc8a3125815014c9db083261516a87bbd1f616debfafcef25f85a1085d63cffb844051,0x430e33b68e9d1c74e8ce7030c3289a5e7ed5ccc570b69e7db6de4c2a7beccf489d08f14518bbd02c5ee8bcd6873edb4bdf802c3de6b99845799e515ccd287670a10fd7d04214ead9c128367080526769f5afafce90c4ee5c08421d50845d6,0xae28ee518cb8134d3b3eb8b82b1bf315e63379f22db792b96d4ebc5df973447fda027e7d303651d19fa680be4ed89d71f94407ea2f67f0d3368e87bd0cb768b9a50d24769fc52ada06e9d413ef424b3da7f03f7f7f6995bece7f290e37f46de,0x5fa2dc8e67ed898cfd8bbcfda016fe8f6b8a1b8263012b8b8a3d94672e04d213d4d372e5b4d3b2e3f6ae662bcd73315e6339a98965cb6f2572db6a766d0bc368b9a23e6d171f4c1d01f91bd6c8e65cb45b5c7ea2e03f517b084b55cb18095c,0xe62bcc67b50da76d0bac9db6d4eeda1706d17342f2da26be7d30f65285afd71f91ccb8fdb6ca22f35723f0079f488c12b8a1d94331448533f69a6eb6d5ccc570b46773f6a4367edb6da9dbad7f027447bda2e3f4f490d0ad4c2cf86167ec8ee,0x17f2962b7d17b02b4e65b262bff44f831f4adf499ff813a178efe5ab511a56ece150767dd413f342cc0c37cd030d7340eaff895a3a7471d3aa43017c9861be687030c3092c1ca3582424adf28fe09a42ba9a76296d351c416a55ecc579a53e,0x53c75afe04e85e3b45c7e9e923a15a10f9f15630fdd8b45b16edba348db4c9765288f60b18163041630adf1bdf159a96282b282b15ae0af315e60b1856f8adf827ee15e79ee4fdf13c325e615e82bd138b0ad3870ad313262b058c9c8f6042b,0x7474ea6dd3a79c3cc5207487333a50f061aad0e06f53837386e87b5c51ac518c04db4a34d3f5b686ca368cfe28d28da3de9fc090c7b10247bb6c8ee91bd66634a16b4a251a91f483dae460a3187ed34ed6dab998ae16c61fb42eb3f6db6d,0x1a0d139f461473179e4d8c95f9317490680a1f9fca60b26a359f804061e8c07d68c5603eb6c286e4e66b26a3fbfd146c639d8a9507646ac1ae2451cd6ad10b6fe066a19d3a82816d20ea09ffb4fbfe298e0c30b2da06184869b79263681c8fe,0xdb6db53cf5afe04e85c3b44dccfd3d24b42b531b3f693f666350091ccfdb1339fb17b9fb5c8fd804cfd5c5c0909095c095c7c4c31412fcf90285e0fad18523d180fad4479e3c183eb2546058cf85d6a841e341a30335a3118cf727ef89e5b4,0x36da9edadb5fc09d0bd3689b3b3494d0ad4c8d89b6d156db6d236db4b3f3f6f5444069d9fb6d5c79203479fb6db4c4f5b6a7aeb541a105b511ae66927a15a98fad00b6dd96db6dbb07b2c2ca418a242f9fb4d475b6a566cc570b46873f686df,0x536b3f4b092f92263455b6db68ab696667e919c82eb5218cfdb6da6ab8d4f3f6db6d528cfa93e7d73298d2012f298ecad4e0cfa6fe7d732b8fd2c24b652ad476d00d96db6dbb2c61f46ccfdb18098c291e8c04db6a54ecc570b6d8c3f698a6,0xf25fe4be1b7c36faa1e7d50366a979f547df7fc09d26e6ec253ed0b52a167f62a26d6137bce5bf04c74ac964a16f2615c99878f1c3d30c73d3fcf08c3e8d7ad1ee311828db6c61fb4d535b6a94e7ed4aad462ba3b6d4e6c3da4481290bd724,0x7252dec066e1e1d4e4b6150729ee54cca91bf8b66fe19bbfd34ec6c29fefea8b83370aae54dc19b92b2402db6393c90d86d52723c654ac905951b528f582725b08670f6012ddf84e775256703c3373e349b354ecf866ecf6006602d92aea,0x1bdd2526e7124ce72ff7f3b7022888d0d2a7c88703c37bad16ff00958260ba4ac7e04ec1304d2e4649142a9ed84379fb4d635b6ea15c2db4c573f6db6daa0d131374da78942b53055006cfdd945bb6a65156db4c9765d8d80cdc435953f066e,0xd8e7d853e15b63636d3e142142975b40abb79f2d85ae9d0b20921378e04ded0e1ace579c0a0da19c2830618603d8104dedb57ed861aaa6d034c0a1571a1a93aa0c6f136d57cf51bfce7026f19c26f02db38b21b40c26f68e77386aeb826f02,0xaad67dd5b72c5bf4d017c9db95ae9d38fed2d81f6952aa6fb0d3e387912aced0e155dd984fbb1329ad4d955b069fcfd065695da59bbaad6b8d9db735ac0af228f74949490c0ab70c9df23781e67dbbde9804ac1305d2586b02760982685b49,0x43c8a4437d60438708426f546cf19aaa31922793c1de036610e98d552841f52556076e021edb0cce670c3558c670ce02ded0e3ab41c355ec24281e19c05bda521b83e04186670c30c39b74e9c8368e9d2ab555b6833941a19d56968386f3c2,0x820c5c07b0970d55f2ab6156fae38715638d5ef4c02560982e92f63813b04c1357142a01b2491b5176ada0cce70ce2a10de73e7fbb6e40c39fd8a95a76e56ba7500bb4d19be441c39ade6e58d8d8d8842af57aac6d0ceab78142fbfb85678c,0xa2c8eb8553dc8bb6015fb701902de7e9a02f93b64df22f2b517b1d1157abdd5abed86137b6cf3ce07efec270e521c7060418695a6d861861bab0b023d7e76d084f85f70b61469b0bf815b0b755b0f3b3b5d3ab9ae6057ba4df6ce5d56f24aa,0xea85dd99e78749d54871446e123631582bde3c89e4b3cf559c70e2ae64949792e45f24ec7482db26c17cc6ca02609adbdb57dab57555da47f9e16d8679e186703ab3895a3a7471d3aa43017c9861d5861861d8e8620004702de042aa2ec68b,0x6a65156db4c976570ac3855b6d23af5db6db6db68ce726dc5a7891c12ced15401b3f76516dfb74691b6da016fee8d4b5070e954f67a7d552d551d41958319f5f5f5f4108434ec0c14d21912b06600ff562310f49e9552a96ba89f1f5a108ca7,0x34f850a5128945842d74ea3dabdba16fcd7f534861b07dc20e4471c59101c0f0b88025211dbf8d3858ddfddff71e2f96c5c9dd22244ae32b1e144399fb4d7b3f6d23af5db46975b6db6d562d6a834385edb6edd70ad15401b3f762d16c5b7ed,0x1b085a1ed845d9dae9d6a0ea08690fd9fb355481e181faa3bc3ecf5042108756a0f083d06ce10d96b9c30b515a367aaa5a109f531d5b3fb2c216ba741ed76ed9db96569f6defef3eab367e16fdf7e5965610b72ca479b82b833853e15b6352d,0x368ab237eecb1149edba348db6d00b7f48ce443b9fb45bb6dab9df0b6db6db6d50695756b8fd3d5af42b455006d6fed16c5b7eda99455b6d325d972b0b6d4a87db5b90b2cb2b0845fe85b9648bb22a7db7554565cfc2da7c2fb842a0973e8b,0xc2db6db6db5fc09d0bdf68adf9fa7ab6e8568ab187eeca2ddb5328ab6da64bb283aed1fd5b302ced80ebadb6dba8be16db6db6d5069a349ba6d3cbf485236cb76eca2dbf6e8d236db402dfd23395a2ddb6d8f5055b6db6daafccccdbb75c2,0x2257399ce7206bb241190c3d9c9e7c04e02679e34db311d5c04df89c007fc9e78e6b19ce732f8cfe027c65e72083cfda06badb6077c2db6db6db541a55d5c07e9f0348523402dfd889fb74691b6da016fe8f7188c14630fda6c1adb55bb662b,0x2f91b8d245677749bb72386f79a60595c0968f02585c9373d30094d0d5497c18e50e0bc0f0800e057b9c3870d876902fb672068ef40c3dbbededed861abb6d0301adb672fb7b619c5b1c1ac2e3870e780ef70a8c25ee736ce1122702475ce11,0x736bf3580cec210abb60abee8cbde6b758269e9c218ca708a2303d2aab2954aa954177fe983b7d567675413f827f069179dbb761bb57ad9861d6ed6b73876b55bf846e76b13816ddd5eedd9ea9c4bfb73222b79779101c0f0d5426b67dd9aa,0x879148821b384387120f51a8c2c1401eb8c3379e83d8f44387b1c17587ad778f1e3818ecfc6bd7ac21fafafafa08431e335c7bebd610eb0eb098319aeee2f7b86f7fab1009d597142bf6d443db30e6c5a9c4ab29f56a541554d9abfece33af,0x7e76e043cd549b82ae3434a9f221c0f84bc0a3ebbc78f1cd9366351efaf5843c7fafafafa08431e335c7bebd610eb0eb03b3087bdc22bdee1bdfeac52830319be441c39b1ece6f0f676e37021d60b04387913b0a466cd60f66101ac10f678c,0x2149586c7087f6870d972bce7f0ceec348eda2c46d36ce0615eaf0c26f68b6583b8603d812d9edb57ed861abeed034c0a039b4c5ee1218124848611569b6e852ad206b2c569bea37ba4a49c57a46e587c3472f7bcd302be604b4b8686ae31fb,0x846e77a6dd42d76714950ee76ed5e7020a0c25c28302491c11b81232da6fb8419a9ac8885e6179101c0f0de6a9f235509ac370d52a48fceefb7b7770a957f76a9daa12fb6b0b84dbbc70c337b704b39aa9372f75422a11504e6ddd54714a84,0xaa594c25eeb0b8454a9524ae777baabde8d5094624aa69af540954df511445508a8454f91bb25508aadefcaff36e7a5d86e20094abdefeb4dbf8d38a4bfb07dc20f8f1b29a6954fd8c381fabc7887edfc6b5848832c66366cb1792240dd846e,0xaa1150892c0c034aaeab8de4b559bdd54b14a84baa1153e2a12ee2e357bdd5e37f5a7de3c30021677fef4f1ef70defe3c2acf5de34f78fab10dd26f7bcd305c26f083500aef9d82bb723cd4d07297d27991174a1a81e1baabddc2a55fd52a96,0xacd6fea7fbfa9f6a1dceffc004c14f8f0254b8a583a57f883235bf153911c7c78915dfc69e52a9f704d5ef7574dfd6a378ba4deee29277e06af7bdfc381abdefe2ea8454248fc5d508a8408bc2a5425dc2a55e2f7557b84de5425eea95cb3b,0x5dac1ecdd905eab744ee3273b54f91aa847624636aec3847d9bb7ebb0ebbb8452ca952a5a1dfd52a5425ee137b4beddf6f6ddaa54b1d83bcd4d407dc208a22a8454249d508a9f237390a869e908ed7a56bf40f149b46a69808022b06fe35e29,0xd30919daa7eaa7ca324af74954a86af7ba4a4aa540926f7bddc5d502792e9712ef778a93baa1153e02b94ae296cedddddff458ceffbb491c13b810f08ec41a596cec10634f9d84e676eddbb7611b9dbbd16232c3ed1dadbe127734d7bb91061,0xa4a4d3f708391119b823b2a7c8d5420476138e28c7c9aa7eaaab8543aea1d8949524ad79dbb59bc6d3966b050ef0ec41a4add820a0c141bfd3497f7692d9dbb76ed6e308ec41ae3760a8e9a3580cee9779111979daa7c8d5423b138e2c88,0x246e512346495ef7706d1823b78bdef7b84de12f7bb8a49dff769239d846ebdd6175ef7bddc300d78bdc4bfb0546e46f7f1791897938a157bdd922112370c5cb4304761023b1b46ff48476fe11d828f7f49490ddd24ef8d24f2c5e0c5b72dce,0x3e16c30970a6c25ef7599c14daf7dbdb7750ed64f24a658cc1cd4d5fee106b0288dbbcc883493799101c0f0bb101577f77fd5b73b76b3d84bdd6632412e141af7777497ceef74824133552a8de8d209461358c9091446dee288d6c428249df,0x37dbdbdb7019c38186affb40d60b682855ef74ab9c39779ce1cbed9c793d7f1771780263823b40116c3097bd37717b84de120524ee0545d61b5ef75bbce2ee2eafdab2914f2469defc6e1358497e1e3cbbc8feec910a3e06029b088dbbf8476,0xecd952f17e312f7bdd6ef5cbe92f10887097706d996e778bdd6db09097bdef7b84debdcbef74d9ef76bd6e37f57ac93196df2da6bdd6cf0c6f7bdfc5ef7bdef7bdefb6701cb5ce1c3973870daf6900409bda1c390340a0da6d86b23b40c3db,0x145aaac9bea300890551a8c040178209bc0a0058ee015279a918dc9bdb81c9527d279911ac54d48a875d3791c8dc53e2f7f1e0686aa1d894d2ed2673b5bfc096f75d6fb0d71d3e29f17c9534d37145348a2fc74f8714f8bb8d9b3254f8b8c69,0x19ee0bbcf7515c4d3791165c3d5136ecb8581546a301005e137810b0be6fa87751a49d827693b9dae0e045e5e0951e971b2a803d2e2e80052ca812a3d54602a2b819502555834aac60079524cd1ea51b024993aa7d16a926a2929363001ca9f,0x2f979eee31c6cdbf46c2a33e5ef7811b80f893f9d8c77bc6e7b2f0a8cf8ecbdd97def70a8d718e7bb917046d73b097bcf73dcf73dbb12371b8d8486bcf73d91])) (by decide+kernel)) (f n45d8_4 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0x1740c856cdbe6956ead50db73681cd8737b709c9f69b70a3fd043b71e16bd64427ce07848e0c0f8563636362108430a1000e0bbcfafce0bcc37ec37f2bb6ce141d6bebf38013e703c2476618e10dbab53bce07d0800ed03361d5ac2003b3d61,0xc20ddb8cd613e703c2136618e10da1f53bce07d0a60298087d61120c7d70349ef40ce3e68186b978e0670e1c756973f661de140f0ce1c9b81a0619c0dc07681cd8737b709ca3067027d23741da516ad5a0ce7f1f347cd035d0d987784b99b3,0xe6b9ba8ef79848eb1b1b108683b6dae5ed0bf4bc2fbfb851c3854601adae38430806e31a3faacfafa0848ecde3f67181dcf4f0806b048ed7af5eb08436210fae3c78fb7ac884f9c0f0c0f8f63636362108436363011825e10e1bf65e035b3,0x42185f70aeaa4313940c0fa1d5ac313863fdfd84ee070670b69e79e79f69f4fb0a103edb1a82c7e16d3d3216913e1428de85ef943a186f9a3e68f9a3e0613c281f697e8f9981d75680bd03120c0bd36e1404e0ce6b091c123a3848ece39b86,0x44811b9ef309f35bdc151ae1e57d7d7d0af30a8d621085460bdd9d9febeb5ebd71c27cc218e2a3c0f0fd0630279fae3eb8563636362108627cc3f5f41386eb8380270c0fb1b086b097e902c7d7786c2d0d8d8c00944273eebebe07d09f30c7,0x616913eda7c284e0945e36bb3a046ec6c2a33e407c8de71e0407eaa067cce0b9404f63703438f9017373f7f89f28d38ebc9d1be64471a39ef3916cf9472e1637c04f9fe37006309c2709c278e1ef1c3f57bcc2f751fd7d043009fac123078e,0xa61f349b0c2042d0b539e1162f79c8c92a7a34accb11c5999e786f30f1cf0f4c336e9fe7802d67c54a2b8089f57573e13e70b6d3dd5a750ad8c3c7db457d77c2dbf7f7048f8a9eeaec680f9b8e7e8546d67d5d2c7c2da7dab6a15b63631839f,0x2faf660f57ab66890d85ef3163f0014d98b0f163f437a27e8fdff13089d17af69612bbed022ca1ed161254f47c798b28f50b33b63878f6d9e18e7a7f9c27fef9fc2709c2709eb29e9c27087eaf79c8e8e9e8febf8528366bc7b309c319f7fc,0xbe2819b29112fee3c38a2425b345308b8188c68c68c5c5ee2850a372cff8ba63488c492704926374531142810b3fb2d2298e89257bddc52ffe495c634759b3453291249c124312486298d234774531a468eb09270490c4ae72253088f3e9889,0x914fb7284210a37e763db085bdfde7de4bf0b7efbe913f92fc2ca29f61721528cad855f1c5f58030df6d09c273eb25f85a1384fc93cbed4c697dc8bc89169e58a7da582947fcb15927162d2c68afa448656cfc2b85eec288933e28dcf3fb331,0xebd7af5842d9fb30b6aecc3f7adccb041434201046c378236ce05e7d4050d9c0ef0d08430a7871be9c35a7b071278610dfab585b2367ac301fb4b19597404740b05f3cfd5fccfd8263450df6960a51ff2c5678c58b4b1fe8c1522434567e172,0xbc7971bc6f792ef911ae3c0fcdefe2008341b826d2ee1386f381102393779bd72dcd340cce67392a7f237be5e46739ce42cf679bd45f0d9e4bfd9fa96e739cd6ddda64dbf9fab0886ffb9bef9bd7972cc9ebcc8e10df586a0a8f52078607c7,0x1bc281f6e739cd7a3da64f499fab3d7da54296543964d35e63c7084370eba82a3d481e181f1f5ebd7ac2f2782effb30bcb6cc3af5a50439e7846f2f0c346a078f517bf6705fdc78421853c397d386ba7ece00c0fdb703eb0bbcecf586fb7b77,0x8637c0ccf3cfcaa40cec0f0843ac6fcebc8f25386c1cece00c0ead61880d9eb0fdb732ca9f69e79e7da7d3ec0fb7bfbcfa1b7e16a642d227fdf7c78e79e13e152c0ef0d81fac25e37e775ebd61ac9ce00c0d3e14bc9179a5f9ce7391bf3cc,0xafb67d507545ffd977c07837a773c7bc32f27df9e3af31f593d79b07fa0eb653519fcf4b8c70d4086a0a8f03c213cfd71f5ebd7ac21938c183ed98669f0431c636a629996502d234757d3406fb61532960a51ff2c5889cfc2d22441ee2c5a58,0x48919c91610b1169613a3c804f060eb2ee50030755f6d607d3e10b69e37d2f1bec29e11bb649e7d0d9f69f09dbe08f9fca5d5f9d01f047cf8236a7d8585b72a5efd3c6fa789bc79f61031f69f086fc9194bc808e4f37303245e432b27ade408,0x1fafaef0a50e0b046087bc07b7fc59a6a6aa8af1b57d589f234e479cbd49596bc5a83c73c3f2733cf0de6959cbd495965966d20fb0b0b48d2fcad8bfc7f7f79f610f1f69f0b2cb2efb6912c55f5cfc2e548a448d5f2cf9782367ed8becfc2d,0x379ec63943835dd82f6703ed8f3dea9ee479cf7590a4614310c491230cce7bffac63b8a1428dd35fde163c7853cf3cf3ed23060adaef7bb8a5faaf1e07db1efaaf23d63185230ac9852319adc6b979a9234e47dfaaa71a9a92b50ad30878cef,0x209d8977609dbb609a07cc9bb7ebb4c3911981eec3775d89ada1b66edf237375c09f027cd28b3b8da4def34c0c3b81312604121926e958260a600302adc3287046e078d0d34761a18c6370381c0e08f6e13b066ce14f23acf3cfb6507d8f7,0x4418d44243081218476f8a76240e6090c09e630249090c25cddf02bde44319124a4a52e615c357bdef34c0c2181312e049371a499a9a0c0a0b1c25c303b9f23781f138d19f6eb6c1d8ddb56ea544a3ceddbb7c7623b628ce1dd6ffc2ddb0be,0x29c2dfb0b4c30999385bf6169e60780a6ce16f91b0b135bcce0e162048604c2982435c897309e49378c121824304861abdbb49adbb04ed29b2526616ced8470937a4bb0495c0307e04c2586ae92a8480baa04a812a04a8140400486b8486,0x91aec4762226bba2836d9bb7ebbcdd86eee6fb8154a8937bdea52260d57497c805eacec14d4d328504ce12587223322f86a078d0d42d8631136619c6f5a166f3a170ba951d85f60becedf18470950c539c021685ff76ec6925702fb4d4d03ce,0x24912577774aaceef7773534c9091446deef38ab7e5225f23728917622412b6c4d84297c5319dbbbbbfe8b3ab6eddd2ecdff56ddae147935bb106987b3b043539dd6ddbb76edd85f676eddb0b6615cee6a69dbb07ac51dbf5d940c4e676edf,0x25e25dc17ffb3dde7bdef7bdef7bbcde12f7012c22376012c697f34bf9a5feec5d843484b8096b9c1634af7a952eeea1db0e64a9cc3384613d3535581446dde56055961c88cc0f79ada6dbb12b7fddffbab7676ed8871c0ead897bb0fe76214,0x37bbb12f7555c25ef7700859dff7695b9db1aebdd8d3097bdef3535e2f79a9ab91bdfc5e4625e4e2855ef7648a15718ddc5dc5e00996133cc5b988b4012ec5daf7bdef7bdef0015731668020d46bdd83b2546626cc31af7614d7bdefe1c17ff,0x2248c4163e4418458e308c75af7142851c2e384cfb1de8025e8edbc8e8ee151892a3b458988a140859f80fda4531c4d1def7b8296a5ec6da8ef7637d4705d2f7e91249c51dd934771626348d1dd14c691a3e3249c1257bdeee0e0f00bef17,0xb2448dbf1c5ee2850a16c5b7c05f401204647ae3c29e79e79f691831eecef7bdc14b52fd71e07db1efaaf27d63185230ac985230cd6e35dc2a348c548df1470f8e1b3ec7982a33e0c140c0a8cfd23e091881518be35c2a35639c0cc4db8546,0x6b28ffd1ffa3b1fa0fca89ed4763a9d263181a8dd43941ce439b7e72caefe3df6fca25129dbf8e590e446bca5832752f7f49c5efe0509a67e008c83a46f0822135af7972c502167e00d569ed903097bf8bbf3ff8e374a125f878f2ef2463279,0x6c651829a3ff476ad0aca0902578170195cd5be7f10b813aca5ba45cb796f15a6353dd3017f41bf14a59373266ffb2d2c1460931b550b6cb6973b9efee408b9fd972b6f1b64677fb5168bbb395fe8cb1597fcabcae572931741cdd1d3d1eba3,0xcdcd86199ce39f6e6e6ee187b6e79b0d30728774dde6e938466ed5a4ad26ee7051376ad262ee7f928be4d840c978a07d62c16180bca5ab54495fa2333b07c85f95fc910d8a3acb314dd0aac514c46293fe2f3b91f8627bff52a2b3453957a,0xa49cb1b274b568e59d5e670d5ff3fceaf57861abc357c2f9fec21c30e1da386739612c2e103b0ad3861a8b28645db6db1d1824c6db6db6db4673399d176da33d1db455cc5fbb2ca4e7edb6a65156db5308d2708a36db9dcf7bb870715e7223,0x18db803c6d9774f79b2ce7e516dc815f3f28cad755b6f2ab3766ed73ecf96d4594b19c8a76898389cafa8d460200bf457a63f867761a586d194f06672f0cf4ca995eaf57861a60cf51001da06983963cc74499b3d4a56d12620b3a7405e898,0x8a812c222c559459459ec1873e46e36e009e3a64a2db9030e7e5195aea9ea8969663b6047696a58eadbe6dabd53e0218e01502490afc25e50e0d71e07c6d241030934c037e8af0eedf38119e6e026d168b740c0916ea516516b827b057cf91b,0xa76de36c8d67cb5175dbf22eff611b78d8294382e96780af1e79c3970eb6e06f79a601bf457c25e490ee0138119e6e02e715812596771b49bcf631dd5020c5c07b0971a657cf82acf7ae3871563c6ef79a607b4c09ee70249b9e982980b8a,0x3d27c9713be46f2f89c6d39ee7b772c0a37367bfbe46e7b9ee512818c27840278de8f9a3e027c8dcb7c971039f250e8e3e381c197cabcc0e7b771c09f349b8db8286236cb9815f46eb80146f5c2d543cf96b82b8013e403e640afafdf2c766,0x1a9976594bcfdb6d4cb6d725bfae0fef9fc2709c2709c23d5484fa821b1b1b1b108427ce329d818237fdf3309f3600f2b594aca7d94ef81e7b3e1ff421194faa27ccf3c3a4eaa43ca08cf79c2511b8dcf613e679f1b8dc6d9633e028db2d67c,0xcdc1d3a1ed20e88cb2b6daababababb42ccc3674ccd9a1725f756d74e9d3aae9d585e966ecddbc9754f0fdb316fb09ece19f779d481e181f0bebebebe821087efef5420e77b3842a351b6db6c8a456db6db6db55025501008ba7abce800f68a,0x6d5b6d5ab56adab55c9a504fceb45d500d2d093d984210b326761fb3fc0fd6f3a82cce1421661d9c285de7f5f5f5f410e178cd9843f5f41e10810d9c20186161b3030d9930756ce3b477a3ab5f6cdb837ec3ade872b6e70f6d5e1c2f40e6c3,0x421c313fb30ea84230b670807ebeab6ccd8e2f56d2d33b76eddb33eccab662ceddbb07cc9bba0f0781da61b31e4ddbf5dd476cddb3660d9bb7ebbef78edef738775bff0b763492edd9e9dffa5d82bc1dbf0279dc055aeae66666665aef85c9,0x430c82283e64f2ce793cd22b69e551130b6f253b48ade8ef332cb8d0c4c9dbc6de4a76a2e05b1dfdab57575bd286ec30cf3c127420c285f6057b4380579ce1c256d20e8e41d6dabc3764da7dcdfd86a1e0a39f761a108430805dc2fafafafa,0x30669da421f61861e606ccf95eb690f9a15abf856ad783439e0d26c338a83765c1b9c3ccb9a90cb397752a1e7f732ccbaaead9a326ef3987bc9c32970cb39cf4a5cffa5c7333332d5a779c23cf0c30c3abcccc87ada41d1c83acccc0f33303,0x6834ababa5d6c84af7a140f8e2b593970d9cbd49595bfd41e3c70fc9857266959cdea4accce739659337ece4f3c78b26c1db283c999fd5d5bb4d9cb26ccda1f7270ca60f270cab19989c9e739cb2a5cfdd8f62aba04c3ad83e6672cfba0dd3a,0xd67fd9d44c80781ff7f610e07c72decdc086b243893e17efeca515151101040281f58b0588052014a8ee117aa8a2a2cc0a28051f852003eea293f7324527fc7142e64e8a693490e9f8623797e532f3965888bfcc2ffbc361081f61c9a1bb0fb,0x2922ac703e2705001cbce445593684c42b2e7f2682c9d4ac21bbc299a308421001bc0379f0dbe1bb0fba0d2aeada07340674d079f84af9a140fb65c7672f516fe4e53b67c6cf19ae162293f26143646194ee786681db8c1fb3080de084f854,0x3379c76808c91052d7345e0500effcdf5291306a67fc09a33028080083809a9a0c22e09f560d060635910486])) (by decide+kernel))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q8_2:L n45T 8 (n45d8_5++n45d8_6):=let f:=S n45cfg (nx:=n45x7) n45q7 n45e7 rfl;(A (f n45d8_5 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0x2afbb3850741001df7aa1470f22559c0f0e164e61087d616487542fe9698d4bf08af34be7e7f38fd4d34d34d208d9506fe54fc045cedf94d34bb5c76d2d9506fe76aa9a69a69a69a696a7d4d37e0ca69a5f2353e3c534d2f85bfd34d0eea69,0x9f1c12f670338f0299f85b7e7db01fb30c709f607eaba950607aa3cf54ab30ae06cd56a85633ea07915481e1087a70c626ce9c21a51390c7da7d84210b085a696d9c286dbdfd7e70bcea06df85a109e990b6fcfaa82a827c355d4a83607fdaa,0x765bf3ec29f6fed569cd69cee834fa8097b34a3edbb29fbe16ec08610bfd94845ece037bea8e47534d3c214f4cdcdb4de55fe955ff2ba71045e4e05702f1525d3ab8e2c42bb78c7354eca6864eaca8bfafc8b35b61436da0dfcead2bfefb0d,0x5f8fc6a4dfe14f4845e3cf045cfcff4cdcdb4ee7e7fa69698d4abf6ff95d302fa078a9e04e9d58a97e7fc5b1c6673274e2922d2c18ea54ecc5a37e7efc1c335267ee89f4369f6d50da5f069f02d9f85b7e7d404bd99a5df0a78610a5a39f4c,0x1fe1c9b38184729e19a4d87bdef3f004894f9283bd5c9ccf3c379878f1c3de18e787cf0045cfbf29a68776c22dcfbf1fb4e4b7fbfa766241989554d208daaaff4d34d69ad05ffa69a69b4ac06ff4d34b5f4d34d3b2dfd34dbfa954a9d826b9f,0x3f76adde93756ead3e685fa061da4725722fcd639c4b7e2f70c780c06287738f0e36362e1815bcd5f84c96c355e479cd5b9a4f06063c74863251c8bb671d2a9e3c78f1c21b8d5ecdac304894f92cd29dea660d9a5b6cdabb66d59a335eb8cfb,0x434e10d8d89f18b8d6b9308c33e987299f5c0f5de6d698360359b36b7c7b9336b6c7f25fa1bd13f47eff89877a3bd2c2770a19438c6f79f80244a777c79c4eef52542dfc66bd719181d29cf0b69de606f81d0c3a0d130ef477a421bf4865ad1,0x16c6d47f5c79b62eb1661d985b03661c21e83b7ced7bb477a35fe77a0612c0e76057a143030e58d4244953d1c789e8f50b333cf0de61e39faacf0c73c36e3021b1b10c605af33b0fdd8870ed7db36c2c1086303181581cefebebebe8210848e,0x210fd7d7d7d04210fdb656fb0fdc23ca30bcea40f0c0f0d86c0fd5f7aef7bddc1cb6a69bdef7bdef7a69662c96f9b2f3656bdef7bf8bdef7bdef7bdef7bdeee29f1e1dd37fa6970312bacd8983918ecc39caecdb07070eef36c3c10fd5ef3,0x84301460d4f1c3ac210843b70befec278a8f1d28303de4f661bf61299c53582180a2d6cf50421b1b10843f6d97a17dfd8611f2639f779847017b381f69c303c2eedb3850c2b1b1b1b10843f41086ff50b584f151e3c0f808d984375f5f99cbe,0x1ce07da70eaa903c303e15ef70eb6e1cc6f17a7fafaa73871b3738bddc3c9695b896f3117a6e0bdf32bbd1822e2483f5f5ca636dcafaacb1e558eae57fa3d28f46ccd47fe9a3ffcaff465895ecfc066e558163fd1d3e68f2239498963fd8f8,0x86a4da78218e1084210c2fbdbfb0c076ce07da709e991ea40560d3c21bf61ebf95ffebeac6c795631f95cad28d5e904a349ca80ddcab02c7fb12c5611a329469896394eefb954b049589696ce3ea0d384210869fec2d9dbedcf0bec27cb5600,0x6f1e3c74aa78f1efaf504363636362108437bdefa9b9aee1feac6f1ee7dc3df5473cf0f7d708466b71ac634fe2fe3509b6cdf958da7a3c7a6f636208b85137377714f8bb8717bd4984c9d3ab15228c579733b93a7156050eeb9f32bbc62386,0x1738710783d4eb466f91070e7359b9678c0f22910df9843d8d8d8d884210abd5eaf57c2fb8619c3fdc21887b39e921e53f02d4950853c607773d99e7874a73eb74dc2f0e17d86af57abd5e18de67f9fefee106acbdf9bab756aadd5a0dd1cdb,0x5355c73339ce721f2f3d40ef2aeb18bedd9f6792654b9656dab56ad5b56adb4eadb55757575769e7b661c2de850d0836fbab531d5b7f6aaad152a0ed2a7eaecdd5b406d1d36f67c3a1dab418619cfe19d5681870e0bb0909d9b66e932107,0x292b75c1550defba756db4ead5b56a23a0d2b7a447001ad5a16661cd368cad0836fbab682967efc822fedb40a99fb555a5ee9c82029604bc240bc07cbde8b3e0a59fb6fed0b33052c25c14b66ed39f052d6d23355279119ce55d3a45d58296,0x1abb4f3fb30de784edb9f756db595fdb5bbfaaadcaa4b5523f52403e7d25b766da448256c42891f482ca34823ce928ddb33e92db69a193b222fc1533e0a5adb95556d756ada0ce50690343900bad5a16661de13b56b56da5378a735cc53b96c,0xf1792e5e296aaf955b5dbbf646b7378e4f8e2663c9a5ce4b8cde59bc337664df0636eac9d0eec597164d8c962bf1b5ed7cb15ec9cb964e5f18fc8e3796374697765725b9b3f9376e0da72df1bf8fc8c88cdb96591195b5d5ab681cf5aababab,0x2e83086d0b75e2864e12a30ebf15691a46ddbb6ba22703a70e1c38956ad793df7b6721691c95ef74a13c0d766f4c264b6195f5dbaf0943b9c78717e36bdaf10577379e1325b0dd3aed939b9f32366eecd29b63259ccb232c9b7ae4e5f18fe3f,0x829604113052d7b9af3026fcc10d8138817b845fc22fe3577143b822f1749fe1736467b4fe42dce9015334c037e8affe7f26eb61a5d6d1be30667add076cc7470bc91cf0bd216670c36f7c095e10db4a683b507602f8e6c357a57a3aee33ba,0x43800c33873f9486e118106186670cce670c36fac0837386184360ce7f0e3ab41c382fc24281e1dce1c426d1cff61b8817234cdff9c044117f12bb8b8d78558c09c03083550dfd846bc22fecc992ef37ee6fbc0972f5dbeb0d0902a5c044357,0x6b75bbdeef4fac07a1d9c07ed571f7ae3c0fb9cdb49043c24d305c333d6d5eaadef2015eaf540adf12993be446b8e1d80cf19181307dc0fcff217a0619cfe4dc2c357ed8741db3030dbef0618757fc85e8f4db47543fb851c1b0ccdd5aae7fb,0x270e3d6ed1d5aae70dd5a79cdf7b67037ec329dc53d83cc440eb7a4ded8667ade95b0c30eb7a0586d0a06e70c34ad036fdc1b7c60e23932da3bd1eaf68ead57386ead7dc666cdd8b7ddb5f7b77bc013c06e0bb4dbb8d6deddeee0e1c702c937,0x6b9c3ac0731581e369b61d85b61bf61d076ff5b9badd07610686afb741dab6238fe19dc0f24049121449748dfd92247fec1291fb5527f09db48904bbd46a928ef46511ec439e030c9c207034f01ed9c3819c0f6f6c373861a5061b8063819c,0x1133191b8316ce31bfb32e4bcce2f9c5732c6bb8a6702425e912fe25fc4847025fc4bfb8713c288d73e28e6f3fe05110c78a999891c4dfda4745c09097a44ad4af52b365234b4739a4690619c38af38186186183c6cc0c36ffc1bffed1d5a,0x39d3ebd74e10e1793d985d2f661797d9869f59f4fe2fe26c4df6902038d670e29bc0d1c676808ba0069e4fc55b881fe92f9c9f17103f813612f8a981ff15e5d629c404f930c38026dff2bcb891de472370739805f78bde46278559c238b6,0xf7846f0e2ccc3d4b1b1a82c08b33087bf8c6f4c6fc82964c14b670ca80a586fcfeac4fe2259cbd52e54353cb03a556395ed701667ab93c972ad99e0c72fd986e199f13e58739dd1918108420a5814b672208df5038296ef8c0c6042108296,0xb7230f5510ff562310f673d243ca8e05a9de342119181c4b33cfd505f1d6306ba89f5239fd4ea6e39aee500d6054ddc5fc5231d578e0a5812502a5afb02ad82bb80c05deb0755c3caa708a9bdef2f3508db26e5db3a873d9372dddf5038296,0xc1d073f084210e4f25f0dbe1bb0fba0d2aeaeb7a56df72690c8503e38b164e5d3672f500b64e54b53cb03878f1c3cb7c9850ddfc329dd5d19be441c39d06ce6f8c6e37021fafafafa0a5eecdceb661084c10ea812a04def814039ce04ab3,0x25e0a99a602f045e08bea1d97ffa49dff7697f92fb3a76770b045e5e0b8cbdaf2fff0be36bf8dafe39aa1dcebd8135eeefdc8eff979e9f271782a1dc7a85f1b056c11e9ce70280e360a6fcf505f19eb8e658468e474393742c454b5bcea2f7e,0xea923d352db8f8098365a73e33afcec0f0842e70c2d467d897dbc9d7e748627fe181e1087546044b3d61a513a3cfda79e79f4f3c21f3f6a179869f6defebf385e75036fc2d084fd90b744fa5f0bfee9ba17fcbc8df3a662ffe745a170b85ff,0x1915fa533d931ab78aede31b04d22c4ab2d9ea3167ea56d8585b68bdd5a582df61858e1e3a273744cfc2dd13dd073f0b4213edfecb3d2eb19d5f5340a77f9ad522a9819d6b3ea89b550ee3e985d2e773b06cbfb7c74e4e9e31db9360c88e352,0x17edaa1ba660c2ba3e7e16e89f5039a5df0a78610a5a79f4c029d6ec81f6a63eb616fba723e1c2dd0616a4b5ecdd1b3f0b744fd551d0b1f69e18434517341e05f633a4c0a9d5a8f3d3133ade1204af02e0202026b2bb7b29d17021aa92e6f,0x1ce0b088d986f3a047b373ad984223676fea567a96c029cfba96ac759c1cf60b39e7d456262e75cc2404d95e058136054c2cbdd3742cbecff2656e91a059ea4c2e4c311eb16798bd58cae2f258952c7c18d345a28e3ad49d675a9903e16a646,0xe6ebf836a10821b3c607d5220844ab3e70c653ea0d6c5779d7306b6c4c17890d6cf830184759f0d6cf9d2e7dd6b41610f9f0d6d9d779bade0d0dfba0d1db7c6d1de8e9d9dff75b03b0960f3b75fd0bc1e0ce6cb06b6cc22305cece6bf0446,0x392cc023f261086661e3c70f4c36e9fe7d748a23ccf8a3a7dfeffc0a23e3c545d411bfbfb48d8dc78a7c5f65ff8bb8d96fef43ba9bd34def4dbb14dee28a6d145d1a96a0e1ce9b53abd5e95e9370b9b0fcf4f4edc08619510e1f5015e0a656,0x17c1961f74009d972be17a19cf50b74e4847a764da06dd65fc79801e2f8f35c79ca9e051f939da1c3c78e1f55a1e8f792d447bbafcd2a9c273d5a810b043d7f5f4fab602997b3762d9843f7fc09d26e6c30a92d29fee6f584f1e72eb8244a7,0x1ceea4ace07e62fe639bb667c2ab53806664d5c97f92f86df0dbecb39f5ccd9bb4e7dd9b7dff02749b9bb084a16a127f6096b09bde72ed8244a7c9672deae4c2e8c66bd7194faad9b0e5e09d8f22c8fb3e5ef9d46b197c2c6dc0d8421082666,0x4f4c95493347a954c0925cf72a7eb926f1a1a9bd8153f74517763602ab120676dc155b252dec09095392d85f0cab59dab3b3efe25fc4bfd34ec6c097f12cc73176bc155b25b1c9e486c36e7195c73b4674ac2548904e4b611fe1ec025bbf09,0x57c754cbde8b91f062676c4dc4c1789b3f1b26b1cff71bb86e373ccfb92b38c0275603346a2c945b25f4c3a9d63a8d80802fa8ba87d32927d1699bb137125f899bd51e992aaa2df3811e9dc7023d36de5569eaa27a009c0aa305aa7ee88d2a,0xbbaed4483b30e757a9c3ead45e10fd5ef3777d47f5f414cfd9bbb6087087a0edf3896936ee9a6c30961309178968259ea73c22c5ef3977c4953d1f1e713d1c7166679e1bcc3c73c3d30dba7f9e3192c94c64be987559f76fd67a95d63b96ac,0xdef771493bfeed3433b77dd7bbbe612f7b8457bdef7bdef7bdef7bdef7b829605c635e1aff3b04ecf57bc8c4e3125e6a54a953318dcef0874486a58d8d408421b7aa4fa56fa9dedc917d58cb0eca3f887955c9c772cd59181c590846432a228,0x60785b03670a10de703ec604237464df220e1ceb73728febebe829a3b377ed9c60714371b810ef218212383abd5edf5b433bbe6050befee16a4c0a21070e1218137038421cfd10ea3c4ace1585d58357bdeee0eb304411045e2f7bdeeab784,0x7ebebe8210848ecc21c3636218c085bf33bcc2efeac6c4f4cade611c0f0800ecc36302ee9c21a70ebebf3b1084210d21fba7d5ab66ad503c303f54606233063d3f5f99d76ebf308421b1b1b1b10870bc6ecc216fbcefb83f7f5627946179d4,0x7372cc181e1c21b0cce9f50629789cf11bc04ec3534c03c7618ea4afc7d7295176aa1dd62b9b815211534f89aa716ca78c7764d832238d4b54926fe355296c1cfd8e6ac6c6c6c4218e1091c1fa08437fab10eb3c5478f03c0076610dd7181fa,0x13c5478ee65b30d086eb094fe2a0c10c0516f538424b66c17b30c6043f5f410842efd82dfb9dea6e07eec4f043cfd6f308dcc36703ec604581a78436011182ec21e3a29ea70e767b3087a70bc9e0c6042108421150ee0c8a4417518019c92e,0x82089dd1f2a9a32c6c736dcab02c5658ec51a733f93e5644729b1751a63794ee8ef7b875b70ec702bc78e11ab1b1e524844e2fc620d5efe2ef25f8f12f5c7b7c92e4dc36167c28351c484086028c7a9e3863c78f1c3181084210df53735ebfb,0x842108422cf5431b811045a83f67ec737d9c0fb181d551cb7670a10c0f08ed9def70eb6e1d96057bc7d43563629224e2fc620d38bcbbe2712de5bc569b86c3cf85015e8ea0920fd7d72825351b1bee57d5658f2b9563ab95caaca3ffcae3a3,0x1128f94904b956058acb1bcaf0562635b24a8d312c729b1b72a9609224aa51c3c73b0d9d4a3b8d7ac21de4f67f5f5f5f41084247043a4f808a9bb80b06bbf8fab1b87a4fa43de3b966842329f5000eccf3c3de396a6ce39d86087504aecc21,0xc623960d49e2b0431c4b30c604385e5704210875371bff081fb12ce07d8c09e98696751cbb069e10dd61ebf95ffebe84b95f559471947cae558c7e5048ee572bff28137f6])) (by decide+kernel)) (f n45d8_6 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0x210fd97edb806d0bf6dc42d4186107ae833043c1dcd7671dccf398ecc59985139843771e2fe3509c6cde0f563c56127e4771aaa34f818bca6b1b1a8ac091d5825026af7a6017897f0e04a059ea4bbc7ac59e9e3b0ca9779647f4b6267c29597,0xb83b7dfe9f17bf8f0343550ec4a69769a59dbcce04b9daef318138f14f8bd34f8bb8a69bd0eea6f4d37bd37f7fb14dee28a6fefc517b95e6794c2072b1d1c1c7563c968e8c9b3791d99226243cf2bb38e76bb378ed67fafafafa0848e0bc0e,0x8443784f5aef1feac6fc74e5e7cd71e778ee59b33cf0fa8f8e1c0076679e1ef7a9470f1d2b3a947714f1dc043bce6cfebebebe8210ae7e08749f14df53735388ff56370f49f487bc7729d084653ea6bbd08466bbd3d4b5d2f37bfdc91b3cd6,0x6cf52d41c3a553d9c3d3aa90e940b5059ecc38b330f6363636210875d0d98b330f35354d3a9b9a8481521feac4621e93e90e93a9cb3421194fa9aeb6679e1d24fa43a4c9e3c9f38e773b31ad7af5846fce4e1b1b1b1b108421492f102204357,0xd1e8afdb701da19eedb98302c3b9ca3001c1fcfb605d1cd963f816496dd1b93674e80b73ba24be7a3001da5ab498bfcf92a9123e79fc2896ea57b165664b60589a9858f3dbf80f6fe28a69d8d81654acf4d4b61caf560b2b1ae7560b2b04a9,0x430d5fb6afdb0f5c20ee8190838161c4560c3ba23378a4c14777ac71ec78f03cf3cf3edc4c03a4861c0b021abf1bf63d778f0a7dc3d4a3cd07bc7725d0ba34faf5c653c2e8c2a4b24e327438775b41a2489224b941f2b4a3d28f4a3d030e8f4,0xe6e739b6ad656302edf1fe66739ce43e649ce53fdcbb25587a961413f3f965b2d9419ed5aead5b55d06ef488e2376f86ef4a3e4beeab92d5cb2b6d5ab56adab55d5756daccccccccb5df0836fbab763ab746d5800ed22eaecdd5bab54375683,0x1750ae1a273756d2a1c545a839e4ee5b1c14cf6adb43a1da1d06911c46ec0073eea13bd216811e7dd52f208bfb6d17bf6a2cbedaa345e5f7a2145edb5ad5b532a5e16da45d5d5cdd579787996ad061ba0c357edabf6c34c07702cce1861e563,0x39ce73d296d69939ff48822d5b58e73e5f52bb1db95127dd392c795d99cb90e7dd5ae42339228d38d1c9b5b622db6aaeaf2741abc345ba0ed061861d5e20c0bab4aab9b0eaeac30dd0917d073d9117e5f6dcaa2edaa1db41d0687113b6e3f9f,0xd5875756187999cb2cb2ca2eff3c6e4e9d3a756ba0ccf57574babb15eaf7568e4c60e7b497369564dbc53698967195c975745d520822dc8bdfb1db5d5a7573333607578ad77c2b6e48ce482338b36fb568493cc02edf9c59cb9164f6f32c0b,0x40bc80be4f6f358ccc664f39ce5952dad7273f8fc8c88cdb9644656d7569d5076d6b33333332d77c2b6dacafed2f7ec76e54bdf756348fd723d6ada98f1d827e12b74429251de8dadf3eeedb6b21e72741e63ac9d076830c3db0c0bab98c3ab,0x9c9b4accce596477993bfc8a239e37274e9d3ab5d07378b336ce5a19c9bbb605e2dbc4e779b789d500d26e59c654dda98a4672b6db6db6dd552db6db6db6dcccccccc32027ebb3be15b9ce7241192f4effa45e9dab5515757d2e25f9c4e4993,0x36d260cf51695da54c1c3d49f4499b4a0495b6c0ea806898493951001da5a98a466aeaf16639f225c78e2abccab7a8ce7cc0d35706f4db47cd1e9f0625a558955a5521cd8625a090619c163c9cbc6d25cda565b78a6d312ce32b92e9d017a5a,0xd00f9f6c6be76075745d5a8a522c923688058ea360200bea2dd3a74ead7419e9ea72bd5eaf756d260cf51001da54c1c3d663a24cda5024adb607540344c249ca8f25d5d1756a2940a22d100b1d46c04017d45ba74e9d5ae833d49d5eaf57ba,0x2e1d500d26ee72a2003b4b5316959612bd6612a32eb18ab48d236edbab691381ddbdbdbdbd8ea9f70de4f7ddb4bc12522c9273e5e01632f0560200bdfb1dab56ad5b6ad2bd5e95a19d28cf6867a7aacaf756d1c3d001ed1266d281256db03a,0x17aec357bde6981a07027bac0926f7db39777cc92a814d4d35f0018b80f612e1b75e6eac2a0af118e121ae31d61c5032387bde22f02beb1a494a14495888058ef52524558ed5ab56adb5695fb695a19eeeadadbbabdd5b470f53779b4a1adb,0x22c7e3e616f5f892f3d863bfd0b3bed0b85bb021c0439d8950f7d9c52543b9dbb1a495c021c2dd9f0f6655b65677dcd2da1735340f39385d042ae854d0b4c36ecc9c2dfb0ba90b852d9b566ce16fd85e61bce16f91b0b135e6e77b8124a6b6,0xb9ddcd649d826cbceddbb74ecedd83d628ee83c1e0765036f6ceddbe46bb11d88de59bc33b7ebb779bb8d6d9b576cddbf5de74573c2c34357bb880f17805ebcec15e5bcbcd4d2a04cab80f61258d377e4c544b67e5eb8e1ef78cfc0afac38a,0x5dbb7b6c78dab625ef77774dacec470ee69af760af7bdddbb71cc12288dbdde7bf804ba411bd3378e156f477a36b0c122adca095b7bbc2151e2a4cedddddff017d5b76ee976789ab6ed7125246c33badbb76eddbb021ceddbd7676f8fb4a2,0xff2ffee9b8bc1e35e4f7bdef7bdef7bdef7077d70acc200be0acc697f34bf9a5feef83843484b8566b9e3e34af7bbba876f6793673d869a9abe655dda5f3a6671dc98a236ef2b1798dc24b0dbd7262acbd71dac7662ac7cbb12b7fddffbab7e,0x89770791bfd3e2f77c6dfef7bdef7bd34be2eff7bd34b33e4dbcf8f9f0f09771793def7bf8bdef7bdef7bb8bc0139c27582bb3dbe8025df075ef7bdef7bc00adcf81a00835faf7666c9b19eef3d7ebdef7bdef77cac278705ffcbef7bb4c6,0x13d663a24cdd8e0bd1c372674e80bd1309272a32df1ba753672cfb77bddc1e4e7d1de2f7bdef7bb8a49dff769bb9dbe86bdef7bdef79a9abdeed33bfb0546f7bdfc5e4625db9708448def7bdc00708448dc30e2f7bdef7bbe5613c38a7c1266,0x6d3d3666fe7a7dbdfcf4d35a0ba6dfb9068bcf40078bd269a8c4e09c00b6e3b4f5514949a8d3b001c9a28ba287d2d3649fb44c1e5e73d4699a602fd15e98fe4dbb0d37b68fa7833397867a7d4da19e877016673861a60cf51001dfc39b4c1c,0x30b5f2d45989c4b91f85be9c1b1371389f071befee385f1beeee3016cfb91b5b71bed6e369ad05e25c85ffdf676c250cf97be79d8f373efb1bf9782b34c05f51750f97bf493fb137f3e0ca5f63f07f3d3f06fe7a85ffa1dc055bfd0ee85ff,0x350edc524effbb4e1cedf8b0d24dcf523ff708bfd0eebdc22fe7a7ecdfcf4d9bbfdee7a69bdfcf4fd1bf9eae7aa6f4d46f76e3dc763721ea9bdea20039dbe8b77583570c5d0b7e1d0b7c9473e18b9f3d0c79f9f7dcd0b0c5c3c7aa5695bef6,0x1a46461148e47791c8c4088f5b1eae7efcfd582212f74ac4088455cc23f4e124723138f8dfbb044cd1938b3f6e7e6ccb5aefcb84e391881171ddb8b71bf5ee36cdd7e36aadc6fcfb8c491ff91c8ef2391b83d4c7a79f933f1ef17b8d781a1a,0x39be2e3e1c534cbe3c4f316278f316595931787831c5b32a93cb97e4b612967cbdf16cc9b05e0acd3017d45ba74e9d5ae833d3f86d0ce959273cddbfb4d9db4339e9a733a726870f4007b4499b4a0495a38a5d0000006898493951001da5a98,0x4bc140401782d00b468d1a01525a0168d1a34022fd00b8f41e81d77197828080054c7ad07a8080760b40d71e8b1cb7c7a12668f52b18124c9f43e8bd093514949b1e63a1f45e8a8f1f1f4b39ce739bbccf11acd162cf14e3c52df7e971d3c69,0x9cb1e63a24cd9eb31d1273174e80bd1309272c798e96ad1cb3eddef7707b59fcb78bdef7b84de12f7bb8a49dff769c99dbf8ebdef7bdef35357bdc4bfb0546e46f7f179189779c891bdef723988a15718df402059c0b468d1a011eced00b402,0x6a2d3130a28b4e6d89ba363b3cdf51703c0a00f491fb1cdf37c0265b18c6a367499aa8cace0492dc3ab2da8d452526a352b6a36f408a19f46911945794055180802fd15f11c4667281a72ed1fcf06672819eb3157abd5e186af57e63a0698,0xde6a6af7bb4ee9a6bc6af74a12f7f1779eedc1842246f7bdef9888448df8c4979cb2cb2ca2ec79e95c9d3a74ead7419e81cf66662bdd5b4af57bab47263073da4b9b4ab26de27540344c4b38cacc74b5317466f45a6261ede7e6f45d8e026f,0x399e786fecbf4ababa616a845f0bee11c3f52569e2ee2f004f33fbe8023fc6bdef781493b81517977797032c27878f2efc026dffc71ba5092fc3c797791fdeed5184292de5ef7707b99fdb78bdef7bdeee29277fdda73e76febaf7bddc5ef7,0x1a907a69db810f01fb3fafafafa0842123821c621e93e90e93a9b1f421194fa80076679e1e6a684bfd2f85a90b0464df4879508c49121454bbf35096327015bbfbfbea6ad5523021ea58d8d4084213c5cf272f3b397a92ac9af16a0f1cf0fc9,0x5939d38617dc2fb84513e4cfb08eced3e9e79e7da7d3d3c75b6179d40d9f6dbacfb6a67d86843efce596596617fde1b084210e4d0dbe79f1fc09cbd6ce5ea4ab253e2d41e3c70fc985d1fba0d2aeae975b213b8503edd495f3d4b5070e7c5b3,0x60c304f0e9810e1ea21c575922084f0f05d9c215183aa04a8140402a0c896fb029bc3ca0c0370ce8b386733d74b0b840c3861abdd429fe773abc30d5e05e81abe17cff610ea0c3abe0dc3e0123d7e7607870b27308755a4313820c0fa18f181,0x1831cfaa3e9141608f7022edf69e9477e4d81a0b268b8f1cff4b8cdf2292bc0982a58dc02bf6e026a6b6c8abd5eead24ac2edb0cf3c33870e4d99c30c00769b61edc20c2854ff6187f9e6f91070e1219b81c38486ac9107ebebebe829d5b3,0x128fd59431515f58d32c7584b6703cf2341953d35a7db5a336689cf927da990bf743b410e091f148a9955821c8b54fd559b0567e1a27db4fb6ea559b43e7e16e89ed079f85b4fb56d42fb856345862020a341361aa7cf81048680808f1ea75e,0x3065a3608a5bd953500ca8c915bd129c6e36e238ce677d5d001c040406dedabed5a634da47f9e1249e78619cab38d1bb4db8473e785487341930c30df030c3db0c30dd058e12862a336b18ab639f4f23455a7db606689cf92fc2dbf7430870,0xbe28f9f5a8b63dcfc344f090d9da9ebad3edad1f9f85ba27eaa96d3dd5a750bee15c8dc246c67d3810486bc7911e7a786833d1bbbc96d1d9278e2b7a2538dc6dc531c38fcb841a60601a45a487816f6b19f46041218688d45b919223cf0a77e,0x10b1da47d184a951e78619c690da39e15ad185e03cc6b039b55a061aad030c339b6b67840c3654da39c3db9bc5260a3e7d638f4243471886c2108413c73e0ca475db87b6683c4e0b5726174616ff667386739612c2e13e70da78639fe7816ae,0x424308313cf0bbd589e5a0d33e0c6524702b1950ca9ef177d51145bf619534393144b1129c6e36afdb54a818708b0d850ca5aa5a28e9acdf053ad1503d84f670b53db5a7d691cfc2dd13ed34b3a8d099f85b4f756a17dc257aad36d52ab5683,0xcd86832d9c16d0bb30de74599db541a06b6d0beb68f5db4a1d84b11961f68efd82ca783088daee2850a3eccfa2e1084158b3e288c08eb0dd71ef0b229140f648c616f7bdd559150dc300dc1ab8d22c5073f03fab20a7058e640d1f443c030a6,0x73836c1d7ac37bde63d894f9283bd5c9ccf3c053667c78e1eff7fc393670308e53fdcdd3c3349b0e1ad8af741a60d6d8982f121ad9f0603096f3e1ad9f3edcfc18e82d3c73e1adb3ac2d985767067a0c3671c89f03c35b0bc68568bc173b3,0x1e4e7687b6387bfdff0e17dedb756b5c269ed9b24e7e0f73ee9fa9e19a4d87140a3474402fc3da5b9aa079e79e7db6078c43db48749d4cfdb3b43d230ba34ec0c14d36447aa906d3eb60a96bc94764e71d2b3f1af5eb0875f5f4fa9dff0a7c6,0xc20e838dc9e486c36c9bb24493bcee098bf35db7723ee840cf479b3f5ddff3496651d0799d27092779e2293c9df147e39f83ac2408eb0dd71167277e3b3c67cc5f670859f839d9f25fe4be1b7c36fb25f8e29939def70b7ed11b8f389e0ef6a,0xfcf4f0c75f3c64de8b4c4c3f3d63b3c2b0be04dc0e37c3461084209f3b136c0f1887b6683cad605ab939da1e9185d1fb3399cce67b0962702f9c369e18e7f9f5c9e4f793c9e4ef3ab363f2d087a0ff097b993e120fb08f3bcf2779da27185e,0x10dc3e8c7a43c4e0b572733cf0e7c78e1eff667393670308484f9e9fee6e9e0e7f9f5aa64c764e71cfd366a84d7af5843afafcd571e70919d853eb6708f83af586f7bcc7b129d571e713aad5c9ccf3c3799f1e387bfdff0e2adb85f7ae14334,0x21a784210c21f5f5f5f41086100de7086a0856ff681e577907db48ef842da1bcedb084216c2c2c7b43d3d707681bd7deac2d23afce86df85a109e79f4fa7d3cfb5c99dba8f0c375d4a3878e7eba9e3c78f1c218e1f5015e0a7dece127075eb,0xba390741b855756199ce061875618791141e7279857c9e686c885a750570b686d3b6e595cae56cc76f1b964442f4480d99911fc3f8c1dabab85e94308dc18679e73f9371b9b40ed11856b46119ce07fc0fdfd8430c27385e61a87946179b046,0x615b5ab44b9bf819fce74ea109ba11e7861dabf856b4611cfe4dcaded0355b61861e606f8796d36818791190e4820feb279cc2d3ef843bf33fce594b8641ba99ce7a52c569b8aeabab7e6c9bf16b7f1ccccccabb56aad8d77dc21f61e6663a,0x17cb5b3f48ce41b7edb617df0b6db6db6db765b6d506995b5570bcd62f690b7f6919ce72142d9208cc2d6ce4f3c79326c31933cf1b2d9c906531c320dd4ac66647279ce72ca9718abab7f5c9c2b64debf26ca1b8d0764c385a4])) (by decide+kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q8_3:L n45T 8 (n45d8_7++(n45d8_8++n45d8_9)):=let f:=S n45cfg (nx:=n45x7) n45q7 n45e7 rfl;(A (f n45d8_7 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0x2fd154c9765a46e8db69143bb1669b400b143ba8edd9699339b402db7554b6db765b6db7b7e8aa64bb2db68aa996d7f2aeaf653d637694f6dfdba341e73e8eb9fb41e76616b66db586777c2db6db6db455a46db6dafe55d5bd86cd63342b6d,0x6db532dee91ae47eecb6da2aa65b5fc4c3e68f639fa7ac8658fda3c06cda7f3f6ecb5336362d21e5cfdfcb7b0180c326c060305eb3f693e64d8b959f165ad7b5f4d2d7b5fb1c9b00339a4bb9fb69500b7f6dfe68d7cf3f68b1fb6db6db68bde,0x7447bff0bdb65a7f9adb750af3b6db6db6dbdd235c8fdd96db4554cb6bf813a4deca789694f6dfdba3a32dd65b6daef315c2db4c96db57475b6f6fd154c9765b6d15532dafe261de8edfa7bbd21746fedd17049df2b2db6d61ac13c2dbddb6d,0x9e187dd841c29a0fb882f57f01fb4fa79f6d8e89ceb3be3edbb214f0c3ee8610c369e17edc0c2f7d877f5f9d81e1087a70c70e0ea084ce180d6c9448a64db6db1e3db6db6d236dbdd235c8fdd96db4554cb6bf87113a0aa7ac8e38f03a16fed,0xbe4040b811d5c790360367b3864cfc1c99817e7cfe4bf436fb2de7e1037b594bde72f78a090b45b16e2729a92a16fe335eb8c8671fdff2232805bab50c850c7dc99ea4a73fcf029105f9a4695a4103e169f6b3e67e16df9f580cc9607dd9c2d,0x9e7ea0f1e3ea147dcdd2e773cd8614d866dcf4f4eeb6de4a208c97f661184700230eee03c8151821fabde70cba8feb8f389ec4210e10e58d52f9a8e39623b268f50b333cf0de61e39faacff7fc88e2381a06140d021d3c31cfb6f2511012f6,0x173fcfafe48e4c3b5bc94f1e3c78e10c708dafce272814fcd9c33608437bde72fb8a47bf0f1382d5c9ccf3c3719af5c66b8eafdb85b9f6ce0611ca7fb9ba7839fe7a7a7513067929e9f56ad5a82108c23a69f504210b8d5e0ff1efe3d3a92b3,0x21e8a8adb6d85e611db6b92db6db6f748d723f765b6d15532dafe446500bb6190add96a624948ec9d6f23723c79189ac5610eb791b9c79c4e5029fbb3867c1d7ac37bde77a8f630f1382d5c9ccf3c3799f1e387bfd99ce19ce0611c0874f0c,0xc4f0dbb549f3b63878f6deef7f7fc09d0bf768f65b4b0964b68164ad5d4353c3349b0e9598fea54a95334f4fde10f7def3b48a53eac414fed9c3460842471e7693ca7b266447e4e679f69661e39e1e9fbfe55d5cd86102aed29fee6f5c3349b,0x4210e8ea1209129df91fc0fcd5e0ccf3c3719ae14f181e83b7cee15b47e68f899f9a0612dae77369a14334f9e9e18eb6faf8c460a3a1f289ffe7e1b304e7586f660b183617bce30fc0c63670dd8f033cfd0dbf7b7e17bced8c04894ecf3b8f3,0xc38eacd44cdab2303a00ea70fab507086cf181f578029ffb3872c1087443d9e3d21e27ac8fc984232335c2329f57cff3896936f8ba6c30ace98a7fb9bd7073fcf18fc7e07070d987400d9bf03877e661178218cbde7e009cdf9c79f81de61,0x179021792f7983ee28f271e713846108437ad494523dea3c9ca6ae4e679e1b8cd70a78671fdff22388e0681850340874f0cd26e383cecc3aecdb6db587377c2dbddb6db6db7ba46b91fbb2db68aa996d7f2aeadecf3f4f593da42dfdba3a228,0xd64bf45531dd6feda2aa65b6db6db6e26d2012f0de98df97b4cfd3d6570df4f6b92dbd51515104611c0290eda06611c029028b8ea43beee0da6a2a2cdea7f4d15632bcf1813f7c18f8d5c4700a3f0a40f93c14a208c1f7661184700a75f9c0,0x2fdd9691ba36db6db6db4c96d076cccc02dfae47c0bd28ffdba36e8cde8b4c4c403d630f52b04dc0f03c621ed490f2bf816a655d9da1ed84210525cf8329f60461a3f6673399ccf611ebe7a7866dfce1bdf9c992fda805adb58776752d4c,0x6a65edf4c066cb4182801edfc514d344bf897f145b3d4b62626202ebfb387b690f111816a5f4d9da1c621eda43a4ea648d9da1ed84210b7139d0f63d0f35354d3b2c7a84982a54fad82a41bdf9c89af3f6a026b6d4af3476dcc5fa2a98f6,0x5312054529a68ffd1a795e5b25ecca23b02a73c457c5f2fe222302d8e9cf4b04dcdbf46554d3f271ce44d99fb4c96dbfcd1db47133f455325d9691ba36db6db6db6d025ed2aeae9b6d096947b2d325a2864ec64be9880dafecf6a510fbfb23e,0xdc3adb8af5786de474adf91067578a8f34289a601bc171c00679e67162bd567210ea57879153fc9f253b081f8503eb160b1fe920d931ecca24314e238d8a5358a4c8327c7638aa9ee2f8bdd84f0c9145ab5454fc8e773d34d34e57b2ffe4a3,0x27171726c1579029e7f2455c9d893c8b54fd81f0b6ea559b2167e10b6db95912a84464cacc4ae4f373d2cac72ca8894e3e6f1c80e64f39972ca927cf185aa91aa0b3282f6622df6fe95bf8bc225dbf220e6ddef79a60bae46490cf3cce057b4,0x6db233ea543edb6d557a47ae168592321208cbca9532f33916d3cb2bbd95def32877a267ee2dadf97e9c9f49833966a432cbc203df9e967166595195df6fca1de899ff4adf6fe967392088f52af6f39644c9bc8472595339c8679f565333a59,0x5e2a544118bac099caa3e8aacce6db22e54abfc2b5a2ab5aaac70a957fb8679eab4f0699b7dbd55ce2e3654abfaad15279cb2cb2cc08f7eb85152c3dbc43cb064f55e14f3cf3ed3cfa2cce87b7aa4fa4f32235c7d47a9a0f03c8208b7281f0,0x36eb9642dfcb35e2d70ba30a79e79f69e7d5e9d9d0f6fe3c7164437356a49a43c0fce739208cc73fa52f2f2469cb2a117f52b19994c9e63fccd164f39651e7a272899faaccb549cb5c4dff2cdce5483e86913eda950542db6916a2e1e85016f,0xc03d166743aa04aa02360a50e06e48b51ea683c0fce739e39e2f25cbc52de7972eb044be31f91c6f93cef063993a271678a80e500c8984cc9be0c703b88e4a25f4480a6ca57ff165c5929c574affd9363258913fd2b4f3965965985feac41,0x39d0f35354d3b2c7a98356a49a43c0fa8d47474402c61ec8a450a78c43da921d29835c2e8c29e79e7da79f579f6743aa04a8140402ab223d4df4f0c1a9bc342704f809c0e070382b216309c36ebb3c2dfbe07961cf9ff5c2e8c29e79e7dae0,0x57936610d88430807941bc64de8b4c4c408d630f587b026e07853c621ed9a0f2c59835c2e8c29e79e7db607d8f43aa04a8140402ab22596c0a6fa786304de1b1952d8989880fafecf0baa450a78c43db48749d51ed0f6c21085aba5a01eaf36,0x2191257001f5250d4de1e507c04301814f1c3ac31c2109e2a38b798684210c214e11a09c08096058c10c06b74e10846c19b30c604f058cfbbcd8376703ed3860787ebe8210860c36705e3d9c214e1913b85636363636210863854609e2a3c0f,0x733cf0f67fafafafa0a936ce6a76610bdc10e7a5667ea54095028080541914053c306a6f0f2a326f91070e8139b9678c0f510e2bac9102360c66bb3c6266ba89f2793d475256679faacff5f5f5f4108574f0439ebc5b33c3aa04a8140402a,0x421d610e7c73c3def7bdf537355e3eabdc3fd58b8f119ae9e9e3c7714f1c21bea141f78f4ea4accf3f50a3ebebebe8210aea60873d787429f5d2e29bb80eaf0e29e9fc5c3ca8c9be441c3a05ece6f8c6e0715c88211887b39e927c160b53036,0xcde8b4c4c40fd63b387b52b041c31b020ebebb3b438c43da921e2705a981767687b61084149f3e0cb89ce87b1e875409502808054fd8c3a560a29b4df4f0c1a9bc375de3c78e81db3f11efac3dc21e3ebbeb15ac63adc6b842335c7b1b1b1b1,0x85b691429e310f6a487960c0b547b43db084216aeae807abc1b3a1d502540a020155914053c306a6f0d8c64b253192fa620867c24359ea5759151ab181354cbdbe980c0629467c19419674ad935812192b8a7c9580b6a95d625714bab20bb67,0x439ebbdb33c3a4f812ffe2fa9b9a96db082423818c35dc4ab290ff562cab267bfbfbfbe594f1fc4797a821961f89e9552966b967808e842329f554b1b1a8108427aefe84677b062ccb0d4597c20c75eb71520f2a326f45a6260b6fcdf0b187,0x6f60e3850633a2bf7f669ca05a2b3426eac5ddd15585003daa425fe97c6d4897f12feb6d8484bf8a04bfd9dc454eac8e4dbab2323a09ea70c07f1abc070b4c26a0b3d9878aed987b87a4fa43de3b01e842329f558d8d8d88421c24767157b3,0x618c13786eb9bc5260a415d6318c2b0fe1358781f70f6cd07963c0b5300eced0f6c2108294e7c1948ebb0231c4ab28749542405d55912cc6b87d47a9a0f03c1c70a22cb038ea91376071c0e381c70a1053458eff67a6a5161bfb016ac8add67,0x1a69bdc8defe2fe2e448a55ef7f17bdef7bde9a59ab281e8b5d09d88dc8862f782cd7bdeee29a6f7717bb8714d4b316793c801b64ca2089642c7a91e913e587b7887012d8b5c7a25a3a30a79e79f69e7d5dcd9d0f6f556fccbb516670831a7,0x2a09a2df427e23722c912f782dc25ef7b82962f8b6c5fe2f74a12f778bc235062f891c5e25e3c78e837b38178e463de0bcc8ea8e79f27d7af5bbcee10eb8f1e3c0cdde6109f1cf4acf585939def7b8296097ffd771886e12f77aef7bddc20ce,0x31c8b273bdef7052d4bf55ee1f5c781f7b91220163bc7b6e95adc6b85d1d7023ac36c29e79e7db63d0e79f7bdee37bf63d57bf1e7aefc79c0fbdef78083b833b40b8909722f3def23108f8b9122957bdef23bdef793def7bc0042d171a0335e,0x1d1756a8670e1c395cfb7b60587702e8e0b75a3999cb2c90872600f1e4291966bc5ae1747be0463e20db0a79e79f6d8f59399e7bc972de6446a972f8c370dd7715714290833f02f1edbc8f3bea8f6878f63c7853ed8e2a10852363d79e4f98a,0x4e1cae7dbd70cd359c78cd9c0fce482082238b13b750b13964d9f1bf7c08f7eb80a852319084210165163f4590d1843ee834abab395ce05d3c3211c0dd771428521167c6b6e8ed3895924e7a33968b36e8edc9289ed4698962d74e9d3ab48ba,0x2f800318c7476cf759473dff24a8ed16125476f46f9fe8d312c5a2854a365a4531d1a3a98962f79ec6394383fd1cf73df1d19257e3a3ff46ae2850a423cfc0135d1db1e464953d1c7b4599de16fae27f671e8b33b610842d230d181f7ece1c,0x2991c9573cfc62e0da6f831aa4f8d526ab32f8f8d54c7c78d53ea994aaea9571aae312f1e3c7425d4f78e463de479df5473cf93eb8f7d7ac2abbb38fae3c78fa9de6109f1cf64e7ac2c9d77bddc04bffeb1431a7d77097ff09e7b1528942126,0xdef7bdd284bf8bbcf779ef7bb8042db0cd9941b4656850c46e4592232ee12f782ed7bdeee0bff97f8b910c78bdc49c17ff2f4f39ce509b2718fb32eb044be265793965c9f1be6ef32aa5c9d53cf2e5c9df5494f38c7327ac2acaa4d4174636,0x31cf0fac21ef7bdc14b66dcd446e1f5dc3b703def7be4b62f7237b862fe2e448c9ef7bdeee2eabdaf7bdeee010b6c336e507d199a14711b9164897bc17e12f7bdef353424e2f7b861c5ef712fec0ebb815ef7be4b62f7237ba5097f172245e7,0x439bb471283b8162061e73999999987007b276a5cda5591cef0e3c972f14bdbcc9768e32aae4fa4dd5861dae4e96930f9a1c57e6666dcdb9c39bb5369419c3387b778f1e3a13ecc6af0beb18eb71ae108cd7af5eb0875c78f1e44057b3084f,0x37237b862fe2e448bcf7bdefe2f7bdeee292d866eca11a35b42967ee28637bdef7bddc300d78bde46271897bdf8c46a7dfd81d7b0d5ce1c3885195e72f6ae712b10e78396ad25697bdef7b8727bdce1c33c68ed030ed1cb49838736f6f6f6c3,0x2c0ee99b9b52ac0579f94015e049de26e6df6f015eff47caff47fe9a40af6854f8aa30770d17369361d88e23ad881d756a343681ddb0cceef402bda015ed030dd3a8424e84057b4049ce70c37aac187efefedd7f67b77bdeee10ab4b7b17,0x6cf7b728256c4af3def7bedd07602bcf8a0c380957fcf51bf2892a34812982d7da1c9b0dce1d781d75692b40eae6eed866708ec18619e78b8e0c30e106142d608b80af1c0c0af691b390af71af26eecb51ab80af539e35e015e106a29b015e,0x3a401237b08712b4c555c6c6812c26b097ac5e469cbd896ac3a5def7bde068057b4045c21418d3072ee1c5dc5dc54b6d1df07e237b681eded875d5a93e81dabab34b4bb61dc338186ea1f61edc20c285f741dbf815e9b02bd41d8439455a,0x639ec9cf585939def7bea6e6abdc3eb8edcd57b91b6da2a8ab23b7f6db6d23ae16d156db6db6db6f7bdedd96a66bbbc6ecedce6227ed42cd6dbdbf455014cfdd96d23dfaed236e8db6db6db6d20123561c176455bfb744fbc2dfdefe0e0a46,0x6f79189e0393be2a11578bfedd435dd509b7b772fbdf6fe7bdeade0408e6d0200aa41b32b95d96d564d01fb7f940811e3b8205aa97a03f6da8b2fed0200817984d963bdf5eb7929ef1c8c7221efaa39e7c9f5ebd71dc043ae3c78fa823084f,0x8ae51635f6cfbbcd1398e0e7c8b6da1baddb60c717feadffa6777a3b7dd6b14bdca0828820081f59f157b4e19472629de13584bd62f9e2ac7a59e7def1b3cf1c0c214127b8d8c6504bde3975fc0c4bef7bc72e7c14b3e5e4e1850a9b83ab3eb,0x2f954e2aad41ff6548b7f7abd5a0f58a56eb726ba4cf56ca5551cfd6ef55b])) (by decide+kernel)) (A (f n45d8_8 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0x4d2d120769954657f6deaab867eb6fdb7e43cf5badcc9e07fd5b12deb658eb62b10924c6916d54ed5b7ed80fecb1980eada4769055341ff6548b7f02a26dbc08127da04012c8df80fa26c080fe546b5c2db5533407ed300d03658f6f6e03c76,0x1800adfc43237f0c8d97eac1919f8f02b7f1c5c66a6a6a6adb6db1fd932014c96b1e67d8ef3f6da4518ad3b6db680b6325b690097bfe56bee67df633f6e2e346b35bfd1ecb48c88cdb9117304563218793cd23220d2c91ae16daa9f93b48b9,0x32c0f503a570330c8d523021e3873f554b1b1a82c08b027f254f3727382e6ab1e1b087bd2b046c9c0cc0a9dfc78e9f5d481033fab1ce739232cc7f1f806e0c8c9590c8d1f85b64acb062a6df033519bf219185797488e90ac569d925b15a71b,0x21879cda4fe5696485d930c7c4471f9c9cc06d795c4e7c78f8f3a96b79d45f7d0014cfeb8cd7190840fb0e4f25f0dbe1ba01c94acc36fdfc21f741a55d5d6f4ae702e9e19a43340defcd4271c9c7decea216e4c073779fc65ff672cf9727a7,0x1ae4b7f6db0bcd1da2ad4cb6db6db402db4804bd2079385e616fdbfb5c85859bd1b3931a466aeaead2ac998707eb27303b497692ac8e77871e4b978aaf325a60e32aae4076937561876b93a5a0de8f9b6199eac4aaef36e70e6ed4da569b6af,0x1ff88c0b2764a6c94bcb26c64b12ce6fef05bfe56ea393ce739430c9865eccbac112c8654b064f8df377991ab7dde643431cc9c576fcf48562b4c8e48adf1586d38da4dbd527d2796f549f13d4d4c63492a812ae9672272cfda85fada3f7a91,0x20679f0dbe1bb1103e693e61b7c8c21f741a55d5bdaecc5d662fb9c0ba7864259dda06f7e73984f319e39e246613cc272f8c7e44ba7398ff64e216d93e219581733c96008e7e41756668b1678a856509c5214f264724a5ead24e365207b2798,0xd07fca4489bf3293c09a4f0502647254e772524173579f481b4e3609792502690327244d265f89f1d02498f8f1a47d24b49c6938d22448913ce40f99307cc42b3e7f28e7d95c4e72f519764e5a367c6f77bcea5620dde1bae3216c2108019e,0x331839ed25cda55934974e617f1e38aaf325a62d32aac13f6937561876b93a5a4c3e685e197e66639e6dce19cb53694197e85fa07999c83b64c1db279431c9c84ec91c63f97c65cb4e4f8f1f1e407b02a64df997e2741409cb12a0aca07e81f,0x31b8103f81ff26fc90dcfc4e0181ecbdbe80982ce7e27c78df9fdf92df90203c1e7e325e7e3a964f3903ce7ed432d6dbdbf455b4adfdb6b10ecd1da2ad4cb6db6db6e26db48489134997b6cfdbfb744b0b3d9226348cd5839e4c1cf6666665a,0xbf13809bf38e720ff9307fc983fe0d1c9e50cf2606d93c81ff27c65b90ec9cb225d638e605276479b40800ff93622d0130c8c9c04c16f40792c80fc0ff91b5c0ff81ff03fe4e0660337e4d42f487e90cc991c9537dc9535d05cd667e42f06d3,0x3699331b4f59fd0ad48fc7e24a2548d00b7f41d33f6992db6bf3315ebb746db6db6db6db6bf9fc7e68fcd96992d04fcfc334852339ce4527640db67322193ce59ac663fce73981981013809cb25c0cc01b6d99fa9c64d4db4d6e4e7f033013,0x1b6db6db6db6daa0d2aeae9b402fed3d683690a46f229af44855236c8edfd156db6db1e38ab455a2adb6db6db76f6f6f6f65a64b75c2b41eb51489e2841890652368b76fe83d6b6db1e1adb588f3c9aedd1b6db6db6db6daa0d22388dee36c,0xc2b739a00d9fa2a832ecb6d2a2dbf6db6b79d4156a62fdeb6db6db6db6daa0d2aeaeb7b2d325b0c856e73401b3f45512ff6ecb6ecb6db7554156a65b6db6db6dae7cccc73ecb765bb29e15b1fd9334203523402dfd080d6dbb2db7fdfaedd1,0xdb6db6d64daa0d0e3e68e2d00b4f5b1c71e3f4291549425006cfd1545b4ab762da016db48ebd76e891b6db6db6db6d506871568e2d00b400f390a4672889fa2ac8dfbb2227ed16dfb6db03bf5dba36e8db6db6db6db541a55d5c0ff6805a7c0,0x30a472425006d48d00b762db6dfdb691d7aedd1236db6db6db6db541a1c9b716805fda79c8500acc96c445a2017f67b52d893d4cbdbe9864d96aeb67c5003dbf8a29a6ec2d16a96cd17c648c7592fd1545b7eecb6db69109f5dba246dac9b6d,0x3fde137faea79f24ef899113f45516dfbb2227ed447cfdb6d624c13ebb746dd1b6db6db6db6a8344c3e68f73bfda0169eb47a15a925b49401b3f45516cc940365282d6805b6d00cc57aedd1b6db6db6db6dafe7f12b44ad96992d04fcfc334,0x691a016ec5a5079fb693f5123255bb2db750af3156a62fe67ed165b4c96db6db6db541a6873b9f65a64d9699219a42806c4b7b09cf3e1858025bbf0c2c3cfae4b617e35892cf8dbe7c30b3f2d99365abaf9f820dfc5bf7f0c2dfe9a6ec2d26,0x8942b45127ff401b49ed79ed16dfbb2227edb6dba8bf5dba36e8db6db6db6daa0d131374da017f69e245fa09676e8ff245bfd006c00dad79ed16edfdb6db6ea15ebb746db698de7edb6db6db541a68d26e9b402fed3ddc2b449fd1ff628036,0xdb6db6db6db541a2612b44ad96992d32433485d196eb280367e8aa64bb2d4c00b6da0198af3156a62feeb6db6db6db6daa0d13095a256cb4c96992190add1ff628036a46805bfb6dbfb6dd42bd76e8db6db6db6db6d5069a349ba6d00bfb4f,0x6db1e38ab53055b12dadb6db6db6db541a1c9b716805fda0079c8500d896f613a67c2a7004b77e2425725b0bf3ac49e7f317c2a73f2d99365abb19f821dfc4bf897fa69bb025fc4bfd12ac96eb2893f455325d9115a016db403315ebb746dd1,0x760a567df8fc0fadfe932429e9058ce06279e08b9f852985eda4dd34f1cf1a6d20b1b3ef058dff2d92f66525181532f8ec6c1bdf54897bf8affd2c14d3ebf08b83c948affcdcdbf6655c73c7c6484a00da91a016ec5a5099fa2aa24e4ab765,0x4c96db6db6daa0d2239ba6d00bfb4f5a6da42e8c9d1359401b49ed79ed16dfbb222b6d8f1d6dac4bb344ebb746dd1b6db6db6db6a8344c22747badb2d3236f6b4f5b2cb4bb4790d9db4a4fe929d9b054727b32929d029c4fcff4e2456c9f1d8,0x22b282b28ec2308e369250808210cf823ce7b9dc7c833ce2fa2388dfb71477353451d6f6911c4711956e88f6eaed110ed000798e7b568377f613866720750866d0b3030c37cd030e230c30f2bcae80367e8aa64bb2db765b6fde4d76e8db6d,0x128f77be4c91475cda50140eb60f5a4d33eea6dd3a92fda0655d81eb0798881a2eed363a0c374ea1159b4d61aa7dd421cb69f7e0d3c01861f8340c3281be3e0c35b7da0652d1047de0258a514b2045cb20ca4b702cad17b273fd820201594,0x295b86045f8b26d84b512fdbdec8df44896db488abeb85156da45c5339cbbc8e2945454440402a79320ca4c3149f957e294558caf3b0808243f1490cc503eb148c1e78f4628c4d8a3e0c698173aa1078e16a2a2ce7b9dc7c834da446eca49a6,0x76edd671e4b6768a113b2227e8aa64bb2227edb7f6dba913aedd1b746db6db6db6daa0d131374da017f69eb4fb485237bdc55c50c6ee2f7708944ff2372327bdef7bb8bdef744deee11289fe46e45922224568915def7bdefe2f7e3126a6af7,0x4391b9ed5a285c2061ba7508aeda6b38703150fb0c30f6c3381ed9c0ef7a2425af3db23b7f455b6db6c78e46da2adb6db6db76f6f6f6f65a64b759c793d9db646fd936cfdee2446db48db1e391b6db455b6da46db6ddbdb0c9cfdaf599fdb,0x44e3e3e04f8a49fbe0c7779e1e78972de7e312f2de5edfc6f79a9a44dee891050a91a62b293cc899613584bd62f9d8897e05e697081f586279e3e9af7be5e3c3cf44cf631a27439793dc238ba508f29b4b87793dcfba9b74ea4ef681f80de7,0x350fbc96545466a13d0894fb93fbd4b224f45c7989e7ea57b44d769fc6ca5ed3a8045c9893866ff5131cb7cccf97b8ea331a84f314ea13d1a13bdd4022ea8045d455023c78f332e5bc98f39225911e793ce5e4bbcb97796f1e4b792c8cb2227,0xcb228314b20b193d089c8dc6a2080c9dea632227a2ccfd48768290b1938d94822c10193080d281820362294c72f8df3714b2524f4684db432d4e8dacf0b9a87513aa69705e4f320fd9307ed9e398f3920cbb26447a6ca1d6cc756cdec1fb3c,0x15c328c9ccb64e2772e6445e88b31de494b31d89c82d94411e4f8e50f6270ec94f2c9c6e0d97263017c9f1f1e44368ee38dbdc6d459f724b080d93cc84064c2036453f6613080d90d2d92259127ca1dec81b6c8f4e080c10182033c62fcfbc,0x53a02f93b7d49654ba8a56099416d93a8e445e88b31d89c1531ac9d85fc0ad7058edea939a4a796404e0f81256980be4d2b059110100a9fb1cb2c3c9cc164e5da4995f64e66b2769654822c7f78d16d3a02fb23d59f22c65ab1e4b22873156,0xf2b8f313cff949f2b949bb64e28131cbbc0ccbe527477a377ca772f8c8de672f25e724195e4c88f8c9e72f25dd952e9bbcc56f97dc9fd8e63222760cf1510d3f8da4dbf8d2ca9776bf37b7f1f09335352eb15896caac49e5995208b1fde345b,0xf7f79e1cf8fac143dd5032f675eb8c853eb8f2c21effa843333e27faef08421ef938236c5038f38f7809bca9dfae3fd5891c592f339792f3920589911f3b2879b31d7b3472e0b918946ca202a37fa37624b96151a8d3e527dca34cb0ca2227,0x7a57220c8032bf4591516a5bb135c163b7aa4e6a63967ae95bf222020153f633858b93cc76f39ca904531eda58fcceb2ca2c8cdfb7f3b0678dc9d3a00757eead574a599f06574199f17cfb605e805d5d0ee75695eaf9bbfb47f193ebce5e4b,0x32ef8b8f8714d31cb1b27307b3979cdb964e4cef26087fb20c4c9d4b1c3c70f5bef0d8420010bf81f60a5da0bc4e26c3ee834c405eb8607575bd2c25aad0a07cb64a6c979964a6c94f2a4114c772763f76487db28ecd945919bde4b201952c,0xe7395932c59441c9e2cdde0c5e62f0cac5c46b345935f962a73c544b4fe36938b889534bc797a78cbbe2e3e1c534cbe3e0799e3339b37ce72b2658b288193c59bbc18bcc5e33c55099a2caa5962a663c5c54474fdf063558b889534e4f2f4f1,0x1e37bcd4d4b2c7c9cc2e792cccb258cace48016c9911ffb2885b31db93b7f149654ba8a57c667b62b7a253ee4fefe5902409afcc4fc54bf289e9afd3f8d94056fe30ba489705beee3d42dafcc2e8775bf8cd4d52c1352f8cc26799e333bb37,0xa4a60e5478e2abccab28e80bd2d44fa4dd5861be6911abf326ed1c4ad00bab4aa439b0cce670f6de3c799972de32b3922591201b2887b31dd93792ef2e5def9bbc96f259196444e271f199fc9f1514d3f7c18e5dde78972e4627189796f2f6f,0x8ab52af8a5ef2f8f888eaf2152038418ee4951e6aeac8de921410e19c692097979ce5e55dcad44e9e6af32aeaf2cb2f1e6629f5bdde68ffe7665944e9cff3331e55d58156c58b38a93859193017da4bce78e3fccccb472d250602faae3fb7f1,0x5312712d3531cb7d7cfad8f4e11ba5341adf6f549c0402a04aba4f2ae63795758c964e4f327ce739077d9ccccce732de4b96f25c47573f9ff725e66dbcc58b32ce3c0ebab495a075790f357561e63a75981bcfbef0c3750fb0c30c3cc0f6ce5,0xdb455a990bca636db6db6db6d238e56f62b5c8fc2f3c6fd2c71c6e6a3b659656c9e64aff27343939632b3920b7f2644816ca226cc77e4edeca4ad2489705c546a8a5737e45751b7a253ee4fec72c864c071e627e9298615cd869fc6ca02b7aa,0x7c1a481e445db3626315fbfd1c8fc022a1193e054fecf0533736a63bc09e78d33736fc1bc1fe95b8d4f1b9ce594bcb289d3ce739659ce73e1e6431b27d2ca6396513f73167b99718d8b2fdd937623ccbef6b7c7f4d2cbcfd159cb91fb6db6d,0x33f8d94056f549cd4c72cf5d2b7dbd5270100a812ae96594c796558c966e4f327ce739c9046739c90581ebc9c8de65932c4acb2ca274e8b3c733fc597789c4f62cbf0e4df6727b14bb7f64dec752bbbff804045de013162a43208276c0fdb4,0x86e70d6e7666735e66e444b06ce42db2753bf2cb20cbc9e72f1e642db5bf154a93fee1e7cfe5dbc05f55d5bf7e4df93629659db27992c0c9cd164e58cace4896449f288db203993b7b2924897519bf351b7a253ee4fec7319113c067a42b,0x5e38a734d38b8bc974e2bd34f1cb2cc2796558c96ce4f358ce739cb2c80db6739ce4f3c7b3272e5895941e4ee668aaeadfdb274e63f8fe6e82d5f87680340cb6304060de7cc0e99bd8e830c373ba7508b1da6b0d53f0fb0c30c3cc73861bf86,0x23dd66424253ade42530905cc991f25e92b37ba2b4bb999fa996099b1c53b81250265f1a4fe92b32912269335b4eb691309e34812134412d7e2c4f1e62cf1cb16564c93bec83bece5e62d831cdde678aa132c5b2a59a2c59e2a2ba7eaaea84,0x1cc6613348c1765eff1a499a5255936d2cb57a3773c366a3d44eabaa58b164f31678e58b2966739cbcc5b0639f0e1e4b97c431962d952cd162cf10929dcb861e38a734e2ccba715e9a5af98e0b4f8912ed2ccc36c903f39322d2ce739792c09,0x747197e2cbf8f42517a517a552f2f2f2f2fc5d2f14bd984f309f1225e63330f93cb16564c93c6ce6339792c1cacf8686acce63309b15e34930b6c99a49865605cc9917b297ab4b345dcccfd48b28b6290b3bb80af8a412612c8697f96cc959,0x1094998a40948609923de649413f04ad664812511ee8068c94b62684ad0952dcb7a1f88b43e4745006da2809ed00000268ac2fb41d76801ec5f697830e2f061c5f41875bde87f47451b9da283aed0f990c9697be0c384d1c65ffcbf8f400f6,0xe596cb65104bbfb5f89e68e2fca71678dc503fbc3eff5d5b3f6d209fe517a60b4b76fe1213188c14622d0f9109ba29450d73f1d18409ac28d1eef651ac4f8241630482867c7bb7b09b1828deca318091ec7bb47b1eff84f1a4fe92b02731,0x6e63a5906ce89e7687c1bf1010022e10a563ab7aaca5f45585efe8dbdba22ead574e9d299e7c195d6dfcee702f402d201711c465fa50cbfe7756a91c564c59e38b288b22391172c9e68acca903dba03f78e2c88b7b4ec35ed0f8dd6d0f841e,0x5af7e7ff195b5efcfed7e574d3762035fb1c8fd468c9ea983d9f107cd9989d9b7bce83e6813d6c81f3264111c3db52b146cea40fb7b81181f6108019e82f1389b0a702e9e181d0695756f7bb4b096b7681b0a8cf8a4de63b6501bf514c46a2,0xf8026b2f61213e01404bbfeec25d84d604848a1af497e31a527fa9097fa5f2352effbbfeb759d897f1424a952395e4b2bc965792294d17bda2da45293ded16d22020f052b205b69141eed02df932b814596f64044831241892020d96c0c4ff,0xffbd9c8d231bf818b8188c746f699670c59dc04caf6fece18264c704d65c50d7d611bf8147812a6ee0bff97f8b8c6a552a7c04d3e07e52287e7f1efc0edf7720f826b01c3025e1421b604bde026cf7f4d9e9a9045efe0a1ab012f5668d9c7b,0x7ff197c63fe31fd93244c6403b6c93e6c83b6ce5e4b281fa7225ff1678d0502645ed23e921bf65224c59e292813057c9012f24e3c692fe5f1494e2cf1a0ff884bf897f49fd27fa6f7984d594b80c688b9e4cb3862cee10df4b56])) (by decide+kernel)) (f n45d8_9 (G 2485 n45g_8 (Y n45h_8 2595 4096 [0xd659ecf67b38a29bdd2a07ff14c0fe2920b1e164cfcb9e908c901e3080f1a62b03c6712df818c07dc781211c5e009e016f091299f49c691f490e1920998a4480f19c24d8671c924cb240afd749fdaf497bf8494b812ff771b1b1712fe93fa4,0x1abab2fd030cbf42fd03f9ecf67a94c2e0c59ecf317acfa22c5932cf6727dd67b3ab46438d2d7a3a709674cb3d9ecf67b3d9ecf674c142659ecf7bb3d9f8c27c013e0534c13365bc01359670c260a2cf67e3b3d9dc2f242f48f938bd217a42f,0xdc6ef09e012f92d8f028bef042a6bdefc6278bdf8dc5ef7705ffcbc4bb82ffe5fc731a34e4e6c05f692c1cf6663366d4dda4a0c9fb55839eabab792c75f3e4bcbd32fc830eabccb57bd2d262ac13f017a55861830ed0bf4396a6d2b402cbc0b,0xa636db6db6db6dbfb7448489134997becfd2c2d7649476e8e8db7e46ce2adb6da46dd1b6910c265b6db6db6da2adfdba3a231cc43090187082ae8dd3291bdfc25097bf84a12e4457b0846f727fc24c6e12f92d8bdc8def7bdef7bdc8dec4237,0x115ac52f52158241f71407dd32581f765745e026b0829f92f613fe9f932b80128909bd7194bd03eea2bdd103eecae8be40928125024a04ff6bf2bf0134a4a72ba69d804fdfe07f09ff95946f6fda4fdbb01e76664766db6db68ab532d629d9,0x8de607fd32781ff03fec59e2a31a4cf260afa040826dc78df94cbe22e19f9483fec460d93b271d8c503fbc46fec99bfbabed1d1b6ff473329b36db6db455a996d972c156db6db6db6dd96a64b19408793796860636d3e08324529cafe4a47b,0xbe06e3c964ece41df6739ce739999991bccc5a6792de4b973fee44756533e2ade3cc5996e38cb223fe31ff18ff891984c807fc983fe4ca03261879307fd9cbc9640bfe20ff931efd03fd364e219193e20b7a02645ec55b3f2fda1cf260ff93,0x9900007b71e2f8f16fb933192d9d9ce6339ce7241006db39972c3cf1f1c9b16e4e7fdc3cf9fcff8d934ab7f7c9cc864c2bb71e4b37673696739ce72411991bccb265841607c326c5993ee10443beee4ff2e37b165fef26ff59c6765da731f93,0x615700f6b80f61287738f0e36362fc6d7b5e9592d82f99fb4802fed2179d725b0023a8b3138900bfb713896bdafa69d800d7b5fb1c8952d99001b3e027800018fb00f6b2dcb6027a80f67c5f73f0d59f32192d00fcf80f601edc78be396e5b,0x2fc56cd4d34d34d34d34c596ff153a9a647482365527b953f01174c7e7e534c38eff4d2ce5947349a6856ca9931cb957fa69032d4d34d34be56a69a695bbdfe9a69f192b8afe98ece25bf17ba509e007b0803d8415cde01325b1e051bde0,0x1d8d807fc29d830f4876c96c31fe158dff259200ddb0023804749f6895ccf7855f4cae874d92d8673ca3ba4d742be65ccbb3a39b4146fe2a9bfbfa6fe60fbfe4a9d8d85afdfde277f64ddfdd637fa6996e993d34d34d2fc14cc29ba643486e,0x2c83b3234e4e1f583eb459e4d8bb1a49c8d334ab01f5a69707d64c3eb661db2618783eb07d6875c987d6c9a49a91e0fac1f5a16b271b0fad0539c6b65fe3710fadfc3eb26691846cbe0e34930fac1f5936d3cb61a37b3c566a4c1f583eb3ace,0x3337ad27ca073f693e2dbe02fad21f2d58cf191e997d14597eb5014cf8df67ed2723f13bf6aed67e0ab5a5c7333b8dc3f7180bee3017cfb91b5371c6fee36a5cfb938861eccb61879393d6030f62c861ee2187930c3d9910c1a39393d6339,0x7614667ed27d12319362d21f3d725b0c13a8b313890096efedc4e25af6be9a760035ed7ec725649e4f59113e982dbe02facf52bac0b6d5927a997b7d30c3b3f0c59fb576f3f674ae4f58e2192b017c9580bea95d62571c1ab1a9b3fa3691626,0x44156895b68ab6da46d23ae02adb6db6db6ededededdbace3caecedb69a6fedb6992db7f6db756ab6db6db6dae773db7639dcf7e7cdc291c90a28dcf8a449c9401e05114a13c589acf8dfe7c519365a2a0af0943b9c7871762fc7b1c89592,0x228a1893bcf113e2913b3f351841444ca70934f84a2cc491c4e26d238913c0f3b84e309d76dfd5e9336aebbcb6066244c95e4f27712df8bdd284f0f3bcf98bcf92d8674ca49a69b42de65fd7846c2097f71e1c6c6c5c4bf897f1223691bcd2e,0x5fb4802fedb487d75c96c03312bffa8b1af6be9a7639360035ed78992145139f1489f92803c0a2294278a2cc49100bfb71226260b1287738f0e2ec5f8e0bd989e3acc96c288da2017f67b52d85fed533317d30c9b2d060a04bf8a29a6ec097f,0x22864ec64be988a1afecf6a5367bfb006a997b7d3019b2d060a007b7f14534d12fe2552d9a29592d80c0619361456])) (by decide+kernel))))
theorem n45q8:L n45T 8 n45d8:=(A (A n45q8_0 n45q8_1) (A n45q8_2 n45q8_3))
set_option maxHeartbeats 0 in
theorem n45e8:894=n45d8.length:=by decide+kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q9:L n45T 9 n45d9:=S n45cfg (nx:=n45x8) n45q8 n45e8 rfl n45d9 (G 1182 n45g_9 (Y n45h_9 1245 2048 [0x20f9b2bef2bee4b44ac4d44cc2ecd1b3070703662ecc9a2cc8f0918bf7d232642325823262b3af23b3b3b3b3466b3d25e4454983dcbcbb325cf49b32f2f2cde6808487d8ac21ffd85821ffd862212115b3cba1b321f5e988dff5f2307fbd7d,0x129c29017370cd2849a0668b9a52d366cd9b0fd5f2767ca39f27e27c2a27ca326a3ca81f9b6f86dc5db93a5b9455b93d5b9444d282b79b6efdb94343b1ca60366c5714d7f36158a4a1f36190a528e6d7cd466d0cd26e9a2fab945ba3351b7,0x1c3bcaab094dd2b62b02ca2c495a7d3f7d6ed6e899673b5bb370ba57855c59058457456858c5815efaddb3469e558ed3cac912beaf793cae2b27c1aa4895f4f8f26270cce95413e0a35a75326eadc99dc7c121af0ca94f61ea4e453f7280278,0x12ea2d43243062e82de2dc31a3043024798a1806195328f72f22d23222fa2f02da3182f82ee2e23122f62ec2e630c2f4c30fc3f98f1261244581907e5a02faf59aca13102a82a67a43087c941f30aa32707242fcfc94912fe21254c2ee12cc,0x9657bcf9c097a9a61a34afbe7299e19b1a51a223cd20d0bbc3d8beccd3bcf24a5338ecd03b33aeccfb0fe196153f2c347e57f8fcb8d2bd17e56395c8bb2d251653ebef0fc3d4b80b60c98c58595514fdcb90b5a6285f532a31c30e164e453f7,0x877766c06bc7006edd87715677241cdfbb36836437a3720ee2743840ee99a37cecdb0d88de0dc0da8d98dd0dbbb9b216d34973ccd4cd4cd4cd4cd0bec87d8e6ec58ad250e1abb35cf5fbbb03ec01766b1ebcd76ffaff61a2d28b0c32cafbe7,0x3f9cd1cb0140143e4ecf89fff59ec7679ca1c91dc3e748f9cc3e74427f4ec05be9d57e19d47a741e9d37a73c739e9db3fe8b1386fb1d02717ebf0f0981ae7ec3606d1fafd81b5fec0206868b43716f72f2c37d0ee334ece28e23b0ee2d2386,0x38e69f573ce38f8bf3c83c23dc3ccacf10f531839f473c1cf83f0cf681eb073d2acf281f189922571d55e3c0cc54251eb09c371ec1df73f8ef3079cd37cf4036b71407449e0e6b1589ff3b4fc4e5a876427fce40ebbf1395701009ff38e3ac,0x19392b22049ff36035e4364160c344c43041440e3fc42c41240c404424410172724c24a8ec43e1727737373fc37ea428166a900c85477c778f2c840f9ab3e845467181868a0c1ae1ad73cfbb196b1f673cf00f938f8f9e0ffcc571cf1ab3de,0x8618788688a8ab7efb878c8c4777e1a9c353872dc5f7bfc6023fc5e2b38af8b750727fd11bf9396c22249ff3fafdcdcc39395808249d00bf3c044a43afd000fe10d109a4e4f08852740afce411210e3f4083f63f443241e41c4063fe42e41a,0x9b125224423d369088f08d09349048ec8e0da4023f0b56c3f31e0955e70f9fa5024f39e64922c92c128bf775df71252bf3014931e7474796fc486465a915fa9c3c4b6b21d4a753875159361868c0da32649eb21d59c716db45eca31222a2d,0x3998e13f3136b0e9ff5f39268b4eb8c5379be809bc46575fcdbe85b59acc55a66c95cadc96f16e25a655b93f63f44b2ca4e2b4ad1b46e3c24a649646c6d24b24fc4f8971956e4e50e492db29208e8baf479472ca35652392315a4b0958ad47c,0x539b29ddd92d7620ddc992d95393b4ecedb4ead6e31e41a9cae78bec7f8c067f8bc16715f16f6cf2dcf31dd45fe62f3f8ca6c4c60bdb4c6ad372bebd66585f3722f396ca6a65b6d31338ecc4d330d91369349329b4d0ad30930135933ab4c8,0xa8a28123429228928027f6f50e50c74973d5368397bf2f2d418de0a857aa0888aa847b060d08ce5ea3dd38b6526ab030a39561c14885d3e0bb428854df51646b5d2850b739b4b83220df9fd7f894418ad9bce54e86d3c325019106ce26d6db,0x5f550af87a9d7a36bd1aa8c6cdbd5111795715395093fb7aa62a52a043aa449c1af19cbebd1b1715f56042bd1b0e55f26fd4dd491ed9d5e8d3d1fbcce14cb79712983a9c87f8a54a401c9be9fbc1dd51a753093014d1d51874a094b9df7d528,0xa362c62c02b56f57e19c9abb1b46f57446058a57c572deaf4ae0ad0b08af02e9e3319cbc5c9c5d0baafa1d629a4dd91d8bad4e4c9feb26d91ada7f5de8fdf5e8d4e63fe55e55adfbd4f9d3c475561559d4c475551daf47d4df3987d549f46a,0x10e5e4b4c675689d2845a6773956691b96916816614fb7acf2ce3a0fde9c97a7297783f60fd83fbd5ab4343fcbe5e57dafeac3b7f540d575efeab1eab6277569aa339319f5934e8400590588777ef3c6756185f593ea339356e39a58e58256c,0x2d64e91875c378ce96f837b25cd90deca02656e8378ae1b07075bc5b85686d1f2bafee57470caedaf3542a2a2a2adfb97973546eefe8b7d78f47d767af178fe2f699c61e32bbd93ebc0743cb5a83dff5d2ad57fbcb916a34e805f864bdf2f07,0x2faecf5e301fc68d77667d781287775da418f2d8798e478bebf22f406cae9636d662b5d6ad5a9b17cdc8bd75d1c9ddbaf7e1ddf1d9d7d6b946d4ba8b9cb90dae656a00ba15af31c26bd7d6d59ebc5f3f8bd865787acaeea4d37d769869687,0xb7efb878c8d47c7e1a9caf0cf098e32510fd8e2ec1fe30281bbe2d19de34e21f0678be81f192e8c87c650232bd81f0574dacd1e42f82f42b6368eeeeeeeee8e8baebbbbb9191af907c2f01b62f72f32ef36bc8bb8a04bd4bc4bbb8b7d78f6,0xdbdbbe1c1d9cf1ce3093fdbe8ecfb023ea80fb0109134c9600934d2a086e266a8dc4cd6234c7d2349698c2ecae6c8d3100895cd11a60591a41e6e6f9f39b4bab227ca056251395e379caadcda3e57638b712b6dbbbbf7365365264b659b29b2,0x2c5dde3934b62ced5cab628c7358c2da740c55daee23c31331156a84c496db3a5d325883b1225418de9c789a589d31f95d25a6313b2b99234c412256bac7b4d234be6e2690e0ed843b0e02ec60e0e0ed0318304d324f2982bb5704c8608606,0xb637e581cfcad1df95f0c494a50ec2f064a0ecce194de4e72aba2653233205bdbb24076672aef23d32231f2e42a232131e774d32738650c48912275a58fefca5294add41b6636506593081a0cad28d241964d18e1892db58d2965dcc656d40e,0x6b90298ce783c36b8c607f1d9d01fc788607d1d6ce55d7d703d583c9e6f0fe94a1e05e4cc81e19ca6f273955d933198196adedd9883c33957811f197996172951997195bb25e4699a0a4a5cf9e9a59511a69652475a59000f395be3f2c427e5,0x1670358ae321acb8ecdccd9c78886ac69c27e3d879871a6fb5303eb52c50af6b33e686c65e8d095a7520834133e63c60f5b4056af15b3f6328669fbebecf4fa4023f3443ecf15aa43f8fdc7b29222acedee5e5d6a11eb45224f9b6f6bc6260f,0x10c363a63817ec1136d34e7ac34c30ffafb6b51fa1f1cd01b03197b35f569d8824d70d541c55e3c783d6d6d5abd26756d84d618e6b5e57efad68d48bc4904d5cd455aa62a535435063f71eca888ab4f7b97978f50af4048df2f1899093c9fcf,0x5dab048ed56166140eac9b3e1d538228737ede5f87317c3780737e828dd1f87315f233400edcdfabe26837036c0731443770737feb727ebc8908dbcda8b98a9cdb8da488a8b7d9a00c36f437cbcbcbcb161cc43ec823760bf4335cf6329b8bf,0x5431d01a82b6027f1e3d719711173c07d6e95c43fde5f4e1da7416fc325efdf54969a4eb843a514e18ee72af32443853832e76f70474983d712ee5f9c97bf3e7620ef7b4f7ac01dcd933b7bef56ac8e4837f2f97959399303ab2551181d5636,0xb5a399d6684eb18cc01d5ab4ee41a750742c78d679672b74e73ead5fab748c735a6f9d13ee74fa472463ae3ee70d347bad4389937572104fe7aff06d71a8e99c75fc5fa13892746a3adf69d7a3ebb3754ad958db9d29c118f1189d11b4ab50e,0x1cbb7283c838efd97747696036b40798ef0ee0b00dbb764a332edc9d265db17a3cccdf6d5432e71e7473390a99676e347338d653ccdf5d76a65a670699a399a5451e5da4c4ef4ed65837077670663e6db51889449dc9a89811b678fe66b859,0x9b65a26966e244cc7632943e8c19e503eb3943e8b0a4e72ac126a3c93c83e51cf87d14367b3d241f76c7d549f73ad6964303ce55f6fcb129f95763f2c1b7e50dfca4c9d87d7726494aa29db5276ff6cf455c0ee92bb4d11df1db9304302780,0xbe8f478ecdf4ab65a3727c87086404647c66d8ad461f0abe3a9e29d22f80d395b0323e3b6bdf1b4c3322f4249b4c6dd2def3b584ccc7352a4ada89e2775db52e297d96af7596aaccac98f6af70f6c88bedf22f3b67d736b6dae4f5c4d2e4c9,0xbf33b856ab0aacfc8e7d5955819e1c9b3eedb26494aa354b2a9c09cf256e3bc668cfad8cc39f52b4f04267ce7c4c78d68ab7ccafa89a3a3a3899545721c4fe7adb1df571bcf95fcc675eb8e6a3d68e0508ef208e9248eedd5aaa23d6d356247,0x5381183041077ef3d274969acebe122a59bede0b34e74d051daf524d4133b94d54182ed48ae86f740749b11a74e4bd3d26f4d304048de9a5a2b1f9e973156d0e976dcf9f9f8d586adfa2b13281e7e72ac97e58a2fca7cdfe39a06bce55e8496,0xba691079ed314cfb50bb3070bd0bad64f13f27d767ae9c595e0cb3bdb74f51d7e475b477ebfda540fafed5d76ddd75ea6eb4fd4c8e0e9d65c374dec84db6e4db2ed5b41f624ded50bbbe9e0c3798941769d0b20abb8342ec193aa7e1dc12d5,0x250fe3168440feff38605dffb865920910fc3ce543c0c3f8b13bcf9e120ab109b1080f8854defe283f287f14842107f7f9e118abd893907cee854bcfd2ebf938fd8e55d255a838742ec99bb0feecdda4973e72a3309cf25483b6aaed6ebb67c,0x2d5bf9f6446db79899492099aba1db6887c3a3b890eda9961bccb238a2822752d622bf44da63190e8ca262184964da072d6b3687b511ddaca22d5abf022b14dbe366df21d193a89b45dab578c6db6d5732e89dd34c9ce52e2de86e2449b65a5,0x5c09c01919b6e0628534ded84d60c10db3f07a1a544e07a2e65c6610ebfbc3e28a50ea75cc6b21e99432cc1f3e95190f42c66d690f72261f99659f5d77e27d631b47c9513ebae770faf0ebaebccd75d775c7c8c8e2683d1978de2259c2a6db1,0xbbb2ea6f74a7699794b4efd3969df4d304d322a9df3a1a133275afbc523b8a2b22a0153c4f64ca8c724bb3ed434cc200bf374b3bdadba7bcebf40b9393f3474747c94b67da05197925ebf2bbc736db7ed748749a22a1d66037a769eca18b5,0x59f8a5b3bb6eeee46471b41f8cccfcdb2ed5c69f718639be46606db7231529441435a3093eeeef04d39d8327a78d2a79c112cc8a341d0eac184ea50d80bbbdfbd6b1d8305fc379f03a4b4da75f21db78ce766aa0c179ca4eaa333b5ee4a4896,0x1fd7c129a261de175b7ba73a07a6cd005103d382e3c05c731a6fdbc388e6e662cded6cc14b78f78d00b9a843ccb3e1f9fc6e33c357324c87e2796575e141b448438cc237e1f8590dad83eb5cfaebbfa3efe4c73e28d8fd639b47caec7c7187,0x72bbd03675d9c52c9b77e6d57b2ea02004d51c42001e2d5c81cff38002e0f192ccb7431729541535c30636d0526069e33df8d03d3027cdd303d34f40327d3852c6a2521d47042455df2fab540e340d54dc75f31d03d37c0a36a6f3d8d3ac8d8,0x3d62a1f4a6aa9a5ea11b7b7f7ecec236bb5f24ac89a77a47c1d3aa1b89133586f4c9712934d2a6c6e24489f33527373996100100fe393f7343c73c99364403fc717373fc0bbf1002ca6d6c9cfcc0e5fd9cff3e48e0fd641b7cec94e64401773,0xd7bebb57fe7e55b5a63ea98a16da3bebaf0e2df5d75d2e32bb75f0eef36cbb572a7c8c8fdd988e12339c31921b6ee63052e82c6bc7db9aac28a2c765a4befdc8f61ed3d912d30b535865053f7ed10238bba146851a697fc45fe8de9927d007b,0x3e70ff7026f3444cc2275f36b0010f956d6a0fb26285f9c9765f51787e577aa6f0e7ccecb2f2994b46de01bafcbab230fc5ab9643e57dd990e1a341c39929b6f063253082e6be60e6da11fc2fa2d3f8aecf95f74f8caebc2e37873e68859842,0x129fbad57e7dc071bd62a9f59f5f80d2427e451eb1eb8594f6129eb4ed2373f5f44ae89c77c47c1e3ac22cd4424808c89397398619591ec3ad38a3888d2710fc38906f26345328306c06105be7be6868794d1721f8b9a9e1f865648b0f5f3,0x3f862faf50c5869f49f849849ce722d0bd0c1865648b0eb511a393fa15b4244246440cc50b2cc])) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n45e9:49=n45d9.length:=by decide+kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45q10:L n45T 10 n45d10:=S n45cfg (nx:=n45x9) n45q9 n45e9 rfl n45d10 (U 512 56 [0x248e9e04964a299450248800049849e974297cae9141024869c049a49a953f99caa8f3e994ba893d024829a049c496933c9bca68d3b9b4b6873a9acc68139,0x2492a004]) (by decide+kernel)
set_option maxHeartbeats 0 in
theorem n45L:Lo n45R n45T 11:=hh4 n45B n45q10 (by decide+kernel)
def U0:=0xa0e000c0a4e7f4c
theorem B0 : baseOK U0 n45R [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,1,17),(5,6,38)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n45R U0 11 := hh60 (show hh23 true n45R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xca8642) n45B n45L (by decide +kernel))

def raw : Nat:=17722227431943798963
def wit : Circuit:=⟨[⟨.or,[0,5]⟩,⟨.or,[4,5]⟩,⟨.and,[2,6]⟩,⟨.and,[0,4]⟩,⟨.or,[1,9]⟩,⟨.and,[3,7]⟩,⟨.or,[3,10]⟩,⟨.not,[11]⟩,⟨.or,[9,13]⟩,⟨.and,[8,10]⟩,⟨.and,[12,14]⟩,⟨.not,[16]⟩,⟨.or,[15,17]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 := ⟨wit,legal,by decide,hh73 legal (by decide +kernel)⟩
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=2) (p2:=26) (p3:=27) (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128909__k13_aux

theorem PEqualNP.Outside.V_meta_128909__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17722227431943798963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17722227431943798963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128909__k13_aux.upper, PEqualNP.Outside.V_meta_128909__k13_aux.lower⟩
