import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132928__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero:Sig:=0
def one:Sig:=BitVec.allOnes 64
def neg (a:Sig):Sig := ~~~a
def bin (d:Nat) (a b:Sig):Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a:Sig):Prop:=a ≠ zero ∧ a ≠ one
def allowed (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem hh8 {u d} (h:allowed u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h:allowed u d) (a b:Sig):bin d a b = bin (flipOp d) b a:=by
  rcases hh8 h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hh7c {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases hh8 h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (target:Sig):Nat → Finset Sig → Prop
  | 0,S=>S = {target} ∧ proper target
  | k + 1,S => ∃ (U:Finset Sig) (a b:Sig) (d:Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target:Sig} (hp:proper target):Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
    (ha:proper a) (hb:proper b) (hab:a ≠ b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target:Sig} {motive:∀ (k:Nat) (S:Finset Sig),Live u target k S → Prop}
    (stop:∀ (hp:proper target),motive 0 {target} (Live.stop hp))
    (binary:∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
      (ha:proper a) (hb:proper b) (hab:a ≠ b)
      (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset Sig} (h:Live u target k S):motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma hh3e {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hh80 {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
private lemma bit_zero (i):bit i zero = false:=by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i):bit i one = true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a:Sig):bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b:Sig):bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b:Sig} (h:∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u && bit 0 a then neg a else a
theorem hh82 (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh74 {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem hh75 {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact hh74 h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem hh21 (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh83 (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,hh21,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute:List Gate → List Sig → List Sig
  | [],w=>w
  | g :: gs,w=>execute gs (w ++ [gv w g])
def hha (w:List Sig) (v:Sig):Prop:=v ∈ w ∨ ¬proper v
def Repr (u:Bool) (w:List Sig) (v:Sig):Prop:=hha w (nrm u v)
private lemma bin_laws (a:Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws:neg zero = one ∧ neg one = zero:=by decide
private lemma hh2c {w:List Sig} {a:Sig} (h:hha w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d:Nat) (hd:allowed u d) (ha:hha w a) (hb:hha w b)
    (no:u = true → a ≠ one ∧ b ≠ one) :
    hha w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz:hha w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:hha w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he:a = b
  · subst b
    left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases hh2c ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases hh2c hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem hh40 (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem hh63 {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh82] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh83 d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh40 a,hh40 b⟩)
theorem hh1e {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=hh75 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact hh1e (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h:Repr true w a):Repr true w (neg a):=by
  unfold Repr
  rwa [nrm_neg]
def isNot (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gate_rep (u:Bool) (w:List Sig) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))):=by
    have unit (v:Sig):prime d v (if d then zero else one) = v:=by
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
          exact hh63 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact hh1e (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma hh64 {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
    (hz:hha w z ∨ (c = 1 ∧ witness u w z)) (sub:∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=hh3e h z hm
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
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs:List Gate) (w:List Sig)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,isNot g = false)
    (hp:proper target) (hout:target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep':hha (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=hh64 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w:List Sig) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
private lemma run_bit (i) (g:Gate) (w:List Sig)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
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
private lemma hh5b (gs:List Gate) (i) (w:List Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R:Type):=R → Bool
def inv {R} (a:Wire R):Wire R:=fun r => !(a r)
def combine {R} (isOr:Bool) (a b:Wire R):Wire R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def comb {R} (d:Nat) (a b:Wire R):Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a:Wire R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def cost {R} (a:Wire R):Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs:List (Wire R)):Nat:=(xs.map cost).sum
def hh2 {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,hh2 u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ hh2 u bank a ∧
      hh2 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:hh2 u bank a) (hb:hh2 u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:hh2 u bank a)
      (hb:hh2 u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h:Reach u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h; exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def kept {α:Type} (save:Bool) (x:α) (xs:List α):=if save then x :: xs else xs
def Run {R} (u:Bool) (goal:Wire R):Nat → List (Wire R) → Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:Wire R) (rest:List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:Wire R}:Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:Wire R} {s:Nat} {xs zs:List (Wire R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:Wire R} {s:Nat} {a b:Wire R} {rest:List (Wire R)} (op:Nat) (hd:allowed u op) (ka kb:Bool)
    (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))):Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:Wire R} {motive:∀ s ws,Run u goal s ws → Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two:∀ {s a b rest} (op:Nat) (hd:allowed u op) (ka kb:Bool) (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem hh27 {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh60 {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem hh19 {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh19 h,hh19⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh18 {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:hh2 u bank a):hh2 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh19 h))
  · exact Or.inl h
theorem hh4d {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh4f {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:hh2 u bank a) (hb:hh2 u bank b):hh2 u bank (combine op a b):=by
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
theorem hhf {R u} {bank v} (w:Wire R) (h:hh2 u bank v):hh2 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh6f {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:hh2 u bank a) (hb:hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (combine op a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a ∨ Constant b
  · refine ⟨p,bank,hp,hh4f op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,hh4d op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca:¬Constant a:=fun h=>c (Or.inl h)
    have cb:¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhf _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh4e {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:hh2 u bank a) (hb:hh2 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh2 u bank x ∧ hh2 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh18 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh18 hu ha,hb,cost_inv a,rfl⟩
theorem hh68 {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:hh2 u bank a) (hb:hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (comb d a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4e hd ha hb
  rw [e,← cx,← cy]
  exact hh6f roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh3d {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh2 u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh68 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh60 a (kept kb b rest) ka
    have hlen' := hh60 b rest kb
    rw [hh27] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh27,hh27]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh13 (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh1f (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact hh13 (observe v) ⟨j,hj⟩
theorem hh54 (f:Wire Row):observe (table f) = f:=by funext r; exact hh13 f r
theorem obs_neg (a:Sig):observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma hh1b (a b:Sig) (U:Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha:j = a then Or.inl ha else if hb:j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha:j = a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb:j = b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem list_run {u} {T:Sig} {k S} (h:Live u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (observe T) k (v.map observe):=by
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
    have er:rest.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:rest.Nodup:=Finset.nodup_toList _
    have bm:=kept_nd kb b rest hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,kept]; rw [h]; exact ar
      · dsimp only [mid,kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd:=kept_nd ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      exact hh1b a b U
    have hf:bin d a b ∉ tail:=fun hz =>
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
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha':j = a then Or.inl ha' else if hb':j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem hh85 (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← hh1f (neg (table f)),obs_neg,hh54]
theorem hh6c (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [hh13,hh21,hh13,hh13]; cases d <;> rfl
theorem hh1c {u} {bank:List (Wire Row)} {a} (h:hh2 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh1e
    cases b
    · exact Or.inl (bit_ext fun i=>(hh13 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh13 _ i).trans (bit_one i).symm)
  · have:=hh85 a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem hh49 {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hh6c] at sub
    have rep:=hh63 d (hh1c ha) (hh1c hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh64 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def hhc (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all hhc = true):w.map (nrm u) = w:=by
  have e:w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [hhc,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem hh76 {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:hhc T = true) (nR:roots.all hhc = true)
    (h:Reach u (roots.map observe) p bank) (hit:hh2 u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1c hit
  rw [hh1f] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [hhc,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh49 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,hh1f,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem hh14 {u T k S} (h:Live u T k S) {r s:Row}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem hh36 {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated:∀ v ∈ roots,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=hh14 h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh28 {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (observe T) → L ≤ p
def hh6 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh44 (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh33 {u roots T L} (hp:proper T) (nT:hhc T = true) (nR:roots.all hhc = true)
    (essential:∀ a ∈ roots,hh44 T roots a)
    (noRun:hh6 u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh76 hp nT nR h ha
  have he:roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact hh36 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem hh1a {v:Sig} (hv:proper v):¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply hh1e
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):Sig:=BitVec.ofNat 64 a
def full:Nat:=18446744073709551615
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p:Nat):tbF w p = w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def tbMask (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
def xN:Nat → Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r:Row) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i:Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i:Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i:Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem hh23 (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
  unfold tbMask
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b:Nat):W (nb o a b) = bin o (W a) (W b):=by
  apply bit_ext; intro r; rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0:o = 0
  · subst h0; exact tb_land a b _
  by_cases h1:o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u:Bool) (o:Nat) (h : (u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full:W full = one:=by
  apply bit_ext; intro r; rw [bit_W,bit_one]; revert r; decide +kernel
theorem W_inj {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R:List Nat):List Sig:=R.map fun i=>W (xN i)
def LowN (u:Bool) (R:List Nat) (T L:Nat):Prop:=Lower u (rootsW R) (W T) L
def baseOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ hhc (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all hhc = true ∧
  (∀ a ∈ rootsW R,hh44 (W T) (rootsW R) a) ∧ proper (W T)
theorem hh20 {T R E} (h:baseOK T R E = true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,hh44 (W T) (rootsW R) a:=by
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
  · have:bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [hhc,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [hhc,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:hh6 u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=hh20 hB
  exact hh33 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh5e {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh7b {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      hh6 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh6 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=hh3e tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,hh5e (hn.erase _) b,hh5e hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact hh1b a b U
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases hkb:kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc:=hh80 tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem hh50 (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem hh71 (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem hh72 {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh7f {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [hh50,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,hh71]
def nth:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>nth xs n
theorem nth_mem:∀ {l:List α} {n:Nat} {x:α},nth l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (nth_mem h)
def asc:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && asc (y :: l)
theorem asc_ok {l:List Nat} (h:asc l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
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
theorem hh79 {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
theorem hh6e (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem hh4c {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma hh10 {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem hh5 {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh4 {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem hh55 {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (hh4 rows) = kept k (hh4 rows a) (ws.map (hh4 rows)):=by cases k <;> rfl
theorem hh2d {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    hh4 rows (comb d a b) = comb d (hh4 rows a) (hh4 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh5c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (hh4 rows goal) s (ws.map (hh4 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh55,hh2d] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (hh4 rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (hh4 rows)))
    (hl:∀ q bs,Reach u roots q bs → hh2 u bs (hh4 rows goal) → L ≤ q) :
    L + mass (ws.map (hh4 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3d nc (hh5c rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh2e (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh2 u (roots.map observe) (hh4 f (observe a))) ∧
    ¬Constant (hh4 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (sumc d l)
def mkPool (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=hh4 f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,hh2 u bank (RF f v)
theorem rf_apply (f:Row → Row) (v:Nat) (r:Row):RF f v r = v.testBit (f r).val:=bit_W _ _
theorem rf_land {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r; have h:=dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f:Row → Row}:RF f 0 = fun _=>false:=by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r; exact dom r
theorem rf_xor {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = inv (RF f m):=by
  funext r; have h:=dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ cost (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:Constant (RF f v):=by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v = true):hh2 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh18 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:hh2 u bank (RF f a)) (hb:hh2 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh2 u next (RF f (nb o a b)) ∧ ∀ v,hh2 u bank v → hh2 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2d]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4e (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):hh2 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh81 {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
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
def cutNorm (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  bif u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cutNorm u d m)
def cutRest (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    bif Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else bif avD u d P m then cutRest u d P vs acc
    else none
def keepC (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def cutEval (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:CutV):Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0 || Nat.beq ma c.1
    bif ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0 || Nat.beq mb c.1
    bif kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0 || Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    bif cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    hh2 u bank (RF f v):=by
  have hp : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av; dsimp only; rw [hc,Bool.true_or])
  · have hm:cutNorm u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    cases hn:u && Nat.blt (Nat.xor d (Nat.land v d)) (Nat.land v d)
    · rw [hn,Bool.cond_false] at got
      exact got
    · rw [hn,Bool.cond_true,rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=hh18 hn.1 got
      rwa [inv_inv'] at out
theorem hh31 {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,hh2 u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h=>by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cutRest at h; dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.cond_false] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.cond_false] at h; cases h
      · simp only [ha,Bool.cond_true] at h
        obtain ⟨ih1,ih2⟩:=hh31 dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,Bool.cond_true] at h
      obtain ⟨ih1,ih2⟩:=hh31 dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (l:List Nat) :
    sumc d l ≤ mass (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,hh27]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh5f {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row → Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (hh4 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh4 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → c.2.1 ≤ p
theorem hh7a {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=hh31 dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.cond_false] at h
    have hkb:kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.cond_false] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b):=by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a:=by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh2 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh2 u bank v → hh2 u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.cond_false,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,Bool.cond_true,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh4 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh2 u bank' v:=by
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
    have bound:=hh3c f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,hh27] at bound
    have m1:=hh5f dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=hh5f dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem hh5a {u d} {f:Row → Row} {bank P} (dom:∀ r,bit (f r) (W d) = true)
    (hP:PS u f bank P):PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  cases hn:u && Nat.blt (Nat.xor d x) x
  · exact hP x hx
  · rw [Bool.cond_true,rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact hh18 hn.1 (hP x hx)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,hh2e u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true):∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=hh81 q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh5a dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem hhe (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=hh13 _ _
theorem hh77 (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [hhe,bit_bin]
theorem hh78 (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [hhe,hhe,hr] at he
  exact he
theorem hh37 (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhe f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhe f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh69 {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh78 f onto
  obtain ⟨fz,fo⟩:=hh37 f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh77] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def swapN (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def hh67 (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem hh38:∀ (i:Fin 5) (r:Row),hh67 i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold hh67; decide +kernel
theorem swap_ok (i:Nat) (hi:i < 5) (v:Nat):W (swapN i v) = rename (sig i) (W v):=by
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
  rcases (hh38 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd:decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3]; simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd:decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3]; simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def permN (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>swapN i v) v
theorem hh62:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=hh62 l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [hhe,hhe,(hh38 ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh73 {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
    (h:hh6 u (W T) k ((s.map (permN l)).map W).toFinset):hh6 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:hh6 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh6 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':hh6 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2:permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(hh38 ⟨i,hi⟩ r).2⟩
      have r2:=hh69 run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)):=by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def only (l:List Nat) (p n a:Nat):Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q:KwD):KwM :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwOK (T:Nat) (q:KwD):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
theorem hh24 (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0 = false ∨ y.testBit 0 = false:=by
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
      have hmod_x:x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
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
theorem hh45 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem hh22 {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh16 (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=hh45 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem hh42 {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem hh57 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem hh43 {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← hh57 hv]
  rw [hh16,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem hh11 {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq:m = 2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq; intro idx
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
def mkRep (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem hh34 (N:Nat):∀ (m x:Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=hh34 N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem hh35 (N:Nat):∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x:=by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge:¬ (Nat.succ i' * N + j < N):=by
        have h1:N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact hh35 N m x hx i' j (by omega) hj
def packU (blkM pow2N:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w:Nat):∀ P:List Nat,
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
theorem packU_tb (N w:Nat):∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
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
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub:i' * N + N + j - N = i' * N + j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem hh2a (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh2a w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh23]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem hh41 (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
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
      exact hh41 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem hh47 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov:∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    hh6 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=hh11 hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j = idx:=by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0:∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=hh28 run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=hh14 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def hh26:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (hh26 fuel mid (xs.take mid)) (hh26 fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=hh26 16 l.length l
def get16:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem hh2b {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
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
theorem hh48 (xs:List α) (fuel n:Nat):Index.flatten (hh26 fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [hh26]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List CutV:=t.1
def Tabs.kws (t:Tabs):List KwD:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:Index CutV) (_kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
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
def suffOr:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match suffOr ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def chkBr (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (prefWs bsWs:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => bif hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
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
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (bif Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    bif Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def goAK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=packU blkM pow2N w PM
  let vw:=Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def hh25 (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => hh25 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def hh56 (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:hh56 T t = true):TabsP u R T t:=by
  simp only [hh56,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hh70 {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ s ∈ next,hh6 u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
    | none=>rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1:get16 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1,hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen,hall0⟩:=hi
        have hall:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0; exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
        have hlt5:∀ j ∈ l,j < 5:=by
          simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
        rw [← hh50]
        apply hh73 l hsym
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
          have hgen:∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _; exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,hh62 l hlt5 he⟩
          exact hgen _ (hh7f nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ hh2b hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact hh7a (ht.1 q (hct ▸ hh2b hg)) ho4 nk hi
def WInv (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem hh51 (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem hh9 {u P Q m1 m2 l1 l2} (h1:KMaskCov u P Q m1 l1) (h2:KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem hh12 {u P Q x} (hx:WInv u P Q x):KMaskCov u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem wInv_mk (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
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
  have huw:uw < 2 ^ (M * N):=packU_lt N w P
  have hvw:vw < 2 ^ (M * N):=hh34 N M (packVraw w (Q.map (Nat.pow 2))) (hh2a w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall]; exact hh42
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [hh35 N M (packVraw w (Q.map (Nat.pow 2))) (hh2a w Q) i j hi hj,hh41 w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,hh43 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem hh66 (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh51 u P Q
  | x :: xs,hxs=>by
    have ih:=hh66 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=hh12 (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs:suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact hh9 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using hh9 hx ih
theorem hh52 {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
theorem kz_cov {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ hh42
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,hh43 hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem kidW_append_fin (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.cond_false] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hh70 ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact hh47 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem hh58 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka:KMaskCov u t.mts t.xts kaM [a]) (hkb:KMaskCov u t.mts t.xts kbM [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:hhb u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub:W z ∈ (a :: b :: (prefWs ++ bsWs)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases hh72 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold hhb at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=ct
  set kwms:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor kRest kz
  cases h1:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (hh9 hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) (hh9 hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem hh6a {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    hh6 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    hh58 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (hh12 ha) (hh12 hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (bif Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hr0
          have hkz:=hh52 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hpk
          have hkz:=hh52 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (bif Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (bif Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (bif Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh22 ua ub _ ha.1) (@hh22 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh22 ub ua _ hb.1) (@hh22 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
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
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=hh66 u P Q tl htl
      unfold goBK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:KMaskCov u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR:=hh9 hkP hsf_cov
        cases hpk_eq:pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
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
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ z ∈ tl,WInv u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none=>rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh6 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=hh20 hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,Bool.cond_true] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.cond_false] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh79 ha
    have lt:=(asc_ok ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:winfo.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo:∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply hh7b ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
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
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc]; exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo':goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (hh51 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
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
      exact hh6a ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=hh7c hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh32 {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    hh25 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh25 at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact hh32 hB ht hct hnx hn ss hs' hl st hst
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
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem hh3 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem hh3b {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx:Index (List Nat)}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl = next.length) (hnx : (Index.flatten nx) = next)
    (h:hh25 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact hh32 hB ht ecuts hnx hI Wpart hs h
def fOf (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T:Nat):Nat:=if T.testBit 0 then T ^^^ full else T
def hh7:List Sig:=rootsW [0,1,2,3,4,5]
def sample (r:Row) (i:Fin 6):Bool:=bit r (hh7.getD i.val zero)
theorem theList:List.ofFn (fun i:Fin 6=>hh7.getD i.val zero) = hh7:=rfl
theorem sampled (r:Row):List.ofFn (sample r) = hh7.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
theorem ti_row:∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb:∀ (k:Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem hh65 (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh84 (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (hh65 r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh84]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates hh7).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,hh5b _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh5d (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh65]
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
  have c0:a0 ≤ 1:=by cases b0 <;> decide
  have c1:a1 ≤ 1:=by cases b1 <;> decide
  have c2:a2 ≤ 1:=by cases b2 <;> decide
  have c3:a3 ≤ 1:=by cases b3 <;> decide
  have c4:a4 ≤ 1:=by cases b4 <;> decide
  have c5:a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem hh6b (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [hh5d]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh6d {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates hh7).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates hh7).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← hh6b x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh20 hB
  have goalEq : (execute C.gates hh7).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r:Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm:nrm u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0]; exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ full:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr:full.testBit r.val = true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates hh7) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates hh7 legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold hh7 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq:S = hh7.toFinset:=by
    ext a; constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact hh36 run hh7 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E = true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k hh7.toFinset:=by
  intro k small run
  have nd:hh7.Nodup:=(hh20 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh3d (hh1a (hh20 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh7d (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem hh17 (gs:List Gate) (hgs:∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (hlen:a.length = b.length) (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact hh7d g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs:List Gate)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno:∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma hh3a (gs:List Gate) (h:gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:isNot g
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
      have hz0:gs.countP isNot = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma hh30 (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma hh2f (p q:Nat) (hle:p &&& q = p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma hh53 {wa wb:List Bool} {va vb:Bool} (hlen:wa.length = wb.length)
    (hle:∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma hh1d (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
    (hle:∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false = true:=by cases hq:wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma hh59 (gs:List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem hh39 {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
    (hnm:nm2OK T p0 p1 p2 p3 = true)
    (hB:baseOK Tp [0,1,2,3,4,5] E = true)
    (hf:LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP isNot:=by
    by_contra hlt2
    have hle1:C.gates.countP isNot ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno:∀ g ∈ C.gates,isNot g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        hh17 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh2f p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=hh3a C.gates h1
      have lgpre:∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost:∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit:∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01:∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh2f p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh2f p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh2f p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [hh30,hh30]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [hh30,hh30]; simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=hh1d g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=hh1d g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=hh53 l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply hh17 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=hh1d g hgop hpre01 hv1
        have hstep01:=hh53 l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply hh17 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=hh59 C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def hh7e (base width:Nat) (words:List Nat):List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def hh3f (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b:baseOK G R' E' = true) (lo:LowN true R' G k)
    (h:hh3f R T R' G d vs m fl = true):hh2e true R T (d,k,vs,fl):=by
  have bp:=hh20 b
  simp only [hh3f,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:Row):bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs:∀ a ∈ rootsW R,hh2 true ((rootsW R').map observe) (hh4 f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=mapCode m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = mapValue c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [bit_W]
      exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad; cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:hh2 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:hh4 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp:tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact hh18 rfl av
  have e:hh4 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
def U (b n:Nat) (ws:List Nat):List Nat:=hh7e b n ws
abbrev PackedIx:=Nat × Nat × Nat × Index Nat
def WX (len b n:Nat) (ws:List Nat):PackedIx :=
  (len,Nat.log2 b,n,toC16 ws)
def hh61 (dict:PackedIx) (i:Nat):Option Nat :=
  let (len,bits,width,words):=dict
  bif Nat.blt i len then
    (get16 words (Nat.div i width)).map fun word =>
      Nat.land (Nat.shiftRight word (Nat.mul bits (Nat.mod i width))) (Nat.sub (Nat.shiftLeft 1 bits) 1)
  else none
def hh15 (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n:Nat) (ws:List Nat):List (Nat × List (Nat × Nat × Nat)) :=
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
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map hh15
    (Nat.div head 8,gates) :: JC base fuel (Nat.div rest (Nat.pow 256 count))
def wireRows (dict:PackedIx) (bound:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    bif Nat.blt x bound then wireRows dict bound xs ((hh61 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:PackedIx) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=hh6e true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=hh4c hd he
def hh29:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (hh29 l) (hh29 r)
theorem hh4b (xs:Index α) : (hh29 xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact hh48 xs 16 xs.length
    | inr n=>simp only [hh29,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:hh25 true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms (hh29 nx) d hs = true) :
    L T (k + 1) d :=
  hh3b hs hc hp hn ((hh4b nx).trans hx) h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value:Nat):Code := .node (some value) .nil .nil
abbrev J (left right:Code):Code := .node none left right
def hh46:Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.shiftRight w 1
    bif Nat.beq (Nat.land w 1) 0 then
      match xs with
      | x :: more=>hh46 fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>hh46 fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):Code :=
  hh46 len shape (U b n ws) []
def readCode:Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    bif Nat.beq (Nat.land w 1) 0 then readCode l (Nat.shiftRight w 1) else readCode r (Nat.shiftRight w 1)
def hh4a (tree:Code) (escape bits mask:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    bif Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      bif Nat.beq v escape then Nat.land rest mask :: hh4a tree escape bits mask fuel (Nat.shiftRight rest bits)
      else v :: hh4a tree escape bits mask fuel rest
def Y (tree:Code) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (hh4a tree escape (Nat.log2 b) (Nat.sub b 1) 512)
def G (base:Nat) (pairs:Nat × PackedIx) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    bif Nat.blt h base then [h]
    else match hh61 pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
abbrev hh0 R T (ss:List SliceD) := ∀ s ∈ ss,hh2e true R T s
theorem zNil {R T}:hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:hh2e true R T s) (hs:hh0 R T ss) :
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
abbrev Bp T R E:=baseOK T R E = true
abbrev Lo R T k:=LowN true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def cutIndex (z:List SliceD):Index (Nat × List (Nat × Nat × Nat)) → Index CutV
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCut true z))
  | .node (.inr k) l r=>Index.branch k (cutIndex z l) (cutIndex z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem hh1 (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 303 18446744073709551616 32 [0xc0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a040404040404040400ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00c000ff00ff00ff004400ff00ff00ff000000fc00fc00fcfcfc00f000f000f0f0f000f000f000f0ccfc00f000f000f030f000f000f000f000f000cc00cc00ccf0fc00cc00cc00cccccc00cc00cc00cc88cc00cc00cc00cc0ccc00cc00cc00cc00cc00aa00aa00aa00aa0044004400440044000000000000fff0000000000000ffcc000000000000ff44000000000000ff00000000000000fcfc000000000000f4f4000000000000f0f0000000000000cccc000000000000cc0000000000000044440000000000003300,0x333333333333303033333333333330003333333333330000333033303330fff03330333033303330330033003300ffcc330033003300ff00330033003300f3f03300330033003300323232323232323230ff30ff30ff303030fc30fc30fc30fc30f030f030f030f0303030303030ff30303030303030fcfc303030303030f0f030303030303030302a2a2a2a2a2a2a2a22222222222222220fff0fff0fff0ccc0fff0fff0fff00f00fff0fff0fff00000fcf0fcf0fcf00cc0fcf0fcf0fcf00000f0f0f0f0f0f00000f000f000f00ff000f000f000f000f000cff0cff0cff0c0c0cfc0cfc0cfc0cfc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0ccccc,0x45454545454544444544454445444544445544554455444444544454445444544444444444445544444444444444545444444444444444444444444444444400444444444444404044444444444440004444444444440000440044004400ff00440044004400440040f040f040f040f04044404440444044404040404040f0f040404040404040403f3f3f3f3f3f3f003f3f3f3f3f3f30303f3f3f3f3f3f0c0c3f3f3f3f3f3f00003f333f333f330f003f0f3f0f3f0f33003f0c3f0c3f0c3f0c3f003f003f003f003f003f003f000f0033ff33ff33ff30f033ff33ff33ff00cc33ff33ff33ff000033f333f333f300f0333333333333cccc3333333333333300,0xa8a8a8a8a8a8a8a8a888a888a888a888a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a08c8c8c8c8c8c0c0c8c888c888c888c8888aa88aa88aa88aa8888888888888ccc8888888888888c8c88888888888888887777777777777700777777777777740077777777777770007777777777774400555555555555550055555555555550505555555555555000555555555555444455555555555544005555555555554040554455445544554455445544554454445544554455444444545454545454545454545454545444445444544454445454544454445444544450505050505050504f444f444f444f444f004f004f004f004c4c4c4c4c4c4c4c,0xc0c0c0c0c0c0f0f0c0c0c0c0c0c0ccccc0c0c0c0c0c0c0c0c000c000c000f0f0c000c000c000c000bfaabfaabfaabfaabfaabfaabfaaafaabf88bf88bf88bf88bf00bf00bf00bf00bbffbbffbbff0000bbbbbbbbbbbbbbaabbbbbbbbbbbbbb00bbbbbbbbbbbbbababbbbbbbbbbbbbaaabbbbbbbbbbbbb0b0bbbbbbbbbbbbb000bbbbbbbbbbbbaaaabbbbbbbbbbbb8800bbbbbbbbbbbb0000bbbabbbabbbabbbabbaabbaabbaabbaabb00bb00bb00ff00bb00bb00bb00bb00babababababababab0f0b0f0b0f0b0f0b0b0b0b0b0b0f0f0b0b0b0b0b0b0b0b0afaaafaaafaaafaaaaaaaaaaaaaabbaaaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aa88aa88aa88aa88,0xcfcccfcccfcccfcccfcccfcccfcc0f00cf0fcf0fcf0fcc00cf00cf00cf00cf00ccffccffccffccccccffccffccffcc00ccffccffccffc0f0ccffccffccff0000ccfcccfcccfcccfcccfcccfcccfc00f0cceecceecceecceeccccccccccccffccccccccccccccfcfccccccccccccccccccccccccccccccc00ccccccccccccc0c0ccccccccccccc000cccccccccccc0c0ccccccccccccc00cccccccccccccc0000ccc0ccc0ccc0fff0ccc0ccc0ccc0ccc0cc0ccc0ccc0ccc0ccc00cc00cc00ff00cc00cc00cc00fcf0cc00cc00cc00cccccc00cc00cc00cc00c0ffc0ffc0ffc0c0c0ffc0ffc0ffc000c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0c0c0c0c0c0ffc0,0xf333f333f333f000f300f300f300f300f2f2f2f2f2f2f2f2f0fff0fff0fff0f0f0fcf0fcf0fcf0fcf0f4f0f4f0f4f0f4f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0b0b0f0f0f0f0f0f04040f0f0f0f0f0f03030f0f0f0f0f0f000f0f0f0f0f0f0f00000f0c0f0c0f0c0ffccf0c0f0c0f0c0f0c0f0b0f0b0f0b0f0b0f040f040f040f040f030f030f030f030f000f000f000ff00f000f000f000fcccf000f000f000f0f0f000f000f000f030f000f000f000f000eeeeeeeeeeeeeeeeeeeceeeceeeceeecececececececececeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdccfcfcfcfcfcfcf00cfcfcfcfcfcfcccc,0xff0cff0cff0c0c0cff00ff00ff00ffccff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00ccccff00ff00ff00cc00ff00ff00ff00c000ff00ff00ff00bb00ff00ff00ff004400ff00ff00ff004000ff00ff00ff003300ff00ff00ff000f00ff00ff00ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcccccfcf0fcf0fcf0fcf0fcccfcccfcccfcfcfcccfcccfcccfcccfcccfcccfcccf000fc30fc30fc30fc30fc00fc00fc00fcfcfc00fc00fc00fc00fbfbfbfbfbfbf0f0fb00fb00fb00fb00fafafafafafafafaf4f4f4f4f4f4f4f4f400f400f400f400f3fff3fff3fff0f0f3f3f3f3f3f3f0f0f3f0f3f0f3f0f3f0f3c0f3c0f3c0f3c0f333f333f333f030,0xffffffffffff3030ffffffffffff0f00ffffffffffff0c0cffffffffffff0404ffffffffffff00f0ffffffffffff00ccffffffffffff0044ffffffffffff0000fffffffffc00fc00fffffffff400f400fffffffff000f000ffffffffcc00cc00ffffffff44004400ffffffff00000000fffff000fffff000ffffcc00ffffcc00ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffccffccffccfcccffccffccffccf0c0ffccffccffccccccffccffccffcc3300ffccffccffcc0f0cffc0ffc0ffc0fff0ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0ff44ff44ff44ff44ff33ff33ff33f030ff33ff33ff33cc00ff30ff30ff303030ff0fff0fff0fcc0c,0xffffffffffffff00fffffffffffffc00fffffffffffff400fffffffffffff0f0fffffffffffff030fffffffffffff000ffffffffffffccccffffffffffffcc00ffffffffffffc0c0ffffffffffffbb00ffffffffffffb0b0ffffffffffff4444ffffffffffff4400ffffffffffff4040ffffffffffff3300]
def n0T:=0x3e3e3e3e3e3e3e3e
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 5 3 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w:Code:=K 15 0x7914 512 455 [0x6eb1d041d593667f2f]
def n0d1:=F Wd 303 ((U 256 64 [0xddb2]).take 2)
def n0x1:=(B n0d1)
def n0d2:=F Wd 303 (Y n0w 319 512 [0xce893])
def n0x2:=(B n0d2)
def n0d3:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1:L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3:L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh5 n0B q3 (by decide +kernel)
def n1T:=0xffe0ffe0ffe0ffe
def n1R:List Nat:=[0,1,2,3]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n1Z:List SliceD:=n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:hh0 n1R n1T n1Z :=
  (show hh0 n1R n1T n1z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n1C:=(BC (JC 16 5 0x4214112212110))
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 5 11 5 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w:Code:=K 9 0x1c4 512 455 [0xb2414fdfad9]
def n1d4:=F Wd 303 (Y n1w 319 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 5:=by
  have f4:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 3) rfl rfl
  have q4:L n1T 4 n1d4:=(f4 n1d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh5 n1B q4 (by decide +kernel)
def n2T:=0x6e6e6e6e6e6e6e6e
def n2R:List Nat:=[0,1,2]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 5 3 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w:Code:=K 15 0x7914 512 455 [0x6c9f4f61d5920a7f2f]
def n2d1:=F Wd 303 ((U 256 64 [0xb27d]).take 2)
def n2x1:=(B n2d1)
def n2d2:=F Wd 303 (Y n2w 319 512 [0xb5863])
def n2x2:=(B n2d2)
def n2d3:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 4:=by
  have f1:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 0) rfl rfl
  have q1:L n2T 1 n2d1:=(f1 n2d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n2d1.length:=by decide +kernel
  have f2:=S n2cfg (nx:=n2x1) q1 e1 rfl
  have q2:L n2T 2 n2d2:=(f2 n2d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n2d2.length:=by decide +kernel
  have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh5 n2B q3 (by decide +kernel)
def n3T:=0xacacacacacacacac
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 4 4 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3d2:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n3B q2 (by decide +kernel)
def n4T:=0x1bb81bb81bb81bb8
def n4R:List Nat:=[0,1,2,3]
def n4E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4z0:List SliceD:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xf0f,3,[0,3,1],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,3,[2,1,0],true)]
def n4Z:List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x462) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n3B n3L (by decide +kernel)) (zNil)))))))
def n4C:=(BC (JC 64 8 0x2105009028818408))
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[2]],[3,4,5,7,8,9,11,12],[0,1,2,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 8 8 8 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w:Code:=K 63 0x727ca591f2632718 512 455 [0x6cbf56482983218b0d774c58cb75aa065e7e3e1e05e2d12bc8fe7b1d8dc3c12870327f32]
def n4h:Code:=K 17 0x1b154 16 1024 [0x154280367]
def n4d3:=F Wd 303 (Y n4w 319 512 [0x2fe629fbb44fdf89ea6448a78])
def n4x3:=(B n4d3)
def n4d4:=F Wd 303 (Y n4w 319 512 [0x17eef98ef6402777acfdd67d359f8d4a7e90c9fbf3f4e89fa5e24303329513f4dc4fd3227e9e17a44617a44fbd2b30])
def n4x4:=(B n4d4)
def n4d5:=F Wd 303 (Y n4w 319 512 [0xa18199ecfbd4a7e9513f49c4fd3b13f4b09fa70])
def n4x5:=(B n4d5)
def n4d6:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 7:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 2 512 []) (by decide +kernel))
  have e3:5 = n4d3.length:=by decide +kernel
  have f4:=S n4cfg (nx:=n4x3) q3 e3 rfl
  have q4:L n4T 4 n4d4:=(f4 n4d4 (U 16 128 [0x6b5a2192812260c6b61156098]) (by decide +kernel))
  have e4:19 = n4d4.length:=by decide +kernel
  have f5:=S n4cfg (nx:=n4x4) q4 e4 rfl
  have q5:L n4T 5 n4d5:=(f5 n4d5 (Y n4h 8 64 [0xe79a7494a28c4ea03d8a33fc2f755c66f2edf3ecebfd84235fe4f6a5af3bb7cf72e35fcf05ef26c8558c9e6c91f952b767f9ab71dee44a4cb1ab0ab93c552588,0x7c93b146644cd25396289f15306a89f]) (by decide +kernel))
  have e5:8 = n4d5.length:=by decide +kernel
  have f6:=S n4cfg (nx:=n4x5) q5 e5 rfl
  have q6:L n4T 6 n4d6:=(f6 n4d6 (U 32 102 [0x8a5ed982c0581c02a0b42c0ac028a0]) (by decide +kernel))
  exact hh5 n4B q6 (by decide +kernel)
def n5T:=0xaaacaaacaaacaaac
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 1 0x0))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 1 8 8 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 512 455 [0xb2414fdfad9]
def n5d3:=F Wd 303 (Y n5w 319 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n5B q3 (by decide +kernel)
def n6T:=0xaafcaafcaafcaafc
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0x3333,3,[0,2,3],false)]
def n6Z:List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 1 0x0))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 1 10 6 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w:Code:=K 9 0x1c4 512 455 [0xb2414fdfad9]
def n6d3:=F Wd 303 (Y n6w 319 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 4:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n6B q3 (by decide +kernel)
def n7T:=0xeefaeefaeefaeefa
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 12 4 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w:Code:=K 9 0x1c4 512 455 [0xb2414fdfad9]
def n7d3:=F Wd 303 (Y n7w 319 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n7B q3 (by decide +kernel)
def n8T:=0xeeeeeefaeeeeeefa
def n8R:List Nat:=[0,1,2,3,4]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x86420) n5B n5L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 1 0x691))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,2,8,12,16,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 1 24 8 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n8d4:=F Wd 303 (Y n8w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4:L n8T 4 n8d4:=(f4 n8d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n8B q4 (by decide +kernel)
def n9T:=0xac00ac00ac00ac
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 4 12 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 512 455 [0xb2414fdfad9]
def n9d3:=F Wd 303 (Y n9w 319 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n9B q3 (by decide +kernel)
def n10T:=0xaafc0000aafc
def n10R:List Nat:=[0,1,2,3,4]
def n10E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0x33333333,4,[0,2,3,4],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x86402) n9B n9L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 1 0x0))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 1 10 22 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n10d4:=F Wd 303 (Y n10w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n10B q4 (by decide +kernel)
def n11T:=0xeacaeacaeacaeaca
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 0 9 7 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11d3:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n11B q3 (by decide +kernel)
def n12T:=0x2ca02ca02ca02ca
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12z0:List SliceD:=[(0xaaaa,3,[3,2,1],true),(0xff,3,[1,0,2],false)]
def n12Z:List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x2461) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x624) n3B n3L (by decide +kernel)) (zNil)))
def n12C:=(BC (JC 16 2 0x80))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 2 5 11 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w:Code:=K 15 0x7924 512 455 [0x9fcbc3a0d7ea09b2b2]
def n12d3:=F Wd 303 (Y n12w 319 512 [0x6c5bc13])
def n12x3:=(B n12d3)
def n12d4:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 5:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4:L n12T 4 n12d4:=(f4 n12d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh5 n12B q4 (by decide +kernel)
def n13T:=0xef0ee000ef0ee
def n13R:List Nat:=[0,1,2,3,4]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,5,21)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x22222222,3,[4,3,2],true),(0x44444444,3,[4,3,2],true),(0xffff,4,[2,0,1,3],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x86420) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x24601) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x24610) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x8264) n6B n6L (by decide +kernel)) (zNil)))))
def n13C:=(BC (JC 32 5 0xcc1c4008))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,5,6,7,12,13,14,15,17,18,19],[0,4,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 5 13 19 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n13d5:=F Wd 303 (Y n13w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 6:=by
  have f5:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 4) rfl rfl
  have q5:L n13T 5 n13d5:=(f5 n13d5 (U 8 170 [0x118480040]) (by decide +kernel))
  exact hh5 n13B q5 (by decide +kernel)
def n14T:=0x88fa88fa88fa88fa
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:hh0 n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 0 8 8 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d3:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3:L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n14B q3 (by decide +kernel)
def n15T:=0x888888fa888888fa
def n15R:List Nat:=[0,1,2,3,4]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,1,17)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0xff00ff,4,[0,1,2,4],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x80642) n14B n14L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 1 0x0))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,3,4,5,6,7,11,15,19,23,27,31],[0,2,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 1 12 20 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n15d4:=F Wd 303 (Y n15w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n15B q4 (by decide +kernel)
def n16T:=0xbcbcbcbcbcbcbcbc
def n16R:List Nat:=[0,1,2]
def n16E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:hh0 n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 0 5 3 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w:Code:=K 15 0x7914 512 455 [0x411d4c0596caca7f2f]
def n16d1:=F Wd 303 ((U 256 64 [0xd960]).take 2)
def n16x1:=(B n16d1)
def n16d2:=F Wd 303 (Y n16w 319 512 [0xb3863])
def n16x2:=(B n16d2)
def n16d3:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 4:=by
  have f1:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 0) rfl rfl
  have q1:L n16T 1 n16d1:=(f1 n16d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n16d1.length:=by decide +kernel
  have f2:=S n16cfg (nx:=n16x1) q1 e1 rfl
  have q2:L n16T 2 n16d2:=(f2 n16d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n16d2.length:=by decide +kernel
  have f3:=S n16cfg (nx:=n16x2) q2 e2 rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh5 n16B q3 (by decide +kernel)
def n17T:=0xaffcaffcaffcaffc
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n17C:=(BC (JC 16 5 0x4214112212110))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 5 12 4 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d4:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 5:=by
  have f4:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 3) rfl rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh5 n17B q4 (by decide +kernel)
def n18T:=0xbcfcbcfcbcfcbcfc
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 5 0x4614414214010))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 5 11 5 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18d4:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh5 n18B q4 (by decide +kernel)
def n19T:=0xacecacecacecacec
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:hh0 n19R n19T n19Z :=
  zNil
def n19C:=(BC [])
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 0 9 7 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d3:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3:L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n19B q3 (by decide +kernel)
def n20T:=0x2e2e2e2e2e2e2e2e
def n20R:List Nat:=[0,1,2]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:hh0 n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 0 4 4 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20d2:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 3:=by
  have f2:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 1) rfl rfl
  have q2:L n20T 2 n20d2:=(f2 n20d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n20B q2 (by decide +kernel)
def n21T:=0x1818181818181818
def n21R:List Nat:=[0,1,2]
def n21E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:hh0 n21R n21T n21Z :=
  zNil
def n21C:=(BC [])
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 0 2 6 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w:Code:=K 41 0x1cb9327c4c8 512 455 [0xb297a09bac5429fcf6631b0bc5c2d9831cea1d9fcc5ced9]
def n21d2:=F Wd 303 (Y n21w 319 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n21x2:=(B n21d2)
def n21d3:=F Wd 303 (Y n21w 319 512 [0x11122deb3dc59e999e82cf5e67ba])
def n21x3:=(B n21d3)
def n21d4:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 5:=by
  have f2:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 1) rfl rfl
  have q2:L n21T 2 n21d2:=(f2 n21d2 (U 2 512 []) (by decide +kernel))
  have e2:8 = n21d2.length:=by decide +kernel
  have f3:=S n21cfg (nx:=n21x2) q2 e2 rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3:7 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh5 n21B q4 (by decide +kernel)
def n22T:=0xabc0abc0abc0abc0
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0x5555,5,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,3,[0,1,3],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zNil))))
def n22C:=(BC (JC 32 8 0x460a205082801200c100))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[6,7,8,9,11,13,15],[0,1,2,3,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 8 7 9 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22d5:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 6:=by
  have f5:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 4) rfl rfl
  have q5:L n22T 5 n22d5:=(f5 n22d5 (U 8 170 [0x1758d30a2c0000090048]) (by decide +kernel))
  exact hh5 n22B q5 (by decide +kernel)
def n23T:=0xaaabccc0aaabccc0
def n23R:List Nat:=[0,1,2,3,4]
def n23E:List (Nat × Nat × Nat):=[(0,18,19),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf000f0,3,[0,1,4],false),(0xf000f00,3,[0,1,4],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x86412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x60142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n3B n3L (by decide +kernel)) (zNil)))))
def n23C:=(BC (JC 32 12 0x664b225892c29c11a404094418d2c09))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[6,7,10,11,14,15,16,17,19,21,23,25,27,29,31],[0,1,2,3,4,5,8,9,12,13,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 12 15 17 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n23h:Code:=K 25 0x1dc4564 16 1024 [0x56410c273ba98]
def n23d6:=F Wd 303 (Y n23w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 7:=by
  have f6:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 5) rfl rfl
  have q6:L n23T 6 n23d6:=(f6 n23d6 (Y n23h 12 16 [0xccb3463245f8e8f77be5ae009cda65bbfdb]) (by decide +kernel))
  exact hh5 n23B q6 (by decide +kernel)
def n24T:=0x1a1a1a1a1a1a1a1a
def n24R:List Nat:=[0,1,2]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:hh0 n24R n24T n24Z :=
  zNil
def n24C:=(BC [])
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 0 3 5 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w:Code:=K 23 0x7c9868 512 455 [0x622c93a852c8be7ed997cc18e82]
def n24d1:=F Wd 303 (Y n24w 319 512 [0x2ff1c])
def n24x1:=(B n24d1)
def n24d2:=F Wd 303 (Y n24w 319 512 [0xa54dcc9bc8b])
def n24x2:=(B n24d2)
def n24d3:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 4:=by
  have f1:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 0) rfl rfl
  have q1:L n24T 1 n24d1:=(f1 n24d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n24d1.length:=by decide +kernel
  have f2:=S n24cfg (nx:=n24x1) q1 e1 rfl
  have q2:L n24T 2 n24d2:=(f2 n24d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n24d2.length:=by decide +kernel
  have f3:=S n24cfg (nx:=n24x2) q2 e2 rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh5 n24B q3 (by decide +kernel)
def n25T:=0x1aa01aa01aa01aa
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x6402) n24B n24L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 5 0x4714412312110))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 5 5 11 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d4:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh5 n25B q4 (by decide +kernel)
def n26T:=0x8ada8ada8ada8ada
def n26R:List Nat:=[0,1,2,3]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f0,3,[3,0,1],true)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x4602) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x2164) n20B n20L (by decide +kernel)) (zNil)))
def n26C:=(BC (JC 16 4 0x82312110))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,3,4,6,7,9,11,15],[0,2,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 4 8 8 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d4:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 4 256 [0xff90]) (by decide +kernel))
  exact hh5 n26B q4 (by decide +kernel)
def n27T:=0xefe0efe0efe0efe
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x5555,3,[1,2,3],false)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x6420) n20B n20L (by decide +kernel)) (zNil))
def n27C:=(BC (JC 16 1 0x0))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 1 10 6 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d3:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 4:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n27B q3 (by decide +kernel)
def n28T:=0x888bcccc888bcccc
def n28R:List Nat:=[0,1,2,3,4]
def n28E:List (Nat × Nat × Nat):=[(0,18,19),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0xf0f0f0f,5,[1,0,4,3],false),(0xffff0000,4,[2,3,1,0],true)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x68024) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x14268) n27B n27L (by decide +kernel)) (zNil)))
def n28C:=(BC (JC 16 6 0x63161108221201))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[2,3,6,7,10,11,14,15,16,17,19,23,27,31],[0,1,4,5,8,9,12,13,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 6 14 18 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n28d5:=F Wd 303 (Y n28w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 6:=by
  have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
  have q5:L n28T 5 n28d5:=(f5 n28d5 (U 8 170 [0x24936dbb1b488]) (by decide +kernel))
  exact hh5 n28B q5 (by decide +kernel)
def n29T:=0x2c2c2c2c2c2c2c2c
def n29R:List Nat:=[0,1,2]
def n29E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:hh0 n29R n29T n29Z :=
  zNil
def n29C:=(BC [])
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 0 3 5 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w:Code:=K 21 0x1f2164 512 455 [0x208f66316cbdb2b29fb1d86c2]
def n29d1:=F Wd 303 (Y n29w 319 512 [0xa0e2])
def n29x1:=(B n29d1)
def n29d2:=F Wd 303 (Y n29w 319 512 [0x1526cf6d76c7])
def n29x2:=(B n29d2)
def n29d3:=F Wd 303 ((U 256 64 [0xd9b282]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 4:=by
  have f1:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 0) rfl rfl
  have q1:L n29T 1 n29d1:=(f1 n29d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n29d1.length:=by decide +kernel
  have f2:=S n29cfg (nx:=n29x1) q1 e1 rfl
  have q2:L n29T 2 n29d2:=(f2 n29d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = n29d2.length:=by decide +kernel
  have f3:=S n29cfg (nx:=n29x2) q2 e2 rfl
  have q3:L n29T 3 n29d3:=(f3 n29d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh5 n29B q3 (by decide +kernel)
def n30T:=0xab80ab80ab80ab8
def n30R:List Nat:=[0,1,2,3]
def n30E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xff,3,[0,2,1],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x462) n3B n3L (by decide +kernel)) (zNil))))
def n30C:=(BC (JC 32 4 0x410a010))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 4 6 10 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w:Code:=K 21 0x1d9318 512 455 [0x3f67f30872025e124143564d9]
def n30d3:=F Wd 303 (Y n30w 319 512 [0x3b83dc15])
def n30x3:=(B n30d3)
def n30d4:=F Wd 303 (Y n30w 319 512 [0x1dc5cf88ef115])
def n30x4:=(B n30d4)
def n30d5:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 6:=by
  have f3:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 2) rfl rfl
  have q3:L n30T 3 n30d3:=(f3 n30d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 8 170 [0x2103ac4]) (by decide +kernel))
  have e4:3 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5:L n30T 5 n30d5:=(f5 n30d5 (U 8 170 [0x4a02590492048249249]) (by decide +kernel))
  exact hh5 n30B q5 (by decide +kernel)
def n31T:=0xaaabccccaaabcccc
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,18,19),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xf000f0,3,[0,1,4],false),(0xf000f00,3,[0,1,4],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x86420) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x60142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n3B n3L (by decide +kernel)) (zNil))))
def n31C:=(BC (JC 32 4 0x4508208))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[2,3,6,7,10,11,14,15,16,17,19,21,23,25,27,29,31],[0,1,4,5,8,9,12,13,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 4 17 15 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n31d5:=F Wd 303 (Y n31w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 6:=by
  have f5:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 4) rfl rfl
  have q5:L n31T 5 n31d5:=(f5 n31d5 (U 4 256 [0x1043014a14]) (by decide +kernel))
  exact hh5 n31B q5 (by decide +kernel)
def n32T:=0xacf0acf0acf0acf0
def n32R:List Nat:=[0,1,2,3]
def n32E:List (Nat × Nat × Nat):=[(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x6412) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zNil)))
def n32C:=(BC (JC 16 4 0x8231201))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 4 8 8 n32X:=hh3 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32d4:=F Wd 303 ((U 256 64 [0xfdd9b282]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4:L n32T 4 n32d4:=(f4 n32d4 (U 4 256 [0xafa4]) (by decide +kernel))
  exact hh5 n32B q4 (by decide +kernel)
def n33T:=0xaaccefc0aaccefc0
def n33R:List Nat:=[0,1,2,3,4]
def n33E:List (Nat × Nat × Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff,4,[3,1,2,0],false),(0xf0f0000,3,[0,1,3],false)]
def n33Z:List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x86420) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x2648) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x16042) n3B n3L (by decide +kernel)) (zNil)))))))
def n33C:=(BC (JC 64 7 0x1065060008a18))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[6,7,8,9,10,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,2,3,4,5,12,16,17,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 7 17 15 n33X:=hh3 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w:Code:=K 11 0x724 512 455 [0x1fad95920a7f0f]
def n33d6:=F Wd 303 (Y n33w 319 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 7:=by
  have f6:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 5) rfl rfl
  have q6:L n33T 6 n33d6:=(f6 n33d6 (U 8 170 [0x84c18d04106131248806131b6db201492]) (by decide +kernel))
  exact hh5 n33B q6 (by decide +kernel)
def n34T:=0xbf88bf88bf88bcfc
def n34R:List Nat:=[0,1,2,3,4,5]
def n34E:List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,2,18),(5,2,34)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0xaaaaaaaaaaaaaaaa,5,[1,3,2,4,5],false),(0x1111111111111111,4,[3,2,4,5],false),(0xcccccccccccccccc,5,[2,4,5,3,0],true),(0xf0f0f0f0f0f0f0f0,6,[4,5,1,3,0],true),(0xff00ff00ff00ff,5,[1,0,2,4,5],false),(0xffff0000,4,[0,3,1,2],false),(0xffff00000000,4,[0,3,1,2],false),(0x2222222222222222,4,[3,2,4,5],false)]
def n34z1:List SliceD:=[(0x4444444444444444,4,[2,4,5,3],true),(0x505050505050505,4,[3,1,4,5],false),(0x5050505050505050,4,[1,4,5,3],true),(0x5500550055005500,5,[4,5,1,2],false),(0x555500005555,7,[3,5,1,2],false),(0xaaaa0000aaaa,4,[1,3,2,5],false),(0x55555555,7,[3,4,1,2],false),(0xaaaaaaaa,4,[1,3,2,4],false)]
def n34z2:List SliceD:=[(0xc3c3c3c3c3c3c3c3,7,[0,3,4,5,1],false),(0xcc33cc33cc33cc33,6,[0,1,4,5,2],false),(0x111100001111,3,[3,2,5],false),(0xcccc0000cccc,4,[2,5,3,0],true),(0x11111111,3,[3,2,4],false),(0xcccccccc,4,[2,4,3,0],true),(0xf00ff00ff00ff00f,6,[0,2,4,5,1],false),(0xf0f00f0ff0f00f0f,7,[0,3,5,1,2],false)]
def n34z3:List SliceD:=[(0xf0f00000f0f,4,[1,3,5,0],false),(0xf0f00000f0f0,5,[5,1,3,0],true),(0xf0f00000,3,[0,3,1],false),(0xf0f0f0f00f0f0f0f,7,[0,3,4,1,2],false),(0xf0f0f0f,4,[1,3,4,0],false),(0xf0f0f0f0,5,[4,1,3,0],true),(0xf0f000000000,3,[0,3,1],false),(0xff000000ff,4,[1,0,2,5],false)]
def n34z4:List SliceD:=[(0xff000000ff00,5,[0,5,1,2],false),(0xff00ff,4,[1,0,2,4],false),(0xff00ff00,5,[0,4,1,2],false),(0xffff,5,[0,1,2,3],false),(0xffff000000000000,4,[0,3,1,2],false)]
def n34Z:List SliceD:=((n34z0 ++ n34z1) ++ (n34z2 ++ (n34z3 ++ n34z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:hh0 n34R n34T n34Z :=
  (zAppend (zAppend (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0xa84621) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x862400) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x64821a) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x42816a) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0xa80624) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x14862) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x104862) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x862401) n5B n5L (by decide +kernel)) (zNil))))))))) (show hh0 n34R n34T n34z1 from zCons (mkMap (m:=0x648210) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x862040) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x648120) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x421860) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x402860) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x804621) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x42860) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84621) n7B n7L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n34R n34T n34z2 from zCons (mkMap (m:=0x864aa2) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x864a42) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x602400) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x406218) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x62400) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46218) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x8644a2) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x6a4a82) n33B n33L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n34R n34T n34z3 from zCons (mkMap (m:=0x604028) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x206148) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x14162) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0xa64a82) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x64028) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x26148) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x104162) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x800624) n14B n14L (by decide +kernel)) (zNil))))))))) (show hh0 n34R n34T n34z4 from zCons (mkMap (m:=0x401862) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x80624) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x41862) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x114862) n19B n19L (by decide +kernel)) (zNil)))))))))
def n34C:=(IC 80 (IC 32 (IC 16 (BC (JC 512 16 0x4034186001818120a02030160111814000211a01)) (BC (JC 512 16 0x4520b48262832783421c0480d461883a190c0614730a298508c28061))) (IC 16 (BC (JC 512 16 0x4388c231c6884b270476b31359c5acc2d2498a210d333a599928a116a6731229448628344719)) (IC 16 (BC (JC 512 16 0x6038c2b0189a48d14848e6245438134b0189a4c2d30682426a312a130a04823a118908e2804062)) (BC (JC 512 16 0x7c36170384080911859cc312425a208cc59096918c2886183694134c1aca0d6312c6ba))))) (IC 48 (IC 16 (BC (JC 512 16 0x6822b418a15a0c4421970301a502d2d0626838c134189a61904d2398640c4ae6344308)) (IC 16 (BC (JC 512 16 0x856b314334a09ad88c5430c828a668d413598a15a8c504d46287693140349ca01a4c55e421a6940313c195a0c4d0ca62)) (BC (JC 512 16 0x6958b2c048100c4cd19454031234061900c5008a626944a2100e3204580c2a01899232d68e62)))) (IC 16 (BC (JC 512 16 0x85623131c0588c2b0866a8d30101888180c4d51960653132b018a1980c4cd018d212d344661908c50a8462)) (IC 16 (BC (JC 512 16 0x8a663144b318998c304ce6280653121c6594c304c8626430b1c660918c51c8c628d4631412398a0910c4c4ce62)) (BC (JC 128 3 0x41863c86d413362))))))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[],[4]],[2,3,4,5,6,7,10,11,12,13,15,19,23,24,25,26,27,28,29,31,35,39,40,41,42,43,44,45,47,51,55,56,57,58,59,60,61,63],[0,1,8,9,14,16,17,18,20,21,22,30,32,33,34,36,37,38,46,48,49,50,52,53,54,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 163 38 26 n34X:=hh3 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w:Code:=K 129 0x1eaac8f7451ec9c92c87f905b261af230 512 455 [0x13f984cd912e8a37922887e965dc6a914353acd1120a4f1f64b01369a3391c54ca564ad3e379ac3a1f1859a887a1f94cd263127938da48536be85ef36ccbe648b420942f287e4554ab2]
def n34h:Code:=K 327 0x7c782dd58764c8f11f2f6479264f1316cc3e81aef44c6ac86da1e31b9e4c9c993e4c9939327e4c98c4 256 512 [0x4051e094c080324a328367127379a99073e84777457723f83492050060c1b330054025c39949385765b6d47443d9d9b97752f26181388786b25126401357e73524a0e0a1117100b2d5f510d221423a1a08e5553403b7a0f312e9f9e98951d191f1c7c968d621a5a59342c294f21482a92918f8b8a8986817d7b79706e6c6966615e5d4e4d4b322b9c908c87806f6a68676563605856464342413c303a38a27f45168215]
def n34d2:=F Wd 303 ((U 256 64 [0x912217]).take 3)
def n34x2:=(B n34d2)
def n34d3:=F Wd 303 (Y n34w 319 512 [0x25ffbb5c2f3263f2a851fb71a9d6ef4c0e9f8d039fe622072fcc640e3f85c0e1dc8e207bd5f43a64])
def n34x3:=(B n34d3)
def n34d4_0:=F Wd 303 (Y n34w 319 512 [0x673767c49f1a77bfaa558e3dba0d22fde3868ffee83459f7aa1ae2bd0e9930bdfd7a0ffc388bd077e068e1b72e74ebe06fc2c76b72c1e7ee5828fdcbf43a04f,0x46bf8f9868aff1a06efbb40c9f77dd5e96b85ffbdb263e61a23fcaa5b9f3a10cbdbb5e96a1dc2e6be887f0aea04c1afc6840f7dd63875503ab6f8c809aefa7f5,0xba1de99d2df9e59ee8fb129eb8d42f9fa1baf7fa17b7a710ccff710d1d7557351ee3e6815bf0b3d7fa50fc87aa1b72f31d7eb5c681bbc7df85a3b7a570c70d,0x2711034fe17350dae1735065fc7cd0327e1867e239f3eeab979a3b72ddff35b971ffd7876e9f])
def n34d4_1:=F Wd 303 (Y n34w 319 512 [0xb411df86eb411bf85ff85cb19572616e0f71c65d45ca0a3fbfab195bfab09cf6e3e681dff21da9d6f0ef4ce96fba3ec4a7ae350be7d03afe16ba81361c442dd,0x6a963b5c2c65533f962bcc98fc7cd0497e43b4e2e3881f1f34121f8f9a08ffcf5])
def n34d4:=(n34d4_0 ++ n34d4_1)
def n34x4:=(I 64 (B n34d4_0) (B n34d4_1))
def n34d5_0:=F Wd 303 (Y n34w 319 512 [0x1716275b72d0f40df85a1e817f0b43c972c392e5a0e1c5850fb6e5a16edcb8e1c589df6e58f49ff72c36b5b963db25cb0d0edcb1e9fae58f439e04fc2bad7a03f,0x1077e16a75717a6a1c49cbd3d071632adba42e85e64e2190f41bf85a126b90c87a0bfc680d5b72d0f415f85a1e827f0b43d047e16800f72d02df81ff186542e38,0x3731c351ae506874c985a0d0b7e1687b72c34fc15fc2d06853f0e320d09fe16823fee71a72f5f41b72d0135c8643d097e1683423f85af6e5a6a3043f0e220d,0x1f54023aab13ae280eadba46809ae5a0dadeabc91e91fb542a38714027b7287a53fbb41a3ffb941a33f])
def n34d5_1:=F Wd 303 (Y n34w 319 512 [0x438a13adb99cb404d7287a1afc284eb433f850f431f85a003ddf4feb3c9bdedd5e8efb9f12748f634e5d5f3941d52ace734ef9e48a3d0a5e787557922011a64,0x1187dcb1ea35930b41a24fc442ba171c3447f954ba3e7390c836e67442b4e2d47f6ed0696a1dc2e6a1a21fc2e6a1b72bad7b72d7b7e3f6143d0dfe1c65448575,0x5f39df7552ab9de68e1b76a8d471e96b85a0d14fe171d0d147e168792e5c7436e5a16ede1da1e89ff0aea0db9687a26fc2d047fdcbff071632adb9624dedcb0d,0xb41a43f46c2d068b3f0b8e1a2bfc])
def n34d5_2:=F Wd 303 (Y n34w 319 512 [0xa0d1c7e1695dedb9681bfd2b85a0d1afe1683469f9eae721906dcb43dbb41a43f19fe1683465f85a0d18fe1687a30fc2c392fead50868e1b72d0387dcb8e3d46,0x50690bf1a0d20fe43b542e3868fff1f341a3efc2d0725cb6dfd1f3deaf47bdaa171d0e2d2a7db7681c3ef0ed0f6fd85a0d1e7e1683475f842a836e5a1e8e7f0b,0x1c2d0692bf0b41a49fc2d06923f2a9742f3521ca0dbd8af31d7ee5a1ed6b858cab48df85a0d22fe1683489f9eae779a76f0f41cdc9e02398089cf6dda1e90ff0b,0x25a08dfb90c87a53fc2d0f4a5f85a051fc2e85a1e943f0c13da172d046fdea963d27fe168349df8589d6937f0b41a4cf])
def n34d5_3:=F Wd 303 (Y n34w 319 512 [0x80972d07f5cba168656f54b13b72d04bfdda096fbc3b411bf72d0457dcb410ff72d0437dcb8e24d72d030ffb85a058fc2d02bfe168227ee5a1262afe1687a54f,0x17169abee2d353dc5a69fb8b4d0f71742d33fdc5a677b8ba16a3ae2d333dc5d0b5357552e85e6a16e6fa3e7390ca3b8b4bcf172d2bbee5e6435b9682a3ee432,0xbd1cf7a37ef46bde8cf99df3c8911f9e2fef45bcae8672f128672f1a85be3e8672deff42debf42de9f42dd5f42dd1f42dcbf42d074e2d363dc5a6bfb8b4d6f,0x31df])
def n34d5_4:=F Wd 303 (Y n34w 319 512 [0x157b15e68edcbeea8f72d7fae5ba7dc5e99c5b73dc5b6fdc5b6bdd0f5677d3c3a49fd678791fce6ecef9ef57a4def497de927bc6ebd21f7a41ef6eaf47bcb43d,0x70b40d7f954b4e2d2985bb85a068fc2c320dae16819bf0ce88569c5a8e0c9f85a062fc2d02ffe16817bf0b40bbf85a05cfc2d02dfe16816bf0c2bdb8ce8857dd,0x12bad27bee615ed3a1eaba1c69cbe7d09db9602273ef54b03ab70b40f3f85a076fc48d0387e15d681bff1f4e5a73e78b51c1bbf0ce5e32716a381367ace5a06cf,0x4b0132b7])
def n34d5_5:=F Wd 303 (Y n34w 319 512 [0xb4b9f71696dee2e3ff85df3415ff72d2dfdcf9a035b9682afee4320a9fb96829fee5aff38b727d0bd350a5d780972d0527dea961fd72d0507dc8567307f632ad,0x16dff4e2d347dd54b687baabd2af79217421a85e6a10ca3ae2d32fdd55d0bcd42ddff357242d757557d3eea5d1f39c86cd1dc5a60fba1da9d5c5a5f7b8b4bdf71,0x1c877a674b7e730bf9cc27e7308f9cc17e7303f9cc0be7301f9cc03e72fff747d395d9cc33f12891befe9eb8d42f9fa3e7dda16edfa16ecfa16ebfa16e1fa1,0x4b0c800f85a083f])
def n34d5_6:=F Wd 303 (Y n34w 319 512 [0x12d0ed70b412bf85a094fc2d049fe16840f842ad38b51c23ff0b4119f955e9079742dc5e9c5a5338b4b8f172d07f79321cb4007])
def n34d5:=((n34d5_0 ++ (n34d5_1 ++ n34d5_2)) ++ ((n34d5_3 ++ n34d5_4) ++ (n34d5_5 ++ n34d5_6)))
def n34x5:=(I 192 (I 64 (B n34d5_0) (I 64 (B n34d5_1) (B n34d5_2))) (I 128 (I 64 (B n34d5_3) (B n34d5_4)) (I 64 (B n34d5_5) (B n34d5_6))))
def n34d6_0:=F Wd 303 (Y n34w 319 512 [0x1b968352b72c36c972c34fd72d06837c09f891e2baf17f7b9cb7afaa16a386dcb43dbb41b7eb968352b72d06a35cb41a12f01fe1683405f85a1e807f0b41a00f,0xb41a8d72d0689fc1bf962b424d72d0f417f85a0d057e1683413f85a5a7871682b7dc5a13adb9687b72d06a301ff0b41a06fc2bad50b8e1c5a011c589d6dcb43d,0x1684eb6e5a1edcb41a8d72d069f8c985a0d0afe242e7219071680d5b72d0f6e5a0dbf04bf0b41a10fcab15485ce434e5e6542d29836f62bcc9c5a1edcb41b7eb9,0x968352a7ec2d0f439f850686ff123c67485a0d0d7e5579239cbcca85470e280471])
def n34d6_1:=F Wd 303 (Y n34w 319 512 [0xa0356dcb41d62b126f6e5a0dbf5cb0d758ac7a8d64cb15c70d11fe17910ad50b51c36f62b4eb15a8fe8770b41a20fc2bae72c320dbd8abad38b43db96836fc7e,0x1f467f85a0d187e58ac392f0e5ec1cae72c32a171c38b406ae2d008db96a962b8e3d46c6a862ad470d2d721de2bad07168046dcb43db968352a27fc2d0689bf0b,0x1b9687b7ec2d068eff0b41a39fc2d0f25eac5641e5ce5b8bd50b4a6a16971e1c5a0357140238b41fce2d09d6dcb43d4ae58ad068d3f0bd8395a0e2d008dbd8ad0,0x16804690ff0b41a40fc2d068fff21de2156a85a8e1c5a011c5a13ad])
def n34d6_2:=F Wd 303 (Y n34w 319 512 [0x1bd8ad030ffb85a1e957f0b43d29fe58ad0f4a5f962b40a3f962c13da172d0f49ff85a13ad25fe58ad06923f2c579a85a0e2d09d6dec5687b5ae341c5a011a43f,0x1758ad33bdd62ba58ad475d62bcd4b15b9be85e442b51dd62b4bcf172d01adcb4025ec5683fae5a13b7b15a097fb968237ee5a089fbd8ad043fdcb54b15c7126,0x16dfbac56daf743bd55e48f48fcce88f60ef44fcb390ace5767304f742c350bcd4b15babe962b747d0b737d2c56e5fa58ad074e2d299d62b4d0f758ae962b4cff,0x4b41b5cb15a758ad47064fcb15a062fcb15a05efcb15a05cfcb15f755ec57dd51ef62b])
def n34d6_3:=F Wd 303 (Y n34w 319 512 [0xd0b4a6012e5a0feb968287ee5d0b432b72d04f7dea9742f3521e2a922b26f2f15d78c1bdce5864276e5a03ab72c5681e7f0b40e1f85a06ffc48f16809b0b42dd,0x96bfc2e5a0b1fb9682c3ee5a0aefb9682b7ee91e21578aeb9cbcca85a8e06b72d0557dcb4153f72d0547dcb414df72bb3fabd562a922bea5ce434e5e69cb787a,0x969a1ee2e962bcd42d475c5a667b8ba16a6aeaa5d0bc88579a8f9e7d15485ce434e5f7547716a7571697fee2d2f3dc5a5dfb8b4b7f716969ee])
def n34d6_4:=F Wd 303 (Y n34w 319 512 [0xaece615ee8672f12891e33a48a978d42debf42de9f42c366a16f1fa17910afbb4b15bb3e85babe962b70fd0b41d38b4d8f7169afee2d353dc5a69fb8aeb4a60d,0xdec5683fbc985a003e1683930bd338b6e7b8b6dfba1eacefa787493facef9ef57a4def483dedd5e8f7bd1df7a37ef46bccef9e4488fcfeaf60f10f9e2fe59ea9,0x362b43b5c2d047fe58ad0467e174b15b8bd0])
def n34d6:=((n34d6_0 ++ n34d6_1) ++ (n34d6_2 ++ (n34d6_3 ++ n34d6_4)))
def n34x6:=(I 128 (I 64 (B n34d6_0) (B n34d6_1)) (I 64 (B n34d6_2) (I 64 (B n34d6_3) (B n34d6_4))))
def n34d7_0:=F Wd 303 (Y n34w 319 512 [0x9575a0dbd8ad0f6f62b41a953f658ad0f439f85a0d32616836f62b43d097e173d8af320dbd8ad0f6f62b41a8c0dfcb15a1e82ff0b41a07fc2d06813f0b41a03f,0xbac5683f9d62b4275b7b15a1ea572c5683ac5680468cff0b54b15c70eb15a011b7b15a1ea36168344ff85a0dbd8ad0f6f62b0d46b2658ad52c56a3868770bd6,0xa758ad4717b15a012f62b4276f62b4113f7b15a126f72c5687a53fcb15a1e93ff2c5683ac5684eb6b5c2d06dfb2c5683477f962b43c972e7b15b8bd0758a804,0xe0e573d8af34f62b787a012f62b41fd7b15a0a1fbd8af350bd62aebd62c1bda13b7b15a03ab72c5685bb962b41b5c33d8a159ec55d9ec5827ba58af352c56e6f])
def n34d7_1:=F Wd 303 (Y n34w 319 512 [0x12b757d2c5683a71694ceb15a687bac574b15a8ebac579a85e442b9ec57dd51dd62b4bff758ad2f3dd62b4b7f172d01adec5682abef62b4153f7b157672d008d,0xd8ad0f2658ad001f2c5683932c56dbf743bd55e4867447b072ce42b395d742c350bcd4b15f7696])
def n34d7:=(n34d7_0 ++ n34d7_1)
def n34x7:=(I 64 (B n34d7_0) (B n34d7_1))
def n34d8:=F Wd 303 (Y n34w 319 512 [0x133d8a159ec55d74b15e64eb15a8e2f62b4025ec5684eb72c5687b962b41a95cb15a0d46cb15a0db2658ad069fb2c5683425f962b41a0df])
def n34x8:=(B n34d8)
def n34d9:=F Wd 303 (Y n34w 319 512 [0x1b15a0d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 10:=by
  have f2:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 1) rfl rfl
  have q2:L n34T 2 n34d2:=(f2 n34d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n34d2.length:=by decide +kernel
  have f3:=S n34cfg (nx:=n34x2) q2 e2 rfl
  have q3:L n34T 3 n34d3:=(f3 n34d3 (U 256 64 [0xa3a3a3]) (by decide +kernel))
  have e3:11 = n34d3.length:=by decide +kernel
  have f4:=S n34cfg (nx:=n34x3) q3 e3 rfl
  have q4:L n34T 4 n34d4:=(A (f4 n34d4_0 (U 256 64 [0xabac2843a3a5a4aba3a46ba36ba364ad38]) (by decide +kernel)) (f4 n34d4_1 (U 256 64 [0xaca4a5436bab28aaa9a8a7a6]) (by decide +kernel)))
  have e4:90 = n34d4.length:=by decide +kernel
  have f5:=S n34cfg (nx:=n34x4) q4 e4 rfl
  have q5:L n34T 5 n34d5:=(A (A (f5 n34d5_0 (U 256 64 [0x6b1e1e1e54a97f227c227cf0227f222828593d3bdc24cf211fd030a864a8a724241e245424a4a522225ff2a45959a320da2424231f1f1fa655a4c2a324281f3c,0xb8b803eeb7e122b3b0baceb23b47b1b0b6ab21b52eb42dae04b96bc7acab]) (by decide +kernel)) (A (f5 n34d5_1 (U 256 64 [0x3b6835151825f0303b5485151715f5128b92822b38351038282b748b24851037171032264228884ae64acb864838383b08364825f5f64825f64ad28afb87c48,0xf10054221e6428c1c1acc0f0bf28be6babbea3c01e1e1e1e1e1ebfbdbf24bd28bc373822221a1a0351ef5fbb2def732424bb5fe45f241f1a1a1f1f1a1a282103,0x1e54ad51242884c60d5104c5280328c428c3848228282020bdc33e7c1e6b6b1f00c25959f21f]) (by decide +kernel)) (f5 n34d5_2 (Y n34h 163 256 [0xbb8912c7199aabaf85c9b9567e6f8da502e147fbecab3eb7eedaa7fa84767c2bfc6a0cbbbd51542d7f550fb17a0fb228698f68eeeea57d4f4ef9fe2382d3ec0,0x1949e77186a92e077085c38c665c39e0c50cdc3977f2e557fb2efddd72afd50e31f76be92e9a823cd0be75f6557cf695765]) (by decide +kernel)))) (A (A (f5 n34d5_3 (Y n34h 163 256 [0x4df926468570b9919f5f72bbee5712273ade5dbb9ce7512e6458513817debe5c4dfdddb82fabbb99ac033c2c03c0448970ecd0b871292523b842e170cc806401,0x5c83c7275eeb5b3bab6a6ef5a52cef25cecaea534e33c595734e3b1ba56aae3129318b1a173713af4c4eb57]) (by decide +kernel)) (f5 n34d5_4 (Y n34h 163 256 [0xecdc4d38c09d8a782304d334d2934bbbcd2170f27e2db5d5bed736e72ef7816b752ba64f4aeee10da5d2be742e1c16d7013b5b8091a7701c6316943e748d1a1,0x2e1c5b8b576f56676f56256b5fcb77775afe5842e170e71dc04c26130efdc4bbf5dcc210984c21098421309844a64333c63078ddbb970eeed7c2bb54cf183c09,0x1ff6d7cbbfecb717f4b68eeeeeeee10e457a3bbbbbb842b5afe75bbd02b5e4d5af3d7736ad7f2c21]) (by decide +kernel))) (A (f5 n34d5_5 (Y n34h 163 256 [0x3a6f9f164a9be72388ecfad7cfb94b4c0efe41d9ceb9e1b9cf05ceddcefaa6e4b9d340635fe5cdc1b5142fd56d24b0be76ae6dc9b4595e6d3f55a7eab4ae8172,0x7e309abea56c5e9ab25af5ef4520b96989cad26a63592d7ab79ef1da715a6f5532c96bd4bcd48b4ef2ddfb9dda41772cc011e6681a6f9f340]) (by decide +kernel)) (f5 n34d5_6 (Y n34h 163 256 [0x1a6bf97ef82e137709dd5f8b83dee318c3bffd684c820e038]) (by decide +kernel)))))
  have e5:399 = n34d5.length:=by decide +kernel
  have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
  have q6:L n34T 6 n34d6:=(A (A (f6 n34d6_0 (Y n34h 163 1024 [0x4dc6437775129bce03fc9b52503fc94d332e65cd0aeb277d25644592a13938424ee24210b87016568480b154380369ce108488cd674711e4e8666d398621a133,0x54a2baab3957b252866a5654615c759935ccccccccfe6eea63777f9ca3b0ed5313bb967d6599b89e01a424cddca3aeeee66c95721d88af81ddc2ee13333333,0x334cd224a7a55d2969554a4a54dce7060646904664122577af990db8a7991c38c072ac961532a66b4ce994f54814ace4adaa528afaa40aa5158a442a9452df64,0x578597a2dccddc2175fd592b2e61ca66b8080fe739564a6b9ce4abb9bb39ce6739fe7397cafd6ac963bd7496f652fe7392a2e5592aae739bb393703ce4ff9c89,0x1332e6b4664f8595d16e66ee10b96d5a191ccb5044658e4f2d21241025a6882048961ee0c1991ccdc38c05a2de992554d65ada2d45a533516770814595c20332,0x2ff66e4beea1cc5a8b5a51d19ae5ed2420bcaee404212f685c2242cf50e02c2d612842d9dc0109e9c210e2e8b562cbbad2cbaad2d64bc2c9516e66ee10be2d6a,0x1696bd46409602b998458d3fce5fd836c07699565d4e5fd6ea905f573029066ee5fd777712ecfd73360ab035ddb4b81dddc2ee1d4199834c4aff3ba7753faa65,0x2d0512411c84399b87180b1d9bb26754ea99e545a7f72231eb9915dddfee6e4e6597a3913842f861dd37cf0d575bc0f698b254df3981619aef02d56a350665f5,0x1f9df4eab8805a3fd0baffc911a3739c9a573f5af259a111399bb842f866d53197730bd33cb1cc7528655696b52889edb98d3be15f2f9d720caa46e0104672248,0x6d270df9e370e0b9b9fef3d7124091224dda41b5449b9483668936e906c574e68489204aff57ea244b6b700912e66e1c6026adf9e14e5b8d1e97371fd30a60e,0x183299fdffb480803a6c003a01679d59cf58ec8039a9ab4e8a6a5382b4d1b55a2280a5d48052ad2725b49c76d2b3caace2a6b5382ea30d9ad34d115a6d266f45,0x26bd07698e4a0e38683a499274d24c926ed9241df5ae00b9fff2a623b29db481c0e531cd7ff531c74dfbd0740a6372f41095fad7ffbbfdf7c1d875d3a29bd5a,0x9e30b33a38cfcab531f754a5ad46b3d41a8cfaba85af0d61583dee0cdac6a16bd4662b15986798ccc199f954cb3e2b44ff7f6ab4c47750717ffa6d31d374c0e,0x1552949703bcd21085c2242d0d0b1f42407011338421a2d6a6396b63aea52e6396ba5294a1fb5aa34d518e5ad8ecca65333332999435a8cd46666b33e69e0cda,0x71a5fe]) (by decide +kernel)) (f6 n34d6_1 (Y n34h 163 1024 [0x281d608252349db294a7cbbba9cdc9f0b2e6eeee10bfce7fd82e9a368584f0b523fee3494b701fd5dcffb80cdddddc4bb455d8dae4399bb85dc27f570a3fcabd,0xfc93dfaec505c865f6f426a15699a6a541a94d508a459777416bbbbfdd6e4e659977377227085d07a8251902a83dc912077371912282d60458302245ef7bdef,0x68e4fb527f8a7b808dc02302197021d669a504e068e89e4c0410e66eafd0cd38712e2690a1d5e43ed2888dfa7970a053255a9a197d394acca52b2564ce5dee,0x15a9f7a8ada4134ce8f0d3b4fd4547d690945289c0244d28244b0144902700973370e301faa88bd3a2ab4d44a5648913a895852289644592a13999384245886d,0x96739ca37673b339d39d92ffcbf9ffff9fffffcfff9802ca3b491fa50059b96445922c9651ca481547a9167248d5cc01651dbc9247eabf9ca948a5bb229444b,0x39cdd9cbe5fef923b9cbf7739ccbe7339bb39ca9fe48aa4d5de0daff219523b80ccddcf024da4a6bc5320dcccfcec1a475fb00b3b248b64ec92c8381d92cec9,0x91512cbfca1b72eff7c945cfd6b32ce13bb99bb842e000093d20003de5050a53bf68a07776524b87e29acfeb6a23a9357bb49698f4cb08e18a6d4454d5a92d,0x115044b61daff11191993da4ccfe4666674cc4960baff10666ee78126d2d3735ce9e03336b0697d79ad52da44eff7c965cfd6bc9668644e66ee10ba5d52ba975,0x2449ad722f934aea0f92cc8b25427332708488cccbe338969c514c8e24a713d3336b078498dc3e94d67f5bcd6948a6fccf88228b933a44f4b326a3cc4d4ced2b,0xe6e2382a9e62bb69fa7b4cde2af4d866bfc79b94ff094e2893333fa9bb9e1cd75a641ae5571a66db5c066668760f330e8667f35991e1b9d0ccda730c554267f,0x4cda730c6142666bd50edca1559d0ccf1833735991e1b99fe86666d39862ea133ffddd39a327df0c89c5bc0193e45f544155f5afff7ba9d0de4b4a459603e9f5,0x4889c892ba4a4d272772772b4928f548ba4929756786a333735991fcf2743]) (by decide +kernel))) (A (f6 n34d6_2 (Y n34h 163 1024 [0xbe07c9644592a1b99934e418c68489cab263fca7d784219064227190922aea55727f8be7f9d46aeef4a072ffcbfffffff7ffddfef9ed244a5d2b49bb95eaab,0x68d157ee8a3a3451a2f7bcf3de57295355aaeeadd0855ca10e00b84485a6a15be8480e03e39c210e5df372d54aa95542bdd92a34a8aa9dc93956454a97ca7d,0x97b7180380e318c2d35ef2d1447708448565a159285c380ad9424056aa1c0171ce1084d8ab0d7758a8421202e15ba89085adad3d087015ae87005a70842b05,0x5dc2158ee08c2bd55db8c36f70630e66e24380e162b856ee318c3b89c3537010ac171830e66f8596901c0718c616ba8755a6bb89c35170b45c118085ccdf0b25,0x1375da99a695c874a2be0777777770b84d9aba53720d46a25ddafad5d77334b2be0777777770b8573a5555c29be0312ed55753eb90e66eeeeeee170adf5e12b6d,0x16eabd7caf197baf36aaf34ababedc0411811ba251ab991b1ad655ea89c18082123abe53416a075dbcadcd375a6af7701c07395eae8e4b39504addd5e29b89,0x702f7421373777c63019a438c31d7433568e535f6636bc489138048944a8920489224dcdf01c073961ada8d1616e8a2f7984ac1d7d889160ab022f6eabdec0d,0x2bcd12695c024beaba533228976f689372f2ac3701c05d39a32ca989320d90b817ca6e6bb52fe99999e03503c3b9e190ba19bb472ab663ee0b1b8138230c75,0x892ea90248208c04104603737c0701a50cb9a624df019b0d4a3a66666419ff4fe8f0ee78c171702421c18c3074dcdddf18c0480e15cb8c091224812252612655,0x5b0b80cd8ba666624cc0a6a01e1dcf0109eb704630ca5c3274dbad75c18c3134dcdddf18c0448718e4f25b1b965e48c31122d7d6045e991efa345adba28bde,0x5b0b17d2301c2cf480adb5aeab206b00927edc04602199b8198a6ed6ca891227009c1817da6e6f8170b16d9a701c2cd6690cd2ad5a50dcf7a6419b2f4d96a6e5,0xbdf468b857451b3d468b817451b3cf3d9b33797a735846e6f4b77736955e448b695811247bdf468b6774512479ef1093091224812460208632a295b2a6e6e9c5,0x4deaa539368aa2a9752e3f8fe3f8fe3f8fec0701c0701c07016be09a90d1a2e3dd146cf38b7438d68eab70ec39c4a13b0e]) (by decide +kernel)) (A (f6 n34d6_3 (Y n34h 163 1024 [0x159b4785fc66256b12a5ad4a32ea9d0a6b3f8fe3f8fe3fb0158701c0701c05af826a4399988ad2b2b995cbb99987f1fc7f1fc7f1fd80e0380e0380e02d7c13521,0xd5015870381682a0b5f07e59e851a56b469a2d6aa5d4b91a56bf931bf3af7ebbea7d40ac340d0340d02ecdf83f2cd426b3e699f14cdd2a6e8d37ead466a3333,0x1b9de0b844f0dd2382965dbaefff9164cb2222c9393b85c24448bb5581161ec8fb7bdef7bdef7bde7aa8aa16baa2a852d6a562b139b542dd8abfb3ecf924bf2be,0x9dcac5ffd53aedda52eb970bf200200202ce99bb999aa55dc0dcdccccff00dddddfaacd75bfd6a8dcf9cfaaef53355efcef203dabbb4eecfddfe73552fce4ef9,0x1fe3f8dcec6e76172b833dcec6719c7f3fca1f72f25c9b81e7eb5b96708cdccdf38ce171b90b85ffffbbbc35e9f73727c237a3bbbbe291dc2e17ce6eb8e1aefd3,0x55922fab24a2cbcd488cfeb5e4b3423373375cee42e172b6dcea2277ba8ff75b93991bbe51dc89dd5fae170b4efffffe7f3f99834de2bfcff2a75cbc772e0679,0x1224ba9289cbe7772772c2392a9b4965f5d1dbbf3e11c754cbf5fceca0b491c54bea5d22f9ed24644644b232a38892da5a825d2f28087014aaa4bebbfcf040a4d,0x175b9be165cc9dddda770b85fe44467ff912c88cf254273325d682902e12fbbbbe7feee6e46f8597a3bbbbb4ee170b9da4cddd649b9b9999bb9c548889fea5d2,0x911badc9ccb2f4722770b85ccccd44a6eea6373333772eefd37af474d6e26d7e774a6fcebb5fbdf73713c1d49f1e9f75b9be11951ddddc2e17c7b6a755df32ff,0x2dc53c19da6d2eeb77c751b9692b7737f965e8eeeeeb3d70b85a7775bd0dd6e4f846f47777759ab85c2d3bbad32af97375b93e165cdddd77aeeee170bea350eb,0x2b3f9e191b9e4df0b867933702984c2d1b99b47819064359b9b991d0f2b332336fe984c2d1b99a215f2a6b373c323733fe4d666f5d3370c999e30df530985a37,0x42d1b99a290f06b3f9b991d0dd4665433370a984c2d1b999cb4b25f25919e4a84666e6417092f16880dcfe7986646743c9ff0ccccf18706984c2d1b99b478cc3,0x2e9dce11cd7372434ccbeb742e600a020088a844b222b8898e2496bf3506a45aa05e6aa833723d60faf932716e5b9bf7de9b9fcf0c8e86e7f3169d0ccdc3a613,0xafb65407457e69696ecc472bf5694b909b9cbbdd77df2f97603f550aa73d2cbf9488b3f47e91164b2fd5241ec1f49d4b92ce497ab980239e966ecbf97e8fd22,0x1caff5acb4d67f9cc017f9ce6733ffe56bc912f0b39ca015ffb93737ce7390b85d7eb9ce72eccb8e9b01a6d3405c905ffd1dafe5fd28a15b908aeddbae120120,0x7399fad7923c277cbc075cdccbe7f9c2e17606e7e445ff953ff225911164a846e6417093014ec9fffffffe600bfce6733fffff99999406bfd73fcff399cce739,0x1cc11739f5af24f8466666e6e170bb0d739999025c462e606b9cce653baf02d7c7c7cbc075fe7f9fe7f9fe7f9d82aeeed3c075dbdbab901545ae607b9c]) (by decide +kernel)) (f6 n34d6_4 (Y n34h 163 1024 [0x15e546e6e170bb1972b5d1d792ca88ccccdcdc2e1762ee56b56686bc96544eeee6e6ff7c170bb1172a52d64545af259a1111b9b85c2ec3dcabea33ca2771cbb9,0xb8d466eec1b5e75d2ffc8a1fab22332a16684666e64170932150820ba7552f92c888aeb7150f34272373270b8be0b8498da440a5656bce554c972579c96544b,0x15911648b34230a91b99169005c24c8dd202d6ff08cd3a64fcd726b46e6a3c32733c9a8ccf2e4530985a3733359fcdcc9ccf264667971e984c2d1bb794f06707d,0x1c19d1d83f2999db579f5ba368e3b2da489645f22d2564466466d51166846b24c8dcc8b147105c24cb5a3897f3591119948b3427237322f82e1264afa8097f2,0xc2948dcc8a853882e1266294e35e19f94edab519a8cccd66e953c19d1c78c2cccecb692846ac94b5a88cfaa2359da4d64991a8ddeb695af058a38a8ec2b0cbd,0x4c26168df186f69e0cceeb0050ad59516b5168142805ae008c6b09d2ba94ba016ba150a715294a3334a750a714ea1dd60089645f22e4ac8888b40a116684461d,0x174b6728cb5ad6e8964416b20e9d6eb5fceb722456eb4974b7bd6ea1fae96cdd0501ace1eb90a5a4115d7b8732d0dcfff531b99d1c65433c9fccccc8cde0ae55,0xb85fe5b456140b5e2f096b25e2d7425e579561b9b85c2ed0569df17846b25e2d745af2646eee170bfcb67eb4b5ad6e8964e96bc905ac82d6416bcb3b792b75c9,0x1ca966e6e66170bb4b7880cf09647855d1d795e54fdd37373353805c2ec40a692b10117c9644545af3459b9ba7956170bb476d40ef84b23beae8b3cd166e6eee1,0x57f35d1cb23caad4c4b59516bca96b51b9ba7b5d6ee75585c2d2dfe75bb5774977c5e12e10ab23c6ae86bcaf26e6eeee6d585c2d2dfe5b556e4067f25911516b,0x2b5a894ca24f6badc9d4c4935753b9f7e75e92e4ff17cff3b5f5ddf497225fc9772c8f3abd312d6545af2a5af26e6e9f55adefaead585c2d2df92b5e5acbc922,0xe98970ad252d792ca8941ab5be34b4da62ca95975af256be4e4b3a62ce7396c6f273c9e4e49f495ad7f592c94b5badd7f762afe5ad6b6c2f407955312e11a4a,0x34ba94a3546d6b5469aa62959455154ca627f5d4f8f8f73d1fe7f9fe7f9eef9fe69db4aeeed392f92b5afeb2592d6bcad4ad328756a77ead6b5c92a6cac9279d,0x34090681a2bf43f05dabf7fea882abf455154ba971a8fe662537a69d0eefe1585cec2e76298a61b6b8335cec7d4afd154553329767d4afe6665d4a5dfa2a994c,0x2616be89ec494f4a5bd88ec457067067067064fe3f8fe3f8fe3f8380e0380e0380e1484c2d7cd9094542beaaea289b250940bf2be2f9b2124f6efaea7c1a0681,0x1fffffffd11a6758b2c574fe3f8fe3f8fe3f8380e0380e0380e1484c2d7d468c5574517ac411048bd2c2c53626a441047f1fc7f191fc7f0701c070120e038521,0x1a34631ba28e8d1468bb76f3fff]) (by decide +kernel)))))
  have e6:308 = n34d6.length:=by decide +kernel
  have f7:=S n34cfg (nx:=n34x6) q6 e6 rfl
  have q7:L n34T 7 n34d7:=(A (f7 n34d7_0 (Y n34h 163 1024 [0x2d2feb5fd4b5a9453551577e54df95f57f72a2b95d5ca7aea7f9d6ff3fcff3fce55577771ce8715f56d8d2b2e3e15b4a5aed2d55cf72b267ffdda771cee39da7,0x559516f73f5afe59d2c29714b6b92c6a945adcfd6bc8939127224e7224e725a51272248939bae5b61726c5e64d932fffcb15726705b1b726c996d644958939,0x15a8b145f5afe59845d5528bcbf5afe598493294d1775266926499acc5ffe4d2555c572b26262697b4a3a4c752fa94b49a692624992668beb5fff72ae5ff2595,0x583e8bc8bed650aa835ef56a923def7bcf7bc6257bb198a1968d1306e8a2f790f3cf1855e7bda1ed0f517a8bc23ca2d512bcf2b3491e78f4f79e7bf9fc5fc94b,0x264d7f9fe7f9fe7f9fe731abbbb4ffcc76fee7df331a1acfdccc7732dd998e7ac769f1da7c7326bddbcc7ad5d682fb2244c6ac08bd83c8916b3de63d7bdefd0f,0xe7266582b99963ee665ace65ace64820cfb13882170082061b41113b451208a2411c843ed67bc208f666619570c3a58533299173330c5ae65d7c5939998e6257,0x1672fffffb9b6efffff602ffff642ffff6bfffb5ffff3330d1b9766ece6819999933a94d4d2a685cccccdd765acb59cce6739ce4cfad65a6b3fcccb8173f9cc,0x743da1ea2f51794baf10f08f099ef3cf7f3fffffffffcdcbffe6661b373fff9b77ffcccc362e1ab4d4a6d535efffffb599998d34d346b569a69a6bfffe7feced,0xb4f73f8e769ce7aede72d6a6912272560458302245e72d24b59ef7bdfa1ec1f45e45ea45790fb59ef79ef78e2b8d2f7694da344e1ba28e8d1468bde48f3cf3de,0x4eca4620a336d9d346636352a94735a1635575154ba971c75d4e715739ebdce175d4b9fe7f9fe7f9fe7f9ce4aeefe39feab9dc1aafbb516ec7cbae7baea09ae7,0x100003c290000efbe9c5050a5667bf6590b20c33dec5da0d5db12c8c48913b6b022c181122db633def3aabdef7adee9ee9eb7b6fb37833df67bdb6def3cf3aeb0,0x9665175b75c4c95bae252d5d4b89cfa545d468b0ec38f3a13b0e09c49871210b804121df490f2a49efde82409da289261d479090821f6b3d2daf1208afd1091e,0x7f4cffe977e8b95ffe8c9dffe8d53f4a9d4fd3094542caaaea2b340cca5c478d528f4a5984785ba9752e2a28aa1530a94a50f3a5450a82a29f55c4e1557cb92e,0x6d6b3df61345ba6d46d9ac9e5b1167dad6f384b7fea3eaabffb95fa7d54ba977d4af9ed4c3a7cd3e2dd4a5dfa2a953a953a94a5287bda9d4a9d53a9ffa99ebf,0x39bae352d3861c0dd0aa0e1868fc3c102acef01861866230cf19eedd9fd46199c3780c360cf1b061988c30c805e9412e68e2bded5d7bbcd98ffbd398efa7f524,0x16dbf66ad2eaa0b503b766ec9e16ecdc815c994f4d01a66253402dce175c6e1950c2861430a1850ce143383fee0cd431f7070370eb87cd91ae1878e0e062670,0xb535eef366436f4e622d6b3df61345ba6d46d9acfb2736c496b59c44b787821759de0db6f7bb76845196e9d2dd2d6e9b1bdd9b6df6b3def3cf426b390abe11f5,0x1c7d12a51d3712a2b7e67a44292ed50fb71dc8a5703cc352d7d63e8dd3bf48bdc3468a51ad6f6e95cd9910bd399b6db6ecddacdbed6fb76b590fb6b7b19d1a875,0x145ef4e66ed6b36eed6d16e9b51b66b376746d9d2b6b59c44b61611ed4b3a8b544e966119514d11b8b2730d10a46715343afd63eb1f458fac2fac7d610db833fa,0x1c19a818fffec0dffcf3ff35d2ae77fff9b9d6efffe6877cd4b5fc7cdd5aa07f1f3cd9919bd39b332deed6b2eceaceacbb376cb3edeed6b38becf3a95eb5b366,0x2dadb6db19bf767dacdb8bdb79d6af36da4d5ed964c7bbfffe8fdfffffffcf1a67547aa3b7e54dffcfff33169a394ce3a68ddfff0a07f0a06140c281850308d5,0x5c5ef3cf51a295dd147468a345ef792caf3c48f3ded0f687a8bd45e4debc43c23de39ef3cf102093df120df8b643c7c481019b7b659128adbb496be02db74dba,0xa82675a0503caa655efd02340251114044c688408f3cfb59e6151091e11e104104a3452fba28bdef3c43cf7b4343cf2a5743cf29a2f3d435a2f3c23c9a57891e,0x17bdef7bde7bc448a71581160c0891b3c92da1ec1f45e45e92d790fb59ef7bdef7bcf7bebe935b527d3dfa04a904a227d08f3c975109047dacf21e11e10410450,0x5494f6e85347939288bc938da248484107f5502d8eaa74d7ab955bb67a6553fa23c23c30c448a755811b3c8b68687bd53ac1ef5345efa1e917bed6422bc91ef,0x1798f6d6b5ac49650b08f7d84c3b0e52a84ec38409c268130e12888408a4d244febcf59f67bde20823c48f082727227d549e452549e4e42420824d0d0a4a92aa5,0x151af4db35ad6b588b1cb6df5611efb08410a7d89c4091384d021025179e2410450ed9f67bde20823c43c22594413366536f4e6b74db45b35a8d88b29949140b6,0x29b5292aab530a9ad306a9f52fa99d386a9552baa54a9208546c4e23444e23451208a2410412104104967d9e23c23defde6cca85e9cd6e9b68b66b51b3c92d6,0xd9dd9dd9dd9dd9d88f08f08f08f08f08f08f08f38bb7aca5e35a977558aa753de969557aa3d3ce99f551a9f546a955556a9dd43698d550a9d53fe9c954da9c5,0xd1cca3999967767767767767767767767623c23c23c23c23c23c23c23ce2edeb2978034005158a900015474141468a2a551f6af7a3dabdd1f6c7db1b3bb3bb3b,0x17133b4e26769d6cb64a6bb7ad75b7bc8105a6f8901bc4620f7fd6db672074db7f74db7b205b6db6d8cdbdb7bde7bcde68ca2b1dbd6651d199a28e651d17abd68,0x2f35e97956fab55b8b5b95c6dd9bb37651baeb75743abad95dc3373dcb85bbe955c99dc5ab6dfba4f526b8f8b5d5a6bb83866eb9fe7f9fe7f9fe7f9d38aeee26,0x17bcf224575ac08b060448bd83c8b6dbdec7dbd6f74f74f5bdb7d9bb3df9edef6db7bd2daf79ef38bdf9b32e17a7374db359f6b5928afd259f67dad6b7e059ef,0x2e9b6dbba41b6db6d0aad9436f6def6def6d79bd2519948657bddbe08178aa282850cdb7e1e0bb567780cce1bc1b6ed65ba74b74b5ba6c6f6ddacfb59e9cd19e,0x48105faf8906db6dfff16f49]) (by decide +kernel)) (f7 n34d7_1 (Y n34h 163 1024 [0x96612395d7cae8852c7c5fee2015d79ae925fa45523a52d2722b8d57eabddf97d221490ba84db8ae5e2ad34b31fe7f9c9fe2f9fe74eabbb9e9cf44d39e9da2,0x71bb37edef7bdef3de79122c156045f833d6f74f74f5becfc6c67d9b7bdef717bde7bcfcd997fbd39ad67bdef1ceb3ecfb5ad67bcd8b858bd523e296d57dabbd,0xb097fffbfd88bf446bb0d5d01aec2d7fffe8c5ffdf3ff741effef77feee3beff3fcff3fcff3fce9dd777b4e7fbb4f69cff7224583ac08bf1fed6f74f74f5becf,0x9019b5b6e9b74dadbb5866fdb76b59f66de7bcda79688336663ef4e6ccb3ab2ecbb3ab659bb3ec365ac35acaedb3d679c6cfb59c6c27fffffffff9e94d0ac3d,0x16c6666b67656b2b6d8c3369ed1994a331e96b2e6b82bc6b36b05195bb9b33257a7359d59765d9d59f66edeecfe9b66b59bf76b595eb67acf38d9f6b1020c8df1,0x161296612057373356ecb811db4ebad6d652ad34b933c992ce16739cf21359e4cb449f5e4cf27264810662f8901bc4620db6d8dff16f92e9b6dbda41b6db6c6,0x1002031006398406668059b7dfb627751867bd8b176ed40bb00d9b858cad2b8b7b966edd9b8b339761fb7e7dd3f2e4c4e5571eb31597bf2bae2ccca3b4abacb5,0x1682bddbddbddbddbddbddbddbddbd42af7bdc5fe1e0cfd677830199c3111bc06c1b065ba74b74b5ba6ed8dbde33da0afb3ecdbb7bb7bcf79ea0d1800019aa40,0x72767c3c1a2acef0199c3780d8b74e96e96b74dbf1bb5ad6b3ecf79ef3d46a3630c22d0dbd66116198c08e6116033386223780d8360cc1ec1e45e45f8fc78cf,0xbde6d48a441f52bff57f3fb94acab3ffa8f5aafe715fc893fcfd4afa274c8ad1d5dee54acff2745535d55fcff2ace4ece4ece739cff2d672767f951ee4ece4e,0x483557c487d6db6dd574db7f74db77755b6ddacdfb6c6f6ddad67d9b79ef36a654202041a8be2416dba6dd36b6db6fc7c48106fdd86f6dbdbb3ecde918b6ede,0x6e3ba972e16ef3b0ac79d8f3b0b15bbcec34771a9b9ac79d4c5d4c29b7067e7633666b6f4e6b3ab2ecbb3ab3ecdbed61acddad61961b67acf38d9eae5b096b10,0x139ab5f56abffffe601618185f26be607fe460346034a75301a300c068daaa535f7e65cd55c7f55c79761b556ea2a8aba97519ab75d750d46c2d33269af36e703,0x4e7a6b656b0d6163b8d630f0d4e3586b319986b0d6150b8336b1fffcbf9ffffe937cbffffc8d1b98cad2f91a77f77fe5ffffe4655cc5ea97c8cdbf6e2ffe481d,0xa3373299460ee66665d4a5cd51546a994ca354ca65294a5151ad51a6a9f32fee61ff33333330f9a5c56e6b476ecc3c368ae6666195d4d86b9f4787998bfdc3,0x175e2ea64cc974da98a1bf17ba7ba7cc97b6f53368257943ddbdd3dd3ddbdb7bb6ddbddbd53af7bf497fe86055653eac52b33328aa2b2ea653332ec47aa94c3d,0x17433a1a64ba6c6286fc5d3af17532664ba6f4da66c628281bc5d3a19d0d325d363699b186186552f246e4f246d25d692e9c8b785d25d3af16dd36e9b20df8ba,0x7ff3f995f57f622fcccba6be5351add564ab2d43b0d1a1c6a50e6b0877d6872f087610ec21d856156b83343b1c975c974e55bcaf25d3af16dd36e9b20df8ba,0x21a68d2ee5a9b9aa7d6ba069a069a069a52ea5157a1a681a434d0afae3966f537ee1bb4a3a786da56d6b655b3a6ddfadc9abfdca703b8da6aa52d6a51a554cb5,0x1cc694a6958ad34d34d5c24ace0b765d72f16dbdb9b6b71b97eb72eaffffd3f4b97fb95752ea3376e482dd72ee5b176efad7f45a9995b9abedbaea5171b72cd6e,0xbd8bb7bb717ab55ef7b8bf1265fffffff17fcfdcac5e2da7aa3eaa96e5d5a958ac486e62f16c65c47efd6e4d5ff333105aa52df567b8d662f16a71acfad7fcc,0xbb7bdbdedef6f7b7bdbcdbdedef696d79dbcb45778c308b996f58a22c0a0a18115288fb57b61ed5ec8fbcf78c1ec1e45e45f8fc7b17fb7bb7bb7bb7bb7bb7bb,0xd9dbc23c23c23c23c23c23c23c2297acf38bb00d00145cfa4000551d0df8b745b20dfb20298fbd1ec014c7dd16db27b6f43b287745da9db6edb23683562ed8fb,0x17767767766eceecede11e11e11e11e11e6de11e114bd679c5da86850a2e8568141428e8681a0d14541428e8199c3511bc062418906b3bb3bb3bb3bb3bb3bb3b,0x7eb47d5174ed49f5f547437e2dd16c837a2a4a93451fafaa2d904376776776]) (by decide +kernel)))
  have e7:96 = n34d7.length:=by decide +kernel
  have f8:=S n34cfg (nx:=n34x7) q7 e7 rfl
  have q8:L n34T 8 n34d8:=(f8 n34d8 (Y n34h 163 512 [0xe666307b07917917e0e766663d4f5ea9af76f76f76f76f76f76f76f76f5457bdee2ffb0c7de987dff238fc23f7e663c2bbee663dff58e663cf58f717e3dc5f8f,0x8de0360d8360c30c30cabae2338b88df6760d7a677c6ff860d9e1f1b333930672dcc19d17306711b06711b06c61845556f598458663023984585eaf4c08e611,0xbc008fdef3ac71f8c58bd8b1f62662f717b17f8e7b8bf19d9e0acb7accf0676633bc333c19c33386f01bc06c920cccc199d7abd33bc333c33330662c46670d7a,0x91605050c08a9447d9014c7db0f600a63ec8fb63ed8b07b07917917abebd635ec748c58fb62f76f76f76f76f76f76f76f76f5857bdfe39ff60c5e4061f7fc8b1,0x251ec87b57b6fde37efdfbf6b6a547b2a0a8f7ff162d903c7edfc8316c0087dbe462de67b6f562c5b75562c5b52e2c7db16e014a863edc5b006000456548000a,0x233163652e3a41349680d50d208e3600f10020b7a4000510f16fc5b20d906fd9014c7df8fb00531f643248333db16fc4a0a3c4829441bcc6d6b58fb63ed8f8fb,0x8cc57746b74dba6d9ad9aca7b65d563a462c6da41ba445013308a022808a02280c2280c22e6896b2809fe9d259a0e9fdbf9b49650cdfb3a6e932d9a4d2584da4,0x1a92d5274fedfcdf56facdfb1e9855b6fd60d63662c3ba4b66594b8fd09f56815fa62d11c6ca1d2a199795a05050cdd2d0341d39941433748cce1b30de032d6b1,0xfd66625a93ebeb374b7e2de66c837d352549d39bebeb33798ddba6dd36cd6cd839d9966156ecafb6605e913e84cc27d09f4d89f58dfd09f422fe896b7d09fe9,0x3a1a1a0a54a953a1a1a1a0a54a952b6aabad5ad0ba1a1a1a0a54a952bfaa8ad4acfab9ab0ad2aceba1a1a1a0a54a952cdaa6ad3acbaccaaead1acaaa54a9fae9,0xb16ed63f60325e32587dff222678988fdec9ac8b8fc6d56cd7e934833162f76f76f76f76f76f76f76f76f6757bde267899ee2f133dc5ea54a952d6ba0a54a9d0,0x176dbb7bb7b3ebdef3d3cf4db8bcf4f716c4cc04c45b94648984c4580c9192c088984c4580c91864b3862226184de03311988cc1ec1e45e45ec0af6dd7e90662f,0x38df8bd83c83c8bd855bc7e392e2eabdc35fa1f49de2939b7d549ce2be3f6d4fcf440f4dd6a9ea85487dbfa6156d7d57b58b6c5c15b35bcc7bb7bb7bb7bb7b6f,0x8da46d695675eb5d75b35bf11b906203720cd8d8d8c30c37236e23720ce2db42f20dc9c831ebc4f441c75271e8f443c5bf16c83641bf149c93bc481e8f441bc,0x906c837e2a48ca4b38621c8372780cc5bc1b18e687d49f1525b7dd525d97c7eda9ff210e46eb779299487db62c5bcc1bc549527c487272106f31b5dd198bbab1,0xdba6d9ad9aca9b670d63a4b31b31f6c5bb58f48850266114279c279c235eb1f38471b31b2962e2279dec463ec469512d6f384e4f1e420edaa4f27210f16fc5b,0x1c133047111c446a512d6711003a40333da9000159ba4a0a3a732959bf62074b1b7fa7f600ccc6dfccc6d8c72cf4ac7dabdf4fb57bccc7db1f6eeac58b1f76e9,0x72dfe9fdb3365bf9ba733a736666ccce9bd5eba73666663996cb3c6e66665ba6dd36cd6cd9f56cb666392e59636cdbbd225e84cc2608d8b8e2265b2ca71c4471,0xabdab18fbcf7998c7145050a28528a18d733de7b735ccccc63efdb157b28f651ed5edc7de7bcf6e3ef3de7bf7efdfb6ad71f6e2e3ef3a7333e2deb3337ed7ae9,0x163d51d7e573d6255557c571d5e55957b56e552a54a952a54a952a54a96b552a54a9538ac53e6deb14affbbd2b3dfd5ff78acf7f528a0a1450a5146667b57b57b,0x156d52d7f57bd5c55257ed7955bd5657cd76d]) (by decide +kernel))
  have e8:14 = n34d8.length:=by decide +kernel
  have f9:=S n34cfg (nx:=n34x8) q8 e8 rfl
  have q9:L n34T 9 n34d9:=(f9 n34d9 (U 256 64 [0x7b02c0707072c2c2c2c070707072c2c2c2c07070707a6a4afac2c2c2c2c07070707a8a3aeaba7a5adaa07070707070707070707070707070707a90707070707,0x70707]) (by decide +kernel))
  exact hh5 n34B q9 (by decide +kernel)

def raw:Nat:=13801491652126751996
def wit:Circuit:=⟨[⟨.or,[5,4]⟩,⟨.or,[6,1]⟩,⟨.or,[6,3]⟩,⟨.and,[2,1]⟩,⟨.not,[9]⟩,⟨.and,[10,3]⟩,⟨.or,[7,2]⟩,⟨.not,[8]⟩,⟨.or,[13,11]⟩,⟨.and,[14,12]⟩,⟨.and,[1,0]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh6d legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):12 ≤ t:=by
  by_contra! hlt
  exact hh39 (T:=raw) (Tp:=n34T) (V:=12) (p0:=2) (p1:=18) (p2:=26) (p3:=30)
    (by decide +kernel) (by decide +kernel) n34B n34L h hlt
end PEqualNP.Outside.V_meta_132928__k12

theorem PEqualNP.Outside.V_meta_132928__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13801491652126751996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13801491652126751996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132928__k12.upper, PEqualNP.Outside.V_meta_132928__k12.lower⟩
