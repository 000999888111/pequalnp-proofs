import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130867__k12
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
def hh1 {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,hh1 u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ hh1 u bank a ∧
      hh1 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:hh1 u bank a) (hb:hh1 u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:hh1 u bank a)
      (hb:hh1 u bank b),motive p bank h →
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
theorem hh18 {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:hh1 u bank a):hh1 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh19 h))
  · exact Or.inl h
theorem hh4d {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh4f {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:hh1 u bank a) (hb:hh1 u bank b):hh1 u bank (combine op a b):=by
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
theorem hhf {R u} {bank v} (w:Wire R) (h:hh1 u bank v):hh1 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh6f {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:hh1 u bank a) (hb:hh1 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh1 u next (combine op a b) ∧
      (∀ v,hh1 u bank v → hh1 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem hh4e {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:hh1 u bank a) (hb:hh1 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh1 u bank x ∧ hh1 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh18 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh18 hu ha,hb,cost_inv a,rfl⟩
theorem hh68 {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:hh1 u bank a) (hb:hh1 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh1 u next (comb d a b) ∧
      (∀ v,hh1 u bank v → hh1 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4e hd ha hb
  rw [e,← cx,← cy]
  exact hh6f roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh3d {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh1 u next goal ∧ q + mass ws ≤ p + s:=by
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
theorem hh1c {u} {bank:List (Wire Row)} {a} (h:hh1 u bank a) :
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
    (h:Reach u (roots.map observe) p bank) (hit:hh1 u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh1 u bank (observe T) → L ≤ p
def hh5 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh44 (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh33 {u roots T L} (hp:proper T) (nT:hhc T = true) (nR:roots.all hhc = true)
    (essential:∀ a ∈ roots,hh44 T roots a)
    (noRun:hh5 u T L roots.toFinset):Lower u roots T (L + 1):=by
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
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:hh5 u (W T) K (rootsW R).toFinset) :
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
      hh5 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh5 u T cap ws.toFinset:=by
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
  ∀ s ∈ Ws,hh5 u (W T) k (s.map W).toFinset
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
theorem hh6 {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh3 {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem hh55 {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (hh3 rows) = kept k (hh3 rows a) (ws.map (hh3 rows)):=by cases k <;> rfl
theorem hh2d {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    hh3 rows (comb d a b) = comb d (hh3 rows a) (hh3 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh5c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (hh3 rows goal) s (ws.map (hh3 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh55,hh2d] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (hh3 rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (hh3 rows)))
    (hl:∀ q bs,Reach u roots q bs → hh1 u bs (hh3 rows goal) → L ≤ q) :
    L + mass (ws.map (hh3 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3d nc (hh5c rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh2e (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh1 u (roots.map observe) (hh3 f (observe a))) ∧
    ¬Constant (hh3 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh1 u bank (hh3 f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=hh3 f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,hh1 u bank (RF f v)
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
    (h:av u d P v = true):hh1 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh18 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:hh1 u bank (RF f a)) (hb:hh1 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh1 u next (RF f (nb o a b)) ∧ ∀ v,hh1 u bank v → hh1 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2d]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4e (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):hh1 u bank (RF f (P.getD i 0)):=by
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
    hh1 u bank (RF f v):=by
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
      (∀ v ∈ l,hh1 u bank (RF f v)) ∧ acc + sumc d l = s0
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
    ((kidW rest a b z ka kb).map observe).map (hh3 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh3 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh1 u bank (hh3 f (observe (W T))) → c.2.1 ≤ p
theorem hh7a {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh5 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh1 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh1 u bank v → hh1 u bank' v) ∧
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh3 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh1 u bank' v:=by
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
    (h:hh5 u (W T) k ((s.map (permN l)).map W).toFinset):hh5 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:hh5 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh5 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':hh5 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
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
    hh5 uB (W T) k (l.map W).toFinset:=by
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
    (hn:∀ s ∈ next,hh5 u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh5 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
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
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh5 u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    hh5 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh5 u (W T0) k (sx.map W).toFinset)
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
    hh5 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    hh5 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (hn:∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh5 u (W T) (k + 1) (s.map W).toFinset:=by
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
        hh5 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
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
    (hn:∀ sx ∈ next,hh5 u (W T) k (sx.map W).toFinset) :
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
theorem hh4 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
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
  have hs:∀ a ∈ rootsW R,hh1 true ((rootsW R').map observe) (hh3 f (observe a)):=by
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
      have av:hh1 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:hh3 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e:hh3 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
def PX (radix len b n:Nat) (ws:List Nat):Nat × PackedIx :=
  (radix,WX len b n ws)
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
theorem hh2 (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 648 18446744073709551616 32 [0xfffff0f000000000fffff00000000000ffffc8c800000000ffff4c4c00000000ffff000000000000fff0fffa00000000ffc8ffc800000000ff4cff4c00000000ff00ff0000000000fafafafa00000000f0faf0fa00000000f0f0fffa00000000f0f0fafa00000000f0f0f0f000000000cccccccc00000000ccccc8c800000000ccccc0cc00000000c8c8c8c800000000c0c8c0c800000000c0c0c8c800000000aafaaafa00000000aaaaaaaa0000000088c888c8000000005a5a5a5a000000004c4c4c4c00000000484848480000000044444c4c0000000000fa00fa0000000000f000fa0000000000cc00cc0000000000c800c800000000004c004c,0xff000000fffa0000ff000000ff000000fefe0000fefe0000fafa0000fafa0000faf00000faf00000f0fa0000f0fa0000f0f00000f0f00000f0f00000f0000000eeee0000eeee0000cccc0000cccc0000c8c8c8c8c8c80000c8c80000c8c80000afaf0000afaa0000afaa0000afaa0000af8c0000af8c0000af000000af000000aeae0000aeae0000aafa0000aafa0000aaaa0000aaaa0000555500005500000050500000505000004c4c00004c4c00000f0f00000f0000000f0c00000f0c00000f0a00000f0a00000f00fafafffa00000f0000000f0000000e0e00000e0e00000c0c00000c0c00000a0a00000a0a00000000fffffafa00000000fffff0fa,0xff00f000ff00f000ff00aa00ff00aa00ff00a000ff00a000ff005000ff005000ff000000ff000000fa00fa00fa00fa00f0aafa00f0aafa00f00ff000f00ff000f000fa00f000fa00f000f000f000f000cc00ccc8ccc8cc00cc00cc00cc00cc00c800c8c8c8c8c800c800c800c800c800c800c80000000000aaf0fa00aaf0fa00aa00aa00aa00aa0055005f000000000055005000550050004c004c004c004c0000ffff0000ff000000ffff000000000000fff00000fff00000ffee0000ffee0000ffcc0000ffcc0000ffc80000ffc80000ffaa0000ffaa0000ff500000ff500000ff4c0000ff4c0000ff00ff00ff000000ff00fafafffa0000ff00f0f0fffa,0xf0f0a000f0f0a000f0f05000f0f05000f0f000a0f0f000a0f0f00000fff00000f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a00000f0a00000f050f000f050f000f0500000f0500000f00afaa0f00afaa0f00af000f00af000f000f000f000f000f0005000f0005000e0e0e0e0e0e0e0e0c3c0c3c0c3c0c3c0c0c0c0c0c0c0c0c0c040c040c040c040afa0afa0afa0afa0a0aff0a0a0aff0a0a0a0f0a0a0a0f0a0a0a0a0a0a0a0a0a08084c4c08084c4c050f050f05000500050f0000050f00000505050505000500040c040c040c040c0404040404cc04cc040404040404040400ffffff0000000000ff00ff00aa00a000ff00ff00000000,0x37ff000037ff0000373f0000373f0000373737370000000037370000ffff0000373700003737000037003700ff00ff003700370037003700333333333300330033333232fffffafa333330323333303233333030333330303333000033330000330033003300330032323232fafafafa3232323232fa32fa32323232323232323230323032303230303230323032303230303232f0f0fafa303030303030303012121212121212120fff0ff00fff0ff00fff0aaa0fff0aaa0fff00ff0f0f00000fff00f00fff00f00ff00ff00ff00ff00faf00a00faf00a00faf00000faf00000f0f0f0f0f000f000f0f0f0f000000000f0f0f000f0f0f000f0f0a0a0f0f0a0a,0x505050f0505050f05050505050f050f0505050505050505050505050500050005040ffcc5040ffcc50005f0050005f004c4c4c4c4c4c4c4c4c4c4c4c4c0c4c0c4c4c4c4c4c004c004c4c4c4c000000004c004c004c004c004848484848484848484848480000000044c444c444c444c44444ff444444ff4444444f4444444f4444444ccc44444ccc44444c4c44444c4c44444c4444444c44444444cc444444cc4444444c4444444c444444444444444444444440444444404444440044444400444440444444404444444040444440404444400044444000440444044404440440c840c840c840c840404040404040403f3f00003f3f000037ff37ff00000000,0x5a5a5a5a0000000055ff50f055ff50f055f550f055f550f055555fff0000000055555f5f5555505055555f5f55005f0055555f5f00000f0055555f5f0000000055555555550055005555555055555550555555005555550055555050555550505555505055555000555550005555500055550050555500505555000055550000555055505550555055445f4c55445f4c554455445544554455055000550550005500f5f05500f5f055005f0055005f0055005500550055005500500055005000545454545454545450ff505050ff505050fa50fa50fa50fa50f050f050f050f05050ff505050ff5050505f5f0000000050505f5050505f5050505a5a50505a5a,0x8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88c888c888c888c888aa88aa88aa88aa8888ff888888ff8888888f8888888f8888888f8088888f8088888ccc88888ccc88888c8c88888c8c88888c8888888c88888888cc888888cc8888888c8888888c888888888888888888888088888880888888808088888080888880008888800084848484848484848080808080cc80cc7777777077777770777777007777770077777070777770707777000077770000775573507755735073507350735073505f5f5f5f5f005f005f5f5f5f00005f005f5f5f005f5f5f005f5f50505f5f50505f505f505f505f505f485f485f005f005f005f005f005f005a5a5a5a5a5a5a5a,0xaaaaffffaaaaffaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaafafaaaaafaaaaaaafaaaaaaafaaaaaaafa0aaaaafa0aaaaaeaeaaaaaeaeaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa0aaaaaaa0aaaaaaa0a0aaaaa0aaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa000aaaaa000aaaaa000aaaa0a0aaaaa0a0aaaaa00a0aaaa00a0aaaa0000aaaa0000aa88af8caa88af8caa0aaa0aaa0aaa0aaa0aa000aa0aa000aa00faf0aa00faf0aa00af00aa00af00aa00aa00aa00aa00a0ffa0ffa0a0a0a0a0f0a0f0a0f0a0f0a0a0ffa0a0a0ffa0a0a0afaaa0a0afaaa0a0a0f0a0a0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0a0a0a0,0xc4c4c4c4c4c4c4c4c0c8c0c8c0c8c0c8c0c0c0c0c0c0c0c0bbbbbbb0bbbbbbb0bbbbbb00bbbbbb00bbbbb0b0bbbbb0b0bbbbaaaabbbbaaaabbaab3a0bbaab3a0b8b8b8b8b8b8b8b8b300b300b300b300afffa0ffafafa0a0afff00ffafaf0000afafafafafaaafaaafafafafaf00af00afafafa0afafafa0afafaf00afafaf00afafa0a0afafa0a0afaf0000afaf0000afaf0000af0f0000afaaafaaafaaafaaafa0afa0afa0afa0af8caf8caf8caf8caf0fa000af0fa000af0f0000af0f0000af00af00af00af00aeaeaeaeaeaeaeaeaaffaafaaaffaafaaaffa0ffaaaaa0a0aaffa0ff00000000aaffa0f0aaffa0f0aafaaafaaafaaafaaafaa0f0aafaa0f0,0xcccccccc00000000ccccc8c8ccccc8c8ccccc8c800000000ccccc0ccccccc0ccccccc0cc00000000ccccc0c8ccccc0c8ccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccc4444cccc40cccccc40cccccc0000cccc0000cc0ccc0ccc0ccc0ccc00cc00fefafefacc00cc00ccc8ccc8cc00cc00cc00cc00c8ffc8ff00000000c8fac8fac8fac8fac8c8ffff00000000c8c8c8c8c8ccc8ccc8c8c8c8c8c8c8c8c8c8c8c8c888c888c8c8c8c8c800c800c8c8c8c840004000c8c8c8c800000000c8c888c8c8c888c8c8c88888c8c88888c8c84040c8c84040c8c80000c8c80000c8c0c8c0c8c0c8c0c800ff00c800ff00c800c800c8c8c8c8c800c800c800c800,0xcfc0cfc0cfc0cfc0cf00cf00cf00cf00cdcfcdcfcd00cd00ccfeccfeccfeccfeccccffffcc00ff00ccccffcc0000ff00ccccefccccccefcccccccfcccccccfcccccccfcc00000f00cccccccccccccccccccccccccc88cc80cccccccccc88c080cccccccccc0ccc04cccccccccc0cc000cccccccccc04cc04cccccccccc00cc00cccccccccc00c000ccccccccc800c800ccccccccc000c000cccccccc8c008c00cccccccc88888080cccccccc88008800cccccccc80808080cccccccc44044404cccccccc44004400cccccccc0c0c0404cccccccc0c040c04cccccccc0c000c00cccccccc04040404cccccccc0000cc00cccccccc00000c00cccccccc00000404,0xf0f00050f0f00050f0f00000f0f000f0f0f00000f0f00000f0c0ffccf0c0ffccf0a0ffaaf0a0ffaaf0a0f0a0f0a0f0a0f050f050f050f050f000ff00f0f0fffaf000ff00f000ff00f000faaaf000faaaf000fa00f0f0fafaf000fa00f000fa00f000f000f000f000efefececafafa0a0eeeeeeeeeeeeeeeeeeeeececaaaaa0a0eeeee0e0eeeee0e0ececececececececeaeaeaeaeaeaeaeadfccdfcc5f005f00dfc8dfc85f005f00ddccdfcc55005f00ddc8ddc855005500dcdcdcdcdcdcdcdccfcfcfcfcf00cf00cfcfcfcccf0fcf00cfcfcccccf0fcc00cfcfc8c80f0f0000cfcfc0c0cfcfc0c0cfcf0000cfcf0000cfcdcfcdcf00cf00cfcd0000cfcd0000,0xf5f5f5f5f5f0f5f0f5f5f5f5f500f500f5f5f5f0f5f5f5f0f5f5f500f5f5f500f5f5f0f0f5f5f0f0f5f0f5f0f5f0f5f0f4f4f4f4f4f4f4f4f0fff0fff000f000f0fff0ff00000000f0ffa0aaf0ffa0aaf0fafffff000ff00f0faf0faf0faf0faf0fa0000f0fa0000f0f0fffff0f0fff0f0f0fffff000ff00f0f0ffff00000000f0f0fffaf0f0fffaf0f0fffa0000ff00f0f0fff8f0f0fff8f0f0fff0f0f0fff0f0f0fafaf0f0fafaf0f0fafaf000fa00f0f0fafa00000000f0f0f0fff000f000f0f0f0f0f8f8f8f8f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f030303030f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0f05050f0f05050f0f000f0f0f000f0,0xff000000ff000000fefefefefefefefefefcfefcfefcfefcfcfefcfefcfefcfefcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fafafafafafafafafafafafafaf0faf0fafafafafaaafaaafafafafafa32fa32fafafafafa00fa00fafafafa50505050fafafafa32323232fafafafa0000fa00fafafafa00000000fafafa00fafafa00fafaf0f0fafaf0f0fafaaafafafaaafafafaaaaafafaaafafafaaaaafafaaaaafafa5050fafa5050fafa0a0afafa0a0afafa00fafafa00fafaf0fffffa00ff00faf0fff0faf0fff0faf0faf0faf0faf0faf0faf0fa00fa00faf00000faf00000faaafaaafaaafaaafa0afa0afa0afa0afa00fa00fa00fa00f8f8f8f8f8f8f8f8,0xffaaf0a0ffaaf0a0ffaa0f0affaa0f0affa0ffa0ffa0ffa0ff55ff50ff55ff50ff55f050ff55f050ff50ff50ff50ff50ff50ff5050505050ff4cff4cff4cff4cff4cff4cff00ff00ff48ff48ff00ff00ff44ff44ff44ff44ff37ff00ff37ff00ff0fff00ff0fff00ff0ff000ff0ff000ff0faa0aff0faa0aff0cff0cff0cff0cff00fff0ff00fff0ff00ff0cff00ff0cff00ff00fffafffaff00ff00fff0fffaff00ff00ffc8ffc8ff00ff00ff4cff4cff00ff00ff00ff00ff00ff0005000500ff00ff0000000000ff00fa00fffffafaff00f000ff00f000ff00aa00ff00aa00ff00a000ff00a000ff005000ff005000ff000f00ff000f00ff000000ffff0000,0xffff00ff00000000ffff00faffff00faffff00f0ffff00f0ffff00aaffff00aaffff0000fffffafaffff0000ffff0000ffff0000ff000000ffff000000000000fffcfffcfffcfffcfff0fffafff0fffafff0fffaff00ff00fff0fff0fff0fff0fff0ff50fff0ff50fff0aaa0fff0aaa0fff05550fff05550ffeeffecffaaffa0ffccffccffccffccffccffccff88ff80ffccffccff00ff00ffccffcc05040504ffccffc8ff00ff00ffccffc0ffccffc0ffc8ffc8ffc8ffc8ffc8ffc8ff00ff00ffc8ffc8c8c8c8c8ffc8ffc800000000ffc80000ffc80000ffafffa0ffafffa0ffaaffaaffaaffaaffaaffa0ffaaffa0ffaaff00ffaaff00ffaafaaaffaafaaa,0xffffc8c800000000ffffc8c0ffffc8c0ffffc800ffffc800ffffc0c0ffffc0c0ffffaf00ffffaf00ffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaff00aa00ffffaa00ffffaa00ffffa0f0ffffa0f0ffffa0a0ffffa0f0ffffa0a0ffffa0a0ffff5555ffff5500ffff5555ff005500ffff5555f0f05050ffff5500ffff5500ffff50f0ffff50f0ffff5050ffff50f0ffff5050ffff5050ffff5050ffff5000ffff505050505050ffff4c4cffff4c4cffff4040ffff4040ffff3032ffff3032ffff3030ffff3030ffff0f0fffff0f00ffff0f0fff000f00ffff0f00ffff0f00ffff0a0affff0a0affff00ffffff0000ffff00ffff000000ffff00ffa0a000a0,0xffffffff0f0f0000ffffffff0f00af00ffffffff0f000f00ffffffff0f000500ffffffff0000ff00ffffffff0000af00ffffffff00000f00ffffffff00000000fffffff0fffffff0ffffffc8ff00ff00ffffff50ffffff50ffffff00ffffff00ffffff00ff00ff00fffffcfcfffffcfcfffffcfc05050404fffffafafffffafafffffafaff00fa00fffffaf0fffffaf0fffffa00fffffa00fffff0fafffff0fafffff0f0fffff0f0fffff0f0fffff000fffff0f0ff00f000fffff0f055555050fffff0a0fffff0a0fffff050fffff050fffff000fffff000ffffccccffffccccffffcccc05050404ffffc8c8ffffc8c8ffffc8c8ffff0000ffffc8c8c8c8c8c8,0xffffffffff00aa00ffffffffff00a000ffffffffff005000ffffffffff000f00ffffffffff000000fffffffffa00fa00fffffffff0f0f0f0fffffffff000fa00fffffffff000f000ffffffffcc00cc00ffffffffc8c8c8c8ffffffffc800c800ffffffffb300b300ffffffffafafa0a0ffffffffaf00af00ffffffffaaaaaaaaffffffffaaaaa0a0ffffffffaaaaa000ffffffffaaaa00a0ffffffffaa00af00ffffffffaa00aa00ffffffffa0a0a0a0ffffffff55055000ffffffff55005f00ffffffff55005500ffffffff55005000ffffffff50f050f0ffffffff50505050ffffffff4c004c00ffffffff37370000ffffffff37003700ffffffff0f0f0f00,0xfffffffffffff0f0ffffffffffff0000ffffffffffaaffa0ffffffffffaaf0a0ffffffffff0fff00ffffffffff0ff000ffffffffff00ff00ffffffffff00f000]
def n0T:=0x4646464646464646
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 3 5 n0X:=hh4 n0B n0tp (hh2 _ _) (by decide +kernel)
def n0w:Code:=K 21 0x1f2164 1024 409 [0x1003f88c1aa885d918a61db6998e]
def n0d1:=F Wd 648 (Y n0w 664 1024 [0x109af])
def n0x1:=(B n0d1)
def n0d2:=F Wd 648 (Y n0w 664 1024 [0x1466df6d76c7])
def n0x2:=(B n0d2)
def n0d3:=F Wd 648 ((U 512 56 [0x69aed18]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1:L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3:L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x72]) (by decide +kernel))
  exact hh6 n0B q3 (by decide +kernel)
def n1T:=0x2626262626262626
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 3 5 n1X:=hh4 n1B n1tp (hh2 _ _) (by decide +kernel)
def n1w:Code:=K 23 0x7c9868 1024 409 [0x6998d4f4ff2f46fa6176a228976518]
def n1d1:=F Wd 648 (Y n1w 664 1024 [0x2f707])
def n1x1:=(B n1d1)
def n1d2:=F Wd 648 (Y n1w 664 1024 [0x934dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 648 ((U 512 56 [0x69aed18]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1:L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh6 n1B q3 (by decide +kernel)
def n2T:=0x426042604260426
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n2Z:List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (JC 16 5 0x4714514214010))
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,5,10],[0,3,4,6,7,8,9,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 5 4 12 n2X:=hh4 n2B n2tp (hh2 _ _) (by decide +kernel)
def n2w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n2d4:=F Wd 648 (Y n2w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4:L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh6 n2B q4 (by decide +kernel)
def n3T:=0xb8b8b8b8b8b8b8b8
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 4 4 n3X:=hh4 n3B n3tp (hh2 _ _) (by decide +kernel)
def n3w:Code:=K 7 0x64 1024 409 [0xa61a65d918]
def n3d2:=F Wd 648 (Y n3w 664 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh6 n3B q2 (by decide +kernel)
def n4T:=0x7c7c7c7c7c7c7c7c
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[1]],[2,3,4,5,6],[0,1,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 5 3 n4X:=hh4 n4B n4tp (hh2 _ _) (by decide +kernel)
def n4w:Code:=K 15 0x7914 1024 409 [0x460ff3ccaa69976a6288]
def n4d1:=F Wd 648 ((U 512 56 [0x34cff]).take 2)
def n4x1:=(B n4d1)
def n4d2:=F Wd 648 (Y n4w 664 1024 [0xb5863])
def n4x2:=(B n4d2)
def n4d3:=F Wd 648 ((U 512 56 [0x69aed18]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1:L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh6 n4B q3 (by decide +kernel)
def n5T:=0x4c7c4c7c4c7c4c7c
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,4,12)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 5 0x4614414314110))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[2,3,4,5,6,10,11,14],[0,1,7,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 5 8 8 n5X:=hh4 n5B n5tp (hh2 _ _) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n5d4:=F Wd 648 (Y n5w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4:L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh6 n5B q4 (by decide +kernel)
def n6T:=0x44744c7c44744c7c
def n6R:List Nat:=[0,1,2,3,4]
def n6E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,4,12),(4,3,19)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def n6Z:List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x86421) n2B n2L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 9 0x6716514614416216014314110))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[2,3,4,5,6,10,11,14,18,20,21,22,26,30],[0,1,7,8,9,12,13,15,16,17,19,23,24,27,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 9 14 16 n6X:=hh4 n6B n6tp (hh2 _ _) (by decide +kernel)
def n6w:Code:=K 11 0x724 1024 409 [0x7a5a65d918a621a]
def n6d5:=F Wd 648 (Y n6w 664 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 6:=by
  have f5:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 4) rfl rfl
  have q5:L n6T 5 n6d5:=(f5 n6d5 (U 16 128 [0x876543210000]) (by decide +kernel))
  exact hh6 n6B q5 (by decide +kernel)
def n7T:=0xacacacacacacacac
def n7R:List Nat:=[0,1,2]
def n7E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 4 4 n7X:=hh4 n7B n7tp (hh2 _ _) (by decide +kernel)
def n7w:Code:=K 7 0x64 1024 409 [0xa61a65d918]
def n7d2:=F Wd 648 (Y n7w 664 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 3:=by
  have f2:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 1) rfl rfl
  have q2:L n7T 2 n7d2:=(f2 n7d2 (U 2 512 []) (by decide +kernel))
  exact hh6 n7B q2 (by decide +kernel)
def n8T:=0xaeacaeacaeacaeac
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[2,3,5,7,9,10,11,13,15],[0,1,4,6,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 0 9 7 n8X:=hh4 n8B n8tp (hh2 _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n8d3:=F Wd 648 (Y n8w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3:L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n8B q3 (by decide +kernel)
def n9T:=0xeefceefceefceefc
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[2,3,4,5,6,7,9,10,11,13,14,15],[0,1,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 12 4 n9X:=hh4 n9B n9tp (hh2 _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n9d3:=F Wd 648 (Y n9w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n9B q3 (by decide +kernel)
def n10T:=0xeefeeefceefeeefc
def n10R:List Nat:=[0,1,2,3,4]
def n10E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[2,3,4,5,6,9,10,13,14,17,18,20,25,26,29,30],[0,1,8,12,16,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 0 16 7 n10X:=hh4 n10B n10tp (hh2 _ _) (by decide +kernel)
def n10w:Code:=K 11 0x724 1024 409 [0x7a5a65d918a621a]
def n10d4:=F Wd 648 (Y n10w 664 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 2 512 []) (by decide +kernel))
  exact hh6 n10B q4 (by decide +kernel)
def n11T:=0xaaecaaecaaecaaec
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 0 9 7 n11X:=hh4 n11B n11tp (hh2 _ _) (by decide +kernel)
def n11w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n11d3:=F Wd 648 (Y n11w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n11B q3 (by decide +kernel)
def n12T:=0xbcbcbcbcbcbcbcbc
def n12R:List Nat:=[0,1,2]
def n12E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 5 3 n12X:=hh4 n12B n12tp (hh2 _ _) (by decide +kernel)
def n12w:Code:=K 15 0x7914 1024 409 [0x460f32e4aa69976a6288]
def n12d1:=F Wd 648 ((U 512 56 [0x34cb9]).take 2)
def n12x1:=(B n12d1)
def n12d2:=F Wd 648 (Y n12w 664 1024 [0xb3863])
def n12x2:=(B n12d2)
def n12d3:=F Wd 648 ((U 512 56 [0x69aed18]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 4:=by
  have f1:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 0) rfl rfl
  have q1:L n12T 1 n12d1:=(f1 n12d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n12d1.length:=by decide +kernel
  have f2:=S n12cfg (nx:=n12x1) q1 e1 rfl
  have q2:L n12T 2 n12d2:=(f2 n12d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n12d2.length:=by decide +kernel
  have f3:=S n12cfg (nx:=n12x2) q2 e2 rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh6 n12B q3 (by decide +kernel)
def n13T:=0xbabcbabcbabcbabc
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,1,2],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zNil))))
def n13C:=(BC (JC 32 5 0x104011c28a1))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[]],[2,3,4,5,7,9,11,12,13,15],[0,1,6,8,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 5 10 6 n13X:=hh4 n13B n13tp (hh2 _ _) (by decide +kernel)
def n13w:Code:=K 21 0x1f2498 1024 409 [0x298a2ccf1be8876da6462147a576]
def n13d3:=F Wd 648 (Y n13w 664 1024 [0x38c37a97])
def n13x3:=(B n13d3)
def n13d4:=F Wd 648 (Y n13w 664 1024 [0xe7a3a1b5427])
def n13x4:=(B n13d4)
def n13d5:=F Wd 648 (Y n13w 664 512 [0xaa1])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 6:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3:L n13T 3 n13d3:=(f3 n13d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x42f5006]) (by decide +kernel))
  have e4:3 = n13d4.length:=by decide +kernel
  have f5:=S n13cfg (nx:=n13x4) q4 e4 rfl
  have q5:L n13T 5 n13d5:=(f5 n13d5 (U 8 170 [0x249e4924773492492492]) (by decide +kernel))
  exact hh6 n13B q5 (by decide +kernel)
def n14T:=0xaebcaebcaebcaebc
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[0,1,2],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zNil))))
def n14C:=(BC (JC 32 5 0x104010c2821))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[]],[2,3,4,5,7,9,10,11,13,15],[0,1,6,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 5 10 6 n14X:=hh4 n14B n14tp (hh2 _ _) (by decide +kernel)
def n14w:Code:=K 21 0x1f2498 1024 409 [0x298a2ccd2328876d764620f7a5a6]
def n14d3:=F Wd 648 (Y n14w 664 1024 [0x38c378b7])
def n14x3:=(B n14d3)
def n14d4:=F Wd 648 (Y n14w 664 1024 [0xe7a329b4527])
def n14x4:=(B n14d4)
def n14d5:=F Wd 648 (Y n14w 664 512 [0xa29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 6:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3:L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 8 170 [0x42f5006]) (by decide +kernel))
  have e4:3 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5:L n14T 5 n14d5:=(f5 n14d5 (U 8 170 [0x249249e4af3492492492]) (by decide +kernel))
  exact hh6 n14B q5 (by decide +kernel)
def n15T:=0xaabaaebcaabaaebc
def n15R:List Nat:=[0,1,2,3,4]
def n15E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,6,[0,1,2,3],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n14B n14L (by decide +kernel)) (zNil))))))
def n15C:=(IC 16 (BC (JC 64 16 0x4369699618920688011d9466515944648d922648592065ad969658)) (IC 16 (BC (JC 64 16 0x4769691218d4469948e22365890c12386350da8f216a3085a218505a5a69416a065050)) (BC (JC 64 9 0x1159624285951a24665891a18d4769161456969a515a))))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[],[1,3]],[2,3,4,5,7,9,10,13,15,17,19,20,23,25,27,29],[0,1,6,8,12,14,16,18,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 41 16 13 n15X:=hh4 n15B n15tp (hh2 _ _) (by decide +kernel)
def n15w:Code:=K 101 0x1fe99393272647c993832e4784 1024 409 [0x6fa628d94a508f1f07b9b963d8d4f48c1c0488b62785e0a7d5d95f15946126464cd1e8710f4370bc2408e8c6460fa221a5d9de620c72aa8b76e89a29a67a64b]
def n15h:Code:=K 83 0x6f9c990f9247cb1c93a84 64 682 [0xa590a371a5933cd14b0256ce2a48511c1188103a207dd61789e5549e6250312]
def n15d3:=F Wd 648 (Y n15w 664 1024 [0x834f7a0f8b817b0cff381b1708f97d06f4754de3fa69d6f4d38de9a7eb])
def n15x3:=(B n15d3)
def n15d4:=F Wd 648 (Y n15w 664 1024 [0xaafb08c59547cb84f07b94d7dbea9a2eef4497a3a27981a723aa7e73bd534fb7ab5e6c0d3ffe9a970fec52eb7a698d16c6a5e6f62971bd8a5faf41a7708e9f6b,0x22297bd07e709e2dc2bcd84e2c0c3df3cc0c2df13d846fb02f08cf081f8477d34])
def n15x4:=(B n15d4)
def n15d5:=F Wd 648 (Y n15w 664 1024 [0x156df02b38844f265356222d9622fb2c4c65c2290f72c53f6faa6a5eef56297a3aa6159e4c229723aa6a5cef56297dbd534cb116c2297ffd8831172f37a22976b,0x89e6102b3c9ec0c3bf3fafc2b9fabef])
def n15x5:=(B n15d5)
def n15d6:=F Wd 648 (Y n15w 664 1024 [0x220567932c45cb9629cfbeac52e4756297ff])
def n15x6:=(B n15d6)
def n15d7:=F Wd 648 (Y n15w 664 1024 [0x56297])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 8:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3:L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  have e3:11 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 64 85 [0x33b727d2db2ef4cbac704afbb1deab70ea9021ae9e6aa68cf7]) (by decide +kernel))
  have e4:36 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5:L n15T 5 n15d5:=(f5 n15d5 (U 128 73 [0x3dceec0c23e49d2c24e40067170e36366c19a198420c6fa9b3703048436a004b456493329acd2a50e3040c18eb43220060212e5d7975aaf02e2ca94817e888cc,0x142716c48ba4480f1bb87029d2556d0206b3297ae3da8adb4a4db5ea814e0809d3a7460c180809830632908c080a3c8422302550048d9ac82d1c315be21234ca,0x489214365da0412d047207dc486f28912a652914]) (by decide +kernel))
  have e5:30 = n15d5.length:=by decide +kernel
  have f6:=S n15cfg (nx:=n15x5) q5 e5 rfl
  have q6:L n15T 6 n15d6:=(f6 n15d6 (Y n15h 41 128 [0x192140061a06340aa4937b2629cc548d73b7eb1fefdfbe67fd232dad8d1f7e855fbebbfd14a56e6736e96566a5294bb5429245b8b3642aa95735457a131b1b6d,0x6cf4b1e975d226982bcf2cd346e679c53cf64deb591c9428d36bddb4389b2f17d3ac2bfa55f4074b75ca4bf7b975d5d763ee77adf16d0ecfa35ad1889246189,0x111110f4088888ced4f0b6f888c3c46664b38dbcca9f4c1e91111a395317]) (by decide +kernel))
  have e6:6 = n15d6.length:=by decide +kernel
  have f7:=S n15cfg (nx:=n15x6) q6 e6 rfl
  have q7:L n15T 7 n15d7:=(f7 n15d7 (U 64 85 [0x4924ae492000000492492000034000be9b6b492492000000c0bc8ba8bb0b]) (by decide +kernel))
  exact hh6 n15B q7 (by decide +kernel)
def n16T:=0x88f088f088f088f0
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n16Z:List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6421) n7B n7L (by decide +kernel)) (zNil))
def n16C:=(BC (JC 16 1 0x0))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 1 6 10 n16X:=hh4 n16B n16tp (hh2 _ _) (by decide +kernel)
def n16w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n16d3:=F Wd 648 (Y n16w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 4:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n16B q3 (by decide +kernel)
def n17T:=0x88f888f088f888f0
def n17R:List Nat:=[0,1,2,3,4]
def n17E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0xaaaaaaaa,4,[1,2,3,4],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x86421) n8B n8L (by decide +kernel)) (zNil))
def n17C:=(BC (JC 16 1 0x0))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[4,5,6,7,11,15,19,20,21,22,23,27,31],[0,1,2,3,9,10,12,13,14,16,17,18,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 1 13 16 n17X:=hh4 n17B n17tp (hh2 _ _) (by decide +kernel)
def n17w:Code:=K 11 0x724 1024 409 [0x7a5a65d918a621a]
def n17d4:=F Wd 648 (Y n17w 664 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 5:=by
  have f4:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 3) rfl rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n17B q4 (by decide +kernel)
def n18T:=0xb8f0b8f0b8f0b8f0
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6412) n7B n7L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 1 0x0))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[4,5,6,7,11,12,13,15],[0,1,2,3,8,9,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 1 8 8 n18X:=hh4 n18B n18tp (hh2 _ _) (by decide +kernel)
def n18w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n18d3:=F Wd 648 (Y n18w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3:L n18T 3 n18d3:=(f3 n18d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n18B q3 (by decide +kernel)
def n19T:=0xb8f8b8f8b8f8b8f8
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,6,14)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:hh0 n19R n19T n19Z :=
  zNil
def n19C:=(BC [])
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[3,4,5,6,7,11,12,13,15],[0,1,2,8,9,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 0 9 7 n19X:=hh4 n19B n19tp (hh2 _ _) (by decide +kernel)
def n19w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n19d3:=F Wd 648 (Y n19w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3:L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n19B q3 (by decide +kernel)
def n20T:=0xb8b8f8f0b8b8f8f0
def n20R:List Nat:=[0,1,2,3,4]
def n20E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0xcccccccc,4,[0,2,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x86412) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n19B n19L (by decide +kernel)) (zNil))))
def n20C:=(BC (JC 32 3 0x4100))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[4,5,6,7,11,12,13,14,19,20,21,23,27,28,29,31],[0,1,2,3,8,9,10,16,17,18,22,24,25,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 3 16 15 n20X:=hh4 n20B n20tp (hh2 _ _) (by decide +kernel)
def n20w:Code:=K 11 0x724 1024 409 [0x7a5a65d918a621a]
def n20d5:=F Wd 648 (Y n20w 664 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 6:=by
  have f5:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 4) rfl rfl
  have q5:L n20T 5 n20d5:=(f5 n20d5 (U 4 256 [0x660090]) (by decide +kernel))
  exact hh6 n20B q5 (by decide +kernel)
def n21T:=0x4740474047404740
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0xff00,3,[0,1,2],true)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zNil)))
def n21C:=(BC (JC 16 2 0x80))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[6,8,9,10,14],[0,1,2,3,4,5,7,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 2 5 11 n21X:=hh4 n21B n21tp (hh2 _ _) (by decide +kernel)
def n21w:Code:=K 15 0x7924 1024 409 [0xa62882a8737a51869976]
def n21d3:=F Wd 648 (Y n21w 664 1024 [0x6c5bc13])
def n21x3:=(B n21d3)
def n21d4:=F Wd 648 (Y n21w 664 512 [0x6c1])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 5:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh6 n21B q4 (by decide +kernel)
def n22T:=0xbff0bff0bff0bff0
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,14,15),(1,12,14),(2,0,4),(3,0,8)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zNil))
def n22C:=(BC (JC 16 5 0x4314012312010))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[4,5,6,7,8,9,10,11,12,13,15],[0,1,2,3,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 5 11 5 n22X:=hh4 n22B n22tp (hh2 _ _) (by decide +kernel)
def n22w:Code:=K 9 0x1c4 1024 409 [0x176462987a5a6]
def n22d4:=F Wd 648 (Y n22w 664 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 5:=by
  have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
  have q4:L n22T 4 n22d4:=(f4 n22d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh6 n22B q4 (by decide +kernel)
def n23T:=0xbfb8bff0bfb8bff0
def n23R:List Nat:=[0,1,2,3,4]
def n23E:List (Nat × Nat × Nat):=[(0,14,15),(1,12,14),(2,0,4),(3,0,8),(4,3,19)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0xcccccccc,6,[0,2,3,4],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x86412) n13B n13L (by decide +kernel)) (zNil))
def n23C:=(IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112016b16910)) (BC (JC 16 9 0x6a1681671661651641471461451)))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[4,5,6,7,8,9,10,11,12,15,19,20,21,23,24,26],[0,1,2,3,14,16,17,18,22,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 25 16 10 n23X:=hh4 n23B n23tp (hh2 _ _) (by decide +kernel)
def n23w:Code:=K 11 0x724 1024 409 [0x7a5a65d918a621a]
def n23h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def n23d6:=F Wd 648 (Y n23w 664 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 7:=by
  have f6:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 5) rfl rfl
  have q6:L n23T 6 n23d6:=(f6 n23d6 (Y n23h 25 32 [0x16b735aa621fdfbcfdd7000271fb6eb2f34e30fd740]) (by decide +kernel))
  exact hh6 n23B q6 (by decide +kernel)
def n24T:=0xb8b8b8f8b8b8b8f8
def n24R:List Nat:=[0,1,2,3,4]
def n24E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,6,22)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0xff00ff,4,[0,1,2,4],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x80642) n19B n19L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 1 0x0))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[3,4,5,6,11,12,13,15,19,20,21,23,27,28,29,31],[0,1,2,8,9,10,14,16,17,18,22,24,25,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 1 16 15 n24X:=hh4 n24B n24tp (hh2 _ _) (by decide +kernel)
def n24w:Code:=K 11 0x724 1024 409 [0x7a5a65d918a621a]
def n24d4:=F Wd 648 (Y n24w 664 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh6 n24B q4 (by decide +kernel)
def n25T:=0xb8f8bff0b8f8bff0
def n25R:List Nat:=[0,1,2,3,4]
def n25E:List (Nat × Nat × Nat):=[(0,14,15),(1,12,14),(2,0,4),(3,0,8),(4,3,19)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],true),(0xffff,5,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x86420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n19B n19L (by decide +kernel)) (zNil))))))))
def n25C:=(IC 32 (IC 16 (BC (JC 32 16 0x468a2c5122c71628b0c50e283140891c48a2431208b3c59630)) (BC (JC 64 16 0x8d234a19012c28821501241848012006a45a51684599164451d1))) (IC 16 (BC (JC 64 16 0x40a59c1806549a6144a60d9528a674a351126a06298128a20498e9610e143a5941)) (BC (JC 64 1 0x1ae1))))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[4,5,6,7,8,9,10,11,12,15,19,20,21,22,27,28],[0,1,2,3,14,16,17,18,24,25,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 49 16 12 n25X:=hh4 n25B n25tp (hh2 _ _) (by decide +kernel)
def n25w:Code:=K 75 0x7ab237932711f8646a8 1024 409 [0x46289326458ea2d791e9a21e1705ba49cf1350bd298800e68d6b112698730f959a2c7b795d964e1a92e8c53298a2976]
def n25h:Code:=K 99 0x7933f264e4c9c4e1ac9b63164 64 682 [0x71605701b9a591e6944d13ce30b207143a62ae884a26a831755bac402119be77d8c23b52346]
def n25d4:=F Wd 648 (Y n25w 664 1024 [0xa8a30bb58bd7c664fd6b1017728997b577289978575993f6])
def n25x4:=(B n25d4)
def n25d5:=F Wd 648 (Y n25w 664 1024 [0x14c1dc9fabb1cce4dd5c9dab938a45f28997ae9992e9906bfb8c80bb944c8be323d577191f3ea647f2eb988fbb23e7db7191f7447cf7647edfb51187dd11f3be,0x38f4876ec4a9ace])
def n25x5:=(B n25d5)
def n25d6:=F Wd 648 (Y n25w 664 1024 [0x7298951d3727310899187ea647cfa991f2bac8fdb5323ff6a647bed4c8f65])
def n25x6:=(B n25d6)
def n25d7:=F Wd 648 (Y n25w 664 1024 [0x14c8f])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 8:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 64 85 [0xaad]) (by decide +kernel))
  have e4:9 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5:L n25T 5 n25d5:=(f5 n25d5 (U 64 85 [0x205f7578205df7f8da8077682a5de5de2bac105d773d5daeb041072d31dd85d761761711e776beeb5daa0820b6d861a9db60aaa86a817aaa81d082c65e699e6,0x81a1d75da28]) (by decide +kernel))
  have e5:27 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6:L n25T 6 n25d6:=(f6 n25d6 (Y n25h 49 128 [0x1f13efff33312ff499e6b95560209a65082faaf821b2a16e84e66eaabff4acb6596591428c72e592e5673f150b465bb9399bffc7a085dc46cab039f437507337,0xc0c72b6ce734cb79777577362c7cebd32f070f1b1dd6399588696912eee6e001fe672b51fbecaa619703740d0d9e1048cccccccc6d92112849be4b333333fc4,0x5cde9fc341bb72ca9ac7ce319c7d6f1de3f59f77773e3c7e8fcd56266fa2ed4d478cee9ba6bfc7a399b9806eefa68cb2c442aaffc44bd51e14765760d80dcde0,0x18aa293bf3dae8a28bbbb83aeeeeeeeede675834f705ce0c4180c5c1bbbbbb841696468aa2ffcfff8ffdbdbd81aaeeeeddea3]) (by decide +kernel))
  have e6:11 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7:L n25T 7 n25d7:=(f7 n25d7 (U 64 85 [0x6f26dcd1cc7be9ccdb6f7000000000000000000716e56d966d6d56e16000000000]) (by decide +kernel))
  exact hh6 n25B q7 (by decide +kernel)
def n26T:=0xb8b8bfb8b8b8bfb8
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0xff00ff00,5,[0,1,2,4],true)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x81642) n21B n21L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 5 0x6b16912312010))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[3,4,5,7,8,9,10,12,15,19,20,21,23,27,28,29],[0,1,2,6,14,16,17,18,22,24,25,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 5 16 13 n26X:=hh4 n26B n26tp (hh2 _ _) (by decide +kernel)
def n26w:Code:=K 11 0x724 1024 409 [0x7a5a65d918a621a]
def n26d5:=F Wd 648 (Y n26w 664 1024 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 6:=by
  have f5:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 4) rfl rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (U 8 170 [0x23011]) (by decide +kernel))
  exact hh6 n26B q5 (by decide +kernel)
def n27T:=0xb8b8bfb8b8f8bff0
def n27R:List Nat:=[0,1,2,3,4,5]
def n27E:List (Nat × Nat × Nat):=[(0,14,15),(1,12,14),(2,0,4),(3,0,8),(4,3,19),(5,3,35)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x5555555555555555,6,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4,5],false),(0xff00ff00ff00ff,6,[0,1,2,4,5],false),(0xff00ff00,5,[0,1,2,4],true),(0xffff0000ffff,7,[0,1,2,3,5],false),(0xffff0000ffff0000,5,[0,1,2,3,5],false)]
def n27z1:List SliceD:=[(0xffffffff,8,[0,1,2,3,4],false),(0xffffffff00000000,6,[0,1,2,3,4],false)]
def n27Z:List SliceD:=(n27z0 ++ n27z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:hh0 n27R n27T n27Z :=
  (zAppend (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0xa86420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0xa86421) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0xa86412) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0xa86042) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0xa80642) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0xa08642) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0xa18642) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n27R n27T n27z1 from zCons (mkMap (m:=0xa8642) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x1a8642) n26B n26L (by decide +kernel)) (zNil))))
def n27C:=(IC 416 (IC 208 (IC 96 (IC 48 (IC 16 (BC (JC 32 16 0x628b0c5822871428a0c5022451208c5c6262cf165891c48630)) (IC 16 (BC (JC 128 16 0x89034c80ca990211800d645a88b4916822cc45908a39146228a45108b191)) (BC (JC 128 16 0xb16a0440ce499c0b2901267202440ca4994091101221202440424880cd89012a640950406c8809319012)))) (IC 16 (BC (JC 128 16 0x2003488289050d72042ae4065544049035a969535a810ab50195490125116404a82241104492)) (IC 16 (BC (JC 128 16 0xaf20251ae68226146a032af232548c249c58a042a2652540ca4ab4809304062d685a50d7204a)) (BC (JC 128 16 0x8d931726250212044c28b40851325ae4c869936280c9020b3c492658924811ac9a00c0))))) (IC 48 (IC 16 (BC (JC 128 16 0x894524d305a5891a29243418482810a2c4c489821353002a004d220ca108083088c8494749)) (IC 16 (BC (JC 128 16 0x40436547130a8d94944c1436246ca4a35ad944a3926b62468e49ae0d8b5b2436b85628e4a35a5921b4c2)) (BC (JC 128 16 0x634286c6ca360d71012a3692446d2490e2e144b392408b8517048d9c911339243898512ca499d949113292)))) (IC 32 (IC 16 (BC (JC 128 16 0x4341651240488e249114492896a251d048da8921c742b16a2486c2c9090c6b1438d8512d24a8e36131b1)) (BC (JC 128 16 0x40212443124a350d92121c2438b9442ce4a250e544a0ca2165248286c9050e11111926712ca24848c958a1ca))) (IC 16 (BC (JC 128 16 0x21432562c6c9098e120c9a86365428c490982131a0c2416084448048850093020c2606286424aa9825553032)) (BC (JC 128 16 0x82418503250606150b21281418444c2498484931109221612482c5058e150b53269419482a5144912192)))))) (IC 96 (IC 48 (IC 16 (BC (JC 128 16 0x41831a82c90e35921b4b282936682c9060a121b5b243686444c44a9105910b11242436555052a862214301)) (IC 16 (BC (JC 128 16 0x688362884a2506158b442ad4425164249908494490924421248c42499484933909289200566424ac08495220c2)) (BC (JC 128 16 0xa5402512ce0aa581944b2826545254e830905a2121b44268418562d1290d0a39092214424468849062e120c4c2)))) (IC 16 (BC (JC 128 16 0xb16a855a8c4a891894491824169855442491484910a29269418552424abd0a154b0426b41854e864a8914950a292)) (IC 16 (BC (JC 128 16 0x84035a830aa589944b5caa9628556c10a1994152a112a74024428c4905aa111a3126a4184d5059618132a312)) (BC (JC 128 16 0x4386650886ca82265331092a9808514830ac906158a0c2ae21255a424a2d06153b192a5602542ca4905ae110a392))))) (IC 48 (IC 16 (BC (JC 128 16 0xaf418558830aac849541092418d6546ce4a819c910b312418a8446cc490d09945414262d0c50e3d951c4ca)) (IC 16 (BC (JC 128 16 0x6912831d298084921c9ae4184c483090884950b542a0692553050a9588950b312b3418558424abc84953b092)) (BC (JC 128 16 0xad222512d40a3106147a0b2418e8442d449a80b509682124d4424a3906146a0c26b2124831b09a484910b492)))) (IC 32 (IC 16 (BC (JC 128 16 0x622225028509848892140c24292c6850900889219112b2439444250d0a11011122322248506c50a1513312)) (BC (JC 128 16 0xaa626554464a2c88930214289222544d4ca2d0a12145c2672225128509948892144c2a563254ec04a9d04952a192))) (IC 16 (BC (JC 128 16 0x672324ca46490d019301192ae23255a870a250e121c1b2438562870aa48c935a1c26943855c87091c8c9229192)) (BC (JC 128 16 0x8b2325124649810d15621b2684384d086c9108c9559192a6422550464acd0e15821b2aa82854cc44a2d0e1569192))))))) (IC 208 (IC 96 (IC 48 (IC 16 (BC (JC 128 16 0xaa808487150a290e1561192a6602554ce09988c921b542436a64d4870abd0d93521b2a640248c4649a50d921a9)) (IC 16 (BC (JC 128 16 0x8d4384d2464a010e1311192ac43855c8729810d95721b2624364c48709810e156a1b242232480464aa98a1553042)) (BC (JC 128 16 0xa269255a804aa0809559012a9609540d3099624133c482a04524871d2a310e147a1b2682324d4464a390e1359192)))) (IC 16 (BC (JC 128 16 0x8b652516c10ac581958a01260835e804acd8e15640c2b36085451b0a8236146b032af432550c24aa59c958b042)) (IC 16 (BC (JC 128 16 0x628b84c11ac9822e121b39240672484ce498e2613144c2674024ca80498226121b29240652484ca4a2d9c944b042)) (BC (JC 128 16 0xa44124c2d7090d1c920a3926b61848a8249860b0b1638e84c6d709824c4a01263828112490a24931c5c2))))) (IC 48 (IC 16 (BC (JC 128 16 0x41672516c3098626159b5ca67412482ca4a2586130a1b2a06944ca824ab104955b0c2a92225428e4aa186150a212)) (IC 16 (BC (JC 128 16 0xae8b9552c489890d9b0c2a1692552c44aa99c957a092a16a24c31d090da8920b5128e6184d28249898b0c5c2)) (BC (JC 128 16 0x65422486c4c98a0c641b16295451d0a3589955b092b1628544d44ab5089512212a9629544d70a2a4d12392)))) (IC 32 (IC 16 (BC (JC 128 16 0xb1432554c44ac58e156a192aa636554c70a990c9551112a96385468a498a4c4a112628d6516c5099d08944b142)) (BC (JC 128 16 0x416924ce8649950c931b4b2474324d2c709a58d922a192434524828a4a398e131c6c289638516c709ad8e131b4c2))) (IC 16 (BC (JC 128 16 0xa1672551030a0626133b092656724c2ca4a2606131b2926561255c8c4ab910940c16a43251ac709a50c921b492)) (BC (JC 128 16 0x8e829505068a221513212ac20256082caa60a551339262892516c2498624931c49289612512d00abe06155c0c2)))))) (IC 112 (IC 48 (IC 16 (BC (JC 128 16 0x8c82851ec5aa241353112808e851d0509a1889414742626a24c0d4499d88944c14265622505130989949303292)) (IC 16 (BC (JC 128 16 0x8b6884d6d10ac5a19543032604352c08abd10957a392a865255e8c4a91a4950b442af890516c44a25889304492)) (BC (JC 128 16 0xb16b44ce88491d949233292446524ca8849a98a3a2126869848c8a491114934b4424544251cd10a25a213444c2)))) (IC 32 (IC 16 (BC (JC 128 16 0xa9652566d70aa636156c4c2a3696546d309a91093446c246692488d24a35a2134a2124767248cce49a22e1223392)) (BC (JC 128 16 0x698b848ace4aad9c95433926b8d64d3130aa99495744c28b6984d713099d14922b2928969855c8a4ab514952b412))) (IC 16 (BC (JC 128 16 0x6a6b84888e49191c955b292a66a2544d50acda6154b312a56a255e8a4acda6554c7424789248b1249ae2e134c6b2)) (BC (JC 128 16 0x851342d70a85ad9354742446a248cd44a39aa134a3128b6a84d517099d18944b5426a89848e8c49adaa122a312))))) (IC 48 (IC 16 (BC (JC 128 16 0x688e8550c10a2dae533a3926547254ad64ab11c944b5c28b6b8566d10aba2a155c6c2aa66254ed24ac5ae156a392)) (IC 16 (BC (JC 128 16 0x686524d4ca4a2e36135b292ae4764ced24a3626134b292676625131509959894544c2646524ccca49ad0d940b9)) (BC (JC 128 16 0xac898545130acd94150c4c2ac89948713290e11959a1b2a98094cd124a3226133b512898e84cad44a2e3a14744c2)))) (IC 32 (IC 16 (BC (JC 128 16 0xab8d95588c4aa59095446c2ab632552c64a2d98944b3126489255b150a998c950c542af89854cd6ca89ad95034b2)) (BC (JC 128 16 0xa28925471acaba0215046b2b0608554c84ab1109554742b06b855d170aa63a5562192aa6325431d09aa24934c492))) (IC 16 (BC (JC 128 16 0xad8924d1124aba22157c492ae83854b124a9e2495934424489254d124a9224950c492a389251f050e249504492)) (BC (JC 32 1 0x159132))))))))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[4,6,8,9,10,12,15,19,22,27,28,35,36,40,41,42],[0,1,2,3,14,17,18,24,25,26,30,33,38,46,54,57])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 833 16 16 n27X:=hh4 n27B n27tp (hh2 _ _) (by decide +kernel)
def n27w:Code:=K 129 0x1fda45d29644e7e4a390a7f49c534d214 1024 409 [0x14c1ecaa8755f9de8d764d479608a39933265473d2e380c486a585da8b4620f74548240f37e8e12f63a6847348614a29a6a228c5c25b2e51299c3e9c1ac6ae024be2d835b471a799be459764ba61e9a0689]
def n27h:Code:=K 1667 0x7fb7c99393279327264fc99393279327264f9327264f264e4c9fe4c9c993c99389e4c9c993e4c9c993c9939327e4c9c993c9939327c99393278993f9327264f264e4c9f264e27264f9327264f264c9f92634a5c7a263f21a9c9964fe4c9c993c9939327c993264e4e47697a2649dc8c47fc9929de4c9c991f9327264f264e4c9f26327264fe4c9c993c9939327932713aaa1f12a768ac9f264c9c4ee4cac8ea726e4c8fe4c9c993c9939327c99327264f93261fb1938b23e4c75b2264d593e4c9c993c993931fc47572648f23991cf130 1024 409 [0x306bfec788dcb4a0a61a4150a47b1057f3b8c41e47e1f4051401f0cf410901e7e5dc4d4ae1c4353d58e56475bf2cfaeaa8a5e8fa327e9c2679965c962498d62c619f57bde8779da73dcd731c26b1a96a1a26718d6316e5ad565495052d424b92442d083e0e936cd3334cc300bd2ac6216f18b72c1b02ada729ba4e91a067c98e2f859fe7f1e6795b86d1aa6859f6057b5d568551374c11740d01350cb324b72d4a827887174300b022afaaea1d856017e53d1a2bc8f5309b1d09a1784c01823d033f6403d394aa620e0308c60118b0f8381830fba18911946b92c6a2ded7813d4f0fb290981cc5fae1d5248781bc59220b02844446d043bc850ec1404847ca326c8b2006c942b5db3b0bc0640c02808bdae5b52d1b0aabaaa9036a89a1a699825e9663a8de3186e19842097c5e9785d874dd1705ae5dd765a9615553649916451053ccd8328c52c8651484f06b3cbaee7b86ccb26c483e0c7b1986598356d254849919c660baca8458728882376b964932438eb060130444281d1d3f4c10d863a66183f8f12e88b388450bc17cfb3dcef3ace5f368d97515181b87c0fc16cd733cc30ec3303be6e2b82cbb0ebbacea19ea3089df277dbe6458a5694450102400e3384b42b09f12810a363450df83fc55000481900dcdb34cbf2bcab29c932364d220b48d0740f0380302c096093f4b51110c580049d12e2d6c1343787728c39,0x2fabdef3bc6efbbaeab7edbb66d8b42ceb16b5ac2a9a9e9ea6296a4a8ea0e82a027f9e6769d66f9b66b9aa6899a6498a6197e5393e4e9324b91a459063e8e22b8aa26892228862086a1584e1283a0b822037f5fb7e9f77d9e7729c7719c5711c3701bd6f1bb6bdab6517d5f16f5a5675915d55d535352b4a52747cf235cd6338c32e4b62582108338cdf32cc72dc9f25c7f12c4710c370bc2307c06febd2f2bc2edba6e6b8ed6b4ecdb22bdaf2b7acaa6a7e959f67b9e2779ca719b25d96a56956529424a91e428ba2887e0d815d9759d26e9b76d9b56cdb26b5a6695a4675785d1735c96c599605714e529494e93948d133e8dc348d12c4932388c228701b051100320ac28cbb00bd6d7b4ab4a96a4a8ea2a7694a2a7396e5794648912408ce0a7b9ea791e3789b95e56d4c52f4b12a479154310a418f73d0cf31cb827084204801ab02be2daafea09362585206805f07adce725bf611715c13b47110425073d8ea364c82fcbb2a47f1d86b0c42aabeac7d1d457941280548fd4843c893f0901ea1c219333403729ca5678261732c8a5dd5e8e414e6e87a1d58cbe168491a0d5951b158947434f02543a0d321c7314c4eecb7addb56b6ac69aa2285a127490e3d8f23b8e6368ca1781202801ff75dd0721a766d9a6659557d5854538481193e4e73998f20c6115d3e448910f1a03b4e82cd6525c721584e070020940713427,0x37c6dc7b1dc6f1ac6717c5b15c2b09c1704bf6fb]
def n27j:Code:=K 1757 0x1ff937139325e4c9c992f9327264f127c8d549cc968f364c9736464f1dc99179327264fe4c9c993c99389e4c9c993e4c9c993c99389fe4c991e298d92b6a1f2c9e4c9c4f24c6cc591f7192e4bc9939327f9327264f264e4c9f24c9c993e4c61b27263eb59164f1326c9c993c3b93279327264f932724e49fc99347931e4c64f9319fc99393279327264f9327264f264e4c9f9327264f264e4c9f264e4c9e4c9c993fe264e4c9e4c9c993e4c9c993c9939327e4c9c993c9939327c98c9c993f264e4c9e4c9c993e49939327f9327264f2632789939a391d9939317264 4096 341 [0x2f72f32f12ef2ee2ea2df2db2d92d82d02ce2c52b52b02a92a729e29829629228e28328228027f27927627526f26d26b26a26826626426226125f25324f24e24c24b24624524123e23822b22a22622422222122021a21521321220e20b2082031fd1fb1fa1f71f61e71ca1c71c61c51c41c31c01bd1bc1bb1af1ab19417d17c16f16916716415d15715314d12b12912711f0f20d70d60ce0c30b90b609602102033833733233132d32732531f31231131030d30b3083073012fe2f42f22f02ed2e92e62e32d62d32cd2c82bd2bc2b72b22a629f29527d27b27827727227126c25d25a25625525225024a24724222e22821f20d2051d91d61d21ba1b71b61b51b31b21ad1a61a51a419d17817417317216c16616015c14e14a14913a1391231130fa0dc0d20d10b109308e08c08a07006c05104003202b02832e3002f52d72d22b42a52a42a32a229d29428a27325b25725124824424023320a1ee1ea1e41e31e21b917916d13112f12c12a11e11510c10a1060f70f40cf0c70b809c08408108006a3022f82da2bf2a024d2252142062011f01eb1ce1c91bf18417117013b11c1101091070f60ea0d90c80bf0bb0a907f07606b03102a0262af2ac1f41d415e1410a09b623f14810f08908207e0fc09007a0542290869b821c1330d003d99a0a70a51dd17a0e40539b726e21e21d1630be0d501b9be9b99b59b32541b1162147,0xcb0c90b70b50a809e08705d03002c0222be2ae28718518017e14f11a0af08f04c9c59c49bf14c01f09b0749b109a05e1860e50aa0c20449b218b03e00199903806000602334033f30f9a29a11891462e82e42c628b1ed1e019013d13c0fb0a409807305f9c12b81d509207806f0599b40880059aa09407b0b00a19c30479a304911b1040ef08534101c03b0140000121db0ec0bc06301900c00a0080da3283263223202f62e52d42d12c22ab2aa29028928626926025e25923a23723121b2192102091f11e91e11d81d31d11c11ae17717616a1611551361261161141050f30d80ca0c50b206505204f01a33c2eb2e72e12cc2c92c420f20c1ec19819618315b1251210e20990670662ca2110dd9af0a20379ad9a91879a719213210e0eb01801399e04201102e01733e33d33b33a9bc2072b911d0fd0c103602f9a42992180fe0f10ba08b0410450049b09ab9a61f31a319714511806e01605804305002903f33933533333030e30c3032f92e22e02cb2c32bb2b32a127a2302271f21df1be19118a15a1441401021000e30e10b40ac09f04a01000d28d23419e1430640469ac9a89a51f81880ff0e00550481930681220ad02d08d01d00f00e00b00907c18213f12d11109d04b9c022d9bb9ae1b01340de07706d04d0020a305a99f33633432f32b32a32932432331e31d31b31a31931731631530a3093053042fd2fb2fa,0x10d0f009503a03405c32c32131c3143132ec2de2dd2d52b62b129a0c628828528427424323d23c23b2392362322172042022001ff0391d71d01c81a719b19a19919518e15f1581511381201190f90e70e618f0830619bd9ba13e11209107d99b9a003c0570273062ff1a00ed0e80b39c216509707204e0562c722302599d99c0071cb1280a606917f0ee0c407903302401e0152fc2cf2ba2a81f91dc1350ae0710df0030f503529728f28c27e27026726525c15907525824923522c1f51ef1e81de1da1cf1cd1cc1c21ac1a91a81a219c18d18c16e16b15615215014b14212e12410b1080f80e90db0d30cd0cc0c00bd0ab06205b3182dc2c12c02ad29c29b29329128127c26322f2161fe1fc1e61e51b81b41aa1a119f18117b1751681541371301171031010d4]
def n27g:Nat × PackedIx:=PX 512 45 262144 113 [0x15aad341a31d8e2d16b3d9e24925048220904a0503186c7a3d0201000002c1600a052190f11881c8cdc0e00e07036636331866397138928943f1fb0d861b8ddbedf26934f87c010088c463e9f721900180c0201198cc52292211072390f87cc6633d9ec361b]
def n27d1:=F Wd 648 ((U 512 56 [0x30ceb]).take 2)
def n27x1:=(B n27d1)
def n27d2:=F Wd 648 ((U 1024 51 [0x24b618f3a21703ac81]).take 7)
def n27x2:=(B n27d2)
def n27d3:=F Wd 648 (Y n27w 664 1024 [0x641eb8aefb26a5a2899ffda938a33fb522145bfaea10675a20544f8aff0833a50571f3c2bba67ff6bbf8c7f6a23a89f4ff08fed446519e5cd37bd185efe16a,0x67f9c4a35d87963248b1854610d35415c61ee7c5eb8ae67ff03e311122cac9cad5c56ec828cf2cbe997458c22fe0ffc76208ffe3a9358bd715ccf2bbee8aefb2,0x25537516619183b497bf817bf959410d6afed8c4ab28fa5162ac3a079619041560d032f7f042f2b2aeb169fe3b545e56747628caebb1f3fc75a8c7cace8ea517,0xb952b47012cea3bab8bbbb14a33e41eb8ae67b541e58c40f2c5aff1733e5455186])
def n27x3:=(B n27d3)
def n27d4_0:=F Wd 648 (Y n27w 664 1024 [0x18af2049014a2f24af1a968808517925a2079234a01d45e495e352d100ca2d1a7a83b4f5aa808a33c6def006a2cbc6d079fda843e7efc278dbde00945e7f6a00a,0xc95c825408a8ee0c52a495e357f83cff1d41e7f03c2424f0ad3f95e5ead41e496881e494681e3808a240d1a7a84fed77e0f1a86880e5193ef05c80b51865e306,0x847469ea0b28ee92578d5fe0f3fc750861ee783cfe07834fed41e495e352d1047492bd0347bb2cf92b49948ad1a95c81a495881a4956827f6bbf092572ef04,0x49d0da84aa31268a20274999481f5179fda83aa2f3fb506545e357f8345e11597e46568ae2683cff1d41e7f03c1a198081e496881a3b6abf])
def n27d4_1:=F Wd 648 (Y n27w 664 1024 [0x17febab5ef46de350d546ba4da1928c1b5a862a317af185c5e2b99f3fc227f967faebde0b5462fe9f49b420dad42851686d099467f9594d069fe2c4ab2aea12a,0x19fe2785cfed446518969f84351b7fed44251686d105464f1b4405185506ba7bb3cd5232cf1ff167f959459fe55d16ffe555341a7f8b12acaba843ff2ff2aa9a5,0x277c2c28dfa78da2ba8daf2b29a2a28dbc6a29a8bcfed4515183e7efc4f519fe555341e7faea24a89f5f26126d39d045e6d40fa4cb06d46a423a8c5fd89fed0b,0xc36a4420ae36bbf1a945e7f6a3128ee0c52a495e357f8430f73c21fac18894ec7817f6a0f24af1a968827f6bbf1814619a7a847f6efc5a51b9])
def n27d4_2:=F Wd 648 (Y n27w 664 1024 [0x172d1834ff5d42df247cf087fe57febab50736922827faea583e7efeab175efe6843af57e057f9a582b5fefc1bf9b551bd477574986eae32c34d116b8d0f6a352,0x3d80cbea76360bb6cbaec9fff2cff7a967f5d5a83eea5a5b9cf3f041f3c93413fb4924171cb47aefe27cdd8dc6d0863be086ec39f3c7a5186ec39f3c775187,0x4b25674582a9eaba841b4e84173f9c8820af63f5edc7bb6feaec3f8bb40208fc24e0cd88335a0cd4821d0cb0ff8b06842e78595fe278571b40f0aebccb6f9a,0x182bd33efec74d74cf9fed02b3fc592b6a])
def n27d4_3:=F Wd 648 (Y n27w 664 1024 [0xb1ff34218caf3fd750b8675a0863afc81516ae36900a319c6d1f144f8ade58fab968c2f742dc72d14fa4ff02aeaaed06835d9ddce097362bb2c6232c1a9e9bbf,0xb4fed24945a195e7f6922a30c54acf6a8568b1a683469248f58ca082d0da46a8c315ba918a32fec9fed0979b5092d3f110a370f9e42a88fc33b209f3759a8465,0xad6abf8b99f3fca2518ceec171b4a15179fda940a373fb527d46338da4f28dcfe59fef56a4e28dbff2bffbd5a934a30ffda932a3278da4ba8c3973496518e865,0xc3c2bc9f95e1be9a83c92d9168a2f24af1a9688b3518736a58a8c349960a2d256b45728c31576d0432f18349])
def n27d4_4:=F Wd 648 (Y n27w 664 1024 [0xbff24eaea10e67620ae369c881eb8e0f06ae3e7b58c1b5a976a339293685987b9e139236b52e945df757c833eea5a7e8c3c2bc7d641e4cfc1e4dea0f24df45a2,0xffbd42dffa8481e7f5050439a7681a1a4882372f28b0cbc22c7577619c465869aa2d71879a0d5dd96543be08733ed047bf5caf5e75eb0774fe2bc5b5167f21e5,0x433120cc2832fa08706fc18fd061f4fd733faf032edc0abaef5a85b8f022bc6dd15e3608ae67c96dd974579fc5693f2bc54115e29cbf83cfea520733fac19054,0xdc7abb7112ecf6833a2])
def n27d4_5:=F Wd 648 (Y n27w 664 1024 [0xdc809cb6f03a813728eecda8bf85274b3cad5d7961dc94568c8230686b5a087353d0447f6e534e5872a587fd4b0f04a2d85ccf2dbbe88b6ef9a2c376e4153fb5,0x18dbcfe6328c3cff31545ebaf3078fa95e4fff83cff7a83062f55c65ae34a1340f8c376371b4c351861ee7984a30c6d30546da7f301466e51d0cbf51879fcbe51,0x7b0e5c5dd5d2592c8230b8117603392865873f0f05c34a5049349105749df73e31d5d266928c3761e4cce512759f2616d3fcca5177ad4ff13e30c54b0e5c663a,0x179ff7a8eb17ae9383e3730f336d45a3d266d28c93be36545abaf2c3761dc74586])
def n27d4_6:=F Wd 648 (Y n27w 664 1024 [0x3254a410ebc9eabac5a4ff1e2a30d2676a89f3c99d8a312baec47c985c30f1d6a30dd87933a5460d0f69d0a2f27f9cea34e6f430ae9369c8a2efac95e67ffc75,0x318929499f8a30d267d28dc933e54582f27f8f751865e3095d063dbb1227eb15ec9483ba75d7a7f81a4ade823dfae57ad256d411efd72bd692b3a0b8bcaca07,0xcb2a61e5684175a0e5d96547bb5d67c95a58a4592bd22c95dd18347bad257557d18eae93441461bb0f268628b99f3fd0751793fd0651733e7fa00a2f256847ea,0xc6e34c1035776ba4c3c10dd8dc69526c5e4a96917518a7315aba4d14516aebcad5dd])
def n27d4_7:=F Wd 648 (Y n27w 664 1024 [0x2aca05e9fe555034354d04f4823f72a5633ef2bc75915cabaa8ad1d3458772516e35a8b0ebc5633e4b2fec96117f078e02529034ec934d50431a628218d304d,0x172e605160b98045865fd15f397d457ceeb972f68b2797a460ffa92ba20793cb9a07c9495c9031576d15978ff8182f05a957903574ab8821cb95a410bc658bd3f,0x63ccbb1ae5d85e9e2c6c8317aae92b07757354b17f4fa59c4597b308b2820b465515a3248ad2c622b4b148ac57af9dd72e61d15e5864582ac1a2c67760b98245,0x177552f162215d94105abbb27a9d])
def n27d4_8:=F Wd 648 (Y n27w 664 1024 [0x3186bd7841392681116514dd690d75a0c50b1d5d79624a5d88f97623c5d889d75abbaee42ce2c478bb1142ec44ebaedaa2e2bb709b2457ceeb973628ad5cbc6d,0x3186e9f3c9a76a37e0cb2a4985c957905c9571274a30e5c69ca8c3761e4d3851b921430b69fc3d18772d1a4ea2d1e9349146d978cab16ae9346d46e61e68d2,0x13e72a53e782517aae6794f9bb1bbb114a9210f0af1f56a83c962503c959d06e92578d59fff8bc9fea4a8ee0c52a495e357fdeb1b9094907937aa8aa30d269e2,0x5ef96311c5e4ac6957519915b169d7b8b718aedc569cb6efca816d1d4407d1ee5])
def n27d4_9:=F Wd 648 (Y n27w 664 1024 [0x1a737bade99545ea04e2821cf1cb407ce54a7cd1c0410f7b6c821dcc45c134268f16694f9285dd5d7c83d75ed53])
def n27d4:=(((n27d4_0 ++ n27d4_1) ++ (n27d4_2 ++ (n27d4_3 ++ n27d4_4))) ++ ((n27d4_5 ++ n27d4_6) ++ (n27d4_7 ++ (n27d4_8 ++ n27d4_9))))
def n27x4:=(I 320 (I 128 (I 64 (B n27d4_0) (B n27d4_1)) (I 64 (B n27d4_2) (I 64 (B n27d4_3) (B n27d4_4)))) (I 128 (I 64 (B n27d4_5) (B n27d4_6)) (I 64 (B n27d4_7) (I 64 (B n27d4_8) (B n27d4_9)))))
def n27d5_0:=F Wd 648 (Y n27w 664 1024 [0x187d8687f5cd274d6a12f36961b5aefc1ef0b49b4ae6d6a5936efeaa0f0da8d481ef0b49b4ae6d6bde0936f782d40d26d095004a2f2febc9fed00545e4b4fc002,0x40551697995e4ff683c969ea12f36efc1ef36d541ef36f780451793c6d00d45a5fd793dd891386344fee8175e9ebc6a9b419f79277c0cfbc93e783cbccacfee,0x1fe16d0c3c171d0da85b4320105c9ffbf0b92619202945e49954095179270783c383da810a3152792d0797c95a4b4af24d047e092d3f6fc1e4b42a403a8b493be,0x324cabbf07932ad541e4cabde0792617202d46da2f16e36524c2d836f255e416d255c416d2f2db49])
def n27d5_1:=F Wd 648 (Y n27w 664 1024 [0x20f27fa0e81e4ff40103c9fe2785bef3af27fb50793fca2412f3ecbc327fb77e0f2febc9686881e4ff0b501ca2f0b8da06a8bc9e36818a2d24caa0f24cfd405a,0x964f1b4b24efbbc124da1920926d09d0493be095022a2cfbc9579341051692ae2681ea3d5793fc2424f2f2c849e495a5e65697f5e3a6baf1a75d693d78d22fed,0x20d0da40a0686d20104932a9667061705fd5218cca369649a168b26d1d4b0da07965e6d77e0f2655aa86e9265dd0fb0d0f6a586d77e3520636d545640f2655,0xc34a1340f069799639f2fe1f61879a56877c586d39115e1c1e5687cf6a124da43a0793690c823328da422])
def n27d5_2:=F Wd 648 (Y n27w 664 1024 [0x20d24d0b4124da72207be4cad26d1d41e49c1e0d24cd640d24cd540d2feee92659277dcf08e7de499a481a4da5693be3290395bcc4f07979959f8bd43681e08a,0x191d3f2327e364fc5e9f7fd3ef92818d7a9eb3fba357b259b5d67e4651994656819261e6834934590349345503493451034bfad30feb47832cf93be08e926882,0xdf73c2d8da5b63be32905cfeddf85c3686482de7f0b5024a3ba5fd78e7292bcbdaa60d24caa0d24d1b411cf97f2feb4ceeb42eeb45eeca09f693dd68f059fd41,0x6da7f685b4345105b478ef82f7432dc3])
def n27d5_3:=F Wd 648 (Y n27w 664 1024 [0x2d08d02ca326279d685c6d085c6ddf83c36874815518d7a9368493688a814519413ecfc36a4f1b424f1b7bc09a8df55e7f0b6868da0b60dbc57916da2b89a092,0x179fda2b20797b45540d0da2a20979b43f40d0dbde067e1b50da586def07881a1f5e7f695e34f50e50343686c81a4995e4ff2bc93d4b24fbc16a0686d0950343,0x1686d255034369268182cf3ad27af24feb4369ea0d0da4620b8193fda5927752c93afcb25a7aefc1a1b4af1a7ad541a1b46f40d0da2fa0686d2b9b6aa2d20687d,0xb434f5341a5e77c0f27fa0e81e4ff40103493ba83df263a83c9383c1e4998a81e5e60783cbe4fc0d24ebf0])
def n27d5_4:=F Wd 648 (Y n27w 664 1024 [0x107926aba095d3f1efca4982d2220b150b7eb3ad2cfeb476d7639f2fe5fd6987f5a382bb1cf97f27ad24f32b4356515a1aa28b6c1670b959d693d687fda0b2,0x277c6520b877cd41f51b92688207945e5fd793fda0ea8bc969f81c51b79fda836a2f278da0d28bcbfaf27fb41951792d3f030a36f3fb505d45e5ed5307926ac2,0x19277c6c20863696e1df350b92657208693afc2e4ef856417277c2a2095464f764f49b41a49dd41a49d7e10a8bc2e36840a3724d1441730fedc7a4ef82e4da5b9,0x5a4ff8b126aca685cc3fb161b80d06e3c1274932c939f9624db7c10d27750b92678a0])
def n27d5_5:=F Wd 648 (Y n27w 664 1024 [0x33fc1e4ffbd4217a4da10f79d541e4ff181045f265b93fcb726552c9ff34b1275ff782d5189277c14a8dc93ba85c93afc2751b6932a8435fdb7fd049d24da12a,0x36f3fb50d146249b43351a75c32c939fb42e49dd42e498d4832518dc6d6a1828dc9957bc1728873cbcb72f5e2dfa5f260f24d63414eb785b60dc84830f3af1f5,0x85cf1b4b7277c2a2ef46fd2f36845e6def078a30f9c6d0ed461cb8da1d28c3e7761cb8da10f79a0e8395187ceec3977617a4da1726552c5e6d2c1b5af783651,0xdbcfe5860c6e3eb9ff34b0e7756a10f2d3f05c932b904349961cdad7e16f26522087bda7a8439b51a905c9b4594173c6d15d05cf1b4b7277c2b2])
def n27d5_6:=F Wd 648 (Y n27w 664 1024 [0x18b9eec9e6a576dff4177550627a4caf785a4ff8b278e7e58935651624d574587bfb0f3fda1172659273fbe0b7933f504349dd41e4da73a0873697c821ef36bde,0x17cf9e4caf27fcd08793ba85bde6278439b5a843c9d7e24a8dcbfb727fb446518736b511146e4b4fc21a8bcbfaf24da20a8db4995421afec3bb0baf7baabb01,0x96d8f9f5515946d978da2a28dbcfed45251879368a0a30c18793e784349d7e11275fefc4f5168f49df09ca30f9dd893c6d089277c25a8dbcfed44a5187bfa3f,0x21cfdf9ef32c3cff685b4ec3cb4f508bcfb73fb77e16ed3d6aa2d28db49b45851879e368aea36cbc6d0b9fdbbf0b63be])
def n27d5_7:=F Wd 648 (Y n27w 664 1024 [0x12c369c88af0e0f2b43e7b50797c95a4b4fc0f27f94481a1b480412f0c9fed2cbcda964b4fdbf0dd24cbba1f61a1ed4b0daefc6a43028dbcfed45b5186bcda2d2,0x2fbc957915a5fd693fcad0324c3cd0697f5a61fd68f49df03c9fe8020926d39103c9383c1a5fddd24cb24efb9e0d277c6520697996df79d793fcb0c3cd2b43be,0x11a9461f38da3428c3e71b4675187ce368caa2f2febc9368c8a36f1aa616f263a85bc303c635169277c30a8ee97c95e5ed530eabc9fe12827da4f759fdd1aa656,0xee873f2c43ec39fa1e587349d3508736a49a03e9265887d873f6bbf08736b55])
def n27d5_8:=F Wd 648 (Y n27w 664 1024 [0x1872e368dca36f0da8d8a34e7e6457ba14fa3dfa7ce57a7cffaf4f9831ba4983c9359d06e9273f088f7ec395ec3febd879d7b1b8338a7c39fbf3c32bc3fe6a352,0x961cdad7e16f26522087bda7a845e7d93fe69624eea5836b52c49d7fbfaac47ee57a3f7c39a761f3bb0e5ddb8d7aec3af1b42e1b48741054dbbf08636d546f51,0x2c18793be08736a0282de4cfd410d2775079369ce821830f27cf0873697c821ef32dbcfe5860c6e3eb9ff760d0f6961cd0d45873ba961ccd04d421e5a7e08693,0x5a4ff8b6c6aa22c3dfd879fe58634f516d8caad08])
def n27d5_9:=F Wd 648 (Y n27w 664 1024 [0xc61daa6d1d1463aaf7985b399542d9f25d86bfb0eec2ebdeeaaec3b7ebb0ed92ec3cf7624a4188d1063706dff4177554f61dabd8767976e59b4657bcff9b55,0x333bb05436fea08fdf9ad3f3527cf9f0e93db8cca32dc98ea5b86079621b5afc2e49948822f36960dad4934112f69ebbf8db43e78eea30e5c6d1d946de5e63aa,0x30cb0e7ed03c221b4be4112f32cbce7e5b0dbcedc3fe5b869fa2c150c7ea189d4338a7c3a1f61ff760d274d2c43bab506f5c92c4969f824b4fc5b20b9265920b,0x649b4e740deb932c9cfda3a8595bccb727f89e0deb])
def n27d5_10:=F Wd 648 (Y n27w 664 1024 [0x12c935a51649ace8b24d6445978649ac68b338e7e5a7586cacec4bfb1031f59fe597864ffbd4b054d3d4d08be4cb727fa0e82e499fa820a847ef9f3e1d24eebbf,0xc9837ae4ff082a18fd433d27c7ef873ef6a97f623b0bb2f755760316187ceec5ee0aec061cbba7c5427dfa863aa8319c182e932cbc2564ff8b24d6d45926b52,0x132bc9ff16d8d514d0b69d8793ba85b1b44f08736b50b69d8793afc81516f5b430868656873f685b43ba85b43afc8051879368fea30f26d1f545bd7338a7d2f,0x176a14f6da4f])
def n27d5_11:=F Wd 648 (Y n27w 664 1024 [0x193be0b927750b927cf0b9275f90ea36f27750b793afc8651b686d21546e3328ebf211461f3bb0ebc6d20d46de7f6a4128c376604d3b0f7f61823f7cf9e4da40a,0x5c152d0b697df043df283a0b7be4750b7930785bcbc0f3d630f9c6d23d461cb8da4728c315ec3e7761cb8da4628dbc983c2de41ed48b51b6936914a372f3685c,0x9ce821830f27cf0873697c821ef32c306371f60d0f6b524d46de396a42de5ed5088f7ec395ec306e38365f847ef873f7e79796da61e59e9385ded53af1d55d87,0x186bfb0eec2ec3cf7624a4188d106374f61dabdb966d1b421830f277c0f26d])
def n27d5_12:=F Wd 648 (Y n27w 664 1024 [0x5a4abc8a651b8e92652a8db49329146de4ff28d461e4ff0793fef528946de7f6a4ea8dbcfed49b5187bfb0f3fda16f3fb5265461f38da4c28c3e7761cb8da4a2,0xc98ea16d266520b60dc5ea196e1a5080f087865f2088f7ec395ec306e38365f847ef873f7e786d6bf8db4932a546da49950a36d24c2da4ab88a751860c3c930b,0x21b91906e364188d106e2f418dc1b7fd06df253af1d55d872eedc6bd761d7a4b6c1bdc1878d52dc966d16d8372328cca30b69db9261e0792673a0b9267220b6,0x24e7e6b4fcd49f3e7c39fbf3f2ca60c49483723a])
def n27d5_13:=F Wd 648 (Y n27w 664 1024 [0x1b69332905b436a5728db4932b546da49958a36d24cab51b68bc5b693c5895d0623dba3f7cfa3c311220c4389fb0c11fbe7ce57b6d1eedb3fabb4027c7ed24ebf,0x5e4b4fc5ba8bcbe4ad25a7e2d946de16de5f216f24c2de4ff0b7930785bc2dbc32dbc83da85bc93f168a36d24cb251b8e92657a8db47bb0f939830f3b72cf930,0x1685879795e5efac85bc9479053ada1623dfb0e57b0efc2ec306734fcc69f0e7efce177a9492c3ca6c9a16f24d5416c1b793cf087926823f461e4b4b8517926d0,0x1b60dc9879a16c7db30f35a974a2deb])
def n27d5_14:=F Wd 648 (Y n27w 664 1024 [0xa4eaea16f0cef4110fb0e7ed3910439b4e3410f0caf0e7f0783c383cdf410d0cad0e7fcf0b8e866920b2fe19a2821caf47ef873c33410439b4c3410c3cd30935,0x67f7c171d0d104165fc343904395ec3cebd1fbf38a7c39e1961cd27486a0b6867ba088f7ec395ec3cebd860dc7063706cbf08fdf9c53e1cfdf9e19621a1e5873,0x5e1ac88af0d62458e873f2db457116f74559161cd3045b811061f9c943ec39f878b05431fa843a1f61ff21e58734ad1618fae7fc93a6850eac30d3b72cf32b43,0x5e750b3fba1ff15e1ada8af0d6c45])
def n27d5_15:=F Wd 648 (Y n27w 664 1024 [0x4311fbba3f8f0c4768311227ec3063715ec306377ebdb6811761a75ed009f9c93f38a7c39fbf3f2ca60c494833ea7c39fbf3f2d2dd3b0ebc658f70b953fe6b5,0x436c1b9093f6de185db72bdb782542dbc79d16de3be8b0f24b6c18787fc2df79d793fef50b79fd44416f3fa8082f7061e1a7e82e1a7e90f0895d0623dbb12aa,0x188f7ec395ec3febd860873f7e79796de3a08b6f1c945b78de22939a4983cbcff81a5e73f0b6ec06864fc3f4e7e75561b8f])
def n27d5_16:=F Wd 648 (Y n27w 664 1024 [0xee9d87936986a2d0324c3cd30946da1b4c151b6979980a371d0d1045fa8c3cbcc21831172865787fc588696a2c39a4e9a10f0cd045f28939badeb8ee9399e1b5,0xff0793fef513e30f7c985bc9fe62a8b7adbadeb8bd42bcbdf5307979cfc2de16de5e5b787fc1bd70d2840cfc5ea1cfcb0e7e942685b06e2f41b787cf03e36c1b,0x2d3b6d7f6db0f930a75b7687572656939fb429d6dda1d5861f9a134995a4e7e569348d5f05b06de4f9e6528dc7b5e52734edbba0a4c2e3dfb6e57b6f04aedb49,0x9f395930792673a34146d836f929266628db3de56f3e4eb6edb47ba4e])
def n27d5_17:=F Wd 648 (Y n27w 664 1024 [0xb3ef24ff81a5fddd24e7e16d27f8586da76e498782e49a44829d73b124cb24e7f7c10c1879342105b06de4c75e7c624a418792669a8c73ef24e7e1724d104692,0x2f1eedb06ddfd5d860c3bf8bb4027c7ef939f9b13f35a7e6a4f9f3f3327c39831b834027c7ef939f9b13f35a7e6a4f87386dff41b7c9492db06e4641b78cca30,0x2d24ef8da51967c9df1b0a30f27f9aea335279266aa8d3af742c34bcb6d1c745b60dbcce2db06de17161830e57b0c187fd7b6c1b])
def n27d5_18:=F Wd 648 (Y n27w 664 1024 [0x7af7beb260f7c9cfc2dfb6f7c96de4ff853ad8cad273f68eb1879d78fac983c939f85bc9ff07c5e49c1e6fa8dbcbccde51b69266ea8c74934411b8a2d24da6d2,0x18dc74933c146de499dea2f24da7728bcbe4c23dc2e542ffa85a49b4e7517926d399461e4da72a8b7ae498539f9915cec4932c939fb4e451879369c6a2deb6,0x11fbe7ce57b4027c7ef9f3e1cfdf9f96530624a41b91d06e36418dc1b7fd06df253af1d55db8d7aec3af496e4b368c2da187aeb1b692ae23c9461a76e59f2678a,0x1b69267aa8db4933d146da2f162574188f6e8fdf3e8f0c4489fb0c1])
def n27d5_19:=F Wd 648 (Y n27w 664 1024 [0x7f83c9ff7a843c9a3a8224a526d41d461e4da8228dc936a06a30f3af1f59fe0f27fdea8028db4930b793fcfd51b8e0dbc933e1461837b830f24cf751b69267b2,0x1346904b2a49b6fa3125292688a8dc74c3cb71d00aecdca3a498474939fa20a27ce564d0d51b7c9493429461e4da84a8c33de586bfb0eeba930b69d87bfaf1f59,0x6684f9f3e1cc1892506804f8fdf0e70dbfe836f929db2a1b8f049d2cfedc5e93067de49ff034935ad034bfad30feb47832cf939f85b4bcb6d27f85c9346d05c9,0xd0eac342a7e1a3ddb8f3febb7e0cb28342a7e804f8fdf])
def n27d5_20:=F Wd 648 (Y n27w 664 1024 [0x31ba4cb12687a4e9b178eba9308793fd1751a75b42c062da4c1a49cfd14518692689a8d3ada3c5869795a5efa9687561869db967e1e5860c395ec3061ff593be,0xf61f3bb0e5ddb8d7aec3af1a7a82da1a6282d837ba761e4d30416d022ec3f39260dee9db811061f9c94932b40c939f87822750ce2a49a1e10f2695a0b68694a0,0x17e614f873f7e70bbda82ef5a9d78eaaeb47d7b0ee0a92dbc68116dcac9ffc21e4a9681e5fd79265797f5e4ff529034bfad27fdea10f9c6a1a0872e34f900734,0x6cbf0cf49f1fbf3a2])
def n27d5_21:=F Wd 648 (Y n27w 664 1024 [0xb42c47bf61caf61e095d860dc706e3d41b2fc23f7e744fcc29f0e7efce177ad4bcb6d30f2dbc72516dcab828b6f178b11efd872bd878257618371c1b8f549fed,0x64f59fdd1aa73f0a75b769d6f0b0c18792af2067de4abc95d414eb685b697ab881a4ab895b416f0b95a417178d59410f9dd872e355503cbcd52410f254d414eb,0x1926b4a08f70b950b49359d03c9e359903c2e359503cbfad24d6440d2feb49358d03cbfad24d6240d24d6140d24d60411d2feb4ceeb45eeca09f693dd8d93f17a,0x16926b5a06926b5206])
def n27d5_22:=F Wd 648 (Y n27w 664 1024 [0x67994460f2f35c5047b85ca85a5fd78ec2ec3e775e4f76574fc7b06244e162a19293f1a27f740baf4f5e354ff81a49ade81e5e6b720797f63dc2e542d24d6d4d,0x5ded4e0aec3b6cbb0c5dd865eedfa4f75e354a4af1d85d87ceebc6c9761d79a545872bd8784d761ff5ec30637065e4f873c6a961f3bb0e5ccea2db5ea5974587,0x6235419f93e1d1a20c45c833ea7e714f876e0c4588336a2fc327a7e204e1a113fe834127c94e93a59fd8f70b950b475575e3a4bb0ee82ec3b92bb0d9dd])
def n27d5_23:=F Wd 648 (Y n27w 664 1024 [0x5c2ef629db8d7aedc5e9e2bc9e6a916504fb49e6a5147ef9f4ae823f7cfa3dbb4027cf98311a20c6e2bd8784974f98311a20c6efd7b1ba75ec9e9833728e926d,0x2e222c35fd877613828b0dd89310618312227ec3bb8bb0eeda2e2c3973668b0d1b24580c5b76da035d87bd78b0e57b0ffaf6fc18941061833c27c7ef873f2e2,0x1868ec22c7b85ca85a5fd78ec275515e5ee922c74bdf52c3dee822b47d70f2c3dee4a2c062dbb12720c3062444fd87865761ddd5d8776d67161f39c54587ce])
def n27d5_24:=F Wd 648 (Y n27w 664 1024 [0x18d39f9955c5ea1618abb68b12ba0c47b767a4f8fe3c3126a0c4488310f27ec3067a4f8fdcaf61bf5ed009f9e93e3f7c39fbf3f2ca60c494836f920b3daa5e6d,0xc6de4ff51546f704f9e49a7ea2deb685b69795bd724c3d1b7979a44a36d1db45b8913f6dd7a4c1e49ad08ab1b69269028c3061e49a38a34eb6860d24e7e8da,0x18d3afaaf01bd6ddbdddb8a574f831d50dc6e8371a20dc60837b83714a785b78e5a90b785b797b542f704f9e496de354ffc7aaf27fdeb1b7926a3a8dbc9fea32,0x3ba5fd78e7292bcbdaa73f8b7ada4abca2deb692ae2])
def n27d5_25:=F Wd 648 (Y n27w 664 1024 [0xb49e0275b478adeb8d975bd717a853e8f0c46e9fa7ce57a7cffaf4f9831ba5e5878e6a2bc7d5cb520deb6eb7af742c3cbcaf2f7d5aa71797c9acea3d57926b1a,0x1a75eee87755e5e04eb6987837ada6705bcbdb640deb68bc0deb])
def n27d5:=((((n27d5_0 ++ (n27d5_1 ++ n27d5_2)) ++ (n27d5_3 ++ (n27d5_4 ++ n27d5_5))) ++ ((n27d5_6 ++ (n27d5_7 ++ n27d5_8)) ++ ((n27d5_9 ++ n27d5_10) ++ (n27d5_11 ++ n27d5_12)))) ++ (((n27d5_13 ++ (n27d5_14 ++ n27d5_15)) ++ (n27d5_16 ++ (n27d5_17 ++ n27d5_18))) ++ ((n27d5_19 ++ (n27d5_20 ++ n27d5_21)) ++ ((n27d5_22 ++ n27d5_23) ++ (n27d5_24 ++ n27d5_25)))))
def n27x5:=(I 832 (I 384 (I 192 (I 64 (B n27d5_0) (I 64 (B n27d5_1) (B n27d5_2))) (I 64 (B n27d5_3) (I 64 (B n27d5_4) (B n27d5_5)))) (I 192 (I 64 (B n27d5_6) (I 64 (B n27d5_7) (B n27d5_8))) (I 128 (I 64 (B n27d5_9) (B n27d5_10)) (I 64 (B n27d5_11) (B n27d5_12))))) (I 384 (I 192 (I 64 (B n27d5_13) (I 64 (B n27d5_14) (B n27d5_15))) (I 64 (B n27d5_16) (I 64 (B n27d5_17) (B n27d5_18)))) (I 192 (I 64 (B n27d5_19) (I 64 (B n27d5_20) (B n27d5_21))) (I 128 (I 64 (B n27d5_22) (B n27d5_23)) (I 64 (B n27d5_24) (B n27d5_25))))))
def n27d6_0:=F Wd 648 (Y n27w 664 1024 [0x193687881e05e5e17926d0e503c0bcbe4c2d40b28bc2eebc2e93682aa2f27baf27a4da09a8bcbfaf02f2f9fed03945e499540b51792d3f00ea2f2febcbe4da022,0xd3d9df72b02d2f0bc7054f5e5e179327995e4ff683cbe4d0740f2f9340104bc31f97c9b77e0f2f0bc936d541e49b45a40f2f0bc9368ac81e5e17926def03c0bc,0x32fec306da03526d0b9265b926dbe0b686d6a16d26d15904aa30d0372cf936844a2d24da10a8f55e4983059e759f8fa7b53e1b4efb957dded502f1e857f59f8f,0x6de4b4fc1528c33f0f24da14a8dc93685c9368f282751b6])
def n27d6_1:=F Wd 648 (Y n27w 664 1024 [0xbcbe4f30b79db797cff0b7926550872a1bf3f0cf8fe9e1cf03717a4da16f2f32c3c9b6aa1124da25a0b97c99624da5b9368acbbc16a8c3c936858a30f24da15a,0x2587936a0e82de5e627843c36b5087936d5421e4da27a0e5461e49b43851b797f6de4ff6868a3724da1928dee86d6a1828dbc932a85ca36cfc3cbfb6f1c3525b,0x4b6f27fb42e5e6def078a36f338da1da8dbc2e36874a36cfc3cbfb6f33bb6f0bbb0e5430ef7a0c33f3e2a7cd6a9e7d4f0e781877854996de5fdb793fda16f2f3,0x6f740c3c9b5a85bc969f821e4da41a08793696de1b51a905bde6d16905bde1b693696dcdad4565de8db3f0f2fec3c93])
def n27d6_2:=F Wd 648 (Y n27w 664 1024 [0x1b697f6e4f761836d01a0cd49e061ef0dc9e9ec3cb4abb6f2cd232dbcbfb6f27f96de4caad087936a2e82e49df043c9b500410f26d35d05bcbccb0e1b686d6bde,0x1792d2a36843c9b50740f24da6ba08786d6a10f26daa896a36f2fec3cf6de64f3685bc9b44f0b786d6a24a8dc6bd4f6e4b3e8da22a8dbc36b511146de4caa10e1,0x5fb7927cf0b979b77e16c1b6736d545651b797f6de4ff68a4a36f24da2828c30619e4da16cfdbc93e78449b77e27a8db493e789aa36f25a7e131461e5fd8693d,0xdbc9fed0b979b77e16f79b6aa2d28dbc9368b2a36f278da2ba8db4bfb6f27bb712270dbaf4996de5fdb793fda16cfdbc93be0b6])
def n27d6_3:=F Wd 648 (Y n27w 664 1024 [0x18c3c9368cca36d2f3685b3f6f24ef82d9fb7927cf0b686d6a16d26daa8bea31d579368bca371a2926d17546f7493685ee86d6a2e28c386da5fd87be4da2d2,0xdbc93e785bc9333d05c7b86dca86da4989e17b830fdc7bf6cfdee70db950dbceb3b0f24cb70d0f2dbc349d3508926d2dc9313cb70daefc21e4da5b786d6aa352,0x636f24da3628dbc9368d6a37b827cfc755fb8c13f7b9e4985bc934b105bc932a8447b861ca8619fb8e7ecbf7c7f4f0ea7df9e49b421e499ae82de499aa82d9f,0x1b8687b5a85bc969f82e5e187ee03526d2dc36b5dfd5636f278da3928dbcbfb6f24da36a])
def n27d6_4:=F Wd 648 (Y n27w 664 1024 [0x5f9a93c0c3df3d87969576de354cb6f2fedbc9fe5b7932ab421e4da8ba0b67ede49df043c9b500410f26d35d05b3f6f24f9e16f2f32c386d9fbdd030f26d6b55,0xb4fc1124da41adfc6da49b42e49b77e3ca8dc9368f287851b7926d1d546de354da3a28df55e5e616f26550870db4bfb6f27bb0c1867e3aae1b680d06e344fdee,0x844936a2e82e49a1682e5f2658936a0e82249b50041726d1d42249b4d741724da67a0b97c996cac9b44f0b86d03c2e5e6587ecabf73ac0c493edc349d35a85c9,0x1b8dd20dc2e9ec4969576e332bb72f93ccb72fedc0dcbe7f96e49a588b724caad])
def n27d6_5:=F Wd 648 (Y n27w 664 1024 [0x1b7926d1fd46de49b47e51b7926d1f54624b4a8da3e28dc932a843f6565fdb99ddb97b82bb70bbb05436fea08fdf9ad3f3527cf9f0e8189786e6706e386a4dbbf,0x9b484518797f61a4f5e4b4a8da10f26d41d03c9369ae821e1b5a906a36d3b6f2fec386d9f9813c9edbcc9e6d0b793689e16f0dad48151b69db67e1e49b48051,0x2f2f90b60c3f71efdb3f715270db950dbbf0a496de4a6c9a7e8dbc969f8b551b793fca251b797f6de4ff6932a36f24da44a8dbf6d24da43a8dbc9b48651b8cca,0x36cf3b6d24ef82e1b4e4416f0da71a0b7870785b4edb493e785bc369869ac61e49b4bc51b])
def n27d6_6:=F Wd 648 (Y n27w 664 1024 [0x61ca861e750c33f1b9f9c553c3a9f7e793d878d2aedc7bc9e6587869922dbc34c116dfb67ede1878b0fd958189268796de1a568b0e1b681879349d342da1df35,0x187ee574fdc7b06e3830fdcaa9fb8f7edb706cbf08fdf9c53e1cfdf9f867ee39fb8ed3f1b9fb8913f65fb86d9fbdc5436d3acedb4b3fb7ba3c4bb6f17bb11ee1,0xdc5e9e196e1a509a07c6de49b4c351879d87926d2f946d830fdc7bf6ce1b72b2f2c3cbe4c2de16de4ff088f7ec395ec3cebd])
def n27d6_7:=F Wd 648 (Y n27w 664 1024 [0x19277c6528db95edb3cbcb71ee1b72a1b697c985bc9fe172ba7ee3d836c564da16d24ef82da49f3c4f8db493e7990a36f2f9331546de5e616c1b8bd06d9e1b40f,0x2fdb3f6f24ef82d9fb79268420b67ede49a0e82d9fb7926802e7c6e3836f24c2e3a49b4d251b2fe49b4d151b6926d33d46de49b4cb51b60db3c9b42d836ce1b6,0x1930b6926d0b79268120b792680235546d836cf2f2c306f7061f8670db3f6e5436d01a0db3f6efe29db67ede59fdb697f6da376a4b6cfdbc993cc219f87926d0b,0xc349369aea36d24c2da49b4d651b69db78dea])
def n27d6_8:=F Wd 648 (Y n27w 664 1024 [0x5ca8619f0ea7df9e49b500518a7bc9369cea36f24da72a8dbf6d24da7228dbc9369c6a36f7c985b06d9e4da3ac6de76de5f2707c6d9fb7926d379461e5f266ba,0x18db3cbcb0e1b697c985bcedbcbe7f85bc934750430619e7b0f2d2a36a0ea371ef26d41546de49b5045187926d405461e5f2616f3b6f2f9fe16f24d1e4111ee18,0x436cfdb950db406836d1e9db7ed9fb7967f6da5fdb6987c96d9fb79327984340dcb3e4db7d1b8e926171d24da8828d97f24da8728db06d9e49a16a36f24da84a,0x1b60db3cbcb6d30f2db06d9e3dd87c9cc187e29e4e67])
def n27d6_9:=F Wd 648 (Y n27w 664 1024 [0x293a0b692692a0b67ede49a4482da4995421e49a3e82da49a3c82d9f879268ea0b69268da6c61e5f2610d27af25a546d45d46da49a2ca36d24d1551b69268a2,0x2fc3cbfb6f1c1525b797f6de4c9ffc2de5fdb793fd40410f24d33410f24d32416f24d30416d3b6fdb4930f05ceb24d0f0b69269620b792695a0bdd24cb724d0f,0x12dc7b86dca86da5fdb793ddb95d3f71ed327985b06de4abc82da4ab882d830fdc7bf6cfdc849c36e5436f04a9796d830fdc7bf6cfdc849c36e5436f04a9db6,0x61e4b3c8b7259b45b60dc8c836cfdc8c9e3328b6f259645b793cca2])
def n27d6_10:=F Wd 648 (Y n27w 664 1024 [0x7b0f1b25db7ede35ebb0e1b780d06da2f76e504fdb3f0f27a4b0f2fec33f125292d2a2dbcbda3458792d122db06f7061c36e5436f09a9d8792d52dbcbda046d,0x31d75d8a7bc0bcbdd55db78e82edbc725761c36d33bb71ee1b72a1b68e1aedbc709761ef705761e37ebb0f1be5db78deaedbc6f176da374bb6f1b65d870db42e,0x10db3f6efda0dee9d436fdb3e4836ef8a9db62b67f63aaef22edc68a3c6bb7ba3c4bb11ee1872a1867ee39fb2fdf9e953c7f4f0ea7df9df77b54bfb0f1d85d87,0x36eff2])
def n27d6_11:=F Wd 648 (Y n27w 664 1024 [0x17e2494fcfea9e3fa787755f88e53f11c27e2344fc4669f88c93f1b9f88993f112a7e2234e1b8d13f7b9f9a93950dbc24836f08a0db400836fdb3f6effa926d,0xcd49f3e7c39fbf3f2ca7e2504c18929061a4941b91d06e464186ea86e364188d106e2f418dc19a947bf12827e8054f1fd3c9d4f9ad53e6a54f3ea78733f1252,0x188dd062244188713f61823f7cf9f867e3aae57b7122780d76d836cf1eedb06d9dfd5da013e3f7c9cfcd69f])
def n27d6_12:=F Wd 648 (Y n27w 664 1024 [0x3db60dc9c9fb6799c5b797b848b0fdc7b86dca86da5ee0a2c3f6d8372627ed9e1716da76de5ebc5b94106d830e1b785906dcac9e2c4ae8311edd1fbe7d1ef26d,0x4365f867a4f8fdf0e7efcfdc9a9f867ee39fb8913f70f27ecbf70db150bbdaa76da59f7961e3b08b14f797baa8b6f2f74116da5f8796de5ee522dbcbdc94587,0x31d57ee374fdc689fb8c13f7b9e5e5b78e722dbcbdcb5216f2f6a85f55e5f279c6faaf27fc6d836cf24cab1b69268da8c47bf61caf61fb95d3f71ec1b8e])
def n27d6_13:=F Wd 648 (Y n27w 664 1024 [0x37b827cf2f93])
def n27d6:=(((n27d6_0 ++ (n27d6_1 ++ n27d6_2)) ++ ((n27d6_3 ++ n27d6_4) ++ (n27d6_5 ++ n27d6_6))) ++ ((n27d6_7 ++ (n27d6_8 ++ n27d6_9)) ++ ((n27d6_10 ++ n27d6_11) ++ (n27d6_12 ++ n27d6_13))))
def n27x6:=(I 448 (I 192 (I 64 (B n27d6_0) (I 64 (B n27d6_1) (B n27d6_2))) (I 128 (I 64 (B n27d6_3) (B n27d6_4)) (I 64 (B n27d6_5) (B n27d6_6)))) (I 192 (I 64 (B n27d6_7) (I 64 (B n27d6_8) (B n27d6_9))) (I 128 (I 64 (B n27d6_10) (B n27d6_11)) (I 64 (B n27d6_12) (B n27d6_13)))))
def n27d7_0:=F Wd 648 (Y n27w 664 1024 [0x216f24da27a0e546de5f2616cfc3bf6e564f6de4c9e6d0b7926daa85bc9368ac82e49b7bc16a8dbc936856a36d24da12a8db4936844a2f2febc0bcbe4da0b2,0x1781b797c9b43c51b797f6d9f877edcabf6f01a7eddef5036f1e141b797c996de49a3a9a16f24da87a0b7926d41d05bc93689e16f0dad42de49b6aa16f24da352,0x5a1724dbbf13d461e49b44b51b7926d12546dfb7926d11546de5fd870dbc06836d036f2f93685bc936a0082de06de49b5a85bc9368d482de4da2b2ef46de5fdb,0x6d9e49b45f51beabc9368bca36f2fedbcbe4da2d28dbcbfb6cfdb53efaaf036f2f93685bc36b50b926ddf85bc9b6aa16f24da352159461c36cfdb3c93])
def n27d7_1:=F Wd 648 (Y n27w 664 1024 [0x9b42de49b500416f036f24dad42e49b77f558df55e4985b3f14fb8fa7db3bf6e564f6de4c9e6d0b79262785bcedbc936a1724dbbf0b7926daa8d4a36d24da2fa,0x2f24da4028dcbfb0fd957ee0350372f9edc993cda1724da83a0b926d40105c93689e1703724dad77f1b7926d1e546de5fd870dbc06836cfdb53efaaf036f2f9,0xb3f7b9c36e5436f3acedb3f7b9f8a7dc7d3eda9f7b9dfb72afdbceb27b6f24f32dc0dc9343cb6f036f24d274d6b1b792d3f461e49b48351b7926d20546e9f7d5,0x1b79796de5f2616c1bdc187ee3dfb])
def n27d7_2:=F Wd 648 (Y n27w 664 1024 [0x1936a00a36f26d1d630f24da6ba8dbc930b7926d35546d836fdb3c930b67ee9f6cf24dbcf8dbc93699ea36f2f930b8f70db950db3f6cf24da27c6de76de49b40f,0x19268ea6c61e49b51751b79268aa8db06dfb6792616cfdb3c936df46de49a16a36f2f930870db3f6cf24da83a8dbc936a0aa36f2f930b67e29f71f4fb677edcac,0x25b79db792d52dbc968116de4b348b6f3b6f259945b797f6e3dc36e5436cfdb53efaaf036f2f993cc2de5e5b79db797cff0b79269620b7926550b79268f20b7,0x1b785ddb78bddb793d258792d2a2dbc968d16e9f7d5792d12])
def n27d7_3:=F Wd 648 (Y n27w 664 1024 [0xbf71227ee234fd97efdc389c36cfdb53efaae5436cfdb3c06a76d9fb67967f6faaf1e45db67e29f71f4fb677edcacbfb6f33bb6f1c35db797b82bb6f1ba526d,0x5e4f1623dfb0e57b6efeaec3f72ba7ee3dfb941306e3836dd50dc68837b8365f847efcd69f9a93e7cf873f7e7ee504fc33f71cfc755fb8dd3f71a27ee304fdee,0x6faaf2f938dbc932ac6d830fdc7bf6ce1b72b2f2dbcce2dbcbdc145b785c5b])
def n27d7:=((n27d7_0 ++ n27d7_1) ++ (n27d7_2 ++ n27d7_3))
def n27x7:=(I 128 (I 64 (B n27d7_0) (B n27d7_1)) (I 64 (B n27d7_2) (B n27d7_3)))
def n27d8:=F Wd 648 (Y n27w 664 1024 [0x136c6de49b50751b7926d40146de49b44f8dbcedbc936b58dc936efe36f24db558dbc9368d4a36f24da2b28dbc93689ea36f24dbde8dbc936872a36f24da16a,0xdbcbcb6c187ee3dfb67efaae1b72a1b780d4edbcbe4b6f264f])
def n27x8:=(B n27d8)
def n27d9:=F Wd 648 (Y n27w 664 1024 [0x1b7926d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 10:=by
  have f1:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 0) rfl rfl
  have q1:L n27T 1 n27d1:=(f1 n27d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n27d1.length:=by decide +kernel
  have f2:=S n27cfg (nx:=n27x1) q1 e1 rfl
  have q2:L n27T 2 n27d2:=(f2 n27d2 (U 1024 51 [0xd0741]) (by decide +kernel))
  have e2:2 = n27d2.length:=by decide +kernel
  have f3:=S n27cfg (nx:=n27x2) q2 e2 rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (U 1024 51 [0x342d0b41d0741d0b41]) (by decide +kernel))
  have e3:63 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4:L n27T 4 n27d4:=(A (A (A (f4 n27d4_0 (U 1024 51 [0x342]) (by decide +kernel)) (f4 n27d4_1 (U 1024 51 [0xd875dd774d19b45d0f43dc744d0f7220b6cdaf41d0779ddb41dc882db082daf70]) (by decide +kernel))) (A (f4 n27d4_2 (U 1024 51 [0x346d1b6dd2348d8b4ad1f58d6347d1b57d248267888]) (by decide +kernel)) (A (f4 n27d4_3 (U 1024 51 [0xd4352d474fdd77bd3866dbf6ddd74dd374dd3374d334bd336ed2f4ad2838]) (by decide +kernel)) (f4 n27d4_4 (U 1024 51 [0xd775c19b46d6b7c19b5b19b4ed675ad6756d559ed5b50d8352d5353]) (by decide +kernel))))) (A (A (f4 n27d4_5 (U 1024 51 [0x377d5364d2360d8f64d7f5fd7b5b19b4519b4319866]) (by decide +kernel)) (f4 n27d4_6 (U 1024 51 [0x360d935ed9466d4f70db36bd336ada34cd9f6cda766dff7edaf6ada74bda34bd9f49d2778]) (by decide +kernel))) (A (f4 n27d4_7 (U 1024 51 [0xd8f6fdd36edb60cd0a0cdcb6cdcb6bdcf5adc741d6b57d5f61]) (by decide +kernel)) (A (f4 n27d4_8 (U 1024 51 [0x378d2b44df77adf37bde776]) (by decide +kernel)) (f4 n27d4_9 (U 1024 51 [0xdff7edf77a]) (by decide +kernel))))))
  have e4:588 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5:L n27T 5 n27d5:=(A (A (A (A (f5 n27d5_0 (U 2048 46 [0xd45a8b5069f5e41285aab61681283369cd35a634b614d203434868ed1da351d684d15a1b43688d15a13450a6d0687341]) (by decide +kernel)) (A (f5 n27d5_1 (U 2048 46 [0x54b6a6dc0ddb13426c2d81ad35a6a8d51acd0c0ced643235b6acd7033b57950191ac3526b419c33b418e4195ac3536b2d7daab5e6a6ff9a9b526a4d7419ce6,0x1b6365]) (by decide +kernel)) (f5 n27d5_2 (U 1024 51 [0x288a0650a2dc770d1438dbb63d912fda367da76fdad2f4bd2fd9b6d]) (by decide +kernel)))) (A (f5 n27d5_3 (U 2048 46 [0x1bb3770c6dd1bbb746ecdd1b9b48844d52103721f5085aa0f06f2444780a31442888e1190c6d1c319111f4539ce8a26f6de1bd111144465c221f4d4d19ce34f,0x375]) (by decide +kernel)) (A (f5 n27d5_4 (U 2048 46 [0x22f8fc932e022cb6086c20a1ca8a760dfd83b086fcdf5beb7c6f81a1bdd7f144446a9119223546a805a144dcc8cb721e03b4768f00b5448510a20c618c608a2,0xe0dc151a104e0dc0d151053daaacf37004b677a0c0f2e09c0ce010539271cbc]) (by decide +kernel)) (f5 n27d5_5 (U 2048 46 [0xcf3525bee3a300fc936d46c4b8c7163706ed7faf818c12863acee26b8d707155a2b338ca72f45ddb89718e25c5a6f710e61cb28aaae1e47e5541f883106380,0x7251da3c49c1f926dc8b9033ce422c01f6c30d84119e87407c3034675e8eda11c9392150270e8]) (by decide +kernel))))) (A (A (f5 n27d5_6 (U 2048 46 [0xfb9f73a8eeab89468ce65a1398a7e571cdd3a0c15003021ea72e54743977294684139aa3ee5dc9d15104e58af392a16e25c95099e0e51c9ce003e07dc948f,0x7621a071bb2690ec8863b1762d1dd804eaaef3dd7345682eb08dbab970eae5bd581bcea9d4ba903e015d1ba0744e85d050a]) (by decide +kernel)) (A (f5 n27d5_7 (U 2048 46 [0x2825032635601f06976b3a1da9312624c657bb87731c63f8690d2ed9db86877318dd63b3770ef62e461768ee9dabbc767071d9c1b76706a0cbc278018e52bb2,0x1e1bc103eefea49cb07e0fc1f84d77aeee9dd31a60ee1dc3ba]) (by decide +kernel)) (f5 n27d5_8 (U 2048 46 [0x29191c340f40413ca794f39e74708f2f34cf3d179a679a390c1fc3f9e58887962201b80500af25e404e00af1de308878a208500a074a0c5e21657482b4b2831,0x78af404103779c38de70e3]) (by decide +kernel)))) (A (A (f5 n27d5_9 (U 2048 46 [0x1f03e6766f91a9bdf7c4f8df0be5146fde0546f8f51b641b627c02262e8897bcf79eebc68023f87f3f87a64c2a2a23b0c471e791c1f8142a205043c07de60e8,0x804fa2063e8810095f3be4]) (by decide +kernel)) (f5 n27d5_10 (U 2048 46 [0xe404e09d5091181f8194ce039c93923c5e3bfc110fec44038110fe84440514700051be8762f92003e4146ffded3dfa0eff5efd067f34a012bfc7f2fedfd038,0x20a41782704402d2982cbee0941082504402c1509d03e07c0e09c13a0640880e3fa000f1a694ca024063901382754339607e01838]) (by decide +kernel))) (A (f5 n27d5_11 (U 2048 46 [0x1b90a28444301f83f07f488e5d25447492a3c1da594a291d2b39749ea581fa5488e9354603e0fc1f8430f70602d0378261382740f8250515d8790e807e0bc15,0x3f3940f8fc03e6aaaed5c03ef6e643db98e07e460fc1f83fa633d907e431a43b2]) (by decide +kernel)) (f5 n27d5_12 (U 2048 46 [0x86b58ab0c3600af22310adabf581ab57207d0d2b48658d31f2324848550a87442a8d51ee909cba4088c0fd5e]) (by decide +kernel)))))) (A (A (A (f5 n27d5_13 (U 2048 46 [0x223c4676b114128256950f1ba4446d710dabc4269d1041fbb4880598b3349876daa1fb4d87cd321eb696d10e1b3b666ca2a5b236386d03eb2c0fac958c02c37,0x11262503b355120d5445888075cf82f03ef71ee0310a00c40ec3d]) (by decide +kernel)) (A (f5 n27d5_14 (U 2048 46 [0xcf19e33d17a804480ad16cc3c4b30f144cf45092316a47493924674a658ab135662bc4f15b15a2ac548a714a28c5033c0fe2744089b0fe1f4b38992c40fc9b,0x1154c4c5430d14ccf452]) (by decide +kernel)) (f5 n27d5_15 (U 2048 46 [0x1a246c910d621748185921a16c65856eb242c758ce19dac0650caf7e3346ead50c63ec3090140a80d00a00625c2cfd30ce367e02f8b22b4ce81f09c67a2bc56,0x34b92916d063442a90e1a0340680d0ee6be867916df63bb5a73d229c7c950c75ee4483e6f91d1d047390e1a5d6c940c75e9df47e7c9209e7489ae60f9b646b,0x48b912295d34889051e456c7891e0b42b46c14b1ae483b8904d66330a2afd568513b9]) (by decide +kernel)))) (A (f5 n27d5_16 (U 2048 46 [0x2bb574ade07e524a407e16ac5ca294328c1f03e6b7280128256ed289b6ca193f27a4ecb00f61ee4e49b9392682b4996eb2624bc963600c5c04911532342b02d,0xb560c1db7e40f6125504d9520ee96d849e21340dd787d15dc1f3a1]) (by decide +kernel)) (A (f5 n27d5_17 (U 2048 46 [0x56bf17e0fbc1481b7dcfb5f63eb0f6f3e0c07b0f6fa83f4e27d41fa7092e9764ba5b0a3144eea59b6e96326a594499684c03d8ad95c4ba5abe9974fa65ccad,0x4bd1402b65d4b896efd9fb07e09cfd5eaceb0fc139fabd49d4fd1fa3f37e6fc9e9bf27a4fc5f83ef052fb903bed7d828c51beb]) (by decide +kernel)) (f5 n27d5_18 (U 2048 46 [0x19d889b135669037b0f36e6d2079a13826cccf9933381fcc574e0f2624c414730e614c1b0009412b5c9800f81f377984dbe60d2e88b1125fc430c20fe208b0,0x2704d182537e66ccb82537a654d79a93305f4dd9b90766b4d3]) (by decide +kernel))))) (A (A (f5 n27d5_19 (U 2048 46 [0x26704d0633d246c389f13dd84cf59e5262548a25ba4b503d558b21d1454979d80cc8202594928a74ca0a9d3143444598418e224e7980196210250c82ca714e1,0x13ba5ecbd40e0bc1782f05e0bc294bc25a81e79c599ed3b503d8406e81d03bb09552442184d]) (by decide +kernel)) (A (f5 n27d5_20 (U 2048 46 [0x21954809d33e8105aa0216a800a0a0354e5a4b3aa72c82b0a031b1282b4ffa5f2c67f05a9613ee4b4fa09c7207e0fc6ff3ea7ccbe1ba134273d6958134274ab,0x9688868a200963ec7b8f31e034ca88e5434340a21c74401f4fb0d037c284d01c1092345051c11a26850f84d19a8446685f53619d4c]) (by decide +kernel)) (f5 n27d5_21 (U 2048 46 [0x28cd186f145e8b515a28eba688a291743471c891c0e8e43c8204b200128258fb1ee3cc788e42885150ba2218c1f5097160f831c8b801224703a290f20812c80,0xde46c351040dd1fcd49a620a690e8105084780e810420aa7c27a95452a0c29a7d07e9ec1ea714de9b535]) (by decide +kernel)))) (A (A (f5 n27d5_22 (U 2048 46 [0x2719309c7200f9c803f6150f84e15c3b61290473051a098539bf04c29cde00b3768dcdc1d936c2403130d36a8d513793364c9831105360740e89af358414d5,0x24920ca3ca7e8e49180e07c0fc8f391618e410481b5381c325]) (by decide +kernel)) (f5 n27d5_23 (U 2048 46 [0xfca603f615a2d1a09d4542704e86d381a854003f425c604e03e518273af43d4f10f21e43c8786353918ce646d0da82f0560bc1570cf602404e30c139ebc93,0xa1a28a85c8f9707261451696e07e5bca6]) (by decide +kernel))) (A (f5 n27d5_24 (U 2048 46 [0x1ddd7104a095aed686f75c1b8d6d0c95b819b70ad95d6b35670c610ead5579cca2aab58cb1746e53c371f83f07e0fc847446880ed70e4641b8942321d078422,0xadb60ab6581144ef6b9825afb02812b5fad4ef2b935ead20fabc408ae80fabb864ad60fabb03f81418e0483f]) (by decide +kernel)) (f5 n27d5_25 (U 2048 46 [0x282beb0860e16ac358caf1032bbba8ae95ce0585a1415c6b856e]) (by decide +kernel)))))))
  have e5:1624 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6:L n27T 6 n27d6:=(A (A (A (f6 n27d6_0 (Y n27h 833 4096 [0x861caea6e09de779b4a6d69b520dc0dc0dc6d88371b426daffc0dc682b57b0ce06ee77ee83614db5f5f5d2e26ff4b27e946b3d23634d993624d8d9136575f27,0x9c9a70c9cc2686870a9cd271e9c8a71a9c62b08d0e4138b4d0d098784e493947825b5b16c1c4a72c9a1c62b0b821bf219c027049bfa19beac0d8e9ee930e05,0x217861f6bb51729c2281aa0724d019121212124094482f0bc484901d36064559349a2e9383448490212670e9cca686871aac2584686c45bc13821cabc12d8e21,0xe1b630484906dffff1241c58c12a6fdd7d8ec74195825fffe82ea0c2c71241958e824890920aaadc1785e248ae85e2489e496513cc124135051459503140f42f,0x142950b11063cbd08d42742f61b1217937d0a10bd8c37689be848a11ac0bd81935210851244d42f4224491250bd88349b0bd24da5075412766e09b2a0d22424c,0x6db821a5b16c87ca1ca870a1ea876a1d2a3e86e880808080909090909091b1abce9d0e8ba49c522424217090a942b448498ec7121212b3b98e8745d16ce1212,0x1419449055452453dc21210c5442416444b42f8eb548ff1244e50c1e97fa24224894f0ff42c50614445109421510d343441458c43e58c61a21eac3436561e5b6,0x892192888b3ff0da0da17a21ac870d907912e9210269fec26f895c24285089452512142e509944f5101042431c4843650f1779e4bed392e4bc5aaee8aa8c612,0x145544849059453449986c484804249eff0d893bbb890909009131048488244b50cd0485e8204091050487e82046ccca0a4b92f16c9cbacdcc736c36242483882,0xb11619814ddfa12a822a2b28a0a1aa820a2a288ea1a283ea28a88c82120109008480424021201090ee243bbbbbbbbbbbbbbbbbbb92eee4b92e832d37c49075,0x19c4786711f147352059e9081f608547451cd33384adf0cfab04e9aa382b8908a7b29f0839bcdf234cdfef382425cdff37e081235a8d8bbcf77f89162bb85f75f,0xc743cf9fe7e7e7384e4dfcf99bd20947c6481ae72711f59c470670e7947951bd9c47571162247a6711ed47351f947251d99c9c83b6489c9c9c82b6727272081,0xcad33e7cf9e73ecf9f3c1024855219e66eddbf374906a08a9063ca235828a07ed582c45888b32ccd1148041d1fd07070747851d148351c54776b37343fce489,0x26d0a99dfbbcf4877268d246c25b2b6cf26eba3]) (by decide +kernel)) (A (f6 n27d6_1 (Y n27h 833 4096 [0x14e94af48c504948b525d4984b3455225fdffbd231fde910fefecfe2de7dd23df2fdf7fdfb37effde9a8a67bfbd329fdee5ff2f2fdf748a52c94b47d889af003,0x638e38591e6d4b5125db52d4b524718e76d472ff93eebc6f37c6f3234befdc8c2932c6db22ea47bd24c3cd226a472932fd12ca291cbeeb08ac531c751382e7f,0x72091ca4931ef9308beee3fdd6777e91aa492916d5cfdd4956ae9289c2a920d5d24da4b625ba902d492ded6e92af492ceeb720a2922b2af2e0cb72914a27bb07,0x2d244ce1d4a1653c70ca50b89ea4604fbeefb9fc293e9d0293c9b8ac624e2c6312756f3f99bdf3bee936af72f3822deea756c751526937d5055ac928b0bed231,0x14aa6b4a9563fd7d10624f69253e73f9fc62e70071b0b3739afe830d6fed57adfd9948950a542954fc68e03d8e05d36335f71e3d700fe59a4792a52891a78232,0x7f7f27851c71a5aa5f0ea84a954d36153fdac962ef13614f6699cbfa741c58c12b5361c0e1824d57632aec09f4ad50694ae58958a55a818a0cac12a1638e36,0x297c96bce0ab2b63a8b6497ea5aa982f207be7036303a82976bfce86b054d72f2076086dbf75dfbd2d5]) (by decide +kernel)) (f6 n27d6_2 (Y n27h 833 4096 [0x7903c62ceedfa60a5a602c7b9dae72b2c843f9a3297aa5136565fbecac92e14bc77c4be5e1260bc1fd83f9cfdf23d1f1c77d7d1df361297e8f8cce14f609d49,0xf2074c253598c8d81679c9c4c76712c59c3a153194af6707c3ed987c3e1f0f8425d23e9c9c83c6489c1022720ad1f0f930dd9b903ac64bb62e8c101aeccc3f,0x52314c163b500e91f634cf7660d2c9fde39de6fde44dd9b903c712eb906b661f93254c06da23188958990a45a164c06da1e9874621d0b526cc914d67f4e70f,0x47c3ed9b66e58df9a3a99a83a65a0ffbc1ff7a5fa9aea5ca988d57f16f73d190ff3e7a349131d0f3fcfc379bd3451f4903b347b3c3664d041f964135d8b9321,0x14c97f7e4130558ddefe93f8ee1d26e8ea3d1e38d35d41d7a63ca2a6c0bf7fdd3514d37f740653494b37f73a253314b07f71f0fbf7fde471be2fdeb56fde451,0x9c7ea620525786f86ef867326e33dcd9fb2b30eb34d84e8d0d291acf6637e7660d269acd2dd4c5470eacc70e95e72049f9b0a9aaa56a33e690a672946e412d9,0x79cedff1f7c763628f5d86b2fe0eb06ac5a75fbae4e653859f88bfcfc0e1a71a0f3f03cfc9c0a7329bea7120dee708f06eba9129a9c71a72ac9fd3854e45381,0x1e6ba5d2e89d8dd187b0f288c3e5f2fba5d17815da6e88643026ba277d3bfe9fbcd2682ba0dbfd98b8069d0edf9287f24687ce8e3506ac3f83a752b9f8b386c3f,0x2684db4d3d272e627831461eecf3cde9dedcf9bcde9da9bf264b9f07379be4a98e94dff9f9bdc6f61e9dcc71839bc1e4a14ef7f3f7985edd4ee7f3f7965ed9,0xc17b5cae2962886f2de8e7a674f35e6577e5f0da672dbb8fc193d530c249d233e7cf4f353d1e7cfa7fa7d6415c57f7befb57b7be7dac8a9e29a1b6d7193c5,0xa7da9f49b1a7442353e5500586c4a5a3c09b17e94da27ba9669b0326acdd08969f9426b4b26b3754afa9ecd714af2842d6eaf122d227ab5babc40348c47053d1,0xa7f29f4b0d95b6a4e5cc]) (by decide +kernel)))) (A (A (f6 n27d6_3 (Y n27h 833 4096 [0x7875434db27c9c9c4caa684ab79c6e21bd33d33b7e6c26fb16b9b6bebebebffff9b4a73938ea3d1d82627ea02a122093f536658e9f6a80a9f8a7f3af93c71b04,0x9d32a7cefdbf6fdbf6fd5989f7ee38982cb61853d7875446e8a74dd2e87453b540d53a4e9553977edfb7edfabdf8c1c796cd31d982cb538633850c42b94e1,0x4b2dc79ad95f0fc3a5aaa929a4aa82a9e2a8ea9faa8aa9eaa8cd959471b8eb1b6631aa4ae70a8b2cbdf8b2cb2d52154654e9538552154c71763df2550454fd,0x638cd3d1aa430c42b993c6f379bc971dd9b76b4ea869c2b51509b5393c23f7f1efc582dfabbdcb4377bb154152a7a3953550555153a7550162a8bbf6fd5def,0xaa63daa93bf56750aa535def2cb6572ccd78baa82a76aa6b8baa7ae9e54b71754e458b81ee7bc71e2f1dd1472cac78bad16bf7edf8b2cb49c6f71ce9e8d525,0x15e871c3020f5fbd7e694ab12ac0ab1aabeab0a59966598b3688b9cbeb886435d2e8310622c12ac0adeb5cc9a459fdeb77d2ffef81361b455347c43d93ef9d419,0x2ad8909bbd5685d0d62ab1a74]) (by decide +kernel)) (f6 n27d6_4 (Y n27h 833 4096 [0x266f36ab8aae0b1ee789a5aadaab4aad6ab32ad4b0cc32b62adc9c2571499efaf9c5547a3e38db35be56f7b33385aadcaf3832ac0ab7aa70ab8a59ac3bf09f49,0xdb43db48c57b5866195c958e6332fe2b95e99c4f466e0d59c10af2cdc18b38215d5618b35886632b422342aac32bc2b18c62b8275747e893cd337a355cdfa2,0x7460759263a902c33dac43d88fe561d5e8fa5863c70619615563563d1195f55717b42b8a7e3618b35895dbdbdf26b08d6236d57e55c1b688d6918afa8595c1,0x68f18e1d1ac7a850cf63ca3358258a64d22efef5b1ce9fe9f2ce511a62b00aaaaaf8aba2af4ab7ab1eab3aaec84973d190fdb7b9fe7e1bcde59ab9aaf2bae11e,0x17dcf8b26d62371592665d9947bed645ecea50d8637f5860d595577470e1d2bef6398636258658d4d35581559157e523959255c598df5f1c3a53ded463874747,0x1b2b2b2b2b26cf77c5b256c156056c953a56e15ce6333ea2b58adeb5ea83ab52985aa4c18ecc1b4ab508c230ff3fcff3fd0dcff3fcff734bd47a7f53fa9f3d651,0x17b77068341a0d0683570650856e138f081c7840ea95b7440416d9105b45ec5a43686d0da1b2cb10208b7ade69cad6ab30ad8b74ba2cdab56ad62b609d16e1b2,0x21df5c06ce5ce65bd6a54342da758adf2616fd31dacea617173359aaf359acd66b35cc09a5e205a5bd56f15ee6b3ed6f55de57170ead5ba4c2ddab3898305a,0x1eace97bd842ceba4bc132dcabccf3731d6bcc62ce306169d3043c8790f21f590f5c75719eee9745c76e80bf74ba5d17915db6e886433e7ae807c0ffc603e1df,0x44042af57abd5eaf57abd5d4255cc4fe55cf53d55ce4e215c95ecf637257b55bc57195b66b620f6add6ded57abd5eaff6abd5eae858ae5b2d5b10fb16842031,0xaed3674bebb3b9947a5eefcdcc75cf318e62d3d967931d9f67d9f675f66745e9650950a573542d44040413e91038957297b3d96d9]) (by decide +kernel))) (A (f6 n27d6_5 (Y n27h 833 4096 [0xdd172e820a76af7220b40ae127b9ee7b9ee5ce7b9ee7b87121ace5d356b95e8567d5c142e0b82e0b8b305d672ee3ccb8ac6af62865cc571d5b858ebb6d6f610,0x15a3570d56f0080200843c0207121ace5d64c185a24c50fa1f43e87fc6a1fcd6759cbaa9830b429858f10e4390f8dc4387121971779b397515c5dd417ece5c,0x1c731c97cbf9b997147b99761432195595c86e9745b257b15a557119fa7e91e91ee893f73731d7bcc6398c185a44c0fc3f0fc3f563f07121973bb3975ded7a5,0x72033e33f90c82f628e2e7220b7aae2e2f22bc6ae1d8aba0985ef4c182d3d9699308e2388e2388e238bc29d17a9e6e65e079b99035e63b0798b4f6c731cc731c,0x1b625f05bcb57159dcc3113bf19737377d9d93cd671c0367732cd2b8ad6759d6759f7599d0e86c6af2a9f6af0a69eaecab32af5ab2eae6b74ba2dc2b7e432190,0x2c0a938afc2e0b97fd6026d897e9601559a5f95bbb25da9cb62942d5f54ecd5f44dcd5f65bb75f257cd7777503dfeba965f54f78605f15b93e12d6c4dc9f096,0xa81efaffa900409811ffe960fad8e3032cf5bfd6fcb32cd8192cd80d0d7f95f958115f757edad3002313bceb970510c411e0d4d4e38d80d9ebfee47796e8b3,0x4c767d9f67d9d7d987ff6dddad7779f9379c3ef6f7d4cc3fb04aa9e15c187de09c376d9f9f3d8199f3e7b73b467cf5fd67cf6edd7e99ebf0afe33ddddddd815,0x16446da23964542cc88db43e2c1945ff3e7cfb3b779955def9b9bb61258396107e9cd2ca39f3307ac22f435fefb3b6430c360c5835e6e63b5798c731759829,0x153fcd56bfcff3fc8c0ba0b6a36d5ad945b5d09b6bfcd6a96d4d5cba1acd516dd0d64a862c94d6eb6716b24a06d8c06035b16c3192f0cb8ac0b05bc3d8c36d919,0x3e37e1ed48b51ad38a86ad68f6d70bfde1fd6d78b5635d7d9b5ad4a88fd6e808fd2ed6b756a56b455a16b65aa98e38e38daed8cd056a75ab96b551ba36b75ab5,0x1bdd43d6c94ee16c86c7ec7ebadb7905eddedcf20bc7a08b2cb2de396c267ba2c5b67ec75152ee3f28f974826a1cb5db0ce437619cd74bfcff77da9c3f36c5a99,0x5d052cb1063ee6e96214456cf4ee96ce6b1010acb2c41f55ac40b2d366aa20b662772b65a971b72973652596da0b0a2d3eb4f2d3ab18a]) (by decide +kernel)) (f6 n27d6_6 (Y n27h 833 4096 [0x4b3fecffb3fd7d7be7083b5dbb1333862096b16ec767fe129ebaf0a4c29ae1072322dd4a892dd2a39add09ddadced75ba1b63f5975d75b49b5c9124083020b,0x13515bb962f5bc1b2b2b2b2ba5d35db49b2b2d7d7df17867f5dbc556c5bc5f086653f75e149857579bb5764b946a0b75b01fefaf9c5947a3f5db7dd76d16b3f,0x972b9db48e3b7b2ec97458b66b7e1895135bd13bc5bc96c15bcd6bd5bd5300811831f3022af3008cce1ab5f2e2082305d72c6bb25ca8b71cc7cb31f85d48442,0x17145cf585b79cff086656e5c4d54575c850a6c81b312ad7ae18aa23af0acc7dab5cb85aa86b9e21747d364e14d92a12e76f26f64e10ecfbb47afc0315dc5d,0x5c4d70f4cce1cb742bce0ea679c0dd4e5f77298dd7e5e3d938d2a92ba030c287c81d6c9714767d52173f67e90861555b05c3dd9ff84a8cebc2bb206e91e115bd,0xb9e2ddc8f4b9be94b92eb2b52cacac99556d377c7055e139db7dc74bf5c69b28ecb9267958cee2cb35bf7dc74be5c61b2c0ff656564e2ab15e9fa9d3f74fdc51,0x59616d74c566ddb7723ef9c5d4b9bf54b92e6c45b896575b59efbbeed69fb6ee47a5cdf8ebb70baedaaebeb8ed76ee47a5cdf6b61adc0b2b2da8b77ae0c9c2,0x5b996595b65c9fc9f3158eed797926d7194d496fe58c171175ec8de6fd76d877c216bebebebb8cacae189be718595c3125d65c2ebd71f8e77af1f8fc76c65b95,0xf1f5f5f5efb48d7d7331991d171b4d4d6ff58c57125b256e94de6f65a5b6985f5bd16ec5c3d25dcf571b41570c8df38d20ab8636faf8ef96f94dd17425b1d,0x6c99716dd5bd9e3ef8e309a79d0176764e078fc770151e8f6c55b918e365b5b71e3f1dbc571378eddab279cfd76764dc78fc770051e8fd76e36b3f2cff5db6d,0x5c996076b6e60d6d6d95b56b75b7345cb5add6d5c1adb9535b38c5c8503520180d6c5b0c64bcb2e4b02c16f0fa460067676e3d95f1b171dc0947a3f8f1f1e3b2,0x145f5cc972b545551651697335cc572854094c05cb9727592138d4e3972f5c89723591d4a15cb172059114f15ca571f58c6318c6318c6318c0301a53819451,0x1abd8f63d30574075f5ecacb5f5cd5173658c973e75f5dccdd772475f5f5f5d7ef41d01639d2e5c96596e5ab9fae548e5b85cf55715cfda08e4ccc4a394d39d,0x163378ee88c71d419758dd197485d15e3c7e82fce94adcae92ab93c78dd29e51fae9014d0945d73d6c7c158f822cb3bf5cd50409cd104e4ab373374b1a0b8f,0x2ea6aa0d06832e2e1e02eacc1a0d068318759597931068341ab305d6edd4175262dd76750a82613c74b9d1d]) (by decide +kernel))))) (A (A (f6 n27d6_7 (Y n27h 833 4096 [0xc1a0c786baeac36a982eb8badaeb4f7da95cf99e12eb0d6ec0baab5b3035bbbbc2a262babf8fef9f33c15d5dadd7d7546b65f6bee5598341abaebedd4d541ba,0xcbbb6c0582d2e6f2ea4ad85a01d0b2fd35c872bf4d6ed4c863214ce3b4b3e6e0d99ce8fccde9578d67a67a70cde9178d5d8943954ec2a870e98fd0e198fdd79,0x30e438a51e226d0e4383876bbf1c6c3a1c1c6ced4ebe5857684d9da97676639acd6f57666631ec73b23314f6160b059d9d5bc5d910b3b3271ebb1a1676542c16,0x5dadcd66b34ef8a32aee29fd2ee4e6b3478abb735d6ef4d6ed8d75e69dd9ada51addb576f67272b779734ed6e6b359a5185dc19c9c7785de59b8376727138536,0x2f06e4fe4fc26781601964d59732e71f6e78ebc13c3838fb2e80558f02b63ad8c82abd1997744fed7757359a3c65dcdadded76c6baeb7776b6616be7cebe79a,0x5d557ba671e215ee3379e5d4deee5eed6f99bd3aeaabdcbadf3379d5d4d7b84c7ccde992de1d7af4b6ac74cc7ccde712dbbc32f5c96d56e9b2e65ce3edcf21,0x1d75e007e828caf169fe2f189e4af14d75d75d65965d72449139382233c22ba6d331f337a95db17b14b2c45663e66f3eb72ddad7b04b2eb1119e78957b8cdea1,0xbd6b3dcb2cbcc2f58cf7397f7964cdeadc679c337a15be33999686f4de455008b2cb118ce66f54b07b8ce66f4096dec9e2d4ef5b257bb79cfe4a9ecac93b9b2,0x96794bc937bef7965965965c01ac3333b2b2b2b2b233b25735ed13555e516345ec9df1e897885eb1df37c802593d07070707b2b29b7b57bb9ed1eee79a523ff3,0x417b7022eb2cb04796bc9a081337337575f1e5822cb2cb33330707b2b2b25745ed53565e556355ecd9b78b5e257ad77c6c9601165054697a24ff57bc4b2cbd3,0xe49f3e7cf4924923cd67bbbbd3698204ffeb2a208102abe7cf9f3f5faf3cc67bbbbb76f000b29ac040b5edd97237a277bd75edd9707d1fb56ab451b5eedf6e,0xcfdee]) (by decide +kernel)) (A (f6 n27d6_8 (Y n27h 833 4096 [0xf75b3135f3e79a7867359acd28e2f92f7d9e72f8ef036f783e2aa53f02c2ab522d44b502874be42a61c5f1994ed46c1abeabd383419f11aca9a619b3df2c10ef,0x6b7d74bafbad98dae58b505965965d635fabf4df4945f6e23f43b623f7d07359aefb528f417cf58755315f397cd5f311c3bb7cb7359a3cf5f29adf457876baeb,0x68799cfb2f0e4dc01ac66b058709c984e986beeab80bed2aeabee2c6cbedaefec71c71c6fbcc6cc8c64c272613befad50bec2d1fa2eb451d5f51edf593d15f4d,0x7c6d0f580a5f357c6653b51adc02efdae5c5df7518cfb087c81c63f6b76467dc453cfd212be9251fb5b3c33ed2eefa8f39ea9dad1fcef700ba3f9007319ac5,0x73559c06a4f8347f0babc213f29004270a354aa677c05afbcbe4aa3ed76a8f3016d6eb6720c04b49496c5252524ba348f9c85a92929253ca7a46a45a85a4f0f,0x175c6b7494948c96f37409287cc08aec2badb01ef607cf3c6f37c0aa6f8e237dcf839bcdf26cc7626ffcfcbcf1bc0fc0b31839bc1e4cd03f01cc7028c7222bb27,0x2f86d75d6d36d643e0d2de8176f102c91df115c752a181660558d5dfb0f3024ed7e38e635762638e3815604dec2c165c6604d3916041a4a4b6292925d53a2a4,0xef118d6f09a1342684d2deacf4d81a5f09c9fc9f81b5973c0b09a07174b607569a5f857815b9919480a0de77bc6e576f8f87e81f7f49f3fb9e43c879e933eb77,0x19c8305ba18455a557e26726e0e59c9b8335b889b114d044bbba084082ddd92e726e0e16116726e0c910dd1e178b4dedd2c24af82bbf39ea9f94e37431e6cf,0x199c6643bcfb5fd7ee82ce0884460b96e2210d6f060a3e3ce6e0e99c830547d83e51ed82d5de59c9c9c9c922727272720b91020f518245efd66fd9bf82c6720b5,0xc912410e439b3b050cdcdbd4b5bbc35d75ba1ae6ed75d6d2ed69d0cce9b9b99d3933a674ce9b579610d35760a563761058e35a28e38e35a26966307070707,0x1ae645adec5adde5aebada65ac7e7b0521d83466e6c1e701e72674ce57a611135860a963861097c060e93378b5dc183e5ba58465a617e36489b52f60e947a60b1,0x1aeb66eac1575d6e98d620410477c51a1847548184651f98456489204083d66099aeb9966b2cbaebacbad19d84053ad83f51ed83d4ff984a47e1f8f558256b,0x548584964843f64884844083d7609d61f608d]) (by decide +kernel)) (f6 n27d6_9 (Y n27h 833 4096 [0x4f699f5d6ef5e9d3575d75b4835cf9f09a134f9e47239ecb3ebaddeb6f5d647aeb6916b4695bf3e709cc26bccffd84f65bf96fcf6184c6b77d3a6aebaeb6926b,0x639e585a657b5df271e08af6849a9af3c10f8171e08302fd01eebcfabc1410a081700cda141608e94bb9bf26f73a4b280cca1458e57279f3e72727cf16fc5bf,0xb5fb0b898965020c4b1260c7661995302046477e73eaf1afbc722258da68577b39e22af050aa93e10bedc29bdaf47db5c2924285660cef939d6f1ad373e79a,0x748f435f8e4f48a8430b0c693e116ea0ccba91b0be9ee30b2ba7aeeeeef0bccf8c36030c09bab2c8bc82f1e8204219997e54475d08522616d3db616174e6169,0xabf312ca9c092e4cebc3ab6d0fec44348160b72e65b4483578936b70e6db43f3578826b616a4b688f6af124bc671f6da1f5abc40a34f48e3e85b9771d281e4d0,0x310cb291d9d72e6aeca44945cb54616d8e616304935cb188557398735948eccb9528b8db26eb5788458c1d957295109876707a8ad8236561dd4fe61d55cd6251,0x4dd997a5e458225d918135cd1ad82fb56eb7c7db24fa64310cae63106abeb10a9a130dcb22b108afcbf3df30a0a4932ec8584205842399ae4cebd1e02d64a57e,0x2c8cc4aabf2fc21042399bafaf12eb972888d5eaec72d5189b63995cb1896510da4888590e39528badb26f3578955ca5524620d4006261abe0f39361b1e3f8f,0x1e7cd0058a155bf56fce6d89f4de197c5bb76f862816515f9152562514454102055788a4e5986d78fe3cddd040a08d7344102b649f4c9625dd7d7d7d734361bd,0x163ca3ac24fef269186b375ff643d6137997fd90d7e8a4ec52a806c53b57ab9ceb1469bd32fab76e08132725852662914026299ab960e718a24de5630989858,0x5f999f3ddddd82d307bccfae7bcc35d5fc7b3435cf9fdcfecfb33dd67d73de5daebad99dafa79655d9bcb2a7de8bf4a46bbfbc9a465acde545ad296c39a39121,0x560d3dfb7a9a8148e621e6e65827987b9f13f98f7de663979b9b987b87b840419a5]) (by decide +kernel)))) (A (A (f6 n27d6_10 (Y n27h 833 4096 [0xc5435cc2a5969c5f75b35b5d62b16565be46eab26c7026b2c63ac74c6fb65651c7e86f9308afccd4c71c2c703651bcac231c29ef5e0071cc2299ff079b43a2a,0x1c848d2b14c8f3c03c84a1b6ddfeef3ecede7c8ef3d3bf58946583c71efec00358fd4a58de5dddc4183e162a5ae6192ebabcbef8f66c6b5286375bdf7bcb2cf81,0x3ccc10c7133f4fd244cfd1d081d71ad3190a52b3f29a9aac30caa47b3f471b81b23eb36afce8fd240c7432dd27b3ce0ad46d658c3be496ac99ef08e64f7860,0xc71c6cdec71d2bbe4c7399068f7a4e8351c6c91ab16f373205bcdcd1b0feffbb79e7c4f32acb0ccf37308083372fd0f0272ccae26f3f1b7f6dfa0d48f32211e,0xc9631c6c40c3aac135c5705163115c4d2498b473863a99947bd5a07070e8dd1b0d7815df57694a964a992863a58d96386253536165569925619d0e315db1fe3,0x18ed7813c72b3739553d938383b04a46c8dc722bc8af12bb6a55326cc99b1d8c6d318ae5353617556d92f61a186250ff1c71c71d8a392ba1ce3c130a5fb521785,0x1e91b2fca70e4c28b028eb93c9fa5d2366d26831e49326bb8c782b0a9b1b478bd293c54cd87075f276705fa552179593d563593e588587775e3b9471da165dce9,0x8e94b5b387e7bed0ae0c0bd0ca3343c3dae78f08ef5bf20c19094558787a525d73b49ff871d6af3b282b1130f2c1bc9d27c9fa51caaf33280ac726d93b4327,0x16d2f6329adb770d10ac6e7ebbc7833f9dc258f6535fc883605573d51291960ffb4f2209ed125dbf07fd979100f6a464ebd4ca423a53162361fdd7e15a5e9651d,0xc0c3dca12ce2bf5391dd727f435f5905e6582f5df9ad8bfa5e42d4f860b934ffa9ffb11fea47ebd1f8b8f8c68f2438ee581136c84a9b2344331ba0229e3c5862,0xcfdcffb3eabaf4ebecf29a7206d73e3d15c5c5cde773e5942e767c6cf9f3ddf5]) (by decide +kernel)) (f6 n27d6_11 (Y n27h 833 4096 [0x133b2b20efda481c9b49060909642114f20e9f27cf8f567cf48267cf9fd74b0ccf3e467cf9f39060ce4e0204ce4bf5b91dd209ade698306989f0ef73f4d147ea6,0xba0b43de75510ef3890e00f9c8627bb233dcf70b9e6d8315d77a01e7bc231bb8c9d7139f32e877fec40ea313f620060e0f3733859fd00f138b3930060e0f58b2,0x141f1baac3b2109adb192b1db208bd13be1bcdebca98cc4baece6bf62319ef55708f74306414e29133003f307011e85833401f390d4047a060c921de7d9bafebf,0x137b66416edc1026765fb5ec7601c1cf7a0f588642535c632963c64155a28e38e38d9d58f9f3ee55d834b28acf958aa6b98f5bd75d7dd6ce8d6bcbc0e0fbe1ef,0x303ccf80e5c2194359e57ef5de7e8d920d19f3fb9f2ca0fa19f3e7b76e08133c2fdccf9fdcfece594567cecfae7b7aebad9ddafb13f9afabcf9cb283e662ad,0x3078b7b51c2994559ed7f16227e68cee1705cef164bbbbb76f076b781f5c2594459e97f05de4099fcd7d5c87e452a66321903cf3de83d6259eef196b1eb3de15,0x6429778bb79c8331c4eef4ac1b3ccdfccde0953598a4133eafe6c44fcde7770ba5173e6ef16eaae30d2bd1b06ab85b28cb3e2fe4c44fc7777e58dfbbc59aded4,0xbb90e43bbc6033736f52cdbb4b5ba1ae6ed75d6d00d7113f1ddde879e79de2fd7a76baeb67f6b9eeeef70f21d63cef17cbd335d75b3f35c44fce721c9ee05ff3,0x1ac7e7ae47e889f9cc1c040139c85aef18cbd5b072b873292b412feac44fce721ebb849008adee7cf9f6ef182aaebdbd53070f728eb40afe8cf7748163cd77,0x438e1c54f6631871a157f65d708f03a1f9f9ed18434390767cf9f3e7cf1f87e3ea67d73dec5ae7d75d6d08d63f3d823f4f9fdcf1f87e3e967d73debdaebada0d,0xcf8cc7f3f18619555ed58444de6f71465356875fe14e543efb06e7f14f184aaf3df7296b432feea72218a714ebbcc852044fe29e2f1bbeefcef8a778060650e3,0xb4903966075d898478b30735d633553538e3715653d6895fe5e7037987fc7f8e73f5f041d8783a9a983b0f16778ff1b0f8e368863c9934643f3e7cfc55ff3de7,0x573ff620703f18b3af8a0e07c1d4d4c0f83ce7ea34607e38e6358cebf]) (by decide +kernel))) (A (f6 n27d6_12 (Y n27h 833 4096 [0x19e6f070771a654d68c5ff101e7f6024301243518d186861b8bb2a2b45aff68313fb00a19ef2188c68bd6efbbcbbe318f78c38cf73de572a8331ccae68a5fe9,0xa2f3266f59bd691e51cc9927cfe7a330333d80d9fa7e9f19efe7e4f37cf378383b8db2a8b46affae4c93e7834643e060667b01a87e7f2caff3e339fcfc9e6f,0xc8d3fbfeeeeee810bbc8823dfad5941f5b158d7324b7aeb5757f1ed1cd69d2e424d264d4721fbe43206c0c89233f236a7bb1ae9af31a0b1f323ae4238e3f417e,0xefe7dac572de2754f2799be3326b76fce4810409a3d7fe647dc1f591c88752611cc46e6f8842f88414ad91b7f7fdd0259116b563ec62b5101010aef8af894a9,0xc71c71c71c71c71c71cf9f254cf9eeeee81cbbcfeba3ee67d73deddaebaeafe3d1a9ed494a81ec522797b655250bbf5d3db3cf9c913242f36fcddddc7bea13d9,0x19505481dafaf47a3ebdf627ec1254994c622160e92c512d63ca421d1ba3618746e8d86b2aa55b252c9221d1ba361b20a94cc93b136b0caaa8c9330d4c7da8e3,0x1642529d932627161a54d593061ad8e38db51c71c71c71c71c71c7cf9c9b326af37777eba3ef62bdae6557b96baebabf8f9345ee15499bd74f70abb52a7870e,0x26daffffea474b5f5d4d187175f5e4e573a51319387aacc48c45208b055efd26ef4bfe22573953a923646e4c553748d91b92e54d94ac64d192d590d23646e345,0x1ff94e65354526b38c08d8dba4a47fffc1b8366d134c1b83706e0db1e525450778da6d26b26dd293c4da4ade94692c7e9b471c6daf417ee9748dbff274d564fd,0x1ec93c93f470bc3dfa8023ba5170b13311aa4cb32eb9e331927e8fd293b52b919f4ff4774a2d16256231b5320e76ac6950471b26bb2a6e7bfe5af02cca7bd2,0x4156ed48e1d93e89ce4fc9d27e2c582c52c49bddf1b1b226a6c7e09b31431229b1b77da4fd1c74a92a464fd28c575f5f5ef927e8e3a545e92d3f4a3116276241,0x823368d468f4762b62593636368cda373f4a3f63b1d20d9544d9993d797250164b135f634d640652962a62517bb6125379bdcf554f2a8a2b20ab0558e9535155,0x31cfcf9a0232b2df3df39f932b0bbbbe9b7a682141026526005ffff36c80e6623693f4da4e5368d568f4762c625d8e3740463fffff4e64d8d8d8da4f9046da,0x32decb732d6db16c5204fa9632ec8582c80acbdacad9cd32d4b25a19f3d2119fdcfaceb3efb3f367f72c0bb9c12ef3ddf995c593180847069b0cfacd64571f,0x198d48f2ea88112e8b8fcb9a59659042092e48e1dc19c187eacbfac969661d2d886e13c4118b997054b5984763f459763f9834b2c827758b3f465f962d54c9,0x23963f59265d9]) (by decide +kernel)) (f6 n27d6_13 (Y n27h 833 4096 [0x54b99896f7b2f7b0b2fb998482775d67eccc02c64bcac96d474c73c3a5c187b9ee3983872f733148e98c63b8f74a6091d316b192eeb25b1]) (by decide +kernel))))))
  have e6:834 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7:L n27T 7 n27d7:=(A (A (f7 n27d7_0 (Y n27h 833 2048 [0x5b12d71126b4b4f5b72db16c6893595ab2da96c285e179a1a1a1a1a35f586868686868d31631af2c6318c0bdaea179a1a3416f63c13827fff85ffffe6869d2ff,0x4d0d0d0d0d0d0d0d0d049a6a17b715824c0bd817b18179a1a05e68686868686825c380970e1c03e1c3fffc2fffffff343434343434ffe1fffe24d4560931abac,0xb02f63186868686825d26d6893685a13d2cc2b697a5c13fffcd0d0d0d0d0d3ffa5fffe24d4d6cc8935b449a82d396e0b6f5b3ad95126b0b555b22d81343434,0x20901237aebaebae1a86b202404990b15f3ae7d7921b9cd70d28510d53535624d516da890935258c609318c61a1a1a1a1a1a1a1a1a1a1a1a30d0482f609302f,0x5bc2ddbbbcdbcadd96f6af8be64c9a368d8add1b9e4c3fced773c96dd079db057ce6a14285f17cb02d7cf9e746c3bceb048090123745bb734120248be2f86a1a,0x7b2dd074219e19cb2dd0ed8c741d0270cf0ce4d3939806060c08c741c38740c23346d1b46d19bd3a3736fcf9f3d1b4648241babcd7c5f17c5f17c5f346d19bb7,0x1a883e1f0f87ce151f20f20f544a88e35a88fbb67fe9f77128f87c3e7decbfb2fc7c3e7dc7c3e1f3d25e6a3e32fccbfacffd0f87cf47dc7d0cee058678672cb,0x6e239157dc0f716f4ddc92a726f76d502add2a70eb8840f714befd0038a0c5a40a8c0a9c1bd37538f7b7f4f6a7faaaa2544708d447ddc1afba0f20f20f20f544,0x7972e4e3170eb8e707b07b07b07b9728f9471c71b9463c1ec1ec1cc7c23a6f4608e38c38e38ee2b7098e3c8edcd638d9bca6a6cde1cffc9bf4e39c0aa835003,0x6b9eb9fa2cff3df9efd73d73b7aebaebadcab5cf7e7bf934bfd2ff22737ae1a2c575f3ae7d771deeb86b243739aeb52fd42852ff9bdd3867901f39fdc23c9f7,0x170ad669ac4fb4c627e27faaccea27e27eb56ace55ace21724aaddfeb76b76b76b73915c83add75fbafcb728728bcf4979e5ed559413e13f5cf5cf5cee317ddf7,0xf7d5d3f6ed19fc67eed3e9f777ddf1efab3db7b759e52bb7418ced4d9ee95fefcbe9d073af65074aaa2dffbba7ceeed559ce3dbac40795dbec5513f13f13ee51,0x1c4f315d5d3f7625acc9fb3befaba7afb5184740ba14a0e9dedd6a7dcaabcabbac8a9cfa5074cd2f8035301dd1741ac4e79a62a62d62d622cba62a62d62d62e8b,0x2e6d41e83dd4a003a4430c3754816bff2b8da9a9dc6e3702d88637569c64837e917f002c67600dd533f6bfefb748941d43cfb0757ed39285675ec91d13dfda2f,0x7a49bb7edd7a43f21fe486fe1bfc8e144939f73f9f97fe81bf50a01bfafbb12d650daffcb972e4ea5e4e7575698f18f18f18f39c5d02e7975c98f18f60b7870,0x10ee75cb5043b9a7a1dc1ddd7574f74f74ee8d0ee0ee73eba17ba62ffa6fd37fffedf675e8e36361d9698bd9bec18337d4cacae92752f497497415fc87e43fe92,0x5f87e2b566f59f7bef7e1f8acc63ef7defbc9bf0fc132c30018600375a1a4a252b491f7b870fbe6c3a0612d0d457e2b32b3b65f7bb358c94f62795599bec09f,0x10c4bf838bf800fe10f7f7e1f87e1daaec9acd497e18fc3f15ab32b3ef7defbd9598c67fbf0fc7f9313071b1b0e94f567dec183ef2f7ecac13efc3f0fc3b45bd6,0x58c04fe40ef11f62eeed1f7400ec272f09dc5d4a043755a3da3df47708af8af8af8afe8f68f3837e8edd7728af8afe8f68f75d7d03ea4bf8057c57c30deaaf21,0x3b0b6116f01fa7beb08f0d76763623629c89b15f3b044bea0fe5f67b6f6fb3ca55f5f3197ca65f4b96f9dfa5bc15dbb7c5bbb5e1bd370c0ed341eefa6c37ca,0xffded6f2a0602e0a3b25238729e2a239cf3de9b803d84ef9691e2a7aaaa8a8156552c658cb19633c25635f165df17b0b616c2d85b0b612c658c58f8b2cbbefa7,0xbd05e0af4d55f55fc99287f43fc58d0ff9e45e37e6be61fe7cce37d77cd7cc96dd079f346fd42846febe7629ade72d4de737e830567a6bb947349e4ae151cf0d,0x1fee1f3e01d1ffe9fe9f17f17da3f82a3f8035081745291494a788f11e23c47a2bc4e6df9f3e6f11e27455fddc3cd57d57d57d57d57d57de23c46e3e78cb71f73,0xbbc5ea2f3978ac5d1745d1745d1703785bc001a072000174900305d4f05d4f05f05e30001183fbbfbbfbbfbba0fae9f0f87a086f2dc5fc5fc5fc5fc5fc5ffee,0x473075a79830b4f287315cee5cb66e5c9debb36ccf31e5cb93d179728ba2e8ba2e8ba2e8ba2e8ba2e8ba2e8ba2e8ba2e788ecdb33c7793847972e5c9e12efd,0x5c3d26c3b15b3da1e13c2784f09ea2f08756ac3ab3545e13b26b3ba47584b09612c2584b09611e523eac3be9de1bb0bfffd98998b34acc43bfde9c737bfad965,0x6ea2f616ef47a3d1e8f87dd83e2bcaf2bcaf2bc37c3ee1be1f0ddbbe1e8f47a3d1e8f42bcaf7c0f98f8631e8f4265795e4db8999a8b9e18fed2edbdd37b7a38,0x12bcaf2bcaf2bdf70c37dde8f47a3d1e8f47a3d1e8f47a3d1e8f42bcaf2bcaf2bcaf7dc7cf41f3183e6307cf47a3d1e8f47a15e5795e57be07c1beef5d6fab7,0xb227b8b220f7f0f7f6e1bdb51322644c89913226644c89befef690decaf7544c8989b226444d79c3cd47e2eafda406c79d8dc911338708994c628af2bcaf0caf,0x1e0f89e4f8d7bc87a8b516a2d45a8b513e0783867906f857bebe47516a2833b9019dc34d4264f9c4f05f05f9d7016fcdd55cdba894d4f5146e09b16c6c8991322,0x1767e6ee2ee27677675c3060c1831dc5dc4ecea1284a100f2852f7cf3e7a5e488c47d7b306245b1fd3063dbf2d2dedff9f31d284a175cb970e5cee772e707c83,0x101e01e288511f4b5f3aebaebac07807b25e7af3d92ffb5b7ae3bf5dbe7baebc9cdd66bacdbea141b7edbf5bea5427d0aaff2a6eaeab6fd5bc7262eceecef9d,0x18e38d87c71b0f8e38e38e3fe3f8fe3f8fe3f826d068464da09df8e3c7cc69df8e38e3c9edd7638e34e2534e2534e24e24891c6510a23eb4a24f28851142ee2,0xbb7bbee8bf806bf1affbee2eb135ee53a0efbc628be152a85ec384361f0de61e1c37a1bc1be7587b9c5f5afa961ffc7f1fc7f1fc7f1fc7f1fc7f1fc7f01c6d0,0x27cf83ffa7d3e8d3ff497ad7eb5fcbfd776cbeb97df9696befc754c77dc9063bbd98952fd3b292292efb7e0bef7b41fa0fca48a4907e83f292001fcac5fc0ede,0x699d18918bbec1df60c62edd833f0cfdd8b2fbee743379ecbd5dde67b6f6f33ca5770898ced40880a2a28108b07fccb9df6b87ce7ce7ce7cf83fc1ff6fc53e7,0x6b335f7de766c63dd600ddc33fe8fbd7e4bf4779d76dfaacae756fd2c677d37531aaa93bf15fda6ddc7ecf75af8b77d9a7530b3dc776ef1d189188b3c59ea67,0x26c34ec180d3a946cc61b2aa4a7b7567d495497d0f9df83cfbef9b4fb4fb4fb4fd495493f35fabdbfb5a7da7f24d7f35fe4bf8dfb7b81ff6c3dcf879428e1e,0x58c7fec025ff26cf1a002c63417fee34d3a9434fcb998df367729b35671be006316316313f771bf8df1c3bb462ff78fde3fffad58d8db36b98d36ad53e6d951,0x36b8e37db7f6f40758c1cfd4852201aa41b3ba4d98a40e63073c678cf198c6319fed09520d948ffff522b1b6646b037d971873c660c1e372e63113f802b57548,0x5b86de7fd2053031]) (by decide +kernel)) (f7 n27d7_1 (Y n27h 833 2048 [0x1850aa18200ce9d421b72cfbb700bcf6fce7f3017017fa7d20433f91722017017816c0d604b039e45c8b200b80be4b5dcf0fcf61eebae1ee44a14722ae7d8f6b,0xf6a56fc1455895895beadf82698824f660c1856256256fc5f17c5f9dd17c5f17cbcd3f34fe5eb86398c3d9ec626bf2d2d35f1846213f8be2f04fe08b8bc10797,0x1d8db1b636c6978a95c3c17787e1f87e1e093bf77dc1b7bdfa083dc197bbdef7bdef7bdef7e1f87efb86ac317bc5f171f7eabdef7a09410b2c0c0656c6d8d515,0x1776c1c77ebdef7bdef7bdef7bdef7bdef7bdef7bdef7e1f87e1f8782cefcc83cc1a77e82ab20c2cbdef7bdef7a0941282504a09410b84f2945c2794a52b636c6,0x1c5f17842c1360fb8bc2053b93b93b93b858858a1a22c58be2f0c95f7eaef174ee4eeb8f5c7b5faf52b17578fa9e3cf1ec5d5c3f0fc3f0fc3f0fc3c1d787e1f7e,0x56be8dd1c2e612aa842c1c6ed2a0d400f53d17c23555c1b553f868b129ff50d37eb8f85ac2255081832ccf9b748476e00749ee5e14b17c2b7bc5d40c577d162,0xa851d5f11faf97bf7eef185cc14616304585a977177177177426638e19b8bc71c71c1d60bb1c719771775dc63e11f28f053c811c71871c71afcbf46b5f5353,0x1efb96fcb7e5bf2df14fc53f10215d7475f53d13d14b142c658a58a2f562ceecee962962848d707dafbaebaf3bb3bb26a7fa9fe4ea1a2c75ceb9f5f1fc7d7d5f,0x3fcf28a512e43c61db0f9fe7fe79449048241512425f2f51e51e908a8f2e4bd97d73d72e3f7e5a59fbe61723c261abf48242abff4f7a795beffd3d0cdc5f17,0xbb3b6cfecfce5767ef9d8bbe9be968cf7d5ddb7b75dcabe62a5eb7d105876c436fa083115484547b03b4d17575496514a287aca25c94528973b5c5cfe7fe7fe7,0x11d115ffbdcc514248476ea9f53224bde8a6a422aa00f47e1fa9a3c5506c9331a634446635f68fe8fe8fe8fcc698df45f45a3fa3f31a6344062137d7c74f115,0x79e4e97cc3fd30f7381ff33efa8507dfaf9d936b8b0860483ef6233129c9861d2fe3cebcf75ff4be37ea2bb17995f09b76103011496b0f783043e62da3935139,0x6fbbc3f8018e10c0e1fc05229294598b34594b373810f32cc59921fcefc1e7df3e6a89512a2544a89511662cd11d896f38acc4362daa895164c9bcfbcf8b5de7,0x620b0458b8c52624a2308c2308c2308d5a000620018fd00c4c920026229cc45398931230001181fb9fb830dfb9fba1e3159efbbeebeebeebee7ee7ee0047fbee,0x2f5f60c1ebea1d0df630729ef259b0c59f79866198661a28b0f52cdceb1658b09662308c2308c2308c2308c2308c2308c2308d12161986898966e1d8ae967111,0x2e167cb6a1359f24708e145c4e10e384d6538470873fe470e3a73a73a73a73a789eb8862f3115d1fffffb6eb6ecd4db70effac3b32b5a69c745143a1be0df1ca,0x4b52d2c5a7b77e10b2cb9f4f8b2cba96f659b3866ce6cf1898c6861acfacf9b39b3e2f8bb18b3eb3e4cd9cd9c9f4df56edf16fd751856e1b7447f4d48462cfb8,0x12fc27842cb2cb2cbd4fa9f53ea72cb2cb2cb97c965adf19d5bd6f5bd6f876f71a5ecb45a2d168b45a5bd6f824f66235bd88182d16a5eb7adf2f5cef99706118,0x1d7f5afe96f5bd6f8d4adeb7968b45a2d168b45a2d168b4b7adeb7adeb7ade206040c168b45a2d168b4b7adeb7adf199108d088168b45a2d3da35a21e13c2784,0x111659302017d717236a889112224440be0beb86170c08413637220889114be5e0be0bf21505f5c97fcf98ed72402b888a5a59111225c02ff5fafd7d2febf5faf,0x12391c8e47e88fd1374724610c226e26e3063b30308614be5e4dc4dd21926e312f8e2ae1831225e63060b45a31195184625a5a58610c29af9858f0810221b8408,0x3bcbf8ae6f0130268e68265cf9ff9f04c098c185c3060c4744c7cffcfcbe5e098134874131897a22311b1ecc1891ac824c18f9f9696f9ff6f983cf11c8e473ee,0x1ad5ab5684feb027ff6fb56ad59a22e344688b8b8b9dcbe5ed11a24885a22e4bdfbeb97df5c65f65f9665f9665f688d13b8f8ae189029865f65f56f6f379bc9e7,0x13a48365ed6d3a35a4e92f979d1739b9970e8743a1d21f2fc591cc7c4c4d7decf6967b4b3da5a3d31e57b3d9ecf67b1d0e91b98e8f65a8d6f62063b30f67b5c2,0xeffbf9c6dfe5e5c45c52f2e2e631edf8c4f7cddc3c79891122962452c488911222e22e25c444b86170c080812224451fdf16fde67c74f8e9f1d3e1f08bef8,0x4f7f2e5cb94bf97f97e5fcbfcbf229e5fe6eefbeb8fdf5ced73bf5deba5bd74b7aef5debbd77aee5fe5f8de98e6311b5e68d2c8e7d77ae2aff7fdfdabfdfeabf,0x1432190c86432190c86432190c864321a3836759d1d95c7cef37347357235319d828c8f641b1c9432190c864321b972e5cb972e5cb972e5c907f2e47bcf79ef,0x9d0e8741030206235a5a107b3d9ecf6b8570ae156b8570ab56ad5ab56ad5ab56ad5b07e0fc1f83eb56ad5ab56978714be3236759d1f987aae7348a799710c86,0x200c301619a11c38d085be4f2a7fc918631bb302289bdd3d11d0e87491e9d0e8746b89d0e8743a083ff442462f67b3d9ecf67b3d9ecf67b3d9ecf67b47b5ec74,0x4981b1e75cd892d2c906e49a72bfb62b624826979c3388e1c1c45318a3e292ac5f17c9762f92ce84d087c47c4622f63342684267c47c44c0dc346019e5a5a2f,0x49cc4989de135380d453531a91c0f6cd31e26c4d275c4c1ae24313626482424fa9093886187269388710e21c4c4d89a4ca1c9864f2710e2132789b1370c4d26d,0xbfd2bd7cacb065725b2d96fb2d96cb65b52bbdde77a87c3870946c646523de0c30c31a83506a0d4942f00e51328194a8d41a989251bc9bf3831e51df9327de,0x1743a25aae8743fcef9968bfce8743a1d11957fbb96ccb35fe87ef72c5edd0e8743a1d0e87f9fe529fe7f94a5294a52a5baa516dd0d0d743a1d0e87f9c032c9,0x670a5822be55db7b6abb48d217b97baf98ab9575f667ec4cff48d218cbe65f5f5f1ae1cc984c66661bddf3b4d2555ddab9505565906c8ac01ae1ce8743a1d0e8,0x12cb2f53ea72e7d3e2cb2110a0b3d986318622d162cb211088442b20b2ca2c10622d168b45938b4eaccd2348988e917cab9572ae55ceceda4691399d22f9d8bbe,0x4b2e2d168b45884422110884426186188b45a2d168b458b2cb2cb2c8442211098c6322d168b458b4e2eb3184298c9088442214407b98ef7168b45a2d168b108b,0x76d19c99c99f19f19c112af94cbe62919d19c93c49eefbbebebeed57d08b297ca0440c5d908844299090885168b45a2d168b45a2d168b10884422c84422cb2cb,0x1aeeefb832cf777fc10d927b04d5634336daee56ae577dc1859651bfaaae63099efafa672ecec4ce4cf39d267be762cbbebe9dace26f8baeebe467467db467,0x3e82fd3d99aec987be3f65cee78f33962a0e33e5b30b03674dc306a72fb2cb5165c1b67c223aedbf5a9d53e2cbee74a59619e2cb834b22c5b0bcf8cd6634b375,0x3111be882f1e793c79acdf23d1e8f47a3d1e8f47d959471c1d60bb1cfa67b3af1a3d1f665e1c25c3cb94c65c0b885c1acd3790013090c30e6aa046e8fd05353,0xf7371ed393939393939797985c1e7bad8c6569c9cbcbcbcbd162e2d64565fd595d69c9c9c9da09631d9bb9dfb35d940a5c974cf63536519d73ccf0671b351b2,0x3a9e21bdcdd7b9f4fa7d3e9f4f8cc66974cbf7bae7dbd82ae7d3ec8a9d53e4b2cd957be7dcfe623f5d5ea1455fc7f6bd34d5e5e5e5ed4e5ea7ae7d3a59f77109,0xd27a7baece11c23b16f59e396e11c24f15c271d9088d71aedb35db66b8d71ae708e127ba7b9999fb133f630d71ae632f9575f32f98c619a6a26633198cda9cb,0x12d39397978b8b16596c2cb631dbe17c2762decbc72fe17c29e4fc2e3f799ed5dabb6f576deaed5dabbe17c2eeeeee6298a8721cd5daba63b371e3cc5410e021c,0x19f4f953aa711325eba2c14e97a2f8f9f0bb2f2f3b2f2f2f2f31d05e9c0f1efb8f7c5bc067525a7276da76da7272727272f2f1659681fd819e2c33c5965d6c2cb,0x1088112662ce3b0b9d4cae95da9e9f2bb198ccec6633198cddd678cd38de3df71ef8b782cee4b9f4fb6e7db73e9f4fa7d3e33198b2cb53153015165975822cb,0xce077c988df6bcf178f7de87a1e87a0bf4fa75dd8e7ce7ddafbb3c73e73f3cd39fe39641fcbbe2cb0881136c226d844088110e7ce7d9c76298ae3a8b2e574ae,0x1b24bac9d9bb9dac9e137d3cde3d923d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47ebc6974765651ebd9595f471ebc71a3d1e8f47a3d1f3354b92ed7990ef9af3b1,0x2bcbd3b15e5e808b97675b3654e4e4e4e4e4e4e4e4e4e4e4e4e4e5e5e5e5e5e5e632b6165b2b6569c9c9c9c9c9cbcbcbcbcbcbc5c58b6318c4e4e4e4e6318f7d,0x19f4fa7d3e9f4fa7c6633198cc66334bb41560a60b582ac1573e9f4fa7d3e9f2a754ea9d53aa754f65d996cca661a0a6da0aafabeafabf8f9f6825e5e5e5e5e,0x1ee7bbdec656c6030180c069e8b00c06030180ca3ea3ec668273e2c1c39c30dbf0f54a794e6633198cc663319a78266334095bb33bd9b4cfa7d3e9f4fa7d3e,0x40c06030180c06030180c069eab00c0651f51f51f51f610463184118c63186d81a53ca794f29d8f9ecb1ec63d8f2cb63d8f63d8f8d6a1befb9f6cf87b437115,0xb1ec7b1ec7b1ec7b1f3e963d8f436f0d9f2a1b63d8f631ec7b1ec7b1e5a1b630b436c631806030180c06030180c06]) (by decide +kernel))) (A (f7 n27d7_2 (G 2457 n27g (Y n27j 833 4096 [0x106030180c46c747ab5035405fb47efef4aa552a954aa503019a3d1cb96a08fd2e954a640c063206d5b1130fed77ed0d9e46d4278294c0a57ffffc0b415fc427,0x1a552a954aa552a954aa552a954aa5030180c0603019a3d1cbd1e8e0974aa552a954aa5528180c060313fdd1fca04a803a3f7f7a552a954a96b48056a08cb065f,0x22104d5ed5ecc5cd7b6a2c58e7543d598897da9765d45880b2c4ec4d456d4a14b436da1a14412c6195635bf0efebd50f5830180c06030180cbe0c0668fdf474a,0x6bc01d2102a22a8721d6e26e24e24e231db3897ea7f5ff7b325990f14bfa7fc050b74ff4fda3f14d4a128841082104269fe9fa83aa10ea4b5245907d50d4b084,0x13c43c4673382c816468975e068683f6842a87a7ecf10f117117119055c4becfbe0cab4dff327990094be7b4d746d5425bf78a6e26e23399ce64732389dc4f5e0,0x30ed0ecd0d022e46237273ea882a1aa3144510a1cc0ac74f09e13c2784f09e1431b93c422422340b0888c67d57dc11ab84233e108c076076bf04a24cb5da1429,0x7e87e27d7a8a0eae8dea8c2cecec7ec7f41d41cc1cc1d5dbd089b9bd8fd8fd950750732d7743d6acc6dfed9db7b84ce7e395731fb018fce15d0ec8c50f61dae,0xc0b1f03bf1b6a0502e0970e171f43728fb8f8211b737a8eada6d3281322858d4c11dd50afdd53dbe71f1b693958cef601df5cbb843b948dc64ce0a6e9059a7,0x1c7c1b4185276058f836a05028694352554914941d3e954c152052ed4ba4b2122a70a95a594796d368b204584125a927ab5c0363d7a8d4163bc1677d721861499,0x5b4da6d369b4da6d36a05028163e0a6af05216e52e6e51d71f0e0da6d36a05028140a1e30c299a8149314b1c64cc702e1c3843e0da6d369b4da817f148dc64c,0x15295b4da6d369b4da6d369b502814088252554915224f9952f541951e782952976a5d2da6d3683102814094d18170e1028140b1f0e0dae088c9f92a62a942da,0x16868af74fbb9bd0956f5394341a0d06995df77b22849ed27f509595ca1728cefae5db6e0d30034bed706205028129b30240b498a5ac0a0502e1c111d3f354c9,0x10d068341a0d068341a0d068341a0d068341a0d06aefbbeefbbeefbbda1a1a1a27db4343429d3729e37068341a0d0683577d76853b4341abbeefbbeef686868,0x3588b13b13382583d13a45489db287d95be4558503d5dd52e1ac5d0ac4fca795df77ddf77ddf77ddf5eefbbda1a034d177ddf77dded0d0d0a7ab4344fbd7cfb,0x13fcff3fcffabeafabefd5f57f7bdfbdefee7f9fe7f9ff2e59f03e4ca651e235d285f247055014486bd62ac558ab1793bf276648649af775ddee2132a82ee562,0xaa4a56f92258b9eabeafabeafabeafabeaf4717bdf2a3aa8cf78ff3fcff3fcff3fcff3fcff3fcff3fcff3feafabeafabeafabfbdde97deef412d52180ff3fcff,0x5df5eefa6698ed2d51077793e80838838223b55354e583d8c40aa63057835c32b42912d1c33928eae4d82c61a71eb4a1eb54658d1d4259ae7552614c0e9d1825,0x154635732a6a350925b3ae127382f5c6b8b8449787243c5554d47255454495549d07d07d07d071f63eddddd55d77a0fa0ea9aaa72efc877d33bb11ac20bb13f7,0x3cc7825b3f302a4222096a8aaa23011f23f025baae20570ae241d54590790772d92703f03c83c83a8f292a7c9703f0389baffd7f62f7afe9162a5aa94a4a8eea,0x78fd95fb5fb3206d5b1230fed67f9ff7d0d9efa84e8daff1fb038fc9df6368d46bedb9c22aba7086ba9c21c23635702c922be2be2be2bd55955562bf98fcc7,0x5286916224a06fca8caeaf1aa99880bcc44c44957167a8fb033d9eac69630daa84c10e0d6943d6a02b2ab7edeeab4eafdfebfc7fc7f7ed7ec27e27f76aeee3f,0xbbb202edb11dddd9615e45dbbd22c9d22c9d22a44deceeecdd9aaeaecf53b3766cfc45111d11dd9bb35205254d492a2b0a9223a2389a11e11d8c184748b150d,0x1fa096bed7d9f0b1c689e384a2744fa2755b51cd8e0e8155d55718e1384e1384e1384e1384e1384e1384e1dbba7a38778e1dddd58976ee9c2709c270ca776c4,0x1972e5cb97ffffffffffffffee0ee0eac4b838870735e5c1dc1d9ecf4623a2742ab1aac2a3208052c1ec1ec1ec1d58155f6c1e614c29852d9fd0768141581411,0x4d6358d6ae6b1ac985ff5d30358d6358d6475530f9599565530bffffaf7ffffffffffffffffffffffffffffffffffffffffffffff9ac6b1ac6b1ac6b2612d30,0xaa7f3f82601318bb448b0ef49459d4a8c6ee654d46a12d60c96b82081641246939291b043724a1b92602afe9630e277f89d2879a751558d9d46b358d6358d6,0x2e402726c3621b63f9fcfe7f3f9b4012bbada5235c9286e4a26abe2980b97f3680256b4ddd56a404d8fe00804a4aa922a90d250852574524c152fd5458055bd,0x1723c65b0d801009c9b1fc7244a4fd157555b1fe7f3f9fcfe7f3f9fcfe6d004028004e4d881b12e5cb96d86c7f3f9fc01008040286e5b45785031262b82e44c,0x40402013936112d3f555d956d7f9fcfe7f3f9fcfe7f3f9b4010095e9011dea4aa922a28a89292beaae6a4982a5fae4afcab7297f3f9fcda0080402012bca02,0x8000000000000000000000000000000000000661986619867006619b3d9ecf67cb67b3d9ecf972e580000000000001b401008040257b40481a9bc24c57255c5,0x89ef921f4f32a454893c9faa7e2eecbeaf5aee58ba058af947619866198661986619d70cc3367873678019ecf0cc330cc3367b3d9eb04b3d9e1cf5e1cc0000,0x37e1ca7c2607c217f17f955cabcdcdf7ff7c2f8572989e4f1e3b5fc9611476561544c6b9622c4588b13bf21db5fdafeeddeba79dd61976588b15627626ed849,0x17e4f29aca70f29721b377c47ec023fb0eb0e7e29df8fcf76f6f55448fc8fefa7b0bfac422fe2ff2a5896ffe17c2642fe2fecaa17b15c28456bafa09efc9df3,0x1d70eed6ce366709588d8413be7771fc69811a2c160b0588dce3dba37115ee11737a17adff46a351a8d5d8dac3afbf162923f23f6561d61ccaa1168b572fb142,0x69fd96b39861b7835c8db594ebf7cabafc1c2bb6e87ec043fa7fa7f27f27ff7b90c1b9bd0fd0fefdc22c573c86ba3bab188844d6b888d469979162e2c43e58,0x1201011ed104794e8d5af56b15a144113d3f756a959e78b88d15de2f0afe7c5f3201c82deabea7a3737b7f12aabc570ae9fefd3fd3fa3c2b26fba1fa1fb2a7f,0x1104ab4fb55a2566df9f10afe6402010040e45e26776e1050c6ee2b9581e24f553d16fe2f9aab3c495addf3f9ef1681de1afbbcb88040103b36e10b9001b967d,0x2b52ace22bf99008021c57085dc577127aadede2bf9ef08040202d3a40103c956991020100808f4881d12b50ad2a2089c9fb2b46acebbc34648040103995691,0xb3c23d1b030347c56d910b6ef9d7bdbf5f250e171fbd2cebf08837840201016b920081e52b5a88102ede1008020de20dedfbc347480401039a56ad104ac4fb9,0x1d458952a543a909355a3ea07f07f07f07f739a3b9cd1d51d51d4a556d7e5b67524bc0a40fe0fe56d4b66b18b1875ad6bd50f5a942ad8e018514aa6fdd7f5c3,0x34487b6d7d5df6a53b4fda763c7b4f7fdd29da9d5297f51f51f51f51cec8764824824f96ddbebc2ea3ea3aa3f016d1547547637529ab81f0988388398c920e,0x93b13b2cf22bf1f15f8f9c92cf0fdc0a0881b77e69462462449a6bb196cd14b8a5d90914bdfba5f06635fd634a5fa24a247b23d918918935e99cadc37d789a24,0x1ff77a213c04a25128944a252f129789480404b96b42c50574272512827d18b7084f9b0a13e13e8c53522522335b48823cf2a463372ccc88bf2441087288276,0x125128944a251290080402010080cde5e6f012a5ad258ae5928944a251289480ae8040201008fae6fab5be56f1fb3767fabb3b2402019036ad89987f6b6f636,0x81faf01faf01f904208de8d89d07fb703f03f40201008040201015d0080cdd9ebe6e80402010094ce6ff2deab76e6ecff576725128944a25128944a25128944a,0x1bf68ad15a2b44bd6897ad17877877cb82b6fe819edf9b768ad1104ae796d720841357abaff43e4108279104f99036ad89d87f6b6f7c427dff7ffaf58dae03f,0xdffaa776d071b8dc6e371b8cbdc65ee30f0798f8412d9e5fa5ad2ac98eac9f0ae494e371bc3afd6ab55afbdd97877873207eb481d46a37da5f79443679794c0e,0x78dc6e371b8dc6e30f0783c1e0f079c38d8f84b96b4c7c19e515c18f8dc6e371b8dc61e2e123c1e0f079c382e3b8fec68a0fcb88fcc8783c640fe353047f697,0xddabb904ff13b58ee5ac7dbb42684df0de1069e072b91db58f0783c1e0f0783c5c54783ce1c0783c1e0f31f05c67822fbf2e1bf71b8dc6e371b8dc6e371b8dc6,0x1d2edeee51b94bd2077ce7ee7ebce7ebce7f2ff2fff2e4adb6db9fb9fffb2e42e4d8f997fb7fb3207dcaedb55aafb4bdffaa6a65cd09a12f3425e685fedfecd8,0x899a23448a2b287e077e4fe53c9b13626c4d8b26d8b26d8bc9611aeab6a67ab98a5c2ed7a976d89b14bfd797f97f633198dabaeca5fe5fd903ec6c0e2311be,0x2c8aadab02478ac52f6297b158ac562b1573b9dfc0b4ad20af894977f062b147c4f940e06798d74a3791c847e572d45175fafec4946e9924539b58a56175729,0x57a87d0fa1fcdb9b1c4a74beba2b6db69b0b25343e87dcee7735cd4f35bf65e5733486e70fdcc1fbff62b8b9ee972b54ee773b9dce552a6486fd739bf45a4fe9,0x45718a4b968a45736e6dcdb9b2e93cdaf9d2fb2e6dcd9903e748e70ff17a5e5c8863f873d3ed3ec743a1d192d3a2e837cfe1bfefe7f43e87d0fa1f43e87af50f,0x383c1aebb83aecbcb06694e0e1fc1eb266b6f1b33857ac1e0f078348b53a47f4eb164e59315d653a11af110243a2914bc8a5e45229148a4560f0622096b4287])) (by decide +kernel)) (f7 n27d7_3 (Y n27h 833 2048 [0x59ff7c178d231ca08eca2a869d534f71acfa38772e60f10098f10f113e9bb7e9dbbb91a04ff201bb2800050933f33ee267dc4cf8f10f17b3e4a4216d8c99f99f,0x6f1786e7002f124db9db9c9f4dd9d284e414ae3373b73c816f020002f0b92642260c612ceaceacee159dc2b3b73b73b9358000011318c676aceacf7796c4e4e0,0xcf75b4dabc8b6804db4da27d376fd284ee46ae3369b4da6d48d51c904bad72bb955bc6a3800000a76ebc5e1c5e1c5e2f178bc5e1b4da52b6cdb98487f5294a,0x4d8dae4b5b37a6d6e11e5a658aa1ecf95b2b9393d0d163e3fe9b963ac1f59d7b5945a558a72acf86fa2d910a28436e909780c1239cc4bd7cdadbb1ab46b15439,0x18a49b6724dafa23a35afd1e8f47a3a9afca6bf29da76d02bf51e8f47a3d416c32e51d008e8eb123a39ecfa13e99ecebc755d8e8f47beab667d0c0d97990c1279,0x1aded0d6b0bdd5f3edec157dd7f6fb7fa4fbce6fab03de1c1a0bc2f437a5bcef2768e1f790030e00a180177994af4ba573191ee4241aeb9ce2e676f9b908b88e,0x103257c2abe7e4763df3723674976c692f93212fd43458eb9cf9fcd8ec763b1f07d6c1f16d7f6e626db35f57fedf651c7a8e3d45a86d0bc7fdbedf6fb31d8f4ad,0x3ceb3566de6f39df97ae1ee987ad75aeb5d6b945ae516bab3566a5ab736b935c5ad4f3af0235cda73036bad701bf36f930f3c8bdbdcdb9c6f794b1ae0a47f7e1,0x33d17d17d4477d4477d17d17f38b38a9835d1e6edfe75f3ac10245f45f63766017a6f3fa006f419ef862ab3566acdcf9f36fcf264acd59b19b59b9e4e45cd7c,0xcf9bae624e31c6cafc79d79d0bff4df0ff58e90c1bfd316baa1b19819c72e43cfcf3fc93dbeade7cfc06e0267e714f6f2cfacdbf9c59c4f8c8ff18dee7f7159,0x5425294a25f25fc96deb6f64e97cc3fd744e898f5e893e7df97be1ee89d137fc2ffccfbfcfbe7d9c638ca207ea207e718e31c638dd13a25326bb3461ae7d7425,0xedec5315f46edfe9379cc6af1784f2264427913222973d9132263e72206f9fb49b8b351420e493db7ed426e4be4bee097dc12f92f92fe44c8881373c68b8fea,0x2e019dc033f317312049a234327ea8bd4a06706727b7ede4f6fdbf6fdbfb7e2dbc3e44d25e7cd4fa730fe92dfc4a1627d3b6ff45e2f1c2f1c2f178bc5e2f36f,0x23cdafc090144288e249179c0da41bbf941b136238d88e3626c4d8828851314c5031c337dccaec4d884f98b9889aa1ae62c148600c1a12485803717b7067067,0x5b96bcbc5cb4d1283e167c2cb2fb6e5969c9ce139c27272727272f2f6997a7682c17360b2cbad85965a743173e2c4e4e26288511300f38a21458fd14401a2fe2,0xe738068b73c3c84fe0d7c937b6fdebdba73a73b84e7709cf9cf9ceb4d7ad2d0dc5af9b1afd7b35ec864e7d589ce9ce4d79789af2f2f2f31d05ec1a8600c05b7,0x1ec7615345d8c208600c021bb7112ce828c0823b6e23a9d471d471d4ea753a9d4ec7604204868d14c229840810a50810a567e55d4ea13ce7ce7279cf9ce0762,0x55b9ee67e67c80f3380689d887839f808f251edbf6476ef3ef3ee1e7dc3cfbcfbcff33f3391d022e78d0cb91d9723a88e475294acfea9e7de7c9f63b04fb1d8,0x5c13c386116366f4aee9fc380e8600c17e1072e5255702e1f6e43cb12b15dc72c0f40f29d3794e9bd03d03dcad3ff28f9728e3d7866e8075e07a0789f33f3393,0xfe7e13190c898c864321903f886401a21e71e5aede001bc190ca59f894773ef3b6fbc9e4f1c4f1c4f2793c9e4f06432a36b76298a6eade376fbc9c4e666793c,0xe48881801c0183860e4f45e5cf21bca7f2e47bf972e4ea5e5ca2c38e9fcfc5341ea683ff3f3f3f3f3f29a34cda4cc787daf2d7863e4e31c4af27d4d5c671b99d,0x161d8761c9f0c36cc364c9e1b63efc3787d0c0c061bc36cd095ab562c562c161c161c161c5b15858c3786f4d9a75d66131160b0df9e1c30b2f8de4efc9d4b71b,0xf261f972e1c3870e5cb962c79720000061d8761d8761d8761d8761d8761d8761d8761d8761d87e1c3870e4e35e5cb972000009c8cd0613b9a5bdad4f58761d87,0x400a1e87a1e87a1e87a1e87a1e87a1e87a1e87a1e87a1e87e1c38700b9c5384d0b80000272b345850e6a6f73541a1e87a1e87a1e87e773b973a33b9dc94f9dce,0x354aa553870aa1ee7bc6c3dcf7bbc11c600471b190d18f40ac64777ddf77ddf77ddfc02ee0174677780a7deef05c0005ddeef70ef48442e74ae2d70c21750e0,0xffdff7fdc0f7e07bc67552353aa550f700320a03df870e1c242a7bba671738653dc00063b400bbeefbbeefbbeefbbeefbbeefbbeefbbeefbbeefbbeefbbeef,0x48779ee204873c703c1e243243f78bdc3490f14def03bdffdff7fdff7fdff7fdff7fdff7fdff7fdff7fdff7fdff1e14783c10ea510ea5294a5294affbfeffbfe,0x174ee3070db43c00000fe3f8fe3f8fe3f8fe3f8fe3f8fe3f8fe3f8fe3f8fe3fa64a994ca87a9543d4a51fca5294a51fc7f1fc7f1fc7f7021f810e1f0e1c3870,0x5b36cdb36cdb36cdb36cdb36cdb36cf870e1c004716e14404000009cef70a5cd6def7b6cdb36cdb36cdb3e143f850f8ce99014e6532a1e0050fe1c387090ed0f,0xb76f59de6187ce743dc2a736b7c5ed78bc5e2f178bce0027001233ab4053ad568040032120012b5c2b55a910809de3270ea020000c7881b36cdb36cdb36cdb3,0x14e4e4e4e4edbf6fdbf6fdbf6fdbc3dbf6f0f987f4dbf6fdbf6f96fa7350dfbe6bc0f9af178bc5e2f178bc5e2f178bc5e2f178bc5e2f179b7edfb7edfb7edf465,0x180ab76f7d95e5e5e5e5e5e2e58bad437b8cf7151ef043da727272727272727272727272727272727272f2f2f2f2f2f535595b0b2d95b2b4e4e86ad7a09632b4e,0xf6a1bf7155ef04bdf53a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d8ec763b1d8ec0810a5294a5294a5294aea753a9d4ea753a8bcbcbcbcbcbcbd8855e5e,0x38959fce7f35e25e2e89bd25d6f259ecb0dfbeeff77d4717ea38bf5e25e26ea6eaeb1bc081777fbbfd8ec763b1d8ec76311bd8ec4065bb7beef63b1d8ec4b08,0xcf2793c9e4f2793c9e4f2793c9e4f2793c9e0c86432190c865471a34b76f5a5ad0800004ed7b856e6e6f93dcf2793c9e4f279904bf12ff2770d28b1d46ea5e2,0xfc492eb792cd6ad58b05850585058516c96e58f89f134dbe9b7adbd6081160b032190c86432190c8032196f00000c86432190c8652dbced437ec0004f2793c,0x19f271ef0fcfefa8aff3ed9b2bf2bea257d44afcafcafdc4b894f59f4edae7d8267d6ddbd0a67cee737b2bf2bf91b93f11bfc4c993e2570d7c4c54cfe73f9fc4,0x77f9f6d1c3f87d461f5187f0fe1f43e87e9fb3e9f35cfb06cfadbb7a16cf9dee7070fe1fc9712e26402f9de1f9e01bdc4b8990db893faf6f4f03705c4b8927d,0x17777b0ad36693add1c54d7b6b5bcdf5b3e7d5d79cf066a30b1ce2df36a8bf9f9f9f9f9f9910fa1fc9cd7c43e87f22287e7cfe453f9b7e687d0fc9f67c9c77f,0x152950bc2f0bc2f0bc2f0bb7f5dddf1439222649ede9e79119fce522eeef72de47bf945979cfc7acfe7f9f9f9f9f9f883d07a0f41ff9f9f9f9f9f9f9f9f9f9501,0x8380e060e0383f0618fc0e0380e0392251fbbc6ae3447e0fb0fb85e1785e1785e1785e1785e1785e1785e1785e1785e170701c0701c0701c1f94a1f94a5294a,0x1e1b86e1b86e1b86e1b86e1b8653c92c9253c92c92e1b86e1b860c538a70e7e71ce3967e0e30c38c39e4cd6616b9c9be8d52786e1b86e1b86e181c0701c0701c,0x118c1861c61861c61f2e5cb94f366bb0b9ce6df56a9b2348d2348d2348c1cfc29e7e261414e14261491e7b88618723c18629c281872299f9d5b8f5c74cfc09880,0xd6ac944a251284fd1cbd04fd01f2e5e8e5c8182fc8318c318393a86186187cb972c86f2e52348d2348d2348ca6034034a60340352348d2348d2348d2348c18c6,0xc9a4d59e935ab56ad26692c9a4d269356ad5b24b5ab43a5fe3919b72a5128944a25128944a25128944a25128944a25129269349a4d5ab25155ab294a56daab30,0xf6bb58e3b0726b8e0e0c31d148a45229148a45229148a45229148a45229148a76bb5daed638a5638a8a295b6a53052a29148a4524d269349a4d269349a4d91d,0x3938e1c399ffff93e4f9b1c9c77fd61d9a1ad0df1cf1875c6b8d7198c2e330b8c398cbe1c89fb39776bb5daed76bb5daed64f7b41f6bb58e0e0f1ced34b7b5da,0x1471d8b95947000002f178bc5e2f178bc5e2f178bc5e2f178bc5e2f1786d369b4da6d3691c5291c5294a55e36d4a60a55e2f178bc64f93e537271c3b29393b327,0x540dfbc01403606516a7ea7d854fb0a9fa9fa9fa4f5aa4a7ca7d86cc5037cd954451d0e4383a7bb91fb69b4da6d369b4da6d6585b406d3691c0011c6d369b4da,0x3d7559db20baadf6fb30fb30fb7dbedf6fb71f6b163b1d94dd62898abfaaad582ad441ac6cf86afff29f29fffacf7536ac53e53f9c929f36361a76d4b27810df,0x9b6525e9de9d83d3b07a77a77a7d4f5ad58a62a574ae9f2d47ffec763ffb1d8ec763baf59bec7cce9b0e361d59e9b9bdacdbd25db624b92fd47bf51317c7fd56,0x1a3d1e8f47a3d1d7e5f97e5fad72bf6bc7d28f211ebe407471ebc71cfa7d0d7a3d1e8f47ff8ee8eeff1d69e8ee8eece6c771b56af7f58756acdb534f30d99971,0xd60ac03582ac1573edabc17dbedf6fb3e4721d2c87fa4fffe41ea23b39a6d90d7684f4ba5975cbc8cfbb575c67c74034db5f29a3a8f47a3d1e8f47a3d1e8f47,0x2c781cb7b738398125db824bb6e49725c9725c97eab560bacb68280482ca0fdbedf6fb7dbedf6fb7dbedf6fb7dbedc7f1fc7f1f6bde3d8ec763b1d8ec7a7082,0x7681863b69b4da6d369b4da6d369b4da6d369b4da6d369b43bcef6889de779de779df59b9659598e0d838742f59ded369b4da6d368c763b1d8ec763b1f38ac7,0xd6e99d5656e56e6319dd6ad179cf0a9e8a5ba5ba5ba5b8ebe75fceeb0ebe779de779de779de7786779df59bd547061d66779de779df241acfbcece756b38ba8e,0xab72b72827d5bb402387371413cc04f027ba67c7ba]) (by decide +kernel))))
  have e7:250 = n27d7.length:=by decide +kernel
  have f8:=S n27cfg (nx:=n27x7) q7 e7 rfl
  have q8:L n27T 8 n27d8:=(f8 n27d8 (G 2457 n27g (Y n27j 833 4096 [0xdb1a0d068341a0d0d60d06b06972e5cb34e60976cb65b2d96cb63268341a0d06832681b20d77e0975e0967f29fc32e5a1827fccb976cb62f5b17ad96cb614206,0x180d553467e3e64d5983e68341a0d068341a0d0681a62d0686b34741819a0d0683435831a6a0c6929a426969a536cb65b2d96cb65b2d96cb65b2d96cb65b2d96c,0x1057d3e9f4fa7d3e80c0c6a69a7a6b49aa26a4fc6a09af26aefc0a05028140a0532fa7d3e9f4fa32fa02cd75d77cd61aff573596ffda5c18140a5e052f028140a,0x2bdce5ee773b9d05ff73e76fc17fe9f4fa7d3e9f4fa1ae3f4fa03037d3e9f4fa7d3e9ac18d75d60c6a2fc6b6fc0a05028140a05028140a05028140a05028140a,0x1e773ab75badd6eb75bd668e83035ff73697dcd953644d8d36b4d9d36679dcee773b9dce87eb75badd6d079addfadb2ade1afeba7a063f76ffb9ffb7fdf9dce,0x1d66b358ac975badd6eb75badd6eb75bad9b535bbf5badeb06bfac1ab75badd6f5831b420d7cd89f7f7e773b9dcee773b9dcee773b9dcee773b9dcee773b9dce,0x759acd66b359acc6633198cc66335697ab5f972e5cb972f59acd66b359ac658cc6633198c658cd7ab4b41260d7ab53a59faa7e8cb96862a0032e5eb358bdac5e,0x28643218f7982bebfe4394fa1d7c1f633198cc6633198cc61b9b8caf8cc66ac56d5b198cc6630dc1d58d3d3724dc5d58ad53d66b359acd66b359acd66b359ac,0x50c867bdef7bdef7bdefad1a426f2d68ad533777e3744df13787e432190c864321993def7bdef7bdec9ef06af5aaff2122826ebf5d6b3dafbd7ba190cbc865e,0x15e272f1389c4edbcb7bdef7bdef7bdef7bebbdef7d68d89bfafad3def7bdef79bb35af8ded37a6b57cdd5bfaff7432190c86432190c86432190c86432190c86,0x24e271389c4e271389d008040201008052259c6b0520e19825cb3854e11972e59389c4e271389cca01008040200ca01ae912d051835d22fc12ebc12fe72c9c4e,0x15e6f2f379bcde82ffb9f4b7e0bf0080402010080400e2d80402906c69c53488040201003836906a09c62712d20e093744e2138749c4e271389c4e271389c4e,0xb79bd2793c9e4f2793dd0d253936e97fdce59f73904e3d3824e613924e456f379bcde6f37a1f93c9e4f2741f64f7e4eca4faee9ee82adfd774bd7be7bddbcde,0x41f060693c9e4f2793c9e4f2739764f7e4f27ba7bdd24f2793c9e4f2738e6e86a29caa728dd2f9bab7fdfddbcde6f379bcde6f379bcde6f379bcde6f379bcde,0x1283a34a0a0a0a0a0a0e393764e8939f41f07c1f07c1f07c1f28282828282839c4dc13a14e7939b4e693834e913a04e7507c1f07ca0a0a35941403030339c181f,0x681c07ae0db6d9c2a708cb3c04efd6f97cae572995f28140657c063ac719a337212a82c9daa762ebc77cea9af7573af6fddb797ca5e5a2f2d3942b3bf6e2828,0x1159e0375f28140a01da340c66c89d9b8e8140a0500e6dc6734e33527e3be4ee93b64ec9e07209c7a6eefc7709d8275cfdcae572b95cae572b95cae572a8140,0x1bfeece672f339799cce6753bdef940a0500ef1a0633654eedc7cae572b95cae572a8140a0701eb836db7cae572a81403ad71dc77a9dcb8ceadb8eddbb95ca,0x2ce673399cce6732994ca6532994d0d03d34345f97ef2dbce1980f1db9b6ce673399cce6743eca6532994840b2afb29932b5b47ba0bb7f5b42b259ecb7fdd005,0x76f06dd7b6ec0dbedf6fb7274b6532994ca65329957d94ca68f73c66fb432994ca651ce2d06a69e22786b45ff73c57dd9cce673399cce673399cce673399cce,0x76fb7dbedf6ebc5e2f178bc5e3625b625cb972cf6197b7dbedf6fb7dbc3ebc5e2f178842af205e325e0340e52d09941865eb723d26fcb9685ad7972f952cea5,0x5011972d58ac5e562f2b158acd64b5e2f178bc5e2f1787acaf178e46cc9eaae4bc5e2f17873ab97c7ae9ea2e4722fc7a6fdb7dbedf6fb7dbedf6fb7dbedf6fb7,0x2ac562b158ac562793c9e4f2793ccf67cb67b3e5cbbf2e5cb3dd6096ac562b158ac5643e9e4f2793c844a7a04f324f6b67cb41960d6cf674b3c24f05972d0cd,0x27dafdef05f4036fc17ef57abd5eaf57a4f2793c9e4f2793c9e3dc53d7d3c9e67fbb3d3c9e4f278e79679aa27b69ed2cff7f7562b158ac562b158ac562b158ac,0x6fb1bdd0a141b7df5b19bdee86f7bd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5e97af57abd2f5eaf57a81c0e070381c0d8c6949f72c6f7f73ae7e3874fcd,0x371e0277eb7cb3d865fcfe7f381c0e070381c0e077e0703637b9f937d8d0381c0e0703819cfac6f8fc13ef58d7fdfdcfc5bf0fc0e070381a11b03bf03650306,0x14066547309c926f89bc2868a02a7e69f6b013a0f9fcfe7f3f9fcfe6bc2b5e15fcd78567d69f53f3f9fcfe7f3532994d7e69cc0874dd7e78edc3d1eeb01dfab4,0xd3a9de7532994c810a9afcd9d4076fd979cd09f39a0be75343ea6d77e6c09afa83addaefefdd5cdf5af75f40254ca653298e91bf3a06fcd7935750e14355025,0xd73966febea74ea753a9d4ea753a9d4ea72f53a9d4e5ea753a9d4ea753a9d4ea753a9d4ea712e4b92e4b92e4bbf07a7e5f675ff7977e5b78f4dba753a9d4e,0x39e25c9725c97644b92e4b92e4bb225f5bf0db536c6bebee06aefc25c9725eb92e4bbf0da5bfaf7e41ac809725c9725ce857e1ad281ca06afc39975f757b8fd9,0xe7b3d9e5ecf67b3cbd9ecf67b3d9ecf67b3d9ecf67b3d9e8542a150a85428e8696a07a743c86bc15f5f0573c56febea67709d82710a1a280a9e9b9ecf67b3d9e,0x30a650a8542a150a650ad67436e6bebf59d2150a854290b9855785428e8563a5743578542a150a3a24e86b6a08a8209d2fb7bdcad533f16fe7b3d9ecf67b3d9e,0x9f726c361b0d86c362f1b0d86c5e361b0d86c361b0d86c361b0d86c361b0d980c06030180c06ba85ac1a006066db6dbce35810e9b9b66c361b0d86c3642a150a,0x82c160b6580c060301806580c0603018082d9af0180c020d380c05737f6fdd5eebe81483036030180c01d3274a9a33720eb71fda7f4eb06427418e4d379503d,0x20b05af39c16bce70582c160b0582c160b058984c263cd4f313ca4f25821a0eb0cf893e1603df418d35d684eeb063c34dc540d4f693ba4ec938950d54064f51,0x9eab86c361b0d86c3322c130999160984c26131aea0ad6582641c44d5ce01bf0ebc3be816831b43ad0a9d60c261309b5aab583031aea0c0c7289bd28209f7a0b,0x386c361b0cbd86c36197b0d86c361b0d86c361b0d86c361b0d86c361b0decf67b3d9ecf61e835cf3daf057d79f235e0ae0c0c78cdfd7d4ceed3b34e29436501d,0x9eb3d0e874197b3d9ecf67b197b3d9ecf67b2ff3b5fb3d9ecf6217becafecf66b3b6d60d7c181bd9ecf67b0e9dafafd79fe35f58321520c56d79f937f0d86,0x164266d4df42f6b899d43c83fd4e8d1335c50b141c44ce5d2b217353e8743a1d0e8743a1d0e8740f45e41f2a26698a0d2277cdcdd79ee37cef13b44e2d4375021,0x1136b556b3954ded4114fc10582c160b0582c160b058984c263ce4f2d34450a53e34f813c44dc940e4f6d3be4ed938c50e14094f5d0582c166de89f909b2d0b,0x6fcdad4366ffce686a994d7e6c2dd7f71bf372193f3f9fcfe7f3f9fcfe7f33ec456a6535f8f57edb6d9e02b4bbe7f32c130984c858898e0534550ad40c44c26,0xf9d4ca65321baa6])) (by decide +kernel))
  have e8:23 = n27d8.length:=by decide +kernel
  have f9:=S n27cfg (nx:=n27x8) q8 e8 rfl
  have q9:L n27T 9 n27d9:=(f9 n27d9 (Y n27h 833 1024 [0x1e8993264f487ad09d59d4deb4774575174e5c3870e1c3870e1c3870e1c3870e1c38264c993264fad05d49eb4b74475074d74a74974675774f74c5c3870e1c38,0x24c993264c993d55264fad0dd51]) (by decide +kernel))
  exact hh6 n27B q9 (by decide +kernel)

def raw:Nat:=13310599498791698416
def wit:Circuit:=⟨[⟨.and,[4,0]⟩,⟨.or,[4,2]⟩,⟨.or,[6,5]⟩,⟨.not,[7]⟩,⟨.or,[8,3]⟩,⟨.and,[10,1]⟩,⟨.and,[9,3]⟩,⟨.not,[11]⟩,⟨.and,[11,0]⟩,⟨.and,[13,2]⟩,⟨.or,[15,14]⟩,⟨.or,[16,12]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh6d legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):12 ≤ t:=by
  by_contra! hlt
  exact hh39 (T:=raw) (Tp:=n27T) (V:=12) (p0:=8) (p1:=24) (p2:=28) (p3:=30)
    (by decide +kernel) (by decide +kernel) n27B n27L h hlt
end PEqualNP.Outside.V_meta_130867__k12

theorem PEqualNP.Outside.V_meta_130867__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310599498791698416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310599498791698416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130867__k12.upper, PEqualNP.Outside.V_meta_130867__k12.lower⟩
