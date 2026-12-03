import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132870__k12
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
theorem hh1 (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 377 18446744073709551616 32 [0x4000c088c880c0000c000c080c080c000c000c000c000c0000ffff0000ff000000ffff0000aa000000ffff000088880000ffff000000000000ff880000ff880000ff000000ff000000f0f07700f7f00000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa0000888800008888000000cc000088cc00000000ffaaff0000000000ffa0ffa000000000ff88ff8800000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000aaaa000000000000aa00aa000000000088888888000000007f007f000000000077007700000000005f005f00000000005500ff000000000055005500000000004444cccc0000000000aa00aa,0xa0a0a0a0a0a0a0a080808080f080f08080808080808080805050f0f00000a0005000f0005000f0004040c0c04040c0c00ff00ff00ff000000ff00ff00aa000000ff00ff00a000a000ff00ff0088008800ff00ff0000000000ff0000aaff000000fa00f0aafaa0f000f000f0a0f0a0f000f000f050f0f0f000f000f000f000f000cc00cc88cc88cc00cc00cc00cc00cc00cc00c088cc80c000cc000088cc000000c800c088c880c000c000c080c080c000aaa0aa00aaa0aa00aa00aa00aa00aa00aa000000aa0000008800888888888800880088008800880088000088880000007f007f7f007f00004c004c004c004c004400cc88cc88cc004400cc004488cc,0x4040c0c0eaeac0c04040c0c04040c0c03f3f3f3f3f003f003f3f3f3f2a002a0037003f0037003f0033333333332233003333333322220000333333332200220033003300330033003232303032323030303030303030303022222222222222220f0f0f0f0f000f000f0f0f0f0a000a000f0f0f0f080808080f0f0f0f080008000f0f0f0f000000000f0c0f0c0f0c0f0c0f080f087f087f080f080f080f080f080f050f0f0a000a000f000f000f000f000e0e0c0c0e0e0c0c0e0c0e0c0e0c0e0c0cae0c0c0cae0c0c0c8c0c0c0c8c0c0c0c0c0c0c8c8c0c0c0c0c0c0c4ccc4ccc0c0c0c0c0ccc0ccc0c0c0c0c0c0c0c0c0c0c0c0c080008000a0a0a0a0aaa0aaa,0x70707070000000005f5f5f5f5f005f005f5f5f5f000000005f55ffff0f000f005f005f005f005f0055ff55ff0000000055aaff0055aaff0055aa550055aa55005555ffff5500ff005555ffff05000f005555ffff0000aa005555ffff000000005544ffcc5544ffcc5500ff005500ff0055005500550055005454fcfc5454fcfc50fff0ff0000000050fa50f050fa50f050f0f0f050f0f0f050f050f050f050f05050f0f0fafaf0f05050f0f05050f0f05050f0f00000a00050505050505050504c4c4c4c4c4c4c4c4c4c4c4c4c004c0044cc44cc44cc44cc4444eecc4444eecc4444cccc4444cccc4444444444cc44cc444444444444444440c840c040c840c0,0x88ff000088ff000088c880c088c880c08888ffff888888888888ff888888ff8888888888ff88ff8888888888888888888888888888008800888888880088008888888080ff88f0808888808088ff80f0888880808888808088880808ff880f08888800008888000088008800ff00ff00880088008800880080f080f080f080f080808080f080f0808080808080f080f08080808080cc80cc80808080808080807f7f7f7f7f007f0077887788778877887777f7f77700f7f0777777777777000077777777770077007777777700000000777700007777000077707770777077707755ffff37003f0077007700770077007350f3f07350f3f07070707070707070,0xaeae0c0caeae0c0caaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaa00aa00aaaaaaaa22aaaa2222aaaa2222aaaa2222aaaa0000ffaaff00aaaa0000fafaf0f0aaaa0000aaaa0000aaaa0000aa000000aaaa000000aa0000aaa0aaa0aaa0aaa0aa00aaa0aa00aaa0aa00aa00aa00aa00aa000000ff00ff00aa000000aa000000a8a8a8a8a8a8a8a8a0f0a0f0a0f0a0f0a0a0a0a0ffa0ffa0a0a0a0a0a0a0a0a0a0a0a0a0a000a0008fff0f0f88ff00008f8f8f8f888888888f888f888f888f888c8c8c8c8c8c8c8c8c8c0c0c8c8c0c0c8c8c0c0c04040c0c8c0c0c0c8c0c0c0c88ff88ff8800880088ff88ff0000000088ff80f088ff80f088ff0000f8fff0f0,0xcccccccc00cc00cccccccccc00000000cccc0000cccc0000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc80cc80cc80cc80cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc00cccc4400cccccc00cc00cc00cc00c8c8c0c0ddc8d5c0c8c8c0c0ccccc4ccc8c8c0c0c8c8c0c0c8c8c0c0c888c000c8c8c0c088888080c8c8c0c088888000c4c4c4c4c4c4c4c4c0c0c0c0d0f0d0f0c0c0c0c0c4ccc4ccc0c0c0c0c0c0c0c0c0c0c0c0c000c000c0c0c0c080008000bf00bf00bf00bf00bbbb3333aaaa2200baba3030baba3030afaf0f0faf000f00afaf0f0faaaa0a00afaf0f0faa000a00afaaafaaafaaafaaafaa0f00afaa0f00af00af00af00af00af000f00af000f00,0xf0f0f0f080008000f0f0f0f05050f0f0f0f0f0f000000000f0c0f0c0f0c0f0c0f080f080f788f788f080f080f780f780f080f080f080f080f080f08080808080f050f0f0f050f0f0f050f0f0a000a000f000f000f700f700f000f000f500f500f000f000f000f000eeeecccceeeecccceecceecceecceecceaeaeaeaeaeaeaeaeaeac0c0eaeac0c0e0e0c0c0e0e0c0c0e0c0e0c0e0c0e0c0dcdcfcfcdcdcfcfcdcdcdcdcdcdcdcdcd8d8f0f0d8d8f0f0cececececececececcffccff88aa0000cccccccccccccccccccccccccc88cc00cccccccc88888888cccccccc88880000cccccccc88008800cccccccc44cc44cccccccccc4444cccccccccccc44444444,0xff00ff0055005500ff00ff0000000000ff000000ff00ff00ff000000ff000000fcfcfcfcfcfcfcfcfafff0ffaaaa0000fafafafafafafafafafaf0f0fafaf0f0fafaf0f0faaaf000fafaf0f0aaaaa0a0fafaf0f0aaaaa000fafaf0f0aa00a000faf0faf0faf0faf0f8f8f8f8f8f8f8f8f8f8f0f0f888f000f7f7f7f7f7f0f7f0f7f7f7f7f080f080f7f7f7f780f080f0f7f7f0f0f777f000f7f0f7f0f7f0f7f0f7f0f7f0f780f780f5f0f5f0f5f0f5f0f3f3f3f3f2f0f2f0f3f3f3f3a200a200f300f300f300f300f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0f0f0f0f0a0f000f0f0f0f0f000f000f0f0f0f0a000a000f0f0f0f080808080,0xff88ff8888888888ff88ff8877007700ff88ff8800880088ff88ff8800000000ff88f080ff88f080ff88f08088888080ff55ffffff00ff00ff55ffffbf00bf00ff55ffffaf00af00ff55ffffaf000f00ff55ffffaa00aaaaff55ffffaa00aa00ff55ffffaa000000ff55ffff00000000ff50fff0ff50fff0ff50fff0fa50f0f0ff40ffc0ff40ffc0ff30ff30ff30ff30ff0fff0fff00ff00ff0cff0cff0cff0cff0cff0c5d0c5d0cff0aff0aff0aff0aff00ffffff00ff00ff00ff00ffaaffaaff00ff00ffaaff00ff00ff00ff88ff88ff00ff00ff00ff00ff00ff00aa000000ff00ff00a000a000ff00ff0088008800ff00ff0077007700ff00ff005500ff00,0xffffffff00aa00aaffffffff00aa0000ffffffff00880088ffffffff00000000ffffff00ffffff00ffffff00ffff0000fffff0f0fffff0f0fffff0f0ff88f080fffff0f088ff80f0fffff0f088888080fffff000f888f000ffffaa00ffffaa00ffffa0a0ffffa0a0ffff8888ffff8888ffff7700ffff7700ffff77000f0f0700ffff0f0fff880f08ffff0f0fff000f00ffff0f0f88880000ffff0000ffff0000ffff0000ff000000ffff000088880000fffafff0fffafff0fff0fff0fff0fff0ffccffccffccffccffc8ffc0ffc8ffc0ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaff00ffaaff00ffaaff0055005500ffa0ffa0ffa0ffa0ff88ff88ff88ff88,0xffffffffffff0000ffffffffffaaff00ffffffffffa0ffa0ffffffffff88ff88ffffffffff00ff00fffffffffafaf0f0fffffffff0f0f0f0ffffffffeeeeccccffffffffccccccccffffffffbbaa3300ffffffffafaa0f00ffffffffaf000f00ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aaa0ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff88880000ffffffff88008800ffffffff77007700ffffffff5f005f00ffffffff5500ff00ffffffff5050f0f0]
def n0T:=0x5c5c5c5c5c5c5c5c
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 4 4 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w:Code:=K 7 0x64 512 455 [0xc4c11cebe]
def n0d2:=F Wd 377 (Y n0w 393 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n0B q2 (by decide +kernel)
def n1T:=0x77f077f077f077f0
def n1R:List Nat:=[0,1,2,3]
def n1E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1z0:List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n1Z:List SliceD:=n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:hh0 n1R n1T n1Z :=
  (show hh0 n1R n1T n1z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zNil))
def n1C:=(BC (JC 16 1 0x0))
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[4,5,6,7,8,9,10,12,13,14],[0,1,2,3,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 1 10 6 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n1d3:=F Wd 377 (Y n1w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f3:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 2) rfl rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n1B q3 (by decide +kernel)
def n2T:=0x7676767676767676
def n2R:List Nat:=[0,1,2]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[0]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 5 3 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w:Code:=K 15 0x7914 512 455 [0x8cc11d6555f39f1379]
def n2d1:=F Wd 377 ((U 256 64 [0xebbe]).take 2)
def n2x1:=(B n2d1)
def n2d2:=F Wd 377 (Y n2w 393 512 [0xfc893])
def n2x2:=(B n2d2)
def n2d3:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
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
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh5 n2B q3 (by decide +kernel)
def n3T:=0x3434343434343434
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 3 5 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w:Code:=K 21 0x1f2164 512 455 [0x2f934611fde608e7c4c6624cf]
def n3d1:=F Wd 377 (Y n3w 393 512 [0xc4d0])
def n3x1:=(B n3d1)
def n3d2:=F Wd 377 (Y n3w 393 512 [0x1466cf6d76c7])
def n3x2:=(B n3d2)
def n3d3:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1:L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x36]) (by decide +kernel))
  exact hh5 n3B q3 (by decide +kernel)
def n4T:=0xcacacacacacacaca
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 4 4 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w:Code:=K 7 0x64 512 455 [0xc4c11cebe]
def n4d2:=F Wd 377 (Y n4w 393 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 3:=by
  have f2:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 1) rfl rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n4B q2 (by decide +kernel)
def n5T:=0x3534353435343534
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 5 0x4714514314110))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[2,4,5,8,10,12,13],[0,1,3,6,7,9,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 5 7 9 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n5d4:=F Wd 377 (Y n5w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4:L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh5 n5B q4 (by decide +kernel)
def n6T:=0x6c6c6c6c6c6c6c6c
def n6R:List Nat:=[0,1,2]
def n6E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[],[1,0,1]],[2,3,5,6],[0,1,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 0 4 4 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w:Code:=K 15 0x6c98 512 455 [0x73deaf3041fab312be]
def n6d1:=F Wd 377 ((U 256 64 [0xe7ac]).take 2)
def n6x1:=(B n6d1)
def n6d2:=F Wd 377 (Y n6w 393 512 [0x3ee65c1])
def n6x2:=(B n6d2)
def n6d3:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 4:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1:L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2:L n6T 2 n6d2:=(f2 n6d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh5 n6B q3 (by decide +kernel)
def n7T:=0x7f6c7f6c7f6c7f6c
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n7Z:List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zNil))
def n7C:=(BC (JC 16 3 0x4314110))
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[2,3,5,6,8,9,10,11,12,13,14],[0,1,4,7,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 3 11 5 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n7d4:=F Wd 377 (Y n7w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 5:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4:L n7T 4 n7d4:=(f4 n7d4 (U 4 256 [0x2400]) (by decide +kernel))
  exact hh5 n7B q4 (by decide +kernel)
def n8T:=0x6464646464646464
def n8R:List Nat:=[0,1,2]
def n8E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 0 3 5 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w:Code:=K 21 0x1f2164 512 455 [0x2bd58551fde5cebec4c6e08e9]
def n8d1:=F Wd 377 (Y n8w 393 512 [0x109bf])
def n8x1:=(B n8d1)
def n8d2:=F Wd 377 (Y n8w 393 512 [0x1466cf6d76c7])
def n8x2:=(B n8d2)
def n8d3:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 4:=by
  have f1:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 0) rfl rfl
  have q1:L n8T 1 n8d1:=(f1 n8d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n8d1.length:=by decide +kernel
  have f2:=S n8cfg (nx:=n8x1) q1 e1 rfl
  have q2:L n8T 2 n8d2:=(f2 n8d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = n8d2.length:=by decide +kernel
  have f3:=S n8cfg (nx:=n8x2) q2 e2 rfl
  have q3:L n8T 3 n8d3:=(f3 n8d3 (U 4 256 [0x72]) (by decide +kernel))
  exact hh5 n8B q3 (by decide +kernel)
def n9T:=0xf7a0f7a0f7a0f7a0
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[5,7,8,9,10,12,13,14,15],[0,1,2,3,4,6,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 9 7 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n9d3:=F Wd 377 (Y n9w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n9B q3 (by decide +kernel)
def n10T:=0x5a705a705a705a70
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n8B n8L (by decide +kernel)) (zNil))))
def n10C:=(BC (JC 32 6 0x11e28b1604594100))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[]],[4,5,6,9,11,12,14],[0,1,2,3,7,8,10,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 6 7 9 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w:Code:=K 23 0x7c8e44 512 455 [0xbce26f74873bcd684a182fa4b04]
def n10h:Code:=K 13 0x1ec0 8 1365 [0x1a3a88]
def n10d3:=F Wd 377 ((U 512 56 [0x92c11ceb4]).take 4)
def n10x3:=(B n10d3)
def n10d4:=F Wd 377 (Y n10w 393 512 [0x278bc759fc335fc325])
def n10x4:=(B n10d4)
def n10d5:=F Wd 377 (Y n10w 393 512 [0x619])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 6:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 4 256 [0x3]) (by decide +kernel))
  have e3:1 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x460c55291]) (by decide +kernel))
  have e4:4 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5:L n10T 5 n10d5:=(f5 n10d5 (Y n10h 6 16 [0x5fdbe7e3d56ad550000]) (by decide +kernel))
  exact hh5 n10B q5 (by decide +kernel)
def n11T:=0xa088a088a088a088
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,3,11)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[3,7,13,15],[0,1,2,4,5,6,8,9,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 0 4 12 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n11d3:=F Wd 377 (Y n11w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n11B q3 (by decide +kernel)
def n12T:=0x5f775a705f775a70
def n12R:List Nat:=[0,1,2,3,4]
def n12E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12z0:List SliceD:=[(0xffff,6,[0,1,2,3],false)]
def n12Z:List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x8642) n10B n10L (by decide +kernel)) (zNil))
def n12C:=(IC 16 (BC (JC 16 16 0x4416316114314214114012312110661651621601221201)) (BC (JC 16 9 0x6b16a1691681671641471461451)))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[4,5,6,9,11,12,14,16,17,18,21,22,24,25,26,27],[0,1,2,3,7,8,10,13,15,19,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 25 16 13 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n12h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x317b56939460f7358b525072906208326]
def n12d6:=F Wd 377 (Y n12w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 7:=by
  have f6:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 5) rfl rfl
  have q6:L n12T 6 n12d6:=(f6 n12d6 (Y n12h 25 32 [0x400fdfbcf0ddadad579c7edb0aca52f39cd38c3f5297631]) (by decide +kernel))
  exact hh5 n12B q6 (by decide +kernel)
def n13T:=0x2626262626262626
def n13R:List Nat:=[0,1,2]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:hh0 n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 0 3 5 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w:Code:=K 23 0x7c9868 512 455 [0x823c198a73410b12e7bcdea32be]
def n13d1:=F Wd 377 (Y n13w 393 512 [0x2f707])
def n13x1:=(B n13d1)
def n13d2:=F Wd 377 (Y n13w 393 512 [0x934dcc9bc8b])
def n13x2:=(B n13d2)
def n13d3:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 4:=by
  have f1:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 0) rfl rfl
  have q1:L n13T 1 n13d1:=(f1 n13d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n13d1.length:=by decide +kernel
  have f2:=S n13cfg (nx:=n13x1) q1 e1 rfl
  have q2:L n13T 2 n13d2:=(f2 n13d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n13d2.length:=by decide +kernel
  have f3:=S n13cfg (nx:=n13x2) q2 e2 rfl
  have q3:L n13T 3 n13d3:=(f3 n13d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh5 n13B q3 (by decide +kernel)
def n14T:=0x2064206420642064
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,2,10)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6142) n13B n13L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 5 0x4614414314110))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[2,5,6,13],[0,1,3,4,7,8,9,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 5 4 12 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n14d4:=F Wd 377 (Y n14w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n14B q4 (by decide +kernel)
def n15T:=0xeca8eca8eca8eca8
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:hh0 n15R n15T n15Z :=
  zNil
def n15C:=(BC [])
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[3,5,7,10,11,13,14,15],[0,1,2,4,6,8,9,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 0 8 8 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n15d3:=F Wd 377 (Y n15w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 4:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3:L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n15B q3 (by decide +kernel)
def n16T:=0x3370337033703370
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:hh0 n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[4,5,6,8,9,12,13],[0,1,2,3,7,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 0 7 9 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n16d3:=F Wd 377 (Y n16w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 4:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n16B q3 (by decide +kernel)
def n17T:=0xe4e4e4e4e4e4e4e4
def n17R:List Nat:=[0,1,2]
def n17E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 0 4 4 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d2:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 3:=by
  have f2:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 1) rfl rfl
  have q2:L n17T 2 n17d2:=(f2 n17d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n17B q2 (by decide +kernel)
def n18T:=0x1b5a1b5a1b5a1b5a
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],true)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n17B n17L (by decide +kernel)) (zNil)))))
def n18C:=(BC (JC 32 12 0x474a2450e2cc8726543520c700821a50528))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[]],[1,3,4,6,8,9,11,12],[0,2,5,7,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 12 8 8 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w:Code:=K 35 0x77264f118 512 455 [0x17d89bedf2f77aa2465e668254295c7192c12f2e7]
def n18h:Code:=K 25 0x1ec61c8 16 1024 [0x5ba876402931c]
def n18d3:=F Wd 377 (Y n18w 393 512 [0x969d13d534f99ea5])
def n18x3:=(B n18d3)
def n18d4:=F Wd 377 (Y n18w 393 512 [0x14eb31e2ce0ce8b78e5471fd471dd])
def n18x4:=(B n18d4)
def n18d5:=F Wd 377 (Y n18w 393 512 [0x9c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 6:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3:L n18T 3 n18d3:=(f3 n18d3 (U 16 128 [0x7878]) (by decide +kernel))
  have e3:4 = n18d3.length:=by decide +kernel
  have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 16 128 [0x615216a925ef3029cd9215b]) (by decide +kernel))
  have e4:7 = n18d4.length:=by decide +kernel
  have f5:=S n18cfg (nx:=n18x4) q4 e4 rfl
  have q5:L n18T 5 n18d5:=(f5 n18d5 (Y n18h 12 32 [0x2c3fe052aaaae1e1c8f368710d5a5]) (by decide +kernel))
  exact hh5 n18B q5 (by decide +kernel)
def n19T:=0xe4cce4cce4cce4cc
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,3,11)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 1 0x0))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[2,3,6,7,10,13,14,15],[0,1,4,5,8,9,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 1 8 8 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w:Code:=K 9 0x1c4 512 455 [0xe75f6264b04]
def n19d3:=F Wd 377 (Y n19w 393 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3:L n19T 3 n19d3:=(f3 n19d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n19B q3 (by decide +kernel)
def n20T:=0x1b335a701b335a70
def n20R:List Nat:=[0,1,2,3,4]
def n20E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0x550055,3,[1,2,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,6,[0,1,2,3],false)]
def n20z1:List SliceD:=[(0xffff0000,4,[0,1,2,3],true)]
def n20Z:List SliceD:=(n20z0 ++ n20z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:hh0 n20R n20T n20Z :=
  (zAppend (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x60420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n10B n10L (by decide +kernel)) (zNil))))))))) (show hh0 n20R n20T n20z1 from zCons (mkMap (m:=0x18642) n19B n19L (by decide +kernel)) (zNil)))
def n20C:=(IC 16 (BC (JC 64 16 0x40e40e20608418f161c50f142c507140c48f121c70)) (IC 16 (BC (JC 128 16 0x8d4024c0e5084c3303a41130ac0e9420194272c080e90181d201180c106350193289)) (BC (JC 16 1 0x699))))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[4,5,6,9,11,12,14,16,17,20,21,24,25,27,28],[0,1,2,3,7,8,10,13,15,18,19,22,23,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 33 15 16 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w:Code:=K 35 0x75926e268 512 455 [0x208b2bedeea86ca639d7c651fd4e26f192ab31379]
def n20h:Code:=K 67 0x7ae25c4f0c6792a64 64 682 [0x79440481b4cd48861730615984b24e00a71a5950d17dd3c7081]
def n20d4:=F Wd 377 (Y n20w 393 512 [0x365c582b9b])
def n20x4:=(B n20d4)
def n20d5:=F Wd 377 (Y n20w 393 512 [0xab39c2f1271e765ceb179ba0bceb0c5fafa])
def n20x5:=(B n20d5)
def n20d6:=F Wd 377 (Y n20w 393 512 [0x379d62e73a82e739a])
def n20x6:=(B n20d6)
def n20d7:=F Wd 377 (Y n20w 393 512 [0x1b9ce])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 8:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4:L n20T 4 n20d4:=(f4 n20d4 (U 32 102 [0x65241dce]) (by decide +kernel))
  have e4:2 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5:L n20T 5 n20d5:=(f5 n20d5 (U 64 85 [0x134d146145069a6ce6c16996625020411c780e81f7886591c71803a259658e38e38e55585538629450000e18071c74e719082082054]) (by decide +kernel))
  have e5:7 = n20d5.length:=by decide +kernel
  have f6:=S n20cfg (nx:=n20x5) q5 e5 rfl
  have q6:L n20T 6 n20d6:=(f6 n20d6 (Y n20h 33 64 [0x3fffffffe9dd3bffffffa4946a924aebffe55ff895b22b615ba732a77db6314a46b44834aef189d70374da9ea4e7297438e3752483b8e3b776759d27394d03]) (by decide +kernel))
  have e6:3 = n20d6.length:=by decide +kernel
  have f7:=S n20cfg (nx:=n20x6) q6 e6 rfl
  have q7:L n20T 7 n20d7:=(f7 n20d7 (Y n20h 33 64 [0xedb5dddedb5dddedb65394ddddedb46b942aa255949]) (by decide +kernel))
  exact hh5 n20B q7 (by decide +kernel)
def n21T:=0x7878787878787878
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
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[0]],[3,4,5,6],[0,1,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 0 4 4 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w:Code:=K 15 0x6c98 512 455 [0x825eaf2e72a26b12be]
def n21d1:=F Wd 377 ((U 512 56 [0x2089a]).take 2)
def n21x1:=(B n21d1)
def n21d2:=F Wd 377 (Y n21w 393 512 [0x3ee65c1])
def n21x2:=(B n21d2)
def n21d3:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 4:=by
  have f1:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 0) rfl rfl
  have q1:L n21T 1 n21d1:=(f1 n21d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n21d1.length:=by decide +kernel
  have f2:=S n21cfg (nx:=n21x1) q1 e1 rfl
  have q2:L n21T 2 n21d2:=(f2 n21d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n21d2.length:=by decide +kernel
  have f3:=S n21cfg (nx:=n21x2) q2 e2 rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh5 n21B q3 (by decide +kernel)
def n22T:=0x7fff78f07fff78f0
def n22R:List Nat:=[0,1,2,3,4]
def n22E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x86421) n7B n7L (by decide +kernel)) (zNil))
def n22C:=(BC (JC 16 9 0x6716616216114314216514010))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[4,5,6,7,11,12,13,14,16,17,18,19,23,24,25,26],[0,1,2,3,8,9,10,15,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 9 16 9 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n22h:Code:=K 19 0x7c988 16 1024 [0x8765439210]
def n22d5:=F Wd 377 (Y n22w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 6:=by
  have f5:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 4) rfl rfl
  have q5:L n22T 5 n22d5:=(f5 n22d5 (Y n22h 9 16 [0x1fbedb73ed649000]) (by decide +kernel))
  exact hh5 n22B q5 (by decide +kernel)
def n23T:=0xb8b8b8b8b8b8b8b8
def n23R:List Nat:=[0,1,2]
def n23E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:hh0 n23R n23T n23Z :=
  zNil
def n23C:=(BC [])
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 0 4 4 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d2:=F Wd 377 ((U 512 56 [0x411cebe]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 3:=by
  have f2:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 1) rfl rfl
  have q2:L n23T 2 n23d2:=(f2 n23d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n23B q2 (by decide +kernel)
def n24T:=0x3b783b783b783b78
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,1,2],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x642) n21B n21L (by decide +kernel)) (zNil))))))
def n24C:=(BC (JC 64 14 0x4445149238519143250d1208505141258020408))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[]],[3,4,5,6,8,9,11,12,13],[0,1,2,7,10,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 14 9 7 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w:Code:=K 73 0x1d793272627e4713898 512 455 [0x1255f6268b2a83c1a0adb6cb3d0480338a03b4173c11b8d8662b29030174b22461210fefb404d5eaf979]
def n24h:Code:=K 29 0x1ec2ec44 16 1024 [0x2a67e358dbc9401]
def n24d3:=F Wd 377 (Y n24w 393 512 [0xca63473fb2464f397c2])
def n24x3:=(B n24d3)
def n24d4:=F Wd 377 (Y n24w 393 512 [0x14ea66e737f67344f39afb39bc78ef6f5877b678491ca974f31a206898c73454639b6461dcd183ba2ca3336fa0ef6da1cd167346cf6facf6daec1c6db61cdb43,0x834922c8e6a06a9296559f4f327d3])
def n24x4:=(B n24d4)
def n24d5:=F Wd 377 (Y n24w 393 512 [0xbb9b9cdbd639b67873739b621cd18736fa1cdb68736fb0e6db61cdbc3])
def n24x5:=(B n24d5)
def n24d6:=F Wd 377 ((U 512 56 [0x92c11cebe]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 7:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 16 128 [0x9]) (by decide +kernel))
  have e3:4 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 32 102 [0x6c60cc5298652994a018250c06053860119e740e2528607080c73c52939d0931c63005aa6014e0882a]) (by decide +kernel))
  have e4:35 = n24d4.length:=by decide +kernel
  have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
  have q5:L n24T 5 n24d5:=(f5 n24d5 (Y n24h 14 64 [0xa4d86640002aaa8a45aec010ff559cee75359f8036aa0d476aad7ed2fea2616bfe3fbee8b1418a4d37e3ff1b01b57cf6078009ce7627dab57dab4366764616f,0x3e1cc959efd770bad69a5470361bcc6160878dafc010ad46075aaffdb83b1dfa6585a9d36f33801c006d9ebedd6769d71da83d63d6b515ff6deeb77c6d0ed419,0x11ffff1f]) (by decide +kernel))
  have e5:11 = n24d5.length:=by decide +kernel
  have f6:=S n24cfg (nx:=n24x5) q5 e5 rfl
  have q6:L n24T 6 n24d6:=(f6 n24d6 (U 32 102 [0x50c082f088320dc0e0081105a60082b4]) (by decide +kernel))
  exact hh5 n24B q6 (by decide +kernel)
def n25T:=0x3b3378703b337870
def n25R:List Nat:=[0,1,2,3,4]
def n25E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,3,11),(4,0,16)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0xff00ff00,7,[0,1,2,4],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x81642) n24B n24L (by decide +kernel)) (zNil))
def n25C:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314214114012212110231201)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[4,5,6,11,12,13,14,16,17,20,21,24,25,27,28,29],[0,1,2,3,7,8,9,10,15,18,19,22,23,26,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 25 16 16 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n25h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148308338bdaa2]
def n25d7:=F Wd 377 (Y n25w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 8:=by
  have f7:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 6) rfl rfl
  have q7:L n25T 7 n25d7:=(f7 n25d7 (Y n25h 25 32 [0x43298840fdfbcf0375e71fb6eb2c0cd38c36b7d76b5]) (by decide +kernel))
  exact hh5 n25B q7 (by decide +kernel)
def n26T:=0xbf3f8800bf3f8800
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,18,22),(3,3,11),(4,0,16)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0xaaaaaaaa,4,[1,2,3,4],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x86421) n9B n9L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 1 0x0))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[11,15,16,17,18,19,20,21,24,25,26,27,28,29,31],[0,1,2,3,4,5,7,8,9,10,12,13,14,22,23,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 1 15 16 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n26d4:=F Wd 377 (Y n26w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4:L n26T 4 n26d4:=(f4 n26d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n26B q4 (by decide +kernel)
def n27T:=0xc8c08880c8c08880
def n27R:List Nat:=[0,1,2,3,4]
def n27E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,6,22)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:hh0 n27R n27T n27Z :=
  zNil
def n27C:=(BC [])
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[7,11,15,22,23,27,30,31],[0,3,5,6,9,10,13,14,18,19,20,21,25,26,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 0 8 16 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n27d4:=F Wd 377 (Y n27w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4:L n27T 4 n27d4:=(f4 n27d4 (U 2 512 []) (by decide +kernel))
  exact hh5 n27B q4 (by decide +kernel)
def n28T:=0x3f3f7f003f3f7f00
def n28R:List Nat:=[0,1,2,3,4]
def n28E:List (Nat × Nat × Nat):=[(0,14,15),(1,13,15),(2,11,15),(3,0,8),(4,0,16)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x86420) n1B n1L (by decide +kernel)) (zNil))
def n28C:=(BC (JC 16 1 0x201))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[8,9,10,11,12,13,14,16,17,18,19,20,21,26,27,28],[0,1,2,3,4,5,6,7,15,22,23,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 1 16 13 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n28d4:=F Wd 377 (Y n28w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 5:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4:L n28T 4 n28d4:=(f4 n28d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n28B q4 (by decide +kernel)
def n29T:=0x37bf778837bf7788
def n29R:List Nat:=[0,1,2,3,4]
def n29E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,18,22),(3,0,8),(4,0,16)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0xf0f0f0f0,7,[0,1,3,4],false)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x86142) n24B n24L (by decide +kernel)) (zNil))
def n29C:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314214114012212110231201)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[3,7,8,9,10,12,13,14,16,17,18,19,20,21,23,26],[0,1,2,4,5,6,11,15,22,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 25 16 12 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n29h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148308338bdaa2]
def n29d7:=F Wd 377 (Y n29w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 8:=by
  have f7:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 6) rfl rfl
  have q7:L n29T 7 n29d7:=(f7 n29d7 (Y n29h 25 32 [0x72988400fdfbcfdd79c703b6eb2f34e30c06b7d76b5]) (by decide +kernel))
  exact hh5 n29B q7 (by decide +kernel)
def n30T:=0x77887f0077887f00
def n30R:List Nat:=[0,1,2,3,4]
def n30E:List (Nat × Nat × Nat):=[(0,14,15),(1,13,15),(2,11,15),(3,0,8),(4,3,19)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaaaaaa,6,[1,2,3,4],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x86421) n10B n10L (by decide +kernel)) (zNil))
def n30C:=(IC 16 (BC (JC 16 16 0x6114314214114012312116616514714416216012212010)) (BC (JC 16 9 0x6b16a1691681671641461451631)))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[8,9,10,11,12,13,14,19,23,24,25,26,28,29,30],[0,1,2,3,4,5,6,7,15,16,17,18,21,22,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 25 15 16 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n30h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x39c5ed5a4e5183dcd62d4941cc520c40]
def n30d6:=F Wd 377 (Y n30w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 7:=by
  have f6:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 5) rfl rfl
  have q6:L n30T 6 n30d6:=(f6 n30d6 (Y n30h 25 32 [0xde7eebced6d6a394bdb79cd6949718e69c61fa10bbffe000000]) (by decide +kernel))
  exact hh5 n30B q6 (by decide +kernel)
def n31T:=0xc840c0c0c840c0c0
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,22,23),(1,4,6),(2,2,6),(3,19,27),(4,7,23)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0xaaaaaaaa,4,[1,2,3,4],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x86421) n11B n11L (by decide +kernel)) (zNil))
def n31C:=(BC (JC 16 1 0x0))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[6,7,14,15,22,27,30,31],[2,3,4,5,10,11,12,13,18,19,20,23,25,26,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 1 8 16 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w:Code:=K 11 0x724 512 455 [0x24b0473afb134c]
def n31d4:=F Wd 377 (Y n31w 393 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4:L n31T 4 n31d4:=(f4 n31d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n31B q4 (by decide +kernel)
def n32T:=0x37bf3f3f77887f00
def n32R:List Nat:=[0,1,2,3,4,5]
def n32E:List (Nat × Nat × Nat):=[(0,14,15),(1,13,15),(2,11,15),(3,0,8),(4,3,19),(5,0,32)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0x555500005555,4,[1,2,3,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5],false),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xff00ff00ff00ff00,5,[0,1,2,4,5],true),(0xffff0000ffff,5,[0,1,2,3,5],false)]
def n32z1:List SliceD:=[(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xffffffff,7,[0,1,2,3,4],false),(0xffffffff00000000,5,[0,1,2,3,4],true)]
def n32Z:List SliceD:=(n32z0 ++ n32z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:hh0 n32R n32T n32Z :=
  (zAppend (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x806420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0xa86421) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0xa86412) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0xa86042) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0xa86142) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0xa80642) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0xa81642) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0xa08642) n28B n28L (by decide +kernel)) (zNil))))))))) (show hh0 n32R n32T n32z1 from zCons (mkMap (m:=0xa18642) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0xa8642) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x1a8642) n31B n31L (by decide +kernel)) (zNil)))))
def n32C:=(IC 272 (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 32 16 0x828c0c6022871428a0c5023151898b345962c5160891448230)) (BC (JC 128 16 0xa188244125a00d22092440241024ab48251031205280824aa48110020431646208c191))) (IC 16 (BC (JC 128 16 0xa18a2547124a8624921c5126a035300490e2493481208240669d04952208a22412440824ab48212089)) (BC (JC 128 16 0xb12044411d0aaa009469042ae209562862ab88211121922043248c06990c5532192a543255440890c4d9a192)))) (IC 32 (IC 16 (BC (JC 128 16 0x10d606ae0c950c592b0432562804a0e2493201a7812549022a92049105122812550412a044d89042)) (BC (JC 128 16 0x20609440c10881011114512208a2512404a208094510128b20254912288a24910449240209480410881025102042))) (IC 16 (BC (JC 128 16 0x20424557024a8a28931104a622084844089a08254589b3402440e6a2049514492a08924c0412980821201022)) (BC (JC 128 16 0x20828441048a0882158a19263209545104ac100959a09261209440c32aae0095145928220451024818a5103142))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x82202550414aac825591022b12035504108822914710428a2045142626285524492a7892512408a2449044a2)) (BC (JC 128 16 0x4281244115288226550431aa065248486490900921a0928a6704ce062c80d44901ab1206558412ab0821541022))) (IC 16 (BC (JC 128 16 0x4143255e410aac81154c112b0412512824abc825452092208a34d6412a2880d21411281412504824acc82558104a)) (BC (JC 128 16 0x8b81251a406a8111d45219241892555044a250c9592192ae43248a06b50c9559042418a2504844906049202112)))) (IC 32 (IC 16 (BC (JC 128 16 0xaa832517144a2224910344aae203548c06aa60c91035ca208d8566410acc8112381ac81255f0249a481958a112)) (BC (JC 128 16 0x4120248a26c50212140a2400302861514550c422409302828ab5021551012a920248284c20))) (IC 16 (BC (JC 128 16 0x8120250a26c8809589012815500891c4a1a1ae40955c810aa080951c4a2408353008aac809219012)) (IC 16 (BC (JC 128 16 0x823241044a090212051824364810a1c4c1a1408145664049010d0c5a2424362848ac5011419012)) (BC (JC 128 16 0x200302c5421a112626084828049023a147418a431c810a3502153c48aa089451b06250a04142))))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x81608564c10ac582144a012a860951ac10981011302960809564804a430496082c1818a1202122)) (BC (JC 128 16 0xac818562802a011a922405260330706060c0304a80a355014ac10e153301aa680a56041491a24541b042))) (IC 16 (BC (JC 128 16 0x83448502890a060e134448a8343850287099624541a0c2814184cd1229822454191c262891542cd82159b1c2)) (BC (JC 128 16 0xb2404541144a823a144910a89201512c42aba0a159a02244891516c06a2580d20448a834685028d088224511448a)))) (IC 32 (IC 16 (BC (JC 128 16 0x8d1362c0698206130b042606384c6c109ae34535b28a6b1286c089984a1c160402486c04901811203012)) (BC (JC 128 16 0x408924851249a24b0451aa38e851cc1098e02531c6c2892004cb1e298e0e14789b26034c1070aa63c531c0c2))) (IC 16 (BC (JC 128 16 0xb1628514844a050895921126292c505823a1204522408a2485144a8e289452012894044c725823612044a2)) (BC (JC 128 16 0xa660254ac049810b14742428a44c3262509146b142894224c51b090a25131414241822485048acd8a15144a2))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x81604552c089c4021c2b1661566c08aa99855721c2aa8094c4870ac581154b30aa86044c0870ab50e155b022)) (BC (JC 128 16 0xa8602556c04a25985304122af438504870a3d98521c1c2668e1487050ac181154c04a8d661564c08911ca1c0c2))) (IC 16 (BC (JC 128 16 0x816184c706a580930c1ae838512d029a04d93012b1602512c04a0580958b40a809354c04a99a05553042)) (BC (JC 128 16 0xaa628514c04a8e36156c0c2638e855b010acd80d20b012691283070a0a0b140c2698d14c3030a35a4550c642)))) (IC 32 (IC 16 (BC (JC 128 16 0x82602505030aba0213509808362d42aa9811304522896b1541132ab60e144b0228d6b1502c50ac5ac553358a)) (BC (JC 128 16 0x61828504c08a384d83042a28c85451f0a9a385554142b0602566c04abe06150c7c2ae8185031b0a0d80941c142))) (IC 16 (BC (JC 128 16 0x8b60251b1d0a2a24534404a60203500d1298a2515446c2a08d855f12298225130449262892562c70a018e5304112)) (IC 16 (BC (JC 128 16 0x89324406ba2055931caa28815550489080d6c142a98244c114498a2894430128a6045488309060d146c2)) (BC (JC 128 10 0x20e289404512a28e8545148a022494746c2898a4513144a2a251454492))))))))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[[]],[8,11,13,14,19,23,25,26,29,30,32,34,35,36,37,55],[0,1,2,3,4,15,17,18,21,27,31,39,46,54,59,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 538 16 16 n32X:=hh3 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w:Code:=K 129 0x1efc19a62e31cda2e25d14c76e32296e0 512 455 [0x1892109d817fbf4d0e901461e8500db22692767814897b31be5aecc2fbc5b0d518a0a6e911f31af999519cd01a700a539ef525a65f53f637ca98e490415eef2b7ba572d2acacd0d6504]
def n32h:Code:=K 1077 0x1ffe4c9c993c99389e4c9c93c2a9d1698f549cb24ee4c9e4c9c4f24c7ca6e89939938ae4c9bf264e4c9e4c9c993e4c9c993c9327e4c9c939270fa8f2d44ac9d8c6c3e2f264e4c9f932724e4c9e4c647f1d13646e993926cae4c8f527894f23fc99393279327264f9327264f264e4c9f9327264f24c9e4c9c993f264e4c9e4c9c993e4c9c98e4c8 1024 409 [0x901a4630d80b0240c7a5e8771db74dd2741c005db16c1a969da66819862d8a6198460d785b96558d605594c52d4a4b12648d1f4410e3f0ef390d8358bf2d8b227c9e2647b1d05f1705915c5515051130470cc2c096037b9cd6914846909414fd364b32708d20c7d1cc6b1a9f7669003b8ac239a34c8ad22832674860557b5b4814506d0ec6205a19861ce7e00f6cc036791e0740d001d819cf1344660a0077c1036dc270f039108088360a7f1f5765d171dc4705b56d182605695093e4c0cc2f47c1e4781c46e1b06517458859bd6c9af6b9a15fd764c51c3c8d434c931c85b84d533f8fa250144a43e404600a5e66d9123b0844a0c62b8a907813245875e57759149328851e84e0bd544e8eb1f86f0382e8560e8320480a01801ff13c3f751fe369271582d00a126895e4552b715133d4dd224187edfa7d9f27c5ef7a9e7791e2785e0775da75dca725c670dba6b5ab6a19b66596651925f1755d16a5895c56959561475194450d3f4f53c4e5384d9354d12f4b925485114310a3dcf63d0f03a8e5388e136cc8310c3304bc2ecb82dcaf2acaa298a326097254760e804826057e5f37b5ec7ade578dde759d573dcc72dc86edb96a9a567d9c621855f97d5c16c5ad6756d41501374cd2d4912242d063fce8380df348cf338cd32cc9308be2e4b52d0b12a0a22849a1dc430e03708c22018058520881dc26f191639895ce1a,0x5c9715bd685855d55d4e5353b4811b3a4e7378dc31ca523075178501344b0f42a846107d1be601525414f398d52208711835091ac64d5f14a063404a6e03007217460fb3cc440984822c6114c120842b06c1182ddf43c0163ce3065bf631665459542102410f93e0b029ca42749b2588f20049114410d0310801f555454a9163005a04197464ed1a18d100d7209172491d06a0f7f4ba1fc70314a01900a435076417a]
def n32j:Code:=K 1111 0x7fb26332c9dc993c9939279318f8a6b458f253927fc99393279327264f9327264f264e49f264e4c9c98f2527a65a8c6b258fc70f125dc993c9939327c98c9c993f9264c96c64ee4c9e498dae4c8d1fb264d5e4c9c99326cfc99393279327264f9327264f264e4c97f24c9c993c9939327c99393279327264ff9319393279327264f931939327c4c63a6588 2048 372 [0x3f003cd98130066788f01d01a002109d81e2344330280cf0960d01e3e040cdb83c07210813814836835051fc3ea764e89c7388704da9b4304604b494227c4c0838cc17a2103e0790f01c43706c0ca1742c21637a6c8d79ae3425fcbb1312383c86a0d31261c82d84a42654c7f0fa1281809483e36c44a0a8ec052798940c615c2a44888130e5e4bb964292420810ca10a1e82702f2a84e83f06f82e3ac0702e42a83906204404805001ff830750ff10124e1586d02d01001e0f2123445788a92b0047ecfd1f63e47c4f79ea3ce790f11e13c0774ed1d7395064e29131ea0606e889392718e19ba35a6acd419b332658ca1922f85d4ba16a2c4570ad1592b051ca31442864fc9e93c2724e09b1352684bc971252424448610a1ee3d87a0f01d4394710e11b6320620c31822f05d8b816e2bc558aa14c28c4c09702e2543b03a008825029f93e67b4f61eb3ca78cef1d63aa73ce61cb3906ecdc9aa34a67cce18830a5f8be9702d85acb395b2825009b93325a4909110b20c3fc740e01be348678ce19a32c648c217c2e45a8b41622a0510a11341dc2183806e08c1100600a851042073846f0c898e3125ccb91712de5a0b095d2ae538a693b24046c748e71bc370638a51181d42f05009a12c1e82a422840fa1be300548a814f1cc3544408708c0d4121ac32657c29030840818dc0d02310760e0fb1e61200e2171161101321a,0x9e184298120220840d82b21e004c78e303282cef9bf318654b31512083e47c0b014e2904e89b12c23c4004908a1041a03104007caa9452544586005a080040cb9191da6343441f1ae2088b89282c0fc0d20f3fa2e88e87f0e0314500640146408697a1201a43183601802c049e93d0770ed9d33a4740e01b13606a4d39a6340660c598a30c610c19782dc594b19602ac530a594a2584989191f2204387e0ef1c83606b0bf16c2c84f89e1321ec3a05f0b81642b8550a8144260470660b012a033dc734d2148234424828fd1b22cc4e08d1061f43986b0d47dccd1001dc2b04742484668c990ad06422a1119d10c054bd96d2281b41d86202c8650c1ce]
def n32g:Nat × PackedIx:=PX 512 17 262144 113 [0x804084422050283c1c7e3f0b85c944a0f078261380c049e4f1389c10080381d088440a042814]
def n32d1:=F Wd 377 ((U 512 56 [0x4ea53799a356f338bd4dda7799cb46f339685e50660]).take 19)
def n32x1:=(B n32d1)
def n32d2:=F Wd 377 (Y n32w 393 512 [0x6a19083fa8641f3e8b47ceff50c83b7d16879d7ea1b27d61b07d4a7bd5eb5e1aab983cb7f5af0c95f5af0c77f4268fbef5087fea75e433f5af0d17ad78602f,0x356f46bae77f29fa9bfcb531c57f68c72dcbf4559b063514d7d446a3798c7aeb897fc3ad72d0fad786b1f])
def n32x2:=(B n32d2)
def n32d3_0:=F Wd 377 (Y n32w 393 512 [0x316fd514b72fa88ab86fbd422af127d719c47f50cb10fd4b7e0e70d7d55bd19b5cefcad5fcce19fad797ab32f8735c71f1d6190aeb29cd3e3977d17ad797a02f,0x18657461ab997eb061ae0e5817461ab983e9bd65706197beb078e5cfa8642b96feb5ccb2b7d6bcbd58642b92beb5e5eac3215c77f5ae7475f50c85bf50c857f42,0xea996e5f52acc3590c83bfd4bd20edf462bfab830d4eb17cebf58ef5cc352d2f9a8bba37f6638642c32163eaf461ab9c7e8c357377d09cbf236fd186ae6cfac1,0x3af2f563f4d129fc3a8aa1e0a072df3537cc1cf582cef5c166fae0b2bf8f5af9e7e8bfa97a41f3ea18678fa316f])
def n32d3_1:=F Wd 377 (Y n32w 393 512 [0x8197c7d60c6614d7cc2ee93fda2fb31eb9ad5fde01e5aeb98afaeb977fed6141a50bcdae575ccb5d720bae761d431c39d18fb94fe5cc637b7eae0b53d705a1f2,0x75b42394fd4e9d79a0bf17dfd4])
def n32d3:=(n32d3_0 ++ n32d3_1)
def n32x3:=(I 64 (B n32d3_0) (B n32d3_1))
def n32d4_0:=F Wd 377 (Y n32w 393 512 [0x1597a42ba882705aece45df590e6fba2f42b184e0cfa80f2ccd8386ac5061ab6757fead9dcb2b60fa66f5ee56b0e5816ad9d2f782beb8ce8bf037d3419c33e05f,0x2b0cf165307393fd4c1ce35f0d7d6b684655a0e1ccd058b9d4c1ce1af0cfd4e3385beb5f15656833867c1df521c885171ca751714afa8b8e669c6471d78ce8bf,0x158662cf157d37af735b7f645629fa11572f54521cdf7a9c455e26fa8435624fa8435620fa865ab59c44de1efae3073873e8e5f641bfa88f0e0bae1565855a7,0x197a42b8efeb0764a748575c1d058ebeb8c1ce39fa0330738d7ea1d90cfea105dfac68268659a1e392c21c7586456b0802d6197efaba9c662dfa865ab])
def n32d4_1:=F Wd 377 (Y n32w 393 512 [0x6726fd4e9ff9267d6b9d912feb5c364b2f4857257d60ec893f583b2247d3676647fa8660b22fd60ec889f5ae74d83c725c1de3ae0e82ff7ac1d9107eb07643cf,0x6729fd625bfd9cbf787a7ec970778ea76475f5c1d0594bea723c3ac032a9f28fd05f91950bf154fa85fa5be6e2fff305f9ebf3943e80cc1ce4ffac1d913bea71,0x19d4cf2caeb83a560ba87665ffab87b64d0b93e6b83b256e19d7074165efac1d9173e9b332b2d7d60871cb1f5832cd8212532c8572b7d60871cabf42963343d6,0x1c6bdcd36fd9c944de9adbfb22161727ce57583b234fd4e3399be8cbd5732fd6086993eb0659b5c81b072fab83bc6b09196514ee147])
def n32d4_2:=F Wd 377 (Y n32w 393 512 [0xac7d5eb0434e7f461cd5d2d5821a70fa32f55cddf422af646dfa80fb335fd60cbd56f587ef75b2f83f76ff3d9747e99b2e6f3597f68d7ebde6b6afdb00fb22b,0x3472fb225e8ab32f561873592fb6c3483bfd60cbd5397d91d7eb1b6b997aa0f2fb317fecbbff4ca0c39a8b6a4fec8bd8c72fb2effd31eccbec87676190b2f48,0xa4be852c73c5aa16efcd6719d1bf42d7cf3fa5eb5f105e31ef9d17f538ce89fa9c62c88fa8064109f53a77e42d4d9d9a07ea01983407d4033067ffa0d9107cf,0x38da1071fae3bc42686166c10360ef1a8a32fe6a29c687514e3238f5395a7])
def n32d4_3:=F Wd 377 (Y n32w 393 512 [0x6b7fdcb1983595afee58c9a7477d595b5078d71c595ea206ff9848edef30a32fe4b082abd610507ac96f81a147eb4f538ce97fa9c674b7d4e33a53eb072fbc7,0x3082a7fad538ab277ea71834e7d4ac7f72affd8aadfdca7ff7ae9dfc56718bface311f59c61feb38c3bd67186fa8a58e19eb38c2fd6557c828a58cd2c651d6ab,0x561697ce5501e5eacfea03cbd58a0c356c3585ead9d5ffac97db61ab9f5106ae3d6dde1a61487222a0190547d365e5e685c3f35c1d965aa1d9a97ea7232a1fa,0x30c2cd832cd8206c1d86b83acef5c1d66faeb9de35c1d657ae0eb17d707589eb83abff])
def n32d4_4:=F Wd 377 (Y n32w 393 512 [0x17bceb072fabafa861cd73f455d83c1cd257e4d8315f36368629e6c184f9b1b4308f322f5fbc03f7897781b05f9e6d72f6f360bbfcd82eef360bb7f571de21872,0x79197ffd6b9c5f5f5ae019a74ffcab561477285fdeb996bae6586d6086b23eb04358ff573f6fb6ec1e0e66e61e4cd83cb3407757eab6a0c35c16efb2bd5b07d,0xcab7f235d73a77e6a01a3307417])
def n32d4:=((n32d4_0 ++ n32d4_1) ++ (n32d4_2 ++ (n32d4_3 ++ n32d4_4)))
def n32x4:=(I 128 (I 64 (B n32d4_0) (B n32d4_1)) (I 64 (B n32d4_2) (I 64 (B n32d4_3) (B n32d4_4))))
def n32d5_0:=F Wd 377 (Y n32w 393 512 [0xbde656b0eccbde09fa88b0d343bc725843416b0ecbf7047d4eee7232acb391926781fea34719d6719c2be05fa6c36442b676656a1b390e3c07f4db787665601f,0x76442b6766560bfa8a0cb336a086ab6778e4b0ecb2cad9edb21a680fbdcd7bc8ad5b21a6874ac16b0ec8bdead9d97eeb0ec865eb084b560afa876796580fbdcd,0x4ad606c8cbea20d99a06900b59c8e7267a8b67234d911fba8b8ce3ff51719c7bea1b390e3d64bd9beea2e33857d17a106c885172303421d69d45c1385819f420,0x441b2e851347134eee723ee715634e5699841b230b8f44ea20d99a0691c759c6747fa8b8cf4bacd9c8dbead9d99a6c88])
def n32d5_1:=F Wd 377 (Y n32w 393 512 [0x1d9ac3b33f7ae086e2e14fa9c51e709fd4e28f384bea109eac23f503644043eb5f2320b1a389a71569d6719c99eb38ce15f077d0b78e72592f66c37b9bc722117,0xf1569d6719e2c19fa9c55a70c7d0a77738a39a718334e2ad385feb5ce46545af6bafb76b4e269c70e69c58b9d6719d0feb39190b2ce338dbd6719eac2bf58397,0x3af66b4e20bae71835d738947c4bf4c7e3b3117d4e33d587bea71479c39f5c72fb30dfd6b88c82c387034da71833430739d75c34bac2138dbd75c2025f0d7d4,0xb6766562efa8427ab167d4e33d58abea6bde45629fac71cbeae38ef1ae38e94bd71c77f7c5e8525f6da2c34cd9de39ab61b3257ab6767fbbef53886ac4df572f,0x3821b25])
def n32d5_2:=F Wd 377 (Y n32w 393 512 [0xcebae71a5d6704e1659c6728f8dbea10eb4eb38cf161afd43bc7358767fb8d3e9b3b390c7eb04364a2d7dd85fb680640d0875a7187d468e3359b4e20684365ab,0x5bd7bceccc29b43a87928a6d146cdb7c1d910a764412ea76442bacd91096fdea7162e71f7d36a0366ad9d9958e3e98fdc5ecc6ff5ae723058d1c4d00c81a7183,0x6b5ce46499f5881a6af786ccd0350f256c36442c03213a86c8857257d43b3911bea1d9c88bf58e3b3227d0a6d0ece443fa6d41d9ae36c43dc30bef0434d68f,0x229d3858a7f583de086c970764414beb5ce465601934e3873403213947e82fc4c17e213943ea10eb4e4ff])
def n32d5_3:=F Wd 377 (Y n32w 393 512 [0xd0a6d086c8c5f4dc3b356cece4b0ec8853b392b97be9b3b32b2cfd6086c8b1f4d9d99595feb0436455fa87681a87928a6c8859c50f3ace33a67d6719d0fe53f,0x3887b86161ab68f21d8a6d0a3f70bfbfb85effb3514da10d43ae086c94536c10d21486904ba90d215d6069096587666df580fb3677b9af799a1d20c766ae560b,0x130a6d01f7b9af7910ad9d9e595b8767580fbdcd7bcf8ea0fbb6bde725756cecd2cbaf79c8dfe57538ecccdf429b36df04364a43644ba90d92bac3b22b32fd636,0x3821a6875c1e66c1f6b6f9deedbeddbd7bce4b01f64b3f56e1d])
def n32d5_4:=F Wd 377 (Y n32w 393 512 [0x2decdc07eeefedc4dee3edee1edecdd83f66e8ffb36a366c1cf6d9927f6d9797f6d9767e99b6f0eb93cd0eb87ccd9d6b799bd9b9b3675ef35c6d887b8617b22b,0x4cbedb21b3581a8792c0d91077fac10d91d7e94197b3532fb32c34c8b0decef1c8853b396595eb10364b378e442997b3574b50a6ce46dfac10d9290d912e6cfa,0x134e30669c558d38147e6140eb4ea29d3c582d42d7ddeb6f00c8203e98fc74d0eb77e6b38ec944de7134e3b39fbe9161bd9de39104bd421b33cfd4501b23c7d4,0x338821fd0bf51a3919514e8679852c60614eee7147])
def n32d5_5:=F Wd 377 (Y n32w 393 512 [0x12c5ce8ffa14e33a3bea71d9a37eb5ce387516be214bd09bce33a2fea710457d468e269c621e69c51e759c438eb38ce8ef43fd4e2ad3ace33c590df538a3ce85f,0x38db10f70c2c354536851f66a281a875140d21671479f8f4281b259c51e748fd4b1f755b7137d6ddad3695bfda58fbb9c8c9a58cccd38a8bcd0f70875a78b54e,0x545c60cc29cad359c51d0eb38a398536851f64b38a390b0c33cc26f72f6ed69b4459ee186781a107ef9a10517f59634713556dc5c418b9e850364b38a3ce99fa,0x674f3c9a718f7ab28b5f7700c83cfd5b5040d8e397d])
def n32d5_6:=F Wd 377 (Y n32w 393 512 [0x1335a58fb0bf6d00d164d391f755f6d00ce1c1654bfbb9d4bf269c639e8eb55ec2da56ffbb807dce464d38e1cd00c841a85f8982fc41ffea29c6aadbeb9c55a7,0xe1bc397d30a6d146cdb7c1de3340d5cfc88a63f1d9ab7e9b50437a29b8766ad9d9c961d91196a87672527d0b5ed75f6ed68d1c563471c3ab5a71867ace473df,0x17379841adff35a3dbd7bcef19853597e68758de680faf79ac458770a3e985368778d0f2a8a0cb336a086a8a4beeefedc4ded77f6f61f9b36df08b0ec536851fb,0x2d947d336de10])
def n32d5_7:=F Wd 377 (Y n32w 393 512 [0x7bc18dff7832fbc189f81b1b638f78219736083cbcd820f1fd5c378435c7eb086b8bd5b21ae0f5c6d887b8617de086f1ad83e03f70c5ffbaf7a2c3b6cc0ff672,0x5b5124f0337b370bdff57072faddf563f1d6d7ac21ad7f56d41de35c71d657cea197db64366b9fac6d887b86172cd888bef11477845ed8a3fed851b6b9edb30b,0x355b7b97ebd82fb05dbb5a777ae01a334e473ef2bae723c3856b9c8cc1d6b9c6d7391956ac710d6cfd4e478705d738ab2b1fb8b91f99b50659ad1ea366e67e7b,0x1d71a3919a])
def n32d5:=(((n32d5_0 ++ n32d5_1) ++ (n32d5_2 ++ n32d5_3)) ++ ((n32d5_4 ++ n32d5_5) ++ (n32d5_6 ++ n32d5_7)))
def n32x5:=(I 256 (I 128 (I 64 (B n32d5_0) (B n32d5_1)) (I 64 (B n32d5_2) (B n32d5_3))) (I 128 (I 64 (B n32d5_4) (B n32d5_5)) (I 64 (B n32d5_6) (B n32d5_7))))
def n32d6_0:=F Wd 377 (Y n32w 393 512 [0xca3ced0c2c364b086c92cb0ec8ad671d98cbd67109eac15f51410d9ac3b32b04fd421b2047d4e46400ff53881a7109ce05fa63bbce3b3e8027d36ef086ce403f,0x6723d85c42669c4179e69c7a0d3883173ace213a63d6719e9759c1dce09ce1659db3e83dfac0d9c92cb0ece456b3884f8bac0d9c9f759c42712fa2f4db78a1bc,0x3086ce410fa9c767d00ffa9db4e4640d3884e7077d09bc50dc4eed90d99a06cd73f2581b392d7d606c88581b392c3d67717b09dd8fc767d0b391f62eda723206,0x33881a7109ce36fa8436634fa9c427abac37c4e21b8bd36ddb84366a281b392c21b34b3ef5ae71059c402c25fa])
def n32d6_1:=F Wd 377 (Y n32w 393 512 [0xb70ecd603ecdb713bb6ef60f8de286f01cef71bc3af79c961d910a7672575876724b15d0a71ec5391f6640fa6dde10d9c871f4c7779c767d037fad73884e36f,0x44ef38ecd671d9f41fbea7716766a29db3e83dfd10d9104bd0a378436723bfd2821b39290d910af51410d9a8a376c86ce4b03644290d9c95d2d50ece46dfa6f6,0x339190514e213a47ea7134e339e2d5ae71514e33d2f42779c40d3884e743fd4e46416723213514eec4efadddad3b69c8c818538266843ad3ace3dce339e2c16a,0x8a71043a8a710214538f42c21d659c40d3884d8b9e853884e99fa])
def n32d6_2:=F Wd 377 (Y n32w 393 512 [0xf73a51fdce937936b779c70e69c643e69c6160a26f38a3aeb6f38c1aceee7232aca29c8fb16b6f75f776b4e3dce3870309de714736b779c60cd3b69c8cab4e7,0x10d9c961f429dc5f776f77131dbddbddec5f38f6c7779c647fb359c766adfe8a14e3b355fd0a72330b5ec17daebedf0dc2eddacdebfedebbf3bbd6de01f7ae723,0x185effb3514d84ef086a1d610d9ae7e54281b392dbe853b69c51fbc3bce397d9a8a6d146cdb7c3713bb6ef88de2821b222a2821b3514])
def n32d6_3:=F Wd 377 (Y n32w 393 512 [0x1c71cbecea7147d9a1eb1b621ee18586a8a28daefeee26dbda3dbd7bdbddfdded1eef61f77af7c6eda86f24fe766dde1927ed0c83c3b14d84ef0a3f70bfbf672,0xeb9c8c856b9c8c82b1dbb1e77164cdb76e28206])
def n32d6:=((n32d6_0 ++ n32d6_1) ++ (n32d6_2 ++ n32d6_3))
def n32x6:=(I 128 (I 64 (B n32d6_0) (B n32d6_1)) (I 64 (B n32d6_2) (B n32d6_3)))
def n32d7_0:=F Wd 377 (Y n32w 393 512 [0xace0d990b38ecfa1671034e2139d67379c43678ba2f53a51e769c6161b3584364b38ef42ce213ace21b8b82bea10d9c813f53886cc11f53884e07fa9c436600f,0x78ecfa0f7f5c4366412f44367257a8436724b543b3915d0a76d5ff9c4366b388690b3884f8bd421b393ef53884e25fa176c2e21b359cde710d9af3d637843672,0xcd610d9115086ce4b0fa63b713bb1e76d3b8b3b3e8a137d73bb9c8c8289df5ceda72321359c40859c7a27a9c42748fd4e33d2f53881a7109ce16ae3b3e83efd4,0x22c07ce21b343d4e21b35e7d0a6cdb713bb71bc5043672a14edb0ee2c07e2710d])
def n32d7_1:=F Wd 377 (Y n32w 393 512 [0x1c37c3bd7fe76d3a51e7b9c6160614eec4ef38a3ece853836687])
def n32d7:=(n32d7_0 ++ n32d7_1)
def n32x7:=(I 64 (B n32d7_0) (B n32d7_1))
def n32d8:=F Wd 377 (Y n32w 393 512 [0x114eec53886cea10d9caa710d991538ecfa2a71059c4273d4e21b3c5ea76d3886cd17a9c43660af])
def n32x8:=(B n32d8)
def n32d9:=F Wd 377 (Y n32w 393 512 [0xce21b3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 10:=by
  have f1:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 0) rfl rfl
  have q1:L n32T 1 n32d1:=(f1 n32d1 (U 2 512 []) (by decide +kernel))
  have e1:7 = n32d1.length:=by decide +kernel
  have f2:=S n32cfg (nx:=n32x1) q1 e1 rfl
  have q2:L n32T 2 n32d2:=(f2 n32d2 (U 1024 51 [0x2208821d86e1c8721b86a1e8761c8761b87a1d87a1a59e1d8761c8821f]) (by decide +kernel))
  have e2:31 = n32d2.length:=by decide +kernel
  have f3:=S n32cfg (nx:=n32x2) q2 e2 rfl
  have q3:L n32T 3 n32d3:=(A (f3 n32d3_0 (U 1024 51 [0x23389e3689a358ca328ae2e8c1678be2e8ae2389224886258b62188a258a90f88236882248a61f8da1f8922743e1e75a1e8d21e8ce318761c8e21c8de1b86e1a,0x22b276298da2875a288d228]) (by decide +kernel)) (f3 n32d3_1 (U 1024 51 [0x8e09d8de1c8ca318c22e8d62c43e1d86a2e88a2f87e208ce358d626]) (by decide +kernel)))
  have e3:90 = n32d3.length:=by decide +kernel
  have f4:=S n32cfg (nx:=n32x3) q3 e3 rfl
  have q4:L n32T 4 n32d4:=(A (A (f4 n32d4_0 (U 1024 51 [0x8ba2f59a4a43e2d43e398ae2c8acca8b01489e278aa298a1a49ba2897e2789e5d89223276229cc9d960140ac2b8761c0f89b86e1e876208721b87e5799221]) (by decide +kernel)) (f4 n32d4_1 (U 1024 51 [0x23a8e62d43e388e10f685a16850f8d90f8e2349510f8c90f43c145154594e472f6712509425e5595a31586308c5669422d43e5b]) (by decide +kernel))) (A (f4 n32d4_2 (U 1024 51 [0x2459666a911a243e3f43e439b66c9ae419a90f99a3390a3f43e3743e409050f43e6343e458ba3e43e628c23c9863a43e609025943e3f8f9668f5458ee689a668,0x25232a349490f43d0f43e1e328ca94651898bd26cbd2f6505864e9364c6924c92da297e4b9226f9265e91a6f]) (by decide +kernel)) (A (f4 n32d4_3 (U 1024 51 [0x22b8ee3b43e3943e5494d0f99a5291e449a6689964f5164b90cbd686386849b26e2126c4009c279489b26e52]) (by decide +kernel)) (f4 n32d4_4 (U 1024 51 [0x2239ca229ca709c265726259921a9aa2f9b2328b66398a608c66b9850f949a280a5a9266b9a25c99d0f9210f43d0f43e658d50f9190f]) (by decide +kernel)))))
  have e4:297 = n32d4.length:=by decide +kernel
  have f5:=S n32cfg (nx:=n32x4) q4 e4 rfl
  have q5:L n32T 5 n32d5:=(A (A (A (f5 n32d5_0 (U 1024 51 [0x2e089622ce90f8713e8821d87a1f8821c88e1f8921e8721d0521c43d0f88542c06ff57aa45790f6868743d4b5294c22c1b2721a0aef904c6609c6609c278cb07,0x1450fa2d014a729c94060188ba28b90018b22b48a2a0062848ca74b40200a266900651519c1866]) (by decide +kernel)) (f5 n32d5_1 (U 1024 51 [0x1bbf02709c1309c4211048bec9e052f609c66bdc270509eb6c270a027b200627b2d09c2709c27949278c6300ac6609c188c4a5272278ba2c8be29c23078ad2c,0x24222c489023f09c1309e3d46ca18f23b1123c286371123811044120b4228448cc2709e331102709c4204c2711048050142388e238140508e0508e05027b9c18,0x1468e48052429264890e4691d0f912456915e43d5e988148fe43]) (by decide +kernel))) (A (f5 n32d5_2 (U 1024 51 [0x25c9772596d4197a58c3d2dc924bcaa5e5314250b095325f95c26138273044e110421390f6860e65c940fc36826519289d9365090249906429464b93e4c9392b,0x96050a02303f25a701126d258969b26e050969bc149b4172481424817b7c66b8414bf66822c8149d2720705c295f310a011014c0e6599964b06619814250d42,0x9e8289d1279ce7515a779da78c525b96b119dd4745c8d9cb3e25844100400501425a71050449c88d]) (by decide +kernel)) (f5 n32d5_3 (U 1024 51 [0x288a3014a25a2a16868728343da143e8443da1ad67f51117c572605337a7ea0051a357ac49ed18c854105336411272045604c8c110c80502604c442302804c28,0x297a6b0ca5a99544146569549a83a8731a755eade9857a9ca4e929ce8e9728d95a824d41448d2448d2493014a2e8a984140514a4d288a40149628452a8f95c14,0xa8d18c8b32a5a46a6f0da5d26]) (by decide +kernel)))) (A (A (f5 n32d5_4 (U 1024 51 [0x1955799d68d5ea1995cd13a0532e051a365f334e995c095e051a367695a1414c06ff91ea2cb95e878146572e4ed3aa2014c4294a669ac02844e6a349925935ab,0x166a9814a4814aaab005014ce414ae265ac6ac58f38ac72343eafc4e896892743ea805166a94811a15ecd72e57a1f6415ecd280a79a34e995579a3a5d5e68d3a,0x140501405014050280a2cd3f0560a02809c2704c130a2cca4d0f52ebeafebd689a4af15eaf2bd9d2ba4f6bb4f11796a94ad16671814966b29f257abaadaad66,0xcb06027b16fe016f0b3af0bb6debb0262084211048ba842bbc1bba0010543cb383fb0ca023814]) (by decide +kernel)) (f5 n32d5_5 (Y n32h 538 1024 [0x1176145433711cf365b2f3cde5e44762b3ecd2cc20db2cb288a89f15164854a328ca952b0d8545176d844adb86d3cacfbb5e2b6d67894fbcca3e7de45214fbc4,0xfb8af15ed3e752da27f2d927b25d2d72d42d304447308430856b60b5815a4e2d52d2056b44b4015856be7de80ad7e767028bf04c3b1c65a1cf8e465ce373d6c5,0x177f4971e785dee91dfe7deddf3c3d026cb156ee2ef7317296d1b1a15cfbd4b8cb88a2cff15140ade4de4de5e446792de33ce3436b74]) (by decide +kernel))) (A (f5 n32d5_6 (U 1024 51 [0x48112541126b110401004411048d02c205014120149a44211042110429ac44b0c480504811095250449b44812048cfc140526d060a5298698e81b2344206c1a,0x288d414198270749d0f017b18142d81d1981e110442801d050261a43c09c82098821084295444122eb2f8be110448f8441084211094250942509410844bac27,0x1a143ee2b4b2e15ad152d0fc2f3b56159c12bdacebcaf29749d2115856b0056b0056b413e4f90fc1f080adbf883026568cc00140fef810013be8271982809c66,0x57a9eb910f]) (by decide +kernel)) (f5 n32d5_7 (U 1024 51 [0x312ae927a5329a3ada8f51d9de64c753398f1ca441496f12b652e4aed8a07125025e4fd3ea350fb5ed343e84c792c4b12bb5a4f4aed597ad4cad90cd30ead95e,0x2a34da9005327c6ab9052539431949d279ab20aa414ced6158667c7e66c8e5fc4d2a4a4140501405339ce014a3c14579c2502a70527dc5ea305146159049de60,0x23bcf49324c8d1088b22f3c8c41d0701b06814053304dd1d710145795e0532fb68db4fae6cbf12b972cc21a2807074a65aca27e9631bc6316aed384dc140533b,0xd0a36277410788b24c179c33f0501424c9328340cf63c9cb401084206c9c]) (by decide +kernel)))))
  have e5:507 = n32d5.length:=by decide +kernel
  have f6:=S n32cfg (nx:=n32x5) q5 e5 rfl
  have q6:L n32T 6 n32d6:=(A (A (f6 n32d6_0 (Y n32h 538 2048 [0x28885c69a2181a5b73cedabedb9a1f11019e7efee7a73155cc5145cf36d39cf9f9edb6d9cf25b3f7f71167edd61f25bafbbba3dd0e087843a5917f3f83bff4e6,0x27a67a627a628a445422b114031ee9cbcb83642030220684484484fbff5dde89c44822635d6bbc4451283b7b7df2b77c5453e33bf36638e14ce228845c688c,0x14722190a143cac8b48fd161a59abe2efeff7f9a8fba68d4a38a30051908cc46c22f23f8fe089276340b18062d84516c228b459168cb7b4585511c1595f0ddd3,0x73e7ff7c314db5c442fdf9e249624c12719d3a4a4126ed4d61767b8f3ceae8b846e4d2f10a3811a88d01114620877fefe3227dc5a2a2a7c45a9bfdfdfc6448e0,0x1f7f772e7dfdfdfddcfbbf3f7bfbb499958e938161b0c6a4dc8fbfb8cff7f79fefee71d6dccecdf9f9fb3ccf9e799f71e708598e79e6767cff6d3bdfdce7eb131,0xa523abbf496c3fdf0fc3d29187fbfbe1feefcfdefefefeed26a4d8e948177ddf1a93c3e7fbfbcf1f7f713b719924f337043b73cf33b71e7992ce7ddcb949c39,0x138e7e7e48e6674ae256333e7627efee5a249d782e117e7e3b90b3492492009604b3cd248624e3ae5b2c847024139b8212324aa662ecf34a8589fbfb888f2c910,0x1498653645681bf827085ed77fa4512d1ae4b624b12e09204a04efbfed4efbd709709251de2e2e04fbc8e47ef7760d384377fda49a257a22f74a41bfbf93aaee8,0x10361f258b6ae92497c4c02622b4495c166705efee06c3e4b16dab49184ba72d6b964b272c94c4922512753a5e1b62789deb168d6fbf8885c796ef8d7521096c,0x22e514088ec4e324e173c10d1f47e6966908e6966a24cf32cf9e79b68926c46695a4c60dbfa42bdeaebeae925e1309575fefefea495451556778dd47667edb4f,0x1a5375d810529f5baa3451e28c1470816817816381638163008074081c000a81832a5ff06281735ff91e25202915aba7ffef6860dc9a7b045c39e62e325438a20,0x154a799f33e67cc88f99a1303060dfe00c28bc89350a748ef1dd4e0a6c8efd71de3bc774c82971428a58dd31dd96659458ebaa4852808f5d29a6705488a4c1,0x45c2e4d62ad1548952d4b4ef1b71d0f551454bd494fdb69f172fe126974b52d172fe12696a90]) (by decide +kernel)) (f6 n32d6_1 (Y n32h 538 2048 [0x6a85840ea71634255f2fbbf7c234383912b11580bffefcd132908722ca7cbbc54b2af38c4d1bd87fd2de4b951893e0ab05e92f5502ab1570aa86d2bfe4ce393,0x17a224b188822c481115d6088b1c18d82ea693b00062d1661e3101db0b942391e2d16bd31bd315d4036ff6ffa3d1dbfef4e5e5e8ec246143371721552e2aaaa,0x463076543dd1d4e2c2ca00786839389880c9c7a2602d5b0718a88c8e7129503f61222918f8c786282ec18593a73a6f44d587f3a61f87f4762c30f19c40ec74,0x2f747a207fabc05abd5eac2c16918c8c68f54c2006ca006bb406c9406160b31418b8edc5cc4bae9cbcba4e3ae262232d1e91151682210b51c1d1c2c0e0442e2,0x164451d1d0caca385a2c168b48d1a947918582d2391b12246c340707a3cbb2a28ec7865e3b817392eba68cca716ad898c284543301978c5c5dc30c3016028a,0x143a32e1930b8c43632c1918b845303291901230b0582d2391c8e472391c8e472f2f2f4763e31d0a9980c9c2a61c153240aa5e5e5d74c18c74749832d28e868,0x3ea7fd409598cd411115e00f7f7b363bfbfb0bbde304723bd8bbfb08df8b34234c2749a33307f4ff4df4ff4c41835de037d37d30fc3f76a4507f15d7404ac0,0x167c3401a091f522078ac279a34c27167865759033915a0ce0111167633a0578831a6ab069869b01042709f5daee53d757ffd89f7833bf7fdf1a27ffce2c20,0xb4a13ffb3f67692767eced1c68c767cd99b38c185f5f2ad2cc389b95d5ef68a2b51a21de222bc8143a1d989dec08ef4350d43ebabff94f6f6e76cfcc27cf7e2,0xe79b8c1c399e6084f208439e6d3ccd979e6f2f3d04d04db0cdb899b6b1979e6dd46de679e79b6e337134371365e7d04d04cb6da4a794f4fe53b89b4814a9a0,0x2221270ffa85fce5e3f6dc8f4f059c21663a2cedae2475c3711d8103c582436a425988883e9b5b717a2254afcdbd9b500444731cf31170a66e24cf3cdb58da8,0x1cfa86e174db9e79c2d2cc47ad3686f35d12d91aa88f0b688952a3b6a21c73503e7e7e5ab00969e3570133a24b3436a82490ef339c59f2dccbb7915526686d4c,0x14b9799a73ade6d05da6d1b096db6b591af092454a81b0f9e931d54515562e5fc90a173e7b5d36db66c04ff52454acfdbac4deaeb9a492c126c1ac09259c0f33,0x11119c76fe2e5cb9f5e9c8d1e3478d1e347a4e0b4b0c5862e4a4dca4e1cb92a54a895172e5c952a54a956c63640acf2b3cacf7257e7e4a95c93b4eb686be2492f,0x33d0d0d0e7ba90e7a19ba1d3f65d3f65d3f65d3f65ca765d3fce53ca7145753aa7d3fa7e6e6f3dd46e2e9dca7d044a328c4445cb972e555051946d9872e5cb91,0xdbc75d954964c4524b3ce089040cdb109671a2ce56dd8b69cbede4f232dba0cb54c66dcccd979b70336b632db90cb65b2d96cb94ecb6dc673e7cf9f3c59e2cf,0x7311111155797979abb832aee084dc3840c75d3ea03554515545fd2c362853f6d9591b4f9eda4abd5f3cfdfdf387fdfdf69fd61f25baadb1c00924bd2898d3af,0x70f4a461f87952ad1c690159e567959f8795f9f92a54a89518932a54ae49a49aa73371666b3c47a38a1c319a9e1c41988aa88aabcbcbce622aa22aa2223da211,0x2b7072244c69edebb2bde71a21ceb792905a5df177c70f293]) (by decide +kernel))) (A (f6 n32d6_2 (Y n32h 538 2048 [0x1c7b3f754f7533f37726eea37d4fa9d2a0e4814527f7727f7727f7727f7727e941fbb93f754f7513f379e6f7780c3a8de0fc1f31327f07e0fc1f4aef50450577,0x952a28a685668566933069c8069234e343433cd1a9f3cd0cfddb93f18ff1367fa9f53ea75ee460badb9eb6e71ee5c99ebd0a2b3f73a9dcb3fc7b3fc7b3fc7b3f,0x181224d484924aef504504cfee48486de2a5467fd3931789a72a544a8a3b4f89bafaba952b1316fa80db51152b3e2fe96c9e2e0d836038c9c719a48d3910d1a,0xa4e60493a095de7cf9f3e78b3c59f3ef67dedeb5c11197781439a2ef77bbddeeed484a0fdde7baaf6f4def524c024e64493c095dd2b0924903c1e6266277a888,0xf5b72e5cba51cb972e5cba41cb9c7a751d198ff5e9cfaf5ea78b3c59f3e7cf9f3dcb9d4ee71f8fc7e3da998f74263dcbabd7a37f49e8bbb9b2ee925712a8e70,0x376fa5f4be97d2d684ca3a81bc0d504926ec4f19f3e7cf5ee5400bd3f8bd7ba217e3dcaf5562f5ee8072bfc4fc4fd7af5f7f6e5cb95ee5ca882058e460badfa,0x445215a841249d382b158ad2158ad3b890e31c77609bbf9f915ddb5f1249c00fa57b55122a54562b158ac562bdc2b493b093a62ec5777773c59e2cf9f762bbb,0xa1f0f9e99dc5573145173cd6b988ed3f39fb67b4fcc73ce16cb5b596cc37ba44664e64d0f87cf4cee2ab98a28b9e6b5cc4769f9cfdb3da7c2d9699365b30dee9,0xa4222a0475266bd78e9f935eb4c74040c0e4ce6cc0edd503b1d8ef343c76b59f9fce7755145ce1fcd378ec4da7ed3f3cf37560bfe696c9c76c9e2e0d836db6d,0x1f53275e724eacbd7427a7340d5c4450f5d3ea9dd2145559829824a3623b4fda7ba886166fe1b1931143d74faa774851556af574a3623b4fda7d5c6166fe1b193,0xaf114da6d36bd369b181c34d04447efed37f7f7f69b4da6d36aa22aa9b4da6d36aa2222aab2453e3ac1cb09b4d9e89369bfbfbfb11116980888888883c65fe1f,0xaf1131d6b26768888a51b1554555172f1d367d53b8b92da7ed3c5cbc44c75ac99dabc5c2222bd37885885f7f7f6ab05ebdd489b5eb505eb485ebdd10bdcf89b,0x4c78dc9b963b5ebc7623040111ce1f155455543d6b955bcedbb4fda7afb6a701d911316fa80db6af51240f0a954a362aa8aabda578e9b3ea9dfb4a5b4fda7f69,0x6262a5735a8aaa2aaa1f0fe56d39e6dd97ed3f69ebe7afcda2263c6e4dcbe935e22239ad4555155476bd78ed0f87f2b691de6bc77b2fda7ed3d7cf1daf5e3b11,0x2d382ad942a2bd788ef35f98e639ad11680bd7b9e1ce82222239aa01d6998ed7af11111cc4608833e22222292e91521521452554874ec96d3f69e94f4e23b312,0x1499fceab9c91d57f9f949247c55d204b9c1204a4924295bc54ae6be7d7affbfb5ebcef935f9afcfd2ff5e97af04ba417825390ed054239717af5e271a7324c9,0xf7cedd79677bcc1f813ffe500c68661a6e29accc6d3831152ad2c352ad2cd52a8a65514d3fc6c83fda38360281fef66a2d737c29c1b0a7ef87774154534ae08e,0x1756b0f04ef7882b61de15ffca7de222bcc19da1aebacc8ef7d677b033bdf31de3b7b7b7de4778421dd3ffef78e25b1e41ae62466feb56bf86027dee91de013b,0x175d89e2760a37739f9d318f1c2391d5c0ef811efbb10888bf305a113fe8787922ca1e28adc77a6babfc45e582223fdfdfcbffea7ef9515304047fbfbf97fdd,0x3445fa733f81fc90267860f5e10e341e9a34f04c797fa940d3c031e5fe6bde0e25ba11c8ef0c47e6b91d9ae5723bf19f0f1cd73c81888f285e837910ca1e773b,0xced5d8f38c26ecedd89e275d238119f9697b8de8e7e7b4b7c79e61374ffdffe7731acb1e80ae879a3b14ededbb6fdd74dfc5452e8075c22222bd81cd99dd91f,0x757ab58e450c05c058eae2a02c41838003ff01f5f57ab404be0072452456a77696f16ad5a9dda]) (by decide +kernel)) (f6 n32d6_3 (Y n32h 538 2048 [0x35b681cd3cf0d1a786599bababa586455993469e106a28d38e1fc4f648a7b82fa1bd99455b47a3c5452c622982f82f82c4638ae0b1a383eba025f20360b60b,0x6d299f53fe1060d941010caf6fe7c42a8c97133efc0104ccd64c6dc503aac02c02fbedf8517915ab33757513dd5ab32b107a61ab5664d1a89cd38f17d8df0ca2,0x463e4a0e0180c1afc01ededacc1ed8af07a85a532a6454c8a9918f92830794e520f151af5cc2798489e38bd6b0cb19b54657ad03c561320b4f13c606db514b19,0x1efef57e3df37c4fb8f7e867bc8131a1fa8bf46fa078ad09fff3cbbda095ec1efff0913c91a00cb8db977b27be2de27903401968af47aa5aa334676e8c8d19,0xb98a776a77deebb3bb515156a2a776ad4ed668fd0b4f909ddab53b5803e0027fed75ab5ae66c3f318d8fd85fc37e10ca19fd27e28a7be2bbe2bbe294e1dea68,0xad816b96ad3ea1f41dea887e477ae22d5a7ca77a991f89deb805822be1f68f847bc04ecf4b5fd687bc5f81b6c706320bf71f602bfc5ea0be71bf83df14bbfa5d,0x1fefea05fdc678cbcb38cf1977271972a005cd470657fe50608cbfcd1a9aededa691ff0b147f41a34fa87d21a5281a3468d1a7281a79e0b910d1a5f52cedd75d,0xd1ec9ce80e40603635793088bdbdd9592af202823aa1fea187fa0298299e311d0e8f19e33c678c4f1c29bdbd88298cd9aac4802031325454b087f6657caf6e2,0x1138250440e2af04c3b364e755ce4c41d5755c67030ceae6489c9ad520595782427320a0b38a3e051024]) (by decide +kernel))))
  have e6:221 = n32d6.length:=by decide +kernel
  have f7:=S n32cfg (nx:=n32x6) q6 e6 rfl
  have q7:L n32T 7 n32d7:=(A (f7 n32d7_0 (Y n32h 538 1024 [0x2beaf0457e6f37b66f6cde6f36069c74f637865dfbbf77f1b8dc6e36ebb865d75d77eec6e3631b75c79ec339b3619a8e7b55dfcf2fafafbbf77f1bebd637cb9e,0x55cae572b8e38e395cae572bb379bcde6f36aecde6f379bcde6f379b38e384e38e572b95cae11188011cde6f379bcd8e6c737261395cae155c2ab95caeab011,0x10718c6337a3634de20b20b063e29a3ffed8a609c13826b55aad56b14c5310914fdfbd7f7ec13fab55a8ad7ecfcff5c539b3452adf5c135f5f826b5ebd56aedeb,0x2311923299d339e10dd623d77277272bad969eca9b34de3782a28a28846318cde37a6cd07341c464440c60c6318cde378282894941dbc03b84076d031830707,0x1d369b4da61d349861bb1f6317b18bd8fb1f63aac115f58022bdb1b63d9b1ecd8db1b63034eea5bd4b4b4b67b3dad32324648ca674ce99d33ca9e8caad3ad32d3,0x378ef1de31253125374ee9dd3ba774ee9ded7edebf6fb7cb72dcb72d9c71c74b72dcb72de9b4da6d369a5bd369b4da6d369b4da638e2d138e96e5b96e5b1111,0xcdcc1598282ba3e8fa3e8dedededefa3e8fa3e8d128944a25128944a25128944a2512897b7bb78bdbdf47d1f47d18da10da1225128944a25138a630d78ef1de3,0x1d2e974ba5d2e974ba5d2e974b366854564d9b138315031311fc7f1fc7f1fe974ba5d2e974ac6461aec2282d4524425a22644c8991322644c3b8770ee1dc3b877,0x33c6f378df46ebd27b4e7b3df7ae2e3718dd7a4c524a2d311143ab73c2310a894b7c4816c500ca2d31111f5d47366cd9b366c7f1fc7f1fc7f1fc7f1fe974ba5,0x8bf14517f3b9dcff6db9f8fd8e0186fa30df47ee630f14a0295d2ba571d34a5294a5299efd4aff5294a654f7eca4ae2e2e95c74dadac74d29b36529d5baed6,0x9c773fe7fb73fdb9ff3fe7e31a90f99d2a46c0e6fcfc71d1c873f3f3f1919197d3be9cfcfcfcfdf7efd8b8fbf7332323232328dc32fb1911d065ef66ce58e4,0x271c74781c71cfcfcfcfcfcfc6464646464fc6464646464646464646471c71cfcfcfcfd1999c5847a47666646464651a065963c0e17e2fc517e28bf17e2fe77,0x5eff1fe352549525497bfbf8ff1fdfaa4a931b8a4fd7b8f817178c4900525496936bb1e3f1d09aed7742a937b2d26e6e5a7e8c37dd5870af8d57e7e7e7e7e7e,0x1358d6cd3d5b56d5b56358d690835beeadab4af68ff88fdbd728d6171735b34dadaf34f56b367564a7ac29eb7272eb186fb2864710a10df47fff1fe37b7b8fc,0x16fb7dbedf6fcdfbf7efdfbf6423bfeed76adf6fcd9148c08b491c9048bcdab7dbe5442ebd2304269b44c1c1e898db1b1a36fd186fa34427def070d16a80cd6,0x76bb56fb7dbedf6fb7e6cd9b376bb5daed5bedf6fb7dbedf2a217175e9209b44e89d13a26368da368dbf7efdfb6bec865a910b5366c904d9189bb5daed76adf,0x40f8b8b81f9a5adae6976d9b2ed1ffeb9e88e699a7efdfbd7f49611fdeb8e0fa94ee395f7ac96daed76bb56fb7dbedf6fb7dbedf6fb7fecdfbf7efddaed76bb5,0x33a9d1267a74492492492496a6a6a6a6a6a6a6a9d48c72d3dcb759263f1a9aa3c1aa393ae5b2c85293fa7f8ff1fdd75daed76bb67bf40ffd76bb64db3dfa26d,0x5a9a9a9a9ab969ee58473a9d4ea752413a2492492496a6a6a6a6a6acb65a8410821042093fa7f4fe9fd3fa7f8ff1fe3fc7f8ff1fc466b66b7d62e2f2b90a753a,0x1111484787c3e1f0c78670b852ad01385d2e970b2e165d2e9706c52e1f0f6e1edc3e1f0e2c46753a9d4e892492492446492492492496a6a6a6a6a6a6a6a6a6a6a,0x20e68d20ed93560c1c1c1f57abaa63636a9f2f206d483974ba5d2e17458242e974ba5d2ee1f0f87c3e1cbb87c3e1f0f87c3e1f0c5c2327822e974ba5d2e938,0xd630d8c31632c7b163d8b19632c7163d52faa5a5a5c5a4a26af5754d5233ff3fe3abd5d535483072992900e500183060f57abd5eaea9aa556ab9b34183b9cb8c,0x8b62dce98b84a748b62d8b62da994ca6532985b532994ca6532994ca69d2233a45b16c5b16c452c521532994ca61531dda452ad413bb4d63ac62d6316b1d63,0xb69be13e7cf849a7972a69dffcf5e10d3dd6784238e29e9efdeb9e531329b29b299672ce59cb3f5f5caa4a875c98862ce59fd0bd084c432c9ac9f58b4b16c5b,0x1ebf5fae0e0e0e0f168b20207079ebc28046f37cf402805f8500ad6b5ad6b5ad6b59d1869e767aebaefe13b6b5ac484e8d1bf50d2a54f636239ecf4a6d3e7e7,0x293a4e93a4e93a4e93a4f31893f5fafd7ebf5faf311478880737136935934947984073380fafd7ebf5fafd78b45a2d478a9a0a3cca4c8454d84cc4575fafd7,0xf53d4ce04e44a0039d007309a67a9ea7dffbf9b0d172135a907a641c1f4cf531b1bd4e6b7f6ffdfb1166cdefc699d0a3c5e4d451fafd7ebf5fafd7ebf5d27898,0x10731155555555555555551f8fc7e3f1f8f84e1384f366cd9b366d555555547e3f1f8f84e1384eab2ac1392cd9b181399d4f53139417efe82e713be82f4ce99,0x286a1a86a1d0faff5febfd7fe3f8fe3f8e87eb43fb67e7fdb555555551f8fc7e3f1f8fc7e3f1f8faacab2acab4ea2ad5555555555551f8fc7e3f1f8fce0039d8,0x33d9aae4b92684684f70e1608f6afdaed757e862d5724dcddc95fd425425fb267b10dd7faff5ff8fe3f8fe3a1a86cf221a8743f5a1d0fafd0fe3f8e3e3a1d0d,0x387acf59eb3c26130984bdbdbdbdbde1f0f87c3e1eb3d67aced9db3d671e7b7b8c49e857eafdc972473fd5fabfcffcff725c917273fd3ff57553fd5fabfd5d5,0x6170b85c2c361b14fd7ac2c374410984c261387c3e1f0f87c3e1f0f0984c26130984b676ced9db3e1f0f87c3e1c70ed9f0f0984c26130984eaeaeaeae1f0f87,0xa1a186e892832322821e50c5388a7b6bcbcbcbcc2c44538a71cc53a1a1a1a1a18a18a711a20143185c2ce878a84385e44514579798b1a3c439fcdb6d90d0faf5,0x5e50d0d0d0d0d0d0d0eda34296d7979797993811a24a0c1cd0d0d0d0c50ceb6c3e675b142075b6961e6811e4579145797979798b1ce9010e8010f643db64343,0x4586c361b0dcc6851a3961b0d86c372234702e586c361b0d86c311111733c45cb0c5618ac3618cf19eeadb679797979b6c66674394316d797979794343434343,0xcae572b95f5a572b95cae572b95cac76223beb75badd61cc4692046572b95cac65671c23b1ceba2b7044e1df5bac2f585eb75bad0b1ce572bda57b4ae572b4b1,0x316efbbeefbbf87c6e52e61eefbbeefbbe387cf11c3ddf15df15df77c678cf8931189357f57f57f57f111137756c6e6e6fd6eb75bac3bce91077d6eb75bad2b,0x7bddeef77bbdde38e1cda39d70089d9b48f23c523c523c8f23e1630ddeef6ddedbbddeef74988f49ebfebfebfebf8e6223175a6b4d69ad235a7ac5a58f58b8b,0x1e4f0bea1bea1b0d86fa86faf2714b9386c4793dedededede8def271bd4a2085d100888de886c364791e4791f9b73a60cda4791e4791fdeef77bbdde23fbdde,0xfdfdfdfdaa7154e3ebd7af5e87d2a738c7384e38efbfb1bd4f5e87d0c9a4c74925441c0f14507c745480a583ef76bddaf76a6ca68bde4e3c9eae0f0783c1f0b,0x68a06a204ea8ca08a90b4e572e512d17ec5fb1447efefee5821e2a22a00ea8cdbd6deb6a70a74f5ebd7dfa31d5398fd64dd64d269375937554e272a7931c72a7,0x37a37b1c9645f917e4e43ce8e438ef9f9daef6bbda9e29f2eeeeefe6eeeeec6746149d19d186991d75d74e75d3be7e7e7e5d75d49d76982eeeeeeeeee972edd,0x31d95e0955c1e0f0783c52d2bdbdbdbdbd07dedededeed7bb5ededeed7b5315297b7b7b7b7b7b578801bd8ac4ab83c1e0f07d1242e83289283052a4811bdbdbd,0x3ebd7af5ebefd7af5ebd7af5e8e31ce38e138e38efbfbfbfba1493c1bd8ac41f5ebd7af5471e87d03c1e0f079d5792c928ae448eab83c1e283c50783c1f578f4,0x1a44b4f69ed3da7a34b4e25a70bf62fdfdfd8bf7591599f7f7f7f7f7f7f7f72c92d10f8beb917d5a55c1c71d5d871df7f7f7f7b7adbd7af5b7aa9caa0f5ebd7a,0x138ef9f9f9f9f9f9daef6bbbbbbdaeea92aa2eeeeeeeeeeeeeeeeefe6eeeeeeeeeeeeeeeeeeee8b28c052ae4486930e38eaec38ef7ff7ff7ff7fa1ca184abc12,0x3648c7fcbf97fa84bea84bf1ff1ff64d92364c7feaeade85e66acbf97f3d8e4cf66aeaead9364ca14a147859385f9f9f917e7e7e7e7e7e7e4e43ce38e8f038e,0x15fc531d629afb462f6d18e8743a68ecac87878479a37bc3bdbdbdeabdbdbdd9596ade60f0f0e874f7261610f72fdaed797f2016292fe5fea818ac9b24dec937,0x6c7a5cb1dd9f49f89f0d5b08d5af4d57bb0ce7e79e8b14493493c937daac626bd935ecacacacaca5b21c2c22bf1ee3e2c31ecdc78dc787878787878788c4be3a,0x6cacacacacacb575756f435754787878787878743a1d47e1696bbe36bbe37b2937b8fc7b7b7c6f8cdec737b1ec7b1ec7b1ec7b1c674675d7b75d7c6f8dd76c7,0x635a955aac1d520ecacacaca5c21d2c42c02cacacac8787878787878787878787879a31d0e8743a1d595959595959346d1b46d18f0f0f0f0f08f3463cf7877b,0x9bf37e6fcdf9bf1cde59bcbca412c603f0fda96a4488888bc83f0fda96a4183060ec701830fda96a7cbca6cd060ee82e501cdea41cde07e0c1c1c1c3f0fda98d,0x1c4e271389c4e271389c4cea6b86cd2ca35d389de3671641e5318472391c8e47c4e271389c4e2679277109df7717696616493bb7e30c15c2b8570ae15c2b9bf,0xbae9a9a9a9acfcfcfcfcaa3bd7d6e56916593d4c08794edbc3053d6eb95a05920f8fedebf6bb2a1ae908efb3cb2cd711c8e472391c8e472391c8f89c4e271389,0xba14853ffe87952bdbed75d94fffcfcefffb84f9f6e15ffe5cb7fe9a73ceba6b689b66a6a6b3f3f3f3fb7b7661b6ebbd6eba6aecfcf8cfbbe3fb7c7dbdbdbdb,0x6c824ce1b868d234cec4465e45e25c44e87533a00ec701cce61b86e1b868d234902205d70e2004e4e56980080101300414852148521485230ceba04c09d9e013,0xd944bcb9292cd8fcd9b341cd9b2917893692f3492f2e4a4bfdfd364d2e626c8e5d603aa41f0d07c3634698d1a4691a62a24cdbf9336ff3311662059a4cc99b38,0x37596313506643f87f4a2e7066f4ba4345cc5be4d9b22936e92683cb83cbcbcbcbcbc692c692929292929292d78b37f66633fcc6737bf15937dffefefef7fdf,0x64626cd07ba07ba07b6cb70bababababababa8d5e8d5e5e5e5e5e5e5e5e5e19d19d1ad62d71d766baebaebaebaed9e5963b7574bcbd3b80ee601cdba49cc944,0x24befff7f7f7f7f7bfeffbfefd9a7bf2f2f2f2f2f2e4a4a4a4a4a4b363f367225301de45c4039b8979ac97979797979725252525fefefe9181b66809a6c904d,0x1bababababa5e5e5e5e5e5e9e0b56ad426cd9b34cc9993326643f87f0fe1fc3f87f4a2e7e797886cba8b80979797979797979725252525252525252525252525,0x40ff3ff3ffd4b0dfddd334afafcd2edebd5dab5eb9201b66dd5d5d5d5ba5d5d5d5d5d5d5d2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f3aebaedb03aecd75d75dba,0x19f740d98f36698e16e9bfb3fb3fbb16a55f5f52afeaa94797d7af2e373ced9e81f9a6699a5daed76bb67bf40ffdfbf7ef5cd3f5daed176fd31e36e381a07f366,0x111a96ef279d76d7279da64898d3bb6f4a76ffdf57a7b79731a954aa5e5f2f97cb77daebb31cc76b131baecf3aea954aa57797cb1e5ba63bab59f]) (by decide +kernel)) (f7 n32d7_1 (G 1045 n32g (Y n32j 538 2048 [0x1fdfdfbfb89444455498954f1896d7b376bb5db6b76bb58ec763b1d8ec7e233afb3e3cdf36b60e6f8bb5dac763d43c557ecf8f2879bf5f36ed3276b1c858ee719,0x569898057a08aaa312a9f34f4f4f4ce67339889cf4f4f4f4c827332d3c3a7874f4cc8e6413211111111111111111111fc73fc73d3d3d3d35b669fe19fcb48fd5,0x139e9e9e9e9add34ff25f3f52b8888888c9cf4f4f4f4ce67339dace6327339e9e9e9e995b2b641a5720fac82733211111111111111fc33f9779fbf69adc3f0cfe,0x2fcbf2fc91dd1cf4e8bf36784ad95f915c575560aefcdace673d3d3d3d3d3d3d3d32b64132a5739904cb4f4f4f4c4444444444444444444447f0cfeb5fe39fe,0x3f7fbafafbe378dab031bfbe7acf53faa9128fe95ccc69f0e1c398e63dda7cc5b28afda76ca29b28a6ca2b8af0d2b14e2bc315e18ae2b8af98e62bb0cc5f9a7,0xd9f67d9ea7f7742b3162d85162c5a0a2ecfb3d5a9678b9fc12af87fdf5870efaf7bf7b1973efa5f4297d0a5f58de370f1b878de378dfdfefbebee47075670bb,0x54f73e858fafaf2f2ebb497d74a86b81f17bab80f9e232e7c2c2e161585615e2cf85cf85af87fb98bb5dcc64520a29054150561505415058767c3b3ecfb3ecf,0x3c75cf903030303e206f77bbdf89f34fddc32f865e5e5e5e5e7fe2aa1f711f1c5d9daf674fafb31406280c57edac0c0c0c0c0e5c0c0c0e19f30cf97bbddeef7,0xcbcbcbcbecf8ebcbcbcbcb81818181af000c0e5c0c0c0c0c0c0c0c0deef77bbddeef77bbddeef7d7d797979797975dc4bf197e2954])) (by decide +kernel)))
  have e7:73 = n32d7.length:=by decide +kernel
  have f8:=S n32cfg (nx:=n32x7) q7 e7 rfl
  have q8:L n32T 8 n32d8:=(f8 n32d8 (G 1045 n32g (Y n32j 538 2048 [0xa1e397974b4b4b4b49101a5ffa4a6a6a6a6a687c53ff53d0f2a727614ec29c9c9c97844421a2d697c44621c2d7a5a42b48569696929a9c35386a6a6a611eeff,0x69d3939393b76eddbb76e4e4e4e4ed2d2d2d2d24ed2d2d2d2d2d2d2d25353535353535353535353535353535353535353ffe5e5ddfe9c9c9c9c9c8844eff4eff,0x7706c368a84c458b44a224058b452538ac568a064b3ecece44e4f91313e1f22e3706f0a6385310d8ffbb70ac532514c94579d0e7d0e7d9c95c4587f8bff16870,0x8ac579d9d9c3e45e6e0d86c562bcece45a0b176b0d86c37bb76e45e6e45c6eddb8361b0d86d928ac56988ac562b158ac579d9d9d9d9d9d9d9d9d9d9d9c2f70b,0x187dd734340ca6011a1bae72793e193e193c9e4f67e5525214a42949494a1e1e1c3c3878787074667f86c362b158ac579d9d9d9d9d9d9d9c2f70bdc1b0da2b131,0x2a527525252525252525252528787878787878787878787878787878787878787ff43c72f2c9e4f2793ffc9fff9795199fea4a4a4a5fea50f0f0f0f0e8c887ff,0xf2a1f3ff94effaeaeaeaef2a323ff95209ff65656564900c7ff8ced52187575751e1548456cacab8e1c3872793c9e4f7344a22411a8337393c9e4f2752525252,0x1fd4907eafafafafafafcb850a5d5d3a89c48e1d5d5dc7656436cacacac8ea1b12307575751e88c048a23f2cac91f18d7574ea2612207575771d9590db2b2b2b2,0x29f7745024a1dd3e9f4fa7d7d7d7d7d7d7d7d7d7d7d7d7d7d7ffd101cbca9f4fa7d3e9f4ff2f2afafafafafa4017ffd7d1d8effa92c4923ba7f0a7f0a7d3e8e8,0x21c1c1c1dfe1c0e0e0e0e0e90407ff07ddb91c9b343853a62130894049c6ed9c747618ec31d1d1c47e50e0e141c283838381c1e183c3070707874667fa7d3e9f,0x51494e94449e6ce3a3a3a38383838383a38383838383838383838381c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1f97963a3a3a3a392691dff1dca8cce5e5,0x3474747474747fe884e5e5e5e549a7f878787878787d1d1d1d1d1d1a3809a1d12a894c268dc46225212608d80f0f0f0f0fa3a3a3a3a3a33e361c31d1d1d1db3,0x1ffe286819ffe29604b26beed7ddebf5a54231d746a0ceba5112786464928208f884852383e4880f89a2b11509584a8130f0f0f0f0f0f0f0fa3a3a3a3a3a3a3a3,0x1c318fafd7ebdd3feeddb9179b9171bb76eddebf5fafd62882288264288296c4b8104c8c8c8ca31323232323232863e21863e2121212121212121212121212121,0xa2f27dbbd7ebf5facc8c92e84132323232322121212121212121212121e36be2968e3bb8eef5fad2b1189919109090a2e27dbb0c63eb])) (by decide +kernel))
  have e8:11 = n32d8.length:=by decide +kernel
  have f9:=S n32cfg (nx:=n32x8) q8 e8 rfl
  have q9:L n32T 9 n32d9:=(f9 n32d9 (Y n32h 538 1024 [0xe6cd997d7d7d7d7f32fafafafafafafaff5ebd7af5ebd7af5ebd7af5ebd7af5ebd7a8d0d034acd9b366888cc343a0d108bebebebf100bfd7af5ebd61f3ac3c75,0x39b366cd2a1c21b2242232566]) (by decide +kernel))
  exact hh5 n32B q9 (by decide +kernel)

def raw:Nat:=14429745139250856191
def wit:Circuit:=⟨[⟨.and,[1,0]⟩,⟨.or,[5,3]⟩,⟨.and,[2,1]⟩,⟨.and,[6,4]⟩,⟨.not,[7]⟩,⟨.or,[10,9]⟩,⟨.or,[6,5]⟩,⟨.not,[9]⟩,⟨.and,[12,8]⟩,⟨.or,[14,11]⟩,⟨.or,[13,3]⟩,⟨.and,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh6d legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):12 ≤ t:=by
  by_contra! hlt
  exact hh39 (T:=raw) (Tp:=n32T) (V:=12) (p0:=0) (p1:=32) (p2:=38) (p3:=55)
    (by decide +kernel) (by decide +kernel) n32B n32L h hlt
end PEqualNP.Outside.V_meta_132870__k12

theorem PEqualNP.Outside.V_meta_132870__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14429745139250856191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14429745139250856191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132870__k12.upper, PEqualNP.Outside.V_meta_132870__k12.lower⟩
