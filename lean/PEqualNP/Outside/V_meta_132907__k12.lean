import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132907__k12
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
def hh0 {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,hh0 u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ hh0 u bank a ∧
      hh0 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:hh0 u bank a) (hb:hh0 u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:hh0 u bank a)
      (hb:hh0 u bank b),motive p bank h →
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
theorem hh18 {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:hh0 u bank a):hh0 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh19 h))
  · exact Or.inl h
theorem hh4d {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh4f {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:hh0 u bank a) (hb:hh0 u bank b):hh0 u bank (combine op a b):=by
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
theorem hhf {R u} {bank v} (w:Wire R) (h:hh0 u bank v):hh0 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh6f {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:hh0 u bank a) (hb:hh0 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh0 u next (combine op a b) ∧
      (∀ v,hh0 u bank v → hh0 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem hh4e {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:hh0 u bank a) (hb:hh0 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh0 u bank x ∧ hh0 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh18 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh18 hu ha,hb,cost_inv a,rfl⟩
theorem hh68 {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:hh0 u bank a) (hb:hh0 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh0 u next (comb d a b) ∧
      (∀ v,hh0 u bank v → hh0 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh4e hd ha hb
  rw [e,← cx,← cy]
  exact hh6f roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh3d {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh0 u next goal ∧ q + mass ws ≤ p + s:=by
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
theorem hh1c {u} {bank:List (Wire Row)} {a} (h:hh0 u bank a) :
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
    (h:Reach u (roots.map observe) p bank) (hit:hh0 u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh0 u bank (observe T) → L ≤ p
def hh4 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh44 (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh33 {u roots T L} (hp:proper T) (nT:hhc T = true) (nR:roots.all hhc = true)
    (essential:∀ a ∈ roots,hh44 T roots a)
    (noRun:hh4 u T L roots.toFinset):Lower u roots T (L + 1):=by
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
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:hh4 u (W T) K (rootsW R).toFinset) :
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
      hh4 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh4 u T cap ws.toFinset:=by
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
  ∀ s ∈ Ws,hh4 u (W T) k (s.map W).toFinset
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
def hh2 {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem hh55 {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (hh2 rows) = kept k (hh2 rows a) (ws.map (hh2 rows)):=by cases k <;> rfl
theorem hh2d {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    hh2 rows (comb d a b) = comb d (hh2 rows a) (hh2 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh5c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (hh2 rows goal) s (ws.map (hh2 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh55,hh2d] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh3c {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (hh2 rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (hh2 rows)))
    (hl:∀ q bs,Reach u roots q bs → hh0 u bs (hh2 rows goal) → L ≤ q) :
    L + mass (ws.map (hh2 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh3d nc (hh5c rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh2e (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh0 u (roots.map observe) (hh2 f (observe a))) ∧
    ¬Constant (hh2 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh0 u bank (hh2 f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=hh2 f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,hh0 u bank (RF f v)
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
    (h:av u d P v = true):hh0 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh18 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:hh0 u bank (RF f a)) (hb:hh0 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh0 u next (RF f (nb o a b)) ∧ ∀ v,hh0 u bank v → hh0 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh2d]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh4e (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):hh0 u bank (RF f (P.getD i 0)):=by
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
    hh0 u bank (RF f v):=by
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
      (∀ v ∈ l,hh0 u bank (RF f v)) ∧ acc + sumc d l = s0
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
    ((kidW rest a b z ka kb).map observe).map (hh2 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh2 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh0 u bank (hh2 f (observe (W T))) → c.2.1 ≤ p
theorem hh7a {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh4 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh0 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh0 u bank v → hh0 u bank' v) ∧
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh2 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh0 u bank' v:=by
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
    (h:hh4 u (W T) k ((s.map (permN l)).map W).toFinset):hh4 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:hh4 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh4 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':hh4 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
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
    hh4 uB (W T) k (l.map W).toFinset:=by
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
    (hn:∀ s ∈ next,hh4 u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh4 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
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
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh4 u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    hh4 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh4 u (W T0) k (sx.map W).toFinset)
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
    hh4 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,hh4 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    hh4 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
    (hn:∀ sx ∈ next,hh4 u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh4 u (W T) (k + 1) (s.map W).toFinset:=by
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
        hh4 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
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
    (hn:∀ sx ∈ next,hh4 u (W T) k (sx.map W).toFinset) :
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
theorem hh5 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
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
  have hs:∀ a ∈ rootsW R,hh0 true ((rootsW R').map observe) (hh2 f (observe a)):=by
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
      have av:hh0 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:hh2 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e:hh2 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
      change hh0 true bank (inv (observe (W G))) at ha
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
abbrev hh1 R T (ss:List SliceD) := ∀ s ∈ ss,hh2e true R T s
theorem zNil {R T}:hh1 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:hh2e true R T s) (hs:hh1 R T ss) :
    hh1 R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha:hh1 R T a) (hb:hh1 R T b) :
    hh1 R T (a ++ b):=by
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
theorem hh3 (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 482 18446744073709551616 32 [0x540054005400540050f0f00050f0f0005000dc005000dc0050005000500050004c004c004c004c003f0000003f000000330000003300000030f0f00030f0f000300030003000300022aaaa0022aaaa00220022002200220010001000100010000effee000effee000cffcc000cffcc000c00cc000c00cc0000fffc0000fffc0000fff00000fff00000ffec0000ffec0000ffdc0000ffdc0000ffd00000ffd00000ffcc0000ffcc0000ffc00000ffc00000ffa00000ffa00000ff500000ff500000ff000000ff000000f0f00000f0f00000f0c00000f0c00000cccc0000cccc0000aaaa0000aaaa00005f4c00005f4c000050500000505000000f0c00000f0c,0xcc0f0c00cc0f0c00cc00fc00cc00fc00cc00ee00cc00ee00cc00cc00cc00cc00cc000000cc000000c0f0f000c0f0f000c000f000c000f000afff5000afff5000af008c00af008c00af000000af000000aaffea00aaffea00aaccee00aaccee00aa00aa00aa00aa00aa00a000aa00a000aa002200aa002200a800a800a800a800a200a200a200a200a0f0f000a0f0f000a0ccec00a0ccec00a000ec00a000ec00a000aa00a000aa00a000a000a000a000a0002000a00020009cffdc009cffdc008cffdc008cffdc008cffcc008cffcc008ccccc008ccccc008c008c008c008c0088cccc0088cccc008800aa008800aa005f0000005f00000055005000550050,0xf000f0c0f000f0c0f000f000f000f000f0000000f0000000cff0c0c0cff0c0c0cae0cae0cae0cae0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0caeae0c0caeae0c0c0c0c0c0c0c0c0aff0a0a0aff0a0a0ace0ace0ace0ace0aaa0a2a0aaa0a2a0a0acece0a0acece0a0a0a0a0a0a0a0a00ff00f000ff00f000ff00cc00ff00cc00ff00a000ff00a000ff000000ff000000fc00fc00fc00fc00fc00f000fc00f000fc00cc00fc00cc00f0ccfc00f0ccfc00f000f000f000f000f0003000f0003000ee00cc00ee00cc00ec00ec00ec00ec00cf00cc00cf00cc00ce00ce00ce00ce00ccffdc00ccffdc00ccffcc00ccffcc00ccf0fc00ccf0fc00ccaaee00ccaaee,0x3330fff03330fff03330333033303330333033003330330033203320332033203310ff503310ff503310331033103310331000003310000030ff303030ff303030fc30fc30fc30fc309cffdc309cffdc3030ff703030ff703030f0f03030f0f030303030303030303010ff503010ff502f2f22222f2f222222ff222222ff22222222fff22222fff222222222222222222220fff02220fff00fcf00cc0fcf00cc0fcf00000fcf00000faf00aa0faf00aa0faf00220faf00220faf00000faf00000f5f00000f5f00000f300f300f300f300f0f000a0f0f000a0f0f00000f0f00000f0cffcc0f0cffcc0f0c0f0c0f0c0f0c0f030f000f030f000f00ff500f00ff50,0x5f000f005f000f005f0000005f00000055551010555510105550fff05550fff05550ddd05550ddd055500010555000105544ffcc5544ffcc55445544554455445454fcfc5454fcfc50d050d050d050d050705070507050705050ffdc5050ffdc5050f0f05050f0f05050f0d05050f0d05050dcdc5050dcdc5050d0d05050d0d050505050505050504c4c4c4c4c4c4c4c44444444444444443f3f3f003f3f3f003f103f103f103f103b3b0a0a3b3b0a0a33f300f033f300f033bb00aa33bb00aa339cffdc339cffdc339c339c339c339c333333103333331033333300333333003333303033333030333320203333202033330022333300223333000033330000,0xa0a2a0a2a0a2a0a2a0a0ffeca0a0ffeca0a0ffe0a0a0ffe0a0a0ffa0a0a0ffa0a0a0f0f0a0a0f0f0a0a0f0e0a0a0f0e0a0a0ececa0a0ececa0a0aaaaa0a0aaaaa0a0aaa8a0a0aaa8a0a0a0a0a0a0a0a0a0a00020a0a00020a080ffcca080ffcca000ff00a000ff008f8f88888f8f88888cac8cac8cac8cac8c8c8c8c8c8c8c8c88ff888888ff888888888888888888888080cccc8080cccc77777700777777007777707077777070777077707770777070707070707070705f5f5f005f5f5f005f5f50505f5f50505f5f4c4c5f5f4c4c5f5f00005f5f00005f5000105f5000105f4c5f4c5f4c5f4c5f4c00005f4c00005f005f005f005f005f0050505f005050,0xaaaaffeeaaaaffeeaaaaffeaaaaaffeaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaa2222aaaa2222aaaa002aaaaa002aaaaa0022aaaa0022aaaa0000aaaa0000aaa8aaa8aaa8aaa8aaa8a0a0aaa8a0a0aaa2aaa0aaa2aaa0aaa20022aaa20022aaa0eeecaaa0eeecaaa0aaa8aaa0aaa8aaa0aaa0aaa0aaa0aaa00020aaa00020aa88aa88aa88aa88aa22aa22aa22aa22aa22aa00aa22aa00aa00aa88aa00aa88a8a8a8a8a8a8a8a8a2a2ffeea2a2ffeea2a2a2a2a2a2a2a2a0ffa0a0a0ffa0a0a0eca0eca0eca0eca0ccffcca0ccffcca0ccf0cca0ccf0cca0ccaf8ca0ccaf8ca0aaa0a2a0aaa0a2a0a8a0aaa0a8a0aaa0a8a0a8a0a8a0a8a0a2ffeea0a2ffee,0xccccfcfcccccfcfccccceeeecccceeeecccccccccccccccccccc8080cccc8080cccc008ccccc008ccccc0088cccc0088cccc0000cccc0000ccc0fff0ccc0fff0ccc0cc00ccc0cc00ccacccacccacccaccc80cc80cc80cc80cc5ccc5ccc5ccc5ccc44cc44cc44cc44cc40ff50cc40ff50cc40cc40cc40cc40cc400000cc400000cc0ccc0ccc0ccc0cc8c8c8c8c8c8c8c8c0ffc0c0c0ffc0c0c0e0f0f0c0e0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0babababababababab3b3a0a0b3b3a0a0afaeafaeafaeafaeafacafacafacafacafa0f0e0afa0f0e0af002300af002300aeaeaeaeaeaeaeaeaeae0c0caeae0c0caaee00ccaaee00ccaaaeffeeaaaeffee,0xf000f0f0f000f0f0f000f0c0f000f0c0eeeeeeeeeeeeeeeeeeeecccceeeeccccececececececececececa0a0ececa0a0eaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0dfdfccccdfdfccccdddddd00dddddd00ddddd0d0ddddd0d0dddd0000dddd0000ddd0ddd0ddd0ddd0dcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfcfcf00cfcfcf00cfcfcccccfcfcccccfcf0000cfcf0000cfccffdccfccffdccf40cf40cf40cf40cf400000cf400000cececececececececece0a0acece0a0accffccccccffccccccfcccfcccfcccfcccfc00f0ccfc00f0ccefccccccefcccccceecceecceecceeccee00aaccee00aaccecccecccecccecccccffdcccccffdcccccffccccccffcc,0xf0fc00ccf0fc00ccf0faf0faf0faf0faf0f0fffcf0f0fffcf0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f05050f0f05050f0f03030f0f03030f0f000c0f0f000c0f0f000a0f0f000a0f0f00030f0f00030f0f00000f0f00000f0e0f0e0f0e0f0e0f0d0f0d0f0d0f0d0f0ccffccf0ccffccf0ccf0ccf0ccf0ccf0ccf0c0f0ccf0c0f0c0ffccf0c0ffccf0c0f0f0f0c0f0f0f0c0f0c0f0c0f0c0f0a0ffeef0a0ffeef0a0ffaaf0a0ffaaf0a0fcecf0a0fcecf0a0f0e0f0a0f0e0f0a0f0a0f0a0f0a0f050fcdcf050fcdcf050f0d0f050f0d0f050f050f050f050f030f030f030f030f030f000f030f000,0xff30fff0ff30fff0ff30ff30ff30ff30ff22ffaaff22ffaaff22ff22ff22ff22ff0fff00ff0fff00ff0fcc0cff0fcc0cff0f0000ff0f0000ff0cff0cff0cff0cff0aff0aff0aff0aff00fff0ff00fff0ff00ffccff00ffccff00ffaaff00ffaaff00ff00ff00ff00ff000000ff000000fcfcfcfcfcfcfcfcfcfcfc00fcfcfc00fcfcccccfcfcccccfcfc5454fcfc5454fcecfcecfcecfcecfcdcfcdcfcdcfcdcfca8fca8fca8fca8fc54fc54fc54fc54fc00fcfcfc00fcfcfafafafafafafafaf5f5f500f5f5f500f5f5c4c4f5f5c4c4f5c4f5c4f5c4f5c4f3f3f300f3f3f300f3a2f3a2f3a2f3a2f0fff0f0f0fff0f0f0fff0c0f0fff0c0f0fcf0fcf0fcf0fc,0xff88ffccff88ffccff88ff88ff88ff88ff80ffccff80ffccff80ff80ff80ff80ff73ff50ff73ff50ff730000ff730000ff70ff70ff70ff70ff703030ff703030ff5fff00ff5fff00ff5ff050ff5ff050ff5f0050ff5f0050ff5f0000ff5f0000ff55f050ff55f050ff55cc44ff55cc44ff553010ff553010ff550000ff550000ff50fff0ff50fff0ff50ffdcff50ffdcff50ffd0ff50ffd0ff50ff50ff50ff50ff50cc40ff50cc40ff503310ff503310ff503010ff503010ff500f00ff500f00ff500010ff500010ff500000ff500000ff4cff4cff4cff4cff33ff30ff33ff30ff33ff22ff33ff22ff33ff00ff33ff00ff33f030ff33f030ff330000ff330000,0xffcc5544ffcc5544ffcc0f0cffcc0f0cffcc008cffcc008cffcc0000ffcc0000ffc0fff0ffc0fff0ffc0ffc0ffc0ffc0ffc00000ffc00000ffafffaaffafffaaffaff0a0ffaff0a0ffaf00a0ffaf00a0ffaeffaeffaeffaeffaaffeeffaaffeeffaaffaaffaaffaaffaaffa0ffaaffa0ffaaff22ffaaff22ffaaff00ffaaff00ffaaf0a0ffaaf0a0ffaa3322ffaa3322ffa8ffa8ffa8ffa8ffa2ffa2ffa2ffa2ffa0ffecffa0ffecffa0ffe0ffa0ffe0ffa0ffaaffa0ffaaffa0ffa8ffa0ffa8ffa0ffa0ffa0ffa0ffa0ff20ffa0ff20ffa0f0f0ffa0f0f0ffa0f0e0ffa0f0e0ffa0a0a0ffa0a0a0ffa03320ffa03320ffa00020ffa00020ffa00000ffa00000,0xfff0fff0fff0fff0fff0ffc0fff0ffc0fff0ff50fff0ff50fff0ff30fff0ff30fff0ff00fff0ff00fff0ccc0fff0ccc0fff05550fff05550fff03330fff03330fff02220fff02220fff00030fff00030fff00020fff00020fff00000fff00000ffeeffeeffeeffeeffecffecffecffecffeca0a0ffeca0a0ffec0000ffec0000ffddccccffddccccffdd0000ffdd0000ffdcffdcffdcffdcffdcff50ffdcff50ffdcccccffdcccccffdc008cffdc008cffdc0000ffdc0000ffd0ffd0ffd0ffd0ffd00000ffd00000ffcf0000ffcf0000ffccffccffccffccffccff00ffccff00ffccf0c0ffccf0c0ffccccccffccccccffccaf8cffccaf8cffcca080ffcca080,0xffffffc0ffffffc0ffffffa0ffffffa0ffffff50ffffff50ffffff00ffffff00fffff0f0fffff0f0fffff0c0fffff0c0fffff0a0fffff0a0fffff050fffff050fffff030fffff030ffffccccffffccccffffaaaaffffaaaaffffa0a0ffffa0a0ffff3030ffff3030ffff2222ffff2222ffff0f0cffff0f0cffff00f0ffff00f0ffff00ccffff00ccffff00aaffff00aaffff00a0ffff00a0ffff008cffff008cffff0030ffff0030ffff0022ffff0022ffff0000ffff0000fffcfffcfffcfffcfffcffccfffcffccfffcf0f0fffcf0f0fffc0000fffc0000fff5f0f0fff5f0f0fff3fff0fff3fff0fff22222fff22222fff20022fff20022fff0fffcfff0fffc,0xffffffff00000000ffffffccffffffcc]
def n0T:=0xcacacacacacacaca
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:hh1 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 4 4 n0X:=hh5 n0B n0tp (hh3 _ _) (by decide +kernel)
def n0w:Code:=K 7 0x64 512 455 [0xf94edfadd]
def n0d2:=F Wd 482 (Y n0w 498 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact hh6 n0B q2 (by decide +kernel)
def n1T:=0x2e2e2e2e2e2e2e2e
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:hh1 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 4 4 n1X:=hh5 n1B n1tp (hh3 _ _) (by decide +kernel)
def n1w:Code:=K 7 0x64 512 455 [0xf94edfadd]
def n1d2:=F Wd 482 (Y n1w 498 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 3:=by
  have f2:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 1) rfl rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 []) (by decide +kernel))
  exact hh6 n1B q2 (by decide +kernel)
def n2T:=0xa320a320a320a32
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2z0:List SliceD:=[(0xaaaa,3,[1,2,3],true),(0x3333,3,[0,2,3],false)]
def n2Z:List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:hh1 n2R n2T n2Z :=
  (show hh1 n2R n2T n2z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zNil)))
def n2C:=(BC (JC 16 2 0x80))
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[]],[1,4,5,9,11],[0,2,3,6,7,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 2 5 11 n2X:=hh5 n2B n2tp (hh3 _ _) (by decide +kernel)
def n2w:Code:=K 15 0x7924 512 455 [0xf978b4a527eb76a73b]
def n2d3:=F Wd 482 (Y n2w 498 512 [0x6e0bc53])
def n2x3:=(B n2d3)
def n2d4:=F Wd 482 (Y n2w 498 512 [0x629])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 5:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n2d3.length:=by decide +kernel
  have f4:=S n2cfg (nx:=n2x3) q3 e3 rfl
  have q4:L n2T 4 n2d4:=(f4 n2d4 (U 4 256 [0x78]) (by decide +kernel))
  exact hh6 n2B q4 (by decide +kernel)
def n3T:=0x2626262626262626
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:hh1 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 3 5 n3X:=hh5 n3B n3tp (hh3 _ _) (by decide +kernel)
def n3w:Code:=K 23 0x7c9868 512 455 [0x9dc65d4b04795fe4fdf178e90dd]
def n3d1:=F Wd 482 (Y n3w 498 512 [0x2f707])
def n3x1:=(B n3d1)
def n3d2:=F Wd 482 (Y n3w 498 512 [0x934dcc9bc8b])
def n3x2:=(B n3d2)
def n3d3:=F Wd 482 ((U 512 56 [0x4edfadd]).take 3)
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
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh6 n3B q3 (by decide +kernel)
def n4T:=0x3636363636363636
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:hh1 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[1,0,1]],[1,2,4,5],[0,3,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 4 4 n4X:=hh5 n4B n4tp (hh3 _ _) (by decide +kernel)
def n4w:Code:=K 13 0x1b18 512 455 [0x3f7e452f14edbb48]
def n4d1:=F Wd 482 ((U 512 56 [0x290fd]).take 2)
def n4x1:=(B n4d1)
def n4d2:=F Wd 482 (Y n4w 498 512 [0x4c9a3b5])
def n4x2:=(B n4d2)
def n4d3:=F Wd 482 ((U 512 56 [0x4edfadd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1:L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh6 n4B q3 (by decide +kernel)
def n5T:=0x606060606060606
def n5R:List Nat:=[0,1,2]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:hh1 n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 0 2 6 n5X:=hh5 n5B n5tp (hh3 _ _) (by decide +kernel)
def n5w:Code:=K 17 0x1d264 512 455 [0x13ba415fc5517eb74a5f2]
def n5d1:=F Wd 482 (Y n5w 498 512 [0x26e9c])
def n5x1:=(B n5d1)
def n5d2:=F Wd 482 (Y n5w 498 512 [0x27abf4])
def n5x2:=(B n5d2)
def n5d3:=F Wd 482 ((U 512 56 [0x4edfadd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 4:=by
  have f1:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 0) rfl rfl
  have q1:L n5T 1 n5d1:=(f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n5d1.length:=by decide +kernel
  have f2:=S n5cfg (nx:=n5x1) q1 e1 rfl
  have q2:L n5T 2 n5d2:=(f2 n5d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh6 n5B q3 (by decide +kernel)
def n6T:=0x636063606360636
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
def n6Z:List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:hh1 n6R n6T n6Z :=
  (show hh1 n6R n6T n6z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x642) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n5B n5L (by decide +kernel)) (zNil)))))
def n6C:=(BC (JC 32 8 0xc41172841ca0c5150740))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[]],[1,2,4,5,9,10],[0,3,6,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 8 6 10 n6X:=hh5 n6B n6tp (hh3 _ _) (by decide +kernel)
def n6w:Code:=K 19 0x75298 512 455 [0x1faddf93a6775139f8a9153]
def n6h:Code:=K 17 0x1c598 16 1024 [0x820673514]
def n6d3:=F Wd 482 (Y n6w 498 512 [0x92be2f1e171])
def n6x3:=(B n6d3)
def n6d4:=F Wd 482 (Y n6w 498 512 [0x22bf137de2fb1])
def n6x4:=(B n6d4)
def n6d5:=F Wd 482 (Y n6w 498 512 [0x12fb])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 6:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 4 256 [0x26]) (by decide +kernel))
  have e3:3 = n6d3.length:=by decide +kernel
  have f4:=S n6cfg (nx:=n6x3) q3 e3 rfl
  have q4:L n6T 4 n6d4:=(f4 n6d4 (U 16 128 [0x322322200238a765a87609]) (by decide +kernel))
  have e4:3 = n6d4.length:=by decide +kernel
  have f5:=S n6cfg (nx:=n6x4) q4 e4 rfl
  have q5:L n6T 5 n6d5:=(f5 n6d5 (Y n6h 8 16 [0xd9555654709e0aaad7555]) (by decide +kernel))
  exact hh6 n6B q5 (by decide +kernel)
def n7T:=0x6262626262626262
def n7R:List Nat:=[0,1,2]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:hh1 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 3 5 n7X:=hh5 n7B n7tp (hh3 _ _) (by decide +kernel)
def n7w:Code:=K 23 0x7c9868 512 455 [0x9dbb9d4e34795fe4fdf178e90dd]
def n7d1:=F Wd 482 (Y n7w 498 512 [0x29f3c])
def n7x1:=(B n7d1)
def n7d2:=F Wd 482 (Y n7w 498 512 [0x934dcc9bc8b])
def n7x2:=(B n7d2)
def n7d3:=F Wd 482 ((U 512 56 [0x4edfadd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f1:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 0) rfl rfl
  have q1:L n7T 1 n7d1:=(f1 n7d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n7d1.length:=by decide +kernel
  have f2:=S n7cfg (nx:=n7x1) q1 e1 rfl
  have q2:L n7T 2 n7d2:=(f2 n7d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = n7d2.length:=by decide +kernel
  have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh6 n7B q3 (by decide +kernel)
def n8T:=0x838083808380838
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:hh1 n8R n8T n8Z :=
  (show hh1 n8R n8T n8z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 5 0x4614414314110))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[3,4,5,11],[0,1,2,6,7,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 5 4 12 n8X:=hh5 n8B n8tp (hh3 _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 512 455 [0xfd6efcaa73b]
def n8d4:=F Wd 482 (Y n8w 498 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4:L n8T 4 n8d4:=(f4 n8d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh6 n8B q4 (by decide +kernel)
def n9T:=0xf8ccf8ccf8ccf8cc
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,8,12),(3,2,10)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:hh1 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[2,3,6,7,11,12,13,14,15],[0,1,4,5,8,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 9 7 n9X:=hh5 n9B n9tp (hh3 _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 512 455 [0xfd6efcaa73b]
def n9d3:=F Wd 482 (Y n9w 498 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact hh6 n9B q3 (by decide +kernel)
def n10T:=0x602060206020602
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:hh1 n10R n10T n10Z :=
  (show hh1 n10R n10T n10z0 from zCons (mkMap (m:=0x6042) n7B n7L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 5 0x4614414314110))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,9,10],[0,2,3,4,5,6,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 5 3 13 n10X:=hh5 n10B n10tp (hh3 _ _) (by decide +kernel)
def n10w:Code:=K 9 0x1c4 512 455 [0xfd6efcaa73b]
def n10d4:=F Wd 482 (Y n10w 498 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh6 n10B q4 (by decide +kernel)
def n11T:=0x2c2c2c2c2c2c2c2c
def n11R:List Nat:=[0,1,2]
def n11E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:hh1 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 0 3 5 n11X:=hh5 n11B n11tp (hh3 _ _) (by decide +kernel)
def n11w:Code:=K 21 0x1f2164 512 455 [0x3756c8f3778a76fdf94763112]
def n11d1:=F Wd 482 (Y n11w 498 512 [0xa0e2])
def n11x1:=(B n11d1)
def n11d2:=F Wd 482 (Y n11w 498 512 [0x1526cf6d76c7])
def n11x2:=(B n11d2)
def n11d3:=F Wd 482 ((U 512 56 [0x4edfadd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 4:=by
  have f1:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 0) rfl rfl
  have q1:L n11T 1 n11d1:=(f1 n11d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n11d1.length:=by decide +kernel
  have f2:=S n11cfg (nx:=n11x1) q1 e1 rfl
  have q2:L n11T 2 n11d2:=(f2 n11d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh6 n11B q3 (by decide +kernel)
def n12T:=0x6c6c6c6c6c6c6c6c
def n12R:List Nat:=[0,1,2]
def n12E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:hh1 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[],[1,0,1]],[2,3,5,6],[0,1,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 4 4 n12X:=hh5 n12B n12tp (hh3 _ _) (by decide +kernel)
def n12w:Code:=K 15 0x6c98 512 455 [0x7ef8fc53b292dbe4dd]
def n12d1:=F Wd 482 ((U 256 64 [0xfdb6]).take 2)
def n12x1:=(B n12d1)
def n12d2:=F Wd 482 (Y n12w 498 512 [0x3ee65c1])
def n12x2:=(B n12d2)
def n12d3:=F Wd 482 ((U 512 56 [0x4edfadd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 4:=by
  have f1:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 0) rfl rfl
  have q1:L n12T 1 n12d1:=(f1 n12d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n12d1.length:=by decide +kernel
  have f2:=S n12cfg (nx:=n12x1) q1 e1 rfl
  have q2:L n12T 2 n12d2:=(f2 n12d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n12d2.length:=by decide +kernel
  have f3:=S n12cfg (nx:=n12x2) q2 e2 rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh6 n12B q3 (by decide +kernel)
def n13T:=0x6c2c6c2c6c2c6c2c
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:hh1 n13R n13T n13Z :=
  (show hh1 n13R n13T n13z0 from zCons (mkMap (m:=0x6142) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x642) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n12B n12L (by decide +kernel)) (zNil))))
def n13C:=(BC (JC 32 6 0x892d042a214a200))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[]],[2,3,5,10,11,13,14],[0,1,4,6,7,8,9,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 6 7 9 n13X:=hh5 n13B n13tp (hh3 _ _) (by decide +kernel)
def n13w:Code:=K 21 0x1d4b24 512 455 [0x377c5f28ecee30ae469baa6fd]
def n13h:Code:=K 13 0x1ec0 8 1365 [0x1a3a50]
def n13d3:=F Wd 482 ((U 512 56 [0xa9c61fadd]).take 4)
def n13x3:=(B n13d3)
def n13d4:=F Wd 482 (Y n13w 498 512 [0x1a8cf753a6ea78dd4e1])
def n13x4:=(B n13d4)
def n13d5:=F Wd 482 (Y n13w 498 512 [0x6a7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 6:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3:L n13T 3 n13d3:=(f3 n13d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x286689551]) (by decide +kernel))
  have e4:4 = n13d4.length:=by decide +kernel
  have f5:=S n13cfg (nx:=n13x4) q4 e4 rfl
  have q5:L n13T 5 n13d5:=(f5 n13d5 (Y n13h 6 16 [0x405aa82ad407f6f9f8f]) (by decide +kernel))
  exact hh6 n13B q5 (by decide +kernel)
def n14T:=0xf2c0f2c0f2c0f2c
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:hh1 n14R n14T n14Z :=
  (show hh1 n14R n14T n14z0 from zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 4 0x4314210411))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[2,3,5,8,9,10,11],[0,1,4,6,7,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 4 7 9 n14X:=hh5 n14B n14tp (hh3 _ _) (by decide +kernel)
def n14w:Code:=K 9 0x1c4 512 455 [0xfd6efcaa73b]
def n14d4:=F Wd 482 (Y n14w 498 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 4 256 [0x380555]) (by decide +kernel))
  exact hh6 n14B q4 (by decide +kernel)
def n15T:=0x6c006c006c006c
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:hh1 n15R n15T n15Z :=
  (show hh1 n15R n15T n15z0 from zCons (mkMap (m:=0x6421) n5B n5L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 5 0x4614514214110))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[2,3,5,6],[0,1,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 5 4 12 n15X:=hh5 n15B n15tp (hh3 _ _) (by decide +kernel)
def n15w:Code:=K 9 0x1c4 512 455 [0xfd6efcaa73b]
def n15d4:=F Wd 482 (Y n15w 498 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh6 n15B q4 (by decide +kernel)
def n16T:=0x6c0f2c006c0f2c
def n16R:List Nat:=[0,1,2,3,4]
def n16E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,6,22)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0x5050505,3,[1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,5,[0,1,2,3],false)]
def n16z1:List SliceD:=[(0xffff0000,5,[0,1,2,3],false)]
def n16Z:List SliceD:=(n16z0 ++ n16z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:hh1 n16R n16T n16Z :=
  (zAppend (show hh1 n16R n16T n16z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n14B n14L (by decide +kernel)) (zNil))))))))) (show hh1 n16R n16T n16z1 from zCons (mkMap (m:=0x18642) n15B n15L (by decide +kernel)) (zNil)))
def n16C:=(IC 144 (IC 64 (IC 32 (IC 16 (BC (JC 16 16 0x4694594496396296196094394092392292192094294198)) (BC (JC 128 16 0x6080e5020a8202280c4035896a12d225a04b3896612ca25904a389))) (IC 16 (BC (JC 128 16 0x455282d62a258853431892014828a28818a08140cae5140c030e11d890)) (BC (JC 128 16 0x8e2264c64634899309189631484d2290904520a10a2262cd05080b4916502d44596091b1)))) (IC 32 (IC 16 (BC (JC 64 16 0x66059514a4069c91d04a45412a011728266ca099ca8065291a921c59b96042290980a66c50580a)) (BC (JC 64 16 0x674229099ca4563a99d04a41672a3903263a59508a4165290994a6145a99504a8d40c986989642901ab2))) (IC 16 (BC (JC 64 16 0x4640c88195265204a01a72826bc9a503285622a1580a69422a091ca64c5a90328f412a3104a81472a091b2)) (IC 16 (BC (JC 128 16 0x8f408484a50d8a0343240666480c8c991019222032414554cc80c91505520a96540750ad4290195d46a042)) (BC (JC 128 16 0x6840648ad6a90119910351240446486ccc9a880932298e2314cca6348c547a2aa8c455480cd099502132b38a)))))) (IC 80 (IC 32 (IC 16 (BC (JC 128 16 0x8d43851a86e90a0c1220a426a65028829098b5a98c4714d2a62599540b32a416814cc8109ad1552032c2)) (BC (JC 64 16 0x68422909a0a4642a9091aa416a29a904a8c43c90916a6643c9a104a6443ca05a8a816829a908a4542aa248d2))) (IC 16 (BC (JC 64 16 0x43682909a8a826a2a390aa426ba90dab28f45290da328c452a350aa456a290d0324364ca3908a8d422a3d0f2)) (IC 16 (BC (JC 128 16 0x6a4364cc8709ad0453421b2236a250a86e9a88c921b34265437487050dc919142665484c8a9a10c545310a)) (BC (JC 128 16 0x666184cec5088b0b2ba65631c8eca351d92331456310c30a1104930b961831888c9118a091))))) (IC 32 (IC 16 (BC (JC 128 16 0x628302ccca0519945338a85681510ca29a60c5318a8a6014c6c51da8535228a6162d6c5a98b4b1)) (BC (JC 64 16 0x62c5858f247050d8f24063c98d0f28369c90d8724061c9850f2816bc90718345c98b96321c8898f2))) (IC 16 (BC (JC 128 16 0x6722ca462880540b5128f4464d04609a0535a12a666284cac4e99109533212a60630cd02a298d944b1b2)) (IC 16 (BC (JC 64 16 0x866aca3d1728c45ca09a92604129999328a642905a928668ca0997a8165e9948ba8a64c9919b28a67491592a)) (BC (JC 128 9 0x33b9654614d4a51d4b541227284d44a2999932b0ba)))))))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[]],[2,3,5,8,9,10,11,18,19,21,22],[0,1,4,6,7,12,13,14,15,16,17,20,23,24,26,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 297 11 16 n16X:=hh5 n16B n16tp (hh3 _ _) (by decide +kernel)
def n16w:Code:=K 129 0x1edd31a3686f4c8ac2f51a9466bc53324 512 455 [0x153f373aa25239989f23caf412ccb6ddaebd1dcb6797a7a3bb9e8939eccf9fb7d46393a65a5e4e72550e52e1f7f9a8ded2ab7047bf7e53bf1b7644eac9d88c9c4eb6b64abe400cfc5e4]
def n16h:Code:=K 595 0x7db83fb205bc932792647f26319e24e3e0aad1e63a496d915c993b9e43d0a98fc35158b3d726498975cbe4c9c993c99389f9327264f264e4c7932713f93192a68e39277b0b24dc94a5654 512 455 [0x32414299c9e210d165fcf1782d6060c6f0a0fc845a2b156a389c2deaeb5eae9185c1f0ea02d65817cb054003fd3298410e05496020293e310a932008e170a422496eb80cace52b19c6461b058f63d48c9a451e6898e1c340b860f07587b698862178940f1d8bc5a04e64f365f4f679ba196611c8c03edb6bb35808b3d014a0e922b1d8a0b04929aa1011890406d069d058f2531489a1d0086d027071071c21e25a363f1c8dc46210983c1972b75b1e510d809ca44e266a1ccc105823f5f8f873b95bedc67b255ca84ea713489401f0d2682b9589047214a24f2590466311486c3210fb7bbb1d4e46530d84c15faf976b857a5cee7237198bc5d2710e471a76acd64b156a6d28902ac9224f97a3214e8f38901dcd24aa0cecd0158fd266a358ec243207280d8641b820880601248791590a18a2cc5529142ef2d0d5a6a9451fd0e6f5e050a62d111f4660f01c29445b]
def n16j:Code:=K 661 0x1fe586c6b14f899d684ec4eb23276b9324de42b47c58b161fe63572645c8b49d97c9939327932711df264e4c9e4c9c985f264e27263f91a2c654f9589a36c8ce4a7b1e26a3c70ed9135c91cb7264e4c7c93528 2048 372 [0x27c1881505c0a4088270351ce388dd03a124670a518c3823bc6f1c60583284606c3443187b07a2449312223c4381a01802e1e03a90f1881886d00723a45c8b10204b1f63cc761cc07c4f0d91f43d8798e81961841c8301b635e310cd18022c3d0050a118e350e908a31e3f8c509402c048d50211fa3206d01a1d0100f206a06c94c7514c148268810e012c4691f23846c8891021241c830e203c2e45b8b60f31b41182c1111e86c0138ca3503986020a4107e8fc1f039c728df1b833c648ae1502744e09a1122003e0690d015c2b04808e1089412724a000091202324608a10d2184207d8f71d83a8720ca186308608bf17c2ec5c0af12e1dc3906e0cc1782e84e08648c3f0282343b4598b21622b44d894120154921121f23d0640a711e1c4200ee1a4254418761a00ac1f8930d40043583b0651985002401d1f03606406e0204903c22a4863904400d200434680fa144660aa1482847785a02834c5488a0fe21c378bc03814c16c679031ee3703301e00c850a20b6106348e10042143384f0431c02c8fe1e23c05ac828e91b0061031682b0558a322642c6f02f04c088420f51d62f45d08c0b80f81d1011ac2c02f8580a83fc4c8981040e2358960080a8261000151e047019]
def n16g:Nat × PackedIx:=PX 256 33 65536 128 [0x1f2014141d1d3502271c202312121c277e7e2224012828012c2c26262422e1e1272765657d7d020241412f2f010124242222001919001a1a20201c1c1f1f19190000]
def n16d1:=F Wd 482 ((U 512 56 [0x68f17e2d2e13c5a1c1f8b3d81f1695cbe296afbc52ff1b1975e2622dbc53b3b78a4c42f110c5de29d8a3c4ec13f8a6226]).take 43)
def n16x1:=(B n16d1)
def n16d2:=F Wd 482 (Y n16w 498 512 [0x62e5099785b5e23ce13e85b589b423961268426c14d17584d6ce4bb031754f926c3bc0bd19717604683c0e03683c0e02e8bad902683c1e00e83c5ec3c56006,0x11776683a16c52ed898d9090781d53c2c2d69a0d9194fa0d29341e750683a9d3da36d8d25a05d21f41a10bfa0ea72ee84b4c46d02e887a0ea7c9af390b41e71fe,0x19678bd117a1ccc1b385d0735e0f479b76ccee1f345ad594799326d02ea1ba11142f4092ff897844])
def n16x2:=(B n16d2)
def n16d3_0:=F Wd 482 (Y n16w 498 512 [0x39dc3818bac1d10f60bacbe2cb8ab62dac49811a1913a603e88b303f2ce1b380d86c82f61b209c06d14d9c3641780ba259b204d06ca01688b36403a0d905e006,0x20788c1e5903c3603c0e03b7603b6e0f2381d9f2c366e70e4c9b61e2b54f8753a7f6693496c36419155f0ea72f6c4e7c097f80ea70b9ce19c2433aaf9705e8,0x8e844da05d6d625d1e47583a9c8934093c9711e8966c887453643da2981f96431a0d5027a0d38361a6a6096836503b40eb2e0dd12cd9c3c6603c5e03c5603c4e,0xd12fe14e844d8fb174227d063ac])
def n16d3_1:=F Wd 482 (Y n16w 498 512 [0x3eb07539c3dfa4264b3af3e2a02ceb4d8bbd9d67b0746bd9781d08e3454a11ae812788d34092ff80492440902492231d1d73fca380e2e1d7fcb8bb418ba156,0x188b303f2ce1f878a13341bf3e1b23955e0d210bda0d0e49fa0d2130eebcf879d4fb0d2532170687246d147443d11675875f6fd7be6edea76ee987044170b8e,0x18ba4d25a05d0a2f451d21b4220ba824226f57b662eb6b84417479d03a13ae8a6ce78af31d34220bad5e074272d12509a7449936133e8b5641264d87074fbd24,0x1348450e834844f68db6349ad07243cfa4a6])
def n16d3_2:=F Wd 482 (Y n16w 498 512 [0x60e6ba96ca741d8635dce4b3646cf06c86cb7acf529c650ad34322bbcb3d1f1ac39e2c8ca7d12cd9c364365bee72fb94a70d61786caef0e62b372a3d06ca516,0x6383b7b5c6b052731d9b6c77348db634d9d1b6c69a1a0fd32b41facf42c0d1a4c0f1780d9039207e0752cb0fee73ee4509152857ba0fe7bb0fd0953c68b7a5ce,0x6d3bc2d5aa5967966e724a94ec9352d26d82ea0386071701ea58079e6583a80e7de8966ce220bac1d40715e1105d3c74220ba7868a6cbaf4220ba7246db1a6fe,0xde30e03da706a36eddb76ddbb56170])
def n16d3_3:=F Wd 482 (Y n16w 498 512 [0x1f514d99d68a6ccaf445981f966e629c99368364113663a9cc51d437454450cd17fd1289781f62e02fea03a25e9305bad9c96c9d78ce170092e3bf355b79dc3a1,0x1ca735e4bdf1b1f9660fce33653c5ecf5ef97b7b1dbd86de9b181e833394f05b29e07653b76ca76dd9cddbe66df2f6f4d8c2ecf79dc077ac0774c3e53b56c3b8e,0x7bda584beae097161dadbe8ea794eeb])
def n16d3:=((n16d3_0 ++ n16d3_1) ++ (n16d3_2 ++ n16d3_3))
def n16x3:=(I 128 (I 64 (B n16d3_0) (B n16d3_1)) (I 64 (B n16d3_2) (B n16d3_3)))
def n16d4_0:=F Wd 482 (Y n16w 498 512 [0x59ca6c8531d6536419c06f01c5d0e5366994d903f3f9f19f103fce39ca3a0a7bb06fce1f9c73970368a6c8531d60e2e83d4a30e7a1356c127881009a0fd67016,0x101d4070e0fb1fd00e85f7b074257c1d0bc760e85c983a18260e876bc1d0eaf83a142f0742b5e5dc7403a1cbe0e846db07dfd08ab60e8449811a3c739d301f453,0x6a5910e54a16f6c3a94152a01806b434ca942dad952873e54a109ca942040568a6ca04e8bb98eb07d8fea03b113731f63ee2fb17f403a9a601d02c075e4])
def n16d4_1:=F Wd 482 (Y n16w 498 512 [0x70fd25361fa496c393bf3e8270ff7e39d57c359c0d04a17869bf83cef48cb6ae68069b381519f80f75b54ce0a898c07badaa0482a2ae0a86be5f0e4a18e05e,0x1df6d8f7a7cecea766ca0d27720cade9b91a66934d9d87e993b0fd07a15fec3f484c3f03f407e353e1fa5c6c3f4b7d86cece4efcfa03fb90656fee473e1fa5ae,0xa26e3ec7f420dd1a8c8680cd1773642ee6381e5349587bb3b3dc7439a4d37f66f36fa7])
def n16d4_2:=F Wd 482 (Y n16w 498 512 [0xb2b25b3e221d14d14708345344dc1fd159f10f68be843ba29b2b2fa3e60de8a6c8531d067453d9f9fce18d14d90a63a0be8149aa05741aa04b433e870fd67076,0x7d08b345ade59715e8a63ac1c5f7693764ec5fd0e4bf12be51d65c55a2c94229d038ba112e8a63ac1c5d0e51d41328eb6bca3ad5c49a227d12f824f10208f453,0x6c7b7d7a4dc4c943950be3649432402453451c32d14e4acbc0dbb8edb89928724a19265425fc31d14d1370c3475f747d8e2fe038ba0bbc4f92e22ed17d08b745,0x1a3acb8db45d3b89f439e864834d1771b75235eeffa2776c9b7d7])
def n16d4_3:=F Wd 482 (Y n16w 498 512 [0x72aa26765d3ecfceed26c9ec1b7d7dbfafd07a9c84e51d41328eb6bca3ad5f3d670f4126bd9550c7b29e755f2f17f3e5c75a28e846fa298eb2a221ca876b1b6,0x709ea60eca697fb29a5c6c974c2e9f7167b3f3ba75eed26c9ec1b7d7dbfafd053b90f5390beebd9f2fe753ec8bf41ea5206a81eb0b097fb3dceb5bf5dece39,0xf776f89bf3f5dd441c2ee38b851ec182e6356f2ca3a05e51d48760e2e872efb6eef76f9fb4fbba8db8b34154b35329a6e6ca69b3b09ea65e])
def n16d4_4:=F Wd 482 (Y n16w 498 512 [0x1ca6993b29a5fec9661166829dc84b3109674cf9e39d4fb29e755d0b83f2a84cd172fb76edbc071742b5c51a17f12345650e5359f3d08e48da29aa10745354206,0x50983459239cbfa3afbc4fa12de8ecefc20e7e104cf8afa2c94254d07e550a3a28e8729acf94d04943445ef5943917bd359f3d08e49fa0eeb54ca69afb29a65e,0x60526a86ed1e8686dd1d7f426ad1d9dfbfa6e412ff08267d14ee6866d1d7ff2099746536ec9250c9229b394d91ca6cd329b21167b3f3e1e7c73e1fe71caaf147,0x6b3e394ff39d3453642a26e98eb071743abc53543868f43437e])
def n16d4_5:=F Wd 482 (Y n16w 498 512 [0xaa237451d0a2f451d0a1745677474284d1e847282d113e8503a29b2151374c75048a6cacf4239cbe91d8f9a28e84f7a2a26e98eb2ee3ee2fb17f43b5c53543c6,0x8a4d5131a29fa4a68ba4e893d14fd24b453f596dd90e542e4c91d14fd24345d39853a40a74b853ab60a7243d7bf2f6fa6c7eb0fd4e72a46b421314d948ed0293,0x3ea5317d92d9f03676c9d7bd96f412fe5239e870bc67f7f2915decf42b9d92cfc0fee42fbb792840fd77b3e7a94ab70e629b2b2fdce751e83f59d45a2fa14de8,0x9b2117becb1fac3f529c])
def n16d4_6:=F Wd 482 (Y n16w 498 512 [0x425fc6b0e4b3f2be53f75eca7ee6d94d04bf1646ca6b0bc3f41e85099e0fd07a1a61fa0f439d69a3c577b3acf45f42b1d0293545768a7e1e257cea7d14d9439,0x853921ebdf97b7d8edf61b7d363d9e837aca7f3ad94fe57b29d4853642ecb6e2cf67e7ee70fd4e725e936edd7bb35ee59d7e15235ef63b7d06f41e7ee42c98f6,0x6d22161683f3eb3cfa15fe8bb9fac3dfd0e1fa0f43442453f59f52c8573a25d36729dd614e6b097bf1b1f9fcba7303f2c853a40a74b853ab6])
def n16d4_7:=F Wd 482 (Y n16w 498 512 [0x3483f3e9b9a2e9303f3e9b7a2e9303f3eb3cfa16ce83f3e9ada2d2216ae8be85a7a2c942d2d1693764a168e8149aa33f41f9f4c9d14d5191a29aa617164a161e,0x565d273ad9749cc365d272bd9a4fc853640c6b573829351dd9a4d453653513d9bedbef70a77a8da7dbdb63d8a6fdb7c2dbedf6fb1dbe837a1ca69dbb2e9375e,0x77db6d8a767b7a75db77518c29e6f01f9a903df45aa46b03f2c853bce0a76fc14ec3829ecfcd7f01f9aee03f356c07e6a983638f67a0de14e83829cff01c99ee,0xdde6dddd6dddcedddc6dd])
def n16d4_8:=F Wd 482 (Y n16w 498 512 [0x18be85eda29b29eba2fa17a68bf4cc9e7a28e85e5a2a26e98e1513d60e2e85e3a2b3e2ebd14d90a89ba63ac1c5d0b920fe7b937f44ba6ce72b69dddf6dddee354,0xed9dc7f539ca3a866ca3a846cacee8ea0fb28ea0bb04913e1a62512f947502d947501d9474ffc31470a3fa7de8a6c8544dd31d64b67c31fb7b9ef412ff08257,0x3bdeb6f74c3eedab6d105fc28f4fc147dc4fd33075f789fa56594d9b9cbea4fb2c90b27c2c9526d9693764ac265f524d964a91ec1244f80e2fbb49bb2579307,0x1d4e])
def n16d4_9:=F Wd 482 (Y n16w 498 512 [0xeaf6e638b8566cb82b3ba3d2051e970a3d5b05c5edd6776ddb74792172db7717b7ebdf6199ddc16dc59d7bb75dbb8eddcf44eedbb6edb76fd7bf376fccc3fa1,0x3be6edf336eef76ee9f7759b7757b689bea76eea36ee936cf7f3bb53bb7bdbbd6ddbceddd36edbf6edbb0e147b5e0bba3dab051ed182ee89beeedc9f7c4dd137,0x62cf7749b67e776a59027670182b275875f4c485b760b6dc1eb])
def n16d4_10:=F Wd 482 (Y n16w 498 512 [0x985dcfc8f97731c5f29e5349514d90a63a05c536729b214c757314d95298d7e89f44bc51c28fea03a25d36704973d13f977db75235b2013dc660a789c174eca1,0xcba6cc53c66ca789d917bf06dfbdb7c4de2eeeecb185dcfcb394d9c06ca6cdf367836fdddbe25])
def n16d4:=(((n16d4_0 ++ n16d4_1) ++ (n16d4_2 ++ (n16d4_3 ++ n16d4_4))) ++ ((n16d4_5 ++ (n16d4_6 ++ n16d4_7)) ++ (n16d4_8 ++ (n16d4_9 ++ n16d4_10))))
def n16x4:=(I 320 (I 128 (I 64 (B n16d4_0) (B n16d4_1)) (I 64 (B n16d4_2) (I 64 (B n16d4_3) (B n16d4_4)))) (I 192 (I 64 (B n16d4_5) (I 64 (B n16d4_6) (B n16d4_7))) (I 64 (B n16d4_8) (I 64 (B n16d4_9) (B n16d4_10)))))
def n16d5_0:=F Wd 482 (Y n16w 498 512 [0x3147dd677a3fa0beb0817d79072e93d9f9f54cbe85a3b29facf9e8738e729fa09c64f4207ea924cba7789f421e864804cbe8455809a2e93d9f9f54ca6a99701e,0x42b3bdabef1a65f168eca7e14fd053deb3fbbf2910a7f4cf9e39c7394fd04e5f1ce8ed94fe86be53dec1bd502feefaddf1ddfa670be8242fd0d7cbe5f1156036,0x13f542bec3f5bf43435f0d6cd0d10bcaacf754cb82f455753bd4fa1a02b4567d082745dc7dd563fa10468acf851f759de8fe82fe1070fcfa])
def n16d5_1:=F Wd 482 (Y n16w 498 512 [0x3e7d6fd5c881fa2b81fa72530fd01fa103f546cec3f546c6c3f5bf43467ecaacfd01abf4207eb7e8699f0fd515db2ab3f406afd084e1faa4930fd6fd0d15705e,0x7d502da2e9354ca6a88585745d3a1a04741faa04347a1a2bb67a1a1bb03f41fa03f42dfd955e93d9c9d9abf3fb3f9ee407ea6780fd02c0fd5c869df49ee7277,0x31d0d77b59de82fa83e1cbe85dfb25df15ac39a2b3e8437a2d4a1a06b45d26a994fd67ca7e82433a29ee7e7d5031a29facf94fd04e535442f2faa13705f41f9,0x1acfa110e8be84a3841a2fa126e0fe])
def n16d5_2:=F Wd 482 (Y n16w 498 512 [0xa117e8bbc4f88105da2d6f7a115e8977c28fbc457d0d77a3ef6b3bd05f507c397d095f2fa177ecbe860992ef8ad62ad147dd1fd0893444fa10208f45a4434116,0xa0f675d5df4281d974efd7f4304cbe84d5b3afe84cbb3afe864997d096f675d5c4fa12becbe846980917d09470cb4593bb27d0e59286831d17d09370c345ac6f,0x313fbebab89fb5f77e9fb77e99b77e95905d3e40bea1f83d4e42e944b85f503c17d3ff0e75fd0beb65d3bcb57d7f4257cba50bcf65a4dec9434cbe8511b2fa1,0x6c9dfaf7bafdbdb9ededcb6f2d5e22b122bd7e])
def n16d5_3:=F Wd 482 (Y n16w 498 512 [0x1de9aa1af97d5083b2faa10365e2faa65c75a2d221a0e7451f747f4236d17d0e5f4341a68a24d89227c3afbe22bebdd3bba7dda9dd57a62776937697ddab64204,0x7d05f40b0bea43809ea109cbea883d97d670be8260984f77f5fadfa9cd02face17d04eaf84f550ddb2faa1b367adfa90ea1af65354926535455f2faa157613d,0x79faef6c1bd05f40b0bea4382fa9484bbfb27bbc5fa10977f64f77a6a817d6179f3d6fd0d02abf5bf439c7397d512db2faa24f613ddd3de22be7ebbdb06])
def n16d5_4:=F Wd 482 (Y n16w 498 512 [0x1d3ef721b7b5bdbc5fa10be9d782fa70ea65f417d0b73653546c6ca6a8cfd84f5519db2fa65ecbea985e5f4c1d97d05f42b8d92ef813ddd3dc5ef88ae2efacf97,0x3bbf4fdb27b40dbbf3fc82fa9c60bea6f82fa9ae0a7bf3f7a0585357204f77ebef521c17d47305f5290f514c17d44705f50fc1ea7217d42b05f4ffc17d3fb05,0xa1ce46d17d0d08ba2fa1a11345f43420e8be86840d17d0d07da2fa1a0f7451d651d0e5d3ee5d3dd567e77721b769364f60dbb5bdbebede2f7f5ef6c3bf64f6d7,0xdf])
def n16d5_5:=F Wd 482 (Y n16w 498 512 [0x394d5357ca6a86ed94d5157ca6a857d94d50d742e29a027a8684dd17d0d097a2fa1a12b45677474396937b25084bf12bd16b8b250d091a2fa1a11f45f434236,0x1439c9fa28e8725ef7918f74ed7414d5c84b3ded4ef6fdb7b58c8429a725329aa33f65f42cbd97d0b27653412ff74f78bf4214d6e5f8d33e5354576ca6829a109,0x6fa1a16345fc20e1f9f41d75713e86857d17d0d0ada2fa1a15745f43429e83f3e829fdc85a4dec9dfcfa1a1af14d05343428e8a6a997d0e7cbe8424a1a22d5df,0x6fa1a17345f4397d0d0b7a2faf2096b45f58412ce8])
def n16d5_6:=F Wd 482 (Y n16w 498 512 [0x229f4343768be8686cd17d0e5f4343568bebc8268d155fac2099f449de4fa1a49229fa0be86863d07e7d079f434ca7e14fc429fd33aaf16910d0c3a2c94342fe,0xd1f747f43b5c5f4343c68ac9e8729fa0ba7c6997c739d3451f7eb64deb3bd1fd0327a9c8e53f59f3d7e853bb29fa09cbea877dabc5f43438e8be86870d1749a0,0x72fa1094268ac9e8507a22d5df439d05a28fbacef47f417d6102faf20e5d26a997d0b47653f4117e873e53f413048be8687fd174e8687dd159f4397d0e73e68,0x6b3e8729fa0977c73a3b45f4344668be8688ad17d0d113a2fa1a22345d286997d0e7])
def n16d5_7:=F Wd 482 (Y n16w 498 512 [0xeeab3f3eb29fa05e53f573974fbb53bb49bb277ebdee9f7ba4db9abf3bda9ded26f697ded5b6f64feefd3f20f5390bea1182fa83e0be9ff8729fa2be53f4e409,0xefd45f0878aef67cf439d5b87314fd05f434ca7e82fa1cea3d17d0d139a29fa0be86899d17d0d12fa29faa257453f4174f8d127a2fa148e8be8521a3c195e253,0x37d0d155a29faa2a745f434cbe873aa345f1cea7d17d0d32fa1cea6d117bd56cfa0aafd4a470fd01fa1a65567e825fec9d5e22b35675fa])
def n16d5_8:=F Wd 482 (Y n16w 498 512 [0xb932fa1746c974fc0fcfa0a7f7216937b277f3e8425f895e997d0b2365f4385e5f42b9d9e2fa1a2cb45f43457e8ba4f67e7d00a7d0d15da2fa1a2b345f43455e,0xef6cbb7b49bda5f7b56dbd93fbbf4fc82ef4fee42fc7f04bbf290bea3582fa8be0f5390bea1182fa83e0be9ff8722fd0bf3653f412ff717e84af97c5d7b29fa,0x1bb2c7baacfcfaca7e81794fc29fab9ca7ea5392e9ee5d67c2e9f76a764f77a6ceed26ec9dfaf7ba7deecb6f167bdd26dcd5f9ded4ef4eb])
def n16d5_9:=F Wd 482 (Y n16w 498 512 [0x1a3374592868ccd14fd613df42cbd14fd613df42c9d17d0d191a2fa1a61714fd653f42bfd17d0e5f4345ce8a7eb29fa15c68974ff29b2117bf832bc457174fd67,0x1f3e9c997d0ba365f42e2d97d0b875229faca7e85b9a29facba7d0b6f453f594fd0b6745d26a8d8d14fd35f4625f4397d095da3a2e93d9f9f41e7d0d19fa2d221,0x2a3582fa8b60bea2b834fa8a60bea2782fa8860f5aba5fd4e42fa84e0bea0d82e944b85f503c39749ee59fa2be5f42f8d974e85efb2fa176eca7e82e9f175ec3,0xdfa2eddfa26ddf9fe417d4b305d27bf3eae42d229060b2547b05f])
def n16d5_10:=F Wd 482 (Y n16w 498 512 [0x1d26dedd7bdcfedecd7bdcdedea46bdede76f6e7b7b72dbdb7eded936f6c3b7b5fdbfae97ded6b7efaeae27ed7ddfa86ddfa76ddfa56ddfa4eddfa3eddfa36434,0x1aaea46bddd390db27bbd367774dfb6ef0f6f74d26c9ed2fb27b5cdba756dbbc0dbdd32774ea9b7d2da77bbedbddeedeef36f775b7bb9dbddc6deea36f167bcb,0x1ba4c29d4ecfcfab9c3f514d94fd44761fa9ce4bacf875f4eeefb6eef76ef1f69f7751b774fb8a4f774e936f49f9df7f2b27b53b])
def n16d5_11:=F Wd 482 (Y n16w 498 512 [0x422f7f5efcbdbf2b6fc5dbebb6fa6c7ba775ee9e7f6e9cd7b96af8d8fcf853fa2e594fd4eb653f538d94fd4df653f536d94fd4cf653f530d94fd4b3653f52bd4,0x1acfa17ae8bebc82f3d147dd1fd0bc74564f42ebd147dd677a3fa0bf8417247832bc4ba7774fb1498557a4fc853a90a6c853a40a74b853ae60a756c14e4853aa6,0x3d7dfb195e22bebddeab89fddfa665e4cacfa94e564f50fd8c9ea73955c4fa0bebc84be564f4ffc3147dcb64deb3bd1fd05f5840bebc82578])
def n16d5_12:=F Wd 482 (Y n16w 498 512 [0x558e2fbb98d5bdbb95d58dbb94d27c2b27d3f05fa5e0bf4ac17e8796564f538d9593d4db651f759de8fe81797d4a364bbe1d9dbf672bc4bfbbf4dcb099475e41,0x1dd44dd31c2ee38b8564a40b94dbac9243d6c9bb92dbb91dbb8fdbb8edbb8ddbb8cdbb89db8bdfbd95e22b8bbbdd9667759c06ddb9edf5e277ddcaf12ef5107dd,0x34d9ca63a89759fcba7dda964027bba6c87776e4fbe25])
def n16d5:=(((n16d5_0 ++ (n16d5_1 ++ n16d5_2)) ++ (n16d5_3 ++ (n16d5_4 ++ n16d5_5))) ++ ((n16d5_6 ++ (n16d5_7 ++ n16d5_8)) ++ ((n16d5_9 ++ n16d5_10) ++ (n16d5_11 ++ n16d5_12))))
def n16x5:=(I 384 (I 192 (I 64 (B n16d5_0) (I 64 (B n16d5_1) (B n16d5_2))) (I 64 (B n16d5_3) (I 64 (B n16d5_4) (B n16d5_5)))) (I 192 (I 64 (B n16d5_6) (I 64 (B n16d5_7) (B n16d5_8))) (I 128 (I 64 (B n16d5_9) (B n16d5_10)) (I 64 (B n16d5_11) (B n16d5_12)))))
def n16d6_0:=F Wd 482 (Y n16w 498 512 [0x142040368ac9e8729fa0ba7d0d32fa10be8699f2fa109cf4349265f43435f2fa1a2d797d085f43402013453f4174aba7fbdfb5d0d32fa1a15f65f5bbe8699701e,0x1540ce8a7e82fa1a05f453f540ae8f43407e8aacfd0529cd5fa1a02f4564f4394fd05d3fba7e86997f77d085f1a67cbe84272f8d0d7cbe345af2faddf434cbe5f,0x2397d095f2fa179ecbe85c9974ef2ca7c4bfbdfb5d085f4257a65f4217d0d20997d0eaf97d085f4349265f4217d0d0af80917d0e5f42b58ab45f42b5873453f,0x6fdafbbf3ec82fa0585f5e40be897])
def n16d6_1:=F Wd 482 (Y n16w 498 512 [0x397d6efa1a36365f54676cbe82fa10beb77d0d33e5f417d084e5f548265f54d5f2faa1bb65f5bbe86924cbeb77d0d0d7cbc5d3bebef2d5e22bebddeab89f4204,0x4a7e86aaed677addf507c217d095c2fa177ea65f439f2fa109cbe869045ae09eee9ee5abc457cfd77b60dfbbf6beefd0320be81617d487013dde5df5bbe81634,0x26bc5f43428e8be86850d14d053de5fef7ed74217d0b92997d085f434cf97d0d15db2fa109cbe869abe5f434376cbe86857d97d0d0d742e2fa1a13744bbfbc4,0x1be84af4cbe86904])
def n16d6_2:=F Wd 482 (Y n16w 498 512 [0x409ca79755dd3e8686ed1593d0e53f404eae9fa1a65f434576cbe8686ed248a7e829fa1a2af1593d0e53f404f7d0d32fa1a36315f453f404e53e25574fd0d0d7,0xdf43441e8ac9e8729fa0ba7d0d32fa10be8699f2fa1098245f4343f68be86874d1593d0e53f41eb564e53faca7aaed2feb74a7f5391a65f439f2fa109d5e29fa,0x3e842fa12bd33c53f404e53cbaaee9f4345768be868a9d1e869955fa1ce398be86893d14fd613abc4bbd3f417d02c72fa12be5f42e4098be873a3b45f4344268,0x1a7e825dfd9394f8955d3])
def n16d6_3:=F Wd 482 (Y n16w 498 512 [0xfa0ba55d3fdefdae868d8d17d0b47453f414fd0d19fa2fa165e8be8593a2fa15c68a7eb25df08bdc9d5e22b8b5777a7bd67d05f40b0bea52397d095f2fa17267,0x217d4a43d45305f511c17d43f07a9c85f50ac17d42305f507c17d12e17d3ff05f4fec394fd04b5774fa12be5f42ebd94fd013df42e4a45f42dcd17d0b6f453,0x36937b4bef6b9b7b5bdbdac6ded5f6f6adb7b277b54dfb27bf6beefd3f20bea7382fa9c60bea6f82fa9b60a7e816155d3f57217d7902fa90e0bea3f82fa8e6])
def n16d6_4:=F Wd 482 (Y n16w 498 512 [0xd567e7c29fdaeb29fa05e53f57384f74eee9f7749eed4eed26ec9dc5efebdfa5b7ebef8974ef74fb8a77974f7ba4dbd29cd5f9ded4ef721b7acef6fdb789f434,0x347096af12b26eb3ba3f8564fb5d6564f40bcbeb0997d79062b27a12bc564f42e48ba4c3c195cb578977bc8c7b])
def n16d6:=((n16d6_0 ++ n16d6_1) ++ (n16d6_2 ++ (n16d6_3 ++ n16d6_4)))
def n16x6:=(I 128 (I 64 (B n16d6_0) (B n16d6_1)) (I 64 (B n16d6_2) (I 64 (B n16d6_3) (B n16d6_4))))
def n16d7:=F Wd 482 (Y n16w 498 512 [0x68aed17d084c5f4348245f434d5e2fa1a1bb45f4349245f4342be8be8686bc5f43442e2fa1a2d717d05f434cbc5f4397d0d00917d0d00da2fa1a01345f43401e,0x3593d0c53f584eae5abc4bbdd3bd3fddfb5d05f40b1cbe84af97d0b92917d0d1b1a2fa1cbe8699e2fa1])
def n16x7:=(B n16d7)
def n16d8:=F Wd 482 (Y n16w 498 512 [0xdf434])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 9:=by
  have f1:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 0) rfl rfl
  have q1:L n16T 1 n16d1:=(f1 n16d1 (U 2 512 []) (by decide +kernel))
  have e1:15 = n16d1.length:=by decide +kernel
  have f2:=S n16cfg (nx:=n16x1) q1 e1 rfl
  have q2:L n16T 2 n16d2:=(f2 n16d2 (U 512 56 [0x1379b4d65d2a994c26d2f984da653199cb2552e94cae6f3498cc25b2c9a4d26d379acde6d36]) (by decide +kernel))
  have e2:48 = n16d2.length:=by decide +kernel
  have f3:=S n16cfg (nx:=n16x2) q2 e2 rfl
  have q3:L n16T 3 n16d3:=(A (A (f3 n16d3_0 (U 512 56 [0x4e673384fcd54d37a128aa736a755a6958954a65b545329aa930a8a9a932998d128732a04f674939f4be7d392855a5d3396cce595895d5e5534]) (by decide +kernel)) (f3 n16d3_1 (U 512 56 [0xa25299cceaa27e73379c27e9b4f9b52e988140d1e8ace9fcfa754839d3a5f2f]) (by decide +kernel))) (A (f3 n16d3_2 (U 512 56 [0xa91c12753a150e8746a0caa829249cea7540a24f27755425168f3f9fd1cdb48]) (by decide +kernel)) (f3 n16d3_3 (U 512 56 [0x9a4ceb12eaa54d4d515353ea14fa724e5956]) (by decide +kernel))))
  have e3:245 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4:L n16T 4 n16d4:=(A (A (A (f4 n16d4_0 (U 1024 51 [0xa24e1732d8bc2d9362d5355988c4d1994c1324bd311a87585d2e1d5317b0261cd330a8504c850140821cc501cc6d1412c83213279ff829e3794145bd714adc3,0x1d92f4be2adf07a8a67a417771f20541727c9f7c5dd27c171fd374e4157c0b6775d97709f27dda764a42f8ab76cbd765d6281353049f66d37009844d8b02bd37,0x4310a348d2348846fd724bd398100180a034e8aa2aca64e5f17c89f]) (by decide +kernel)) (f4 n16d4_1 (U 1024 51 [0xc7694cb528c76913b50d8f4ed426388c2108e624cb6193e3b9121948a4f4414ed3d5e88a4f08220882208891d93c1ed3c320c8324a74f13b4fd401ed22458ee,0xa6204812a8906f49250552298816f9c32493e188a62495117092541c34adc52308454c73205c42314f1cd3d521c14f5c02494e70cce531a4694ce5114b32d4c,0xaa4614745449299421c0701c076188a60549f27c1727ca7745210b1cc744d27354473032551ca4fd547253f461c82495318dc2710812493e2494551862204a6,0x188a60549f27c1727c9f5586353d305560b84c754b9435207953d4d54d294b54a29a0a1894a298a65254c]) (by decide +kernel))) (A (f4 n16d4_2 (U 1024 51 [0x935860181c937a89f4d5a15815f7cd5f5c1715782a1a95e7b1ed1355d0b4797f075188735707356e0e844782a205818267408421084210d2099585655755dc3,0xaf30171300d25c1f35bd160b56e659685a96d1fc271fd6c1fd6b1fc7f5a600820b61fc7e5a5365f9801fd68589e3]) (by decide +kernel)) (A (f4 n16d4_3 (U 512 56 [0x54abafb74c15f42a9385a886c418887c6c499fa09046d3b5e306792f97e7a82c1962efacbc5db5978c1dd4b04153a970581bddef037420cec2ab1532985ac1,0x14556bfdf66f6c3ea8a6f6b]) (by decide +kernel)) (f4 n16d4_4 (U 1024 51 [0x17281f52102f5a095008701c0532058a154712058a1a98a6203142c8e6208e61c64244642046d1c5b81a8551c4816e8641b46d1902661db125c8e0bd6861585,0x13466873669f8849981f9f7185f41f9f618598279e8098120503364ddf50d901d6191e0755098c6458d645906309e]) (by decide +kernel))))) (A (A (f4 n16d4_5 (U 1024 51 [0x1a91bdaa6a4256918633a0a099a3824ca8282d824cc31e0a81a057d88368866069d31d5a0290a4278a005cbd67c00674002809f3019f5899e27de324d9f67415,0x631af6dda96adb0628711518516dae70db609d856d5b07b4276d1ed0501d1b86d6b1ab1c9b31b5b01cdae6bc5b6b46d1b5ab1cc546b46d6a92b]) (by decide +kernel)) (A (f4 n16d4_6 (U 1024 51 [0x2f6bdfb6a82a6b9fb7e9f81b5ef205ee5e1ed20de00742d6c86d761d36e06a1cdb825db16b1a8715775dd766d9b770d766d1b5075756cc7261c816c9b00a86a,0x1c162dc769dc6241bd639c05e97970c1d0748184c946f0736c21b20588860816ee171b6161ce1523da98408e1cc810be1317212172118420f8398d835fd7f1b9,0x214625c2206130057a5e58f]) (by decide +kernel)) (f4 n16d4_7 (U 1024 51 [0xb02c0b02c0b11734884735a672c842115a0982f73826098d23483234826299ba098846e426099172102c09914459a32509525614]) (by decide +kernel)))) (A (f4 n16d4_8 (U 1024 51 [0x17b7d89f279f41857157ddd18dd62f5dc6489f280a02f5db008011c1d86687527dd727dd87bc9e05ca4755a1005d52fdd3749d2689e63b9c36f826871cf0b02c,0x5fc622ca015fa0027de1001ff5f493780d6000d677995358d6354d57e463055de004d57e593358d60b42d0b597279607ddf8]) (by decide +kernel)) (A (f4 n16d4_9 (U 1024 51 [0x1d527c936789358c15674931c02a008022e4701c02d84c761c02a27ca0828630b4011c00084e1283e0c60c277ac2709d7c7f8272820a2820978981602082c607,0x15278a55846227c9e004172c817054a02809f27817054b905463055e527c1527de36509f280a027de30549f0549f681d759d6567cbf671d4661d25cc9f5999f,0x7bc2a1d9e01c02a169ed27de527ca027de427de705c1505c1527ca005cb72dc171889e18863298170549f279e61880118c17]) (by decide +kernel)) (f4 n16d4_10 (U 1024 51 [0x15b855315741a18caa28d4a18d4a584622a8a64e49324d6424caa4e5692a515299f9191487e92e8686f1d47727ca47c49f7c89f759f0008017b92c7602734870,0x1d4641d618556161dc6a57a1d5521454520480754ae0d1c4534aa1b645fb1d8757f61d068711a93386d5783c6f0a94f4ca16570751d94f641fa]) (by decide +kernel))))))
  have e4:677 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5:L n16T 5 n16d5:=(A (A (A (f5 n16d5_0 (U 1024 51 [0x19bc41e2052f06ad30a2df1b45aa5c19a6cc54b87da1001a312c052570985b02de41f82579d2a399de065e64addc7947f069c7065cd09b260bc65c4c3608229,0x3a1e30a0280272807e280092807b1c12fdcb7506b792288a2812ed976d1f4a0ddc7d3581ad60d535427d740b1f75209f5709b250bef812c6509af71888606aee,0x131248504c86a118020085011846141320781d14002008ba4cc5026c50140501405013c4f1404f1a87e1907f13c4f27d2d30cc3278a0280a0028a0e2b89280a0,0x1e141374d47013c0e010504e001005304d04f4d4501404f0781405033074ba0bd3c1407da144f26c500d932098208a8e14c4264385014050208504c08214050,0x5013c5013c5014050140501406a070814d87314050140504c8504d090140504f8504dc6a0bedb2046420401004500bc2f1413d06ad40741e141324eec20741d,0x3880978d27c11278a027f45280501d07404c274f470068ba2e85009d334f07d27f7b1f450140273585014050140121d06419000000d5354e14d865c502214138,0x150000005f43ec01705d412c0b051cb62c0b0514b05115d2c1592c015558b005c1705d5056c704e8501404f140501413e1413b1a87427d391f87e1f89e0487e,0x9f27d4e0589f0549e09c7d1f49fd10a027c9fec74627ca02c1422d953529405694d524b62d94c05557561552c0b627d5153c9f5715227d565201727cb05195e,0x360d8320c8411044110564080d109c2b42c840c832598320c88458562429640c96558d6742c32599605a0d21c07057c190689e50c9f55c9e560b627cb65514b,0x230d97709832858381941f5ac2308d755bc2308d735b97218c410c884195775d1780c8415b56c5a9765c5700c8320c8320c8320c8320d8360d8360d8360d836,0xc832640635a87b5a87b5e57a104260c83209884210650988e238310c4db0c4410c832]) (by decide +kernel)) (A (f5 n16d5_1 (U 1024 51 [0x17d29d7e18d8032d6e67462228845b48a32c632286318d9c228631ec6329cc6318a718cc60d8841058918c2616d6b2117c0c84163c632116b5ec321044163863,0x19e1ed8318c631d81d0741d074760741db8ab30757018c4165431b857018c4164c24b80325f579228ce688a6a1001a3d6d5b88a2288418c636848a18c7b18c62,0x92204816901ab4c2f20428b95715c87b5f1841ec841ec7b68c7b61c6318c796147661881205814a6e4ad18d2317b6097267c79b8c7b211711ec8c1ec7b1ec7b,0x3210441449774286546af418992104325d441608320c86510032105960d97412449644491257f606f50c4490c46318d1c5d2f40d8630d8015cd7318d855e87b,0x11a098310c4361048418d88c3b2d0d84166863605210d8416642c5d5941059661041104320c88421084210843a484210e9104e93a4320c88464832c04320c90a,0x84c8c84660842106565d9166c320c832210845a5a05f986098260984110431c38310c5770c84119426bd4620c826449124491265d124497d6146218d1a46826,0x6218d1e0c424984365e0ee3b99b3b86318c636318b18c620c4a6298ee0c4aa0c72d18c4943178628622991b2102665f240bef612c3265841104846508421084,0x1136c0da07f1744daf197166baceb46d51e02f6b681a0a86098310983111802197156b321caf200bf0c0bc260c4260c517258e909c5108d1e4782f4791e0bc2f,0x5a6e5bae8c0e1a9b81f84d1b1b70087e12b7627c4d40b7027b4bceca0237398c47e135b36d37f0990a09865c7c2fc2c2f6c879b5acb0bdb118a87]) (by decide +kernel)) (f5 n16d5_2 (U 1024 51 [0x339714271fb3b069c809c7e1fe301d140701bf281be280a0281bd28390278a02839d27ca028001280272807e094072800270767da4016edbc399e23c1e60d036,0x6a1fdc51a86a1f8330cc3313433509c92d01a06825e389e09425e789f094250381a0342528025d1c251a87fdc070505c62d0b4711cad9b6a038270686addb4c,0x247504a1d000180dd000d040501405014044f74cf213d024084f73c4f09d0109c7f13d0140501405d33c84f4090213dce400274042709c4f72c001d07e1906a,0xe377c173ca5e3be593de5e0665e92e4c0664c0664b0541f001e63bcc076c74000ef125d63bdd576516374dd769d73bc2d0b75670c4912449375da000d00b426,0x250947d0947e3d0da36905368da21c8709c273c827d200805cf20273d7140700036000000980005c1f000f23a0d907de138de09dc3d07c029dddd1f8271f80c,0x2d0035271cd9410d93676f3bc273bcef2148509c270fc154036e3bc33054ef09f6e064ef09d00db8fbd54333c0efecb600675f067613cf38d7f601f87e068fd,0x10441770ef1f87e418dd37441778ef000dd]) (by decide +kernel)))) (A (f5 n16d5_3 (U 1024 51 [0xe6398152f01505425e88e32f02509425097481f87e3c8f2379073c9df00000d4dc80400e084ad2b4ad09c270000009c27384e1421080400e09cef0000009c27,0x333aceb0cf492d8b638ce3e88e605cb605c17094b6094250940ae88170b02c0400e3c8270000009c27581e30400e374d1374a109c270000009c27e88152f0bc,0x15058ee3b9e53bcee79cdd374ee3b9e63bcee000003002709cc0300153000007c7e0cd004012a3c900401000cc7e0cceb3ac27404eb401bb3c900403ae0ccf2,0xda7c1f1368443690f36436860238483843c2f0816b08dee84c380bc4c3601a5a81a8aa297b49e50c9e279e97a8150549e0589e09c7e1f8252809ed28a07a1eb,0x380683831cc4004023102f0e43932227288c8322267e0a27e62231ccc1f5fb881f07de1f310c80ecd906a0c818467d07d7e4da36607825f27d5f63681f08cda,0x5a4c2008101a834021a85a1685f17c5a7f9fd800538105a7fc35805ff0d6030669e0d402868020d4021f4a219c6719c67068677e4ce7e0ce5b4c85b8c87e838,0x20c4c5ed1187323c1a840647c60a80c6d1b6111b46d2081e83c021604419d700e20286420baa01ad45a17c5f1685a1105f1103517c5b8083517a020d45f06414,0x68822088282c1a]) (by decide +kernel)) (A (f5 n16d5_4 (U 1024 51 [0x6d1aa110681a2088219c678309282c925c4825c88283932845ee821ff83c380e07306c010081b0bc1bad45820a041685314c581605383c8214c021a88220a04,0x2170d9fc08d7312a151284a008021281b12aea12a140d4351284a008021281b1ac44110460d45f1ac6b008021ae12848461906a1a8821a846816002084d1346d,0x2080bcd807cda08c4a0fc440fc4310c351003e86835008da08cda110da369f581cda43c233a42208c3519c3b08c1c86606288231b036160351b06c008021b217,0x360d8d9365f7828d9438580d4531605814c57864360d8d9365f6824d9438d9c60678542319e1407c23c3e1d07e1c0d40207e1d0d9ef08c260830f0b10f86d75,0x65104415ddfa83862194651950a20ca219c3519c3519c670d43508c350e8a219df9830341102636c65194327e20b110db288671104672e211184611823364d9,0xa05121e7d0a089ca07cc02894a07c8a02b0a0278a027ca0000020040009ca01f8a001c7d2882c19c2c7ee101121b110230d83885e11c60204397710426194a6,0x22c8ae2d0080f08c0208c028a81f8a50908c0208c3b009e8515468a223890ac4ccac8807d7107d1f622282262800200a2500a1f280ad]) (by decide +kernel)) (f5 n16d5_5 (Y n16h 297 1024 [0xc0b6b6f3a944c5f5e1d69ffc793cf44a2590f3cfe69928f45f72bc10419d9dc19d0190ef9812734b9244a8e44832362a50871e71641917562a10e1daf1af10d,0x1431ad4dd9b71d975d1acc42905e639acdb374dd367d37598284a4e38fd6fad72c224ecdbb269acb262a3399b66e3aa9b8cb1dd4d959b3e3d758f58e3b2ca77b,0x1bee8f28ee5ea66336cc8e66633719d1bdbd238a9ba6cf3ed3a4b3238e3666f4aded4d48e6d48dabee34859165897db13510fe7f286b68cc6d498e4ea4717259,0x301fa70b3f2bd7834907a6c919b8fa66c259b66d9b66e3999b8d6c380bc3b7b3c05d9b765371edb765371e5659b71bd662146d61d9ece9b2d3610ad365b36ec,0x135b6b50ae924d6edc8f471d67d694a12d6dc4edca94bb7ac8948b567d6d3bdc71c8b71225235c199068fe90ee4b28620cc8147f485443e7510148a0ed1968c5b,0x170caee18e1873be500fd4906f15a73c934955c1b83069178a228ddc1b0106c02ec84fe67f5b8933e7]) (by decide +kernel))))) (A (A (f5 n16d5_6 (U 1024 51 [0x65b9c6208e50196e61897c94633235ee2364f9488d23656236530bc811e02f0bc6fae02f5ee507ba551e254004de08ee80ec848b82f7564d2544108041ba42d,0x5a050141685a9242709e5c0525b04a5d43c2675a582549510441438952549543c26051dc95c411042645def18c2007c28005177bc634641f0640008c839450a,0x280a0c611f6860084802c009880b12660c1b050be6008aff3681f3d4f51f87e3d47e4acf23d4f53ca5e000000340f3b0ec05c0007c9e09e5b974000485a1685a,0x14998dbd9947e2807e283512782727f9f27c2727b4e0978f09c03280041f88799b50dd027069f29934fdac7d09f7c1f48599ac5b481a06ad509c8707264,0x26b9b66c6f8a09bca02789f27c9e01ca009c7d1f4270066f9a9f39b8070000002269214000642721d1399cda07f17088274fc1e06e670782709e680781304888,0x9e0289e9d81adfb321d1f49d07d27b7d1f41ad64271d00c1f7530982f07efa06aef09c1c9d81ab5ab90bc5309c529d0a4a1cb94a1b39cc1906a729c41a7a54a,0x2719f81a06b7f09c199f81b0cc6d1b50d3a000064e805ce807e7a07a790ec859e02714a78064030714b2789e2809e281bf9d4092833727b91278271f87e]) (by decide +kernel)) (A (f5 n16d5_7 (U 1024 51 [0xc5004c40bc2be48027e6870ef7d00a86df0b933e85dec6329c01312840036d0b777d8df5a008721f51d3c872208721c87d374bab400d14c6294c4d007d0bf2f,0xc7310c4a102d0b42d0b7a1de02d06c2d7da833188521485e7f6b21486214b7331fba2051e6c62004c4e54637eb94314a52946218862e4cb31887a18862188c6,0x621886218bbc2cc621e8623307da23b70bc2f1302fed08b3309614451258515867f3102f3102f0ac2b06c2b0ac2b314c57e4ce0ec3b0783b0ec3b318a725495,0x28e0a01fc640108a8e06425328c43128ca29b5e876da2c19064c4a242709fa0db0270641918e4433bc028e441f7be5f4c7294c429bbd18d7d7e8a531ca529483,0x330481207a9516a980669b1b4280c4260804c180280902218460a4c28a5129a481b0686f004280741e1bc00068b9000267f063125fc18ca4124000a001c6801,0x53a9e00a685905033a8c33a7c120501eb046d1b4120781d1a81d164277fc19a82a20a2a5abc1e7f85a076a1b07710641da91fda584fa744fa7014052ae07812,0x5b1685b16c5aac8260985a170260a05c808190502816eb10887316934a6aa7aa473068011a9ff16a4fa645a17428a985a16aa81682816c5bac2921cc5aa5a9a,0x2a90681ae8c0e1a819168140502716a72a805a16aa816aa21681d16aa1a76a3a7c1d0101b06e2ba801405203a942709c190669ca7e9b07695a92021785a17428,0x1074141ac1d074148d01d076aa816ab050330741d0cc000500005012070140641d0523f074800501e0527807604a9c120501edc4120481e078120745a4d6a3,0x2807f1a]) (by decide +kernel)) (f5 n16d5_8 (U 1024 51 [0x1a0bf31048000701e8d40115026cb06209b121971b00423c24010ec1d0b4260906208afd02412adab7048001a81ead41aa781d0529b07400ab2ac0b3000cc00,0x8881ec509f5021c8705012d30050681e1b4271481d1e6ba06e670bf421b6ba2206d1b6c41b46d222aa7173f1babb1b42714a06ae4130481e09c27cc8000001c,0x19dd5c7de41d0747809c781e02f1e02709c8b22c8b09c000002709d82af46f8235e190641901304898190640782714050000000741ea7ebb0480006c1e0641e,0x2bf1e87a188620741e1e0780041b0bc27e945ab060ddc40fe8c1d0786f0340106c0fdfc2800a0cb59c8df802b54271906426064b50271d8760741c09c0106ed3,0x2d0b46d21a09b486d1b414074140481d09f742148523c8f842d809fa90741e1bc00a801daf85209e0fea079b100106fa71da50af60ee981e0781e1e4791e41e,0x2c01e02706c2f06c2f09c270ac2b06c270641960c1909c1ba8ba80667e0a3b30a01e0781e07a0c2483b0ec1d1d8950741d07495936bc1cc1b06ed3a5c1d70f7a,0x7882078204811bc2f1e2caa66c7a4ec822c8bed88bb24010042f1e02f0682fed42706a2ca97b3072c30741e8d881aea11ebc1e076dda8c700cc8f2585114562,0x1a9b3e2c1bc01b22a6f15851cc7906c1a4dada6c02ff10766160e1e4731e651b19afb647920e92b407a1ebc31ead71886223c1ab6064ee184b1a37]) (by decide +kernel)))) (A (A (f5 n16d5_9 (Y n16h 297 1024 [0x3e34ddbd2937f166e79ebdaf694d66d20d1107d1005f1329563d10c1953c311111e5510dc0b8171d245bd88eccbc98f9163fc7a408f8e288a7531389a9ef1a,0x16ee2f54aa797551bd3499842575546c48edcb136d51ea47333353535211b523aaea6ae0c16459f36166dd987ad7998cc92dd37adda53ac98f3ea8aa99bb7f2a,0x3c4baa6464358fae7a3aa9909d4ca646ddbd3299e654c6f4d2c7573509d6866de8430c9932219264c9b7ea6e32e65bac7399313241fec4d6595484aaa591d523,0x6ca3a8f5d63da1bac363d61b1c361b4d241e46ed84ddf52efebd758f286c986c7ac36386c369a615990aeca3ba985a653236ede994cf32a637a6959f575d714,0x1f9e25f6ef9999c485ee2712302edf89c4a69550c2f06ef78f181b286c377c41b0dd133754232f8a91bf861bbd69430dc2d06c377b4e6dc361ba366e1bbd285a,0x12efaf29220829a267e363784cc03cbf4306a37f86ac26982c7944a3853d787ff4cd64ced9e6955ecd7a575582406eedba5f76e32fabb8fd5cd0beae715e3d14,0x424c59be330fbb63996c862eb254015d7b3bebbd5]) (by decide +kernel)) (f5 n16d5_10 (Y n16h 297 1024 [0xd8909edf6c384cd2e27db0ab0774c7ee14bee900c7678eeb25618d47c35b497ac65630fdc05bed82b78cc7c3e3578681f718ac1a97c5ee40f5e7ce67f5bf9cfd,0xaf61177586a84155bfa4df94b9830ed955ceb6333061cb298f8758304ec6511ffc307cdc9e306b19347304ec3adc963fde49584356411f0e68adf94332b57b3,0x1592b0be7c8b25ba402cc76804031ca013a4ff581562b1f64e9a70bf5edbaf6df00a68bdc5acca97951702a5df40c5ca862ea94aad9975d2308bc2766b379574,0x1c32c661f9b825ce79b81d58c3ac61d630fcd3dd8d2d81534c39a61cd30e6986e7cd29792ce4b201659658e5cc71c71c71cfb4c160f55940abdc0201be01c85,0x60638e3c22f38fcdd956152bc7ab1ab17613234c1adebd2c8d2345e8bd1bf7209bd3532994f1c1deaec2994ca740562d0cb2c460b3803f7d05973261631963f7,0x18e3652c2a2f96a]) (by decide +kernel))) (A (f5 n16d5_11 (Y n16h 297 1024 [0x8996b3b627ce097b6dd23caf66277cd6d5194aec13bceb66c36f37955665dcaaee5337a607dca2a5b9d881f728a96f865e6f209bd36590c4e7d2e1779bc7eb2e,0x6d19cc4f6e05eb02e05e5739b7816e6e6ddcc4ecd43d750f50e3d43d438e37313b234d6348d321a3413136ee627614f52994e742994e81aceb6c4e3e8bdb72db,0x3dcd42569db789deb6b256f1c74db76feb69b6fb788db7110cd226443060176f1005c0bc46f57b703d9c0f6f6e0703a0eb4a7313db81eb0381e5f6f6e0703a0a,0xd94c71d0f5ad6bad966f74ebaf9bf0686ad5b5d6cb37ba638f7b6fbdb76f007bdb7dbc52f5b86b384a566d9bf37e0d0b5a959becb2cf5bbeb3bd596cdb8e376a,0x156ae74c2a9d2749d27465ac7ab166acb31da04b1c7e6fc18e3656c6eb2c2b74e2cb2952c26f37e0af6dd7b6ebdb75edbf82dfc13d7b6ebd9f66b658addf7b77,0xef8f2aac8f0da3c9eb025cb972e599ac297cdf834456c56357596596398dcb98e38e3b2cb2ca426b2c8abb68e38e38e39d2c65e2d900c7a9d20164e966f65e,0x2939040938499a4933588873e87c532cba4998491257490690ed24f961f2d240448ad490198c7f4b24cbe81272541ce5adb5b06f20d22f69da769c1a73ab60d,0x291241a449a0cf749384939a9271257489a933eb3c8d6e7f6851fd3d344f36196189340a049cad067971e6373a8ffe879c5ca03536cce4893369241a43b4844,0x85131b747262dadadf0719fe03e03e6c36c570f8b6ece944a0a728e14ca6e7d307a39d6932fdf489e6a616d6f9c6f2eca5fbafdff3f72271c314ea0e31918c,0xcb37180d80d80f4197ad9d930cccccf9d8cfb01b019de02ef992fb267c98018b7cd56e03e03e03]) (by decide +kernel)) (f5 n16d5_12 (U 1024 51 [0x4d134d5354d6cf06a1a8120485314e5d0505314c120485314e4a09c00048d604a5d1d027014009702754f541f4251f47d2789f27c9e0407d03c2509ca0d88a0,0x141fa4e0979c278132789e283632807c06ba9193b82e0b81f49ee6c7d883b71ac6b350741d074050141ac6b000004b0d41ac6b1d0131a86a1a86a1d01496c12,0x6b1fa21180dd2340134063054493b8ddd6c01343b91284a000001284a354d5000003cc7e03c0d3ccf318060000001806009c1feb485000275509e1f89e1f87e,0x7d27c7d89fbe69b68d9002cd22500556278a9e101500017000157487d893bb05d5605415054a905415718a9744a92a62f2f0a99ab642a6232a61eee8a9e00a9,0x3a4068194e9b606bc23bf6e3e4f9000001f87e0cc0f1f80d3e4f93e47e3bf3d3e4f905c150541505c173bc2774cf209cf23c8fee8a773bcfe3f81706228efe46,0x6b350191acd41d0000006b1afcb1afaa0785390c5306453138700481209c5314c53f2853ea24214c70f201a1c3c70681e908531a8701c3c66ab738b46f03bc5,0x6c1b0191242709c49124120486c1b06c1b0741d0000006c1b0d3cf86c1b1d8124491242709c4912419128000004a12860eac191800000060183cc180d0,0x3b0ec3bd64d4350de37c2d0b4d33b82d3765834c2d0b75c0b75a454d0343b90b42d104410b4dd0b42d95cd30b758370d034041214d3214d921427364d90646c,0x9e5609ee141827817278bc4e4bc2787d09c7d2789e4b78327a6de1c9e283992801755d582a5c92f3542a5d02f09e9ae6c70386e0b33279c2e049e98cbc2f32e,0x382280021f8251f8279d7419bc089bca0cd8a0997302799c27d9d27f9327b945678000800004001f8271f8279d12eefb401f4089b9c100735990a12872f27957,0x279eca027ca01f417060000580027f841f89f1f8279e4a027ca02800b7b09f27f8b27f831f89f1f8272780c278a0278a0279a727da827f9727b987a95ae1b87,0xd01d41a0681906470e907009e7a1c19e1c19f1c3a6064194efaf95427d78279d92ff1f420681a9cdb4f173a998751d73105c9f05c9e0609e27c9ee147e0947e,0x1004a14f0a1edca16b4a1ed07d7287d1f474190741a9b91c0741a86a1a83313470cfc6a1abcd1abaf0b02c1445114451144275a3ac0ac2b0ac2b0ac27340d1,0x6c9a3693c9f0fc46e95ff23c26d028f17c11d53e4f7cd1d7b8958756b875edbb50684b0681a6c5a168bc0ef3bd7ad5d57bbfeebbb70401]) (by decide +kernel))))))
  have e5:825 = n16d5.length:=by decide +kernel
  have f6:=S n16cfg (nx:=n16x5) q5 e5 rfl
  have q6:L n16T 6 n16d6:=(A (A (f6 n16d6_0 (G 1122 n16g (Y n16j 297 2048 [0x1248ef0d078047ed0e4a577a82e076f258e35d1893ad41e03d2302a34008370782c10d0176894a0fec1008ed272876e860b8d0cfda864a58d0d1fa871813220,0x13d08c2fedf2f4c5eee5f2cbcbcfb27052f039b9d27673906b9719f540fe4a960104a568082569243c116a1e48fd58d746a608043fe4111bb7dcc6e2343d0e4ad,0x99cceacd56499ca4673399cce85ec33948ce52a407f053080946a710286a473258f69b57cb1f8d38b1b612d488612f70cbcbcbdb097244e6e64e1258cd97d36c,0x20a0a822914be74f4f4f4e4c97373737327893a5cc1b9c853f253d3afa57834f89fa7f29ece9f5b9b9b055ce9d633930496a4c529149b12e523399ca4e6e652,0x125ebc263f0c8f2970cc572fcb94b3ea452bc0c183064d1266e792c49dae6e79e0ce0306d6969883def83f0183072c1836e4b3041833dcdce937b3541ae5c6dc5,0x5cde96d6e6e74db228a31ebb866bd09bd59bd50322c9b2c0c6c8c61305fc61375b09924d19b8dde3a6d8ffd18647dac7c46e1d8d1da248e321c61489bae64d5,0x692337480ea949958f5f864ec374d7a6d7be441c1cfaa13d5f548f4d4f5e7a57422ef3b0cbc88eaa5e0227c0e6e6d8e63098bc13993976cf4f4f4d920f5131,0x75fafd7d0fa86a1d3c547c9eaa8fc7f9dba286ee8ee9ebf5e6ee8656f6e65afd793f49f250d2849404a226ee85158fb7ef5fde71921b405c66e7f18dd0a2a505,0x2a8a8b6b0e290523cedf37613f4a421c1c1c1c55d2aa8767f81dcde6213d78b887ff3a713d75b4eb07072d30d30c4f928caa0750a8a8545cf0e54e6f358fd236,0x12beddbb5e2b76159424a72ff6b2cf7cab21c1ddb7e7b4d77f9781e7b4141fa122b2b28094a439503950395038ac395039528545454542a4872a7378a9ac3960e,0xba1454a6aef19574aede631bfe1ef1595e79595dea95e2b2869414a7a5352b292de54a92a1593d550ac25312b28eaa14b553cedf2a97caa5525458396cf542b,0x17ae0a0daf4fe54d635faf28aba303cc3a6bf8d79484a3253d29c94a63f87e8bfdcff4f5f001747fef3988843fc748bf35fe3a6bfc542a0f8a9af8ff33b0ba687,0x2d8d970d5c34ae31b15c616c55cb32ae5cd2e2abdcae3431b25364ab0b01a6c6cb05794af28383b5e1ce9b61313db0707154439fd7ebf984c3b58777afec7fb6,0x5dfb8dde98c708da1a1a185a5bae2fe8c3048c6c2c48c1a6cb8b43717d55ee572eeb616d4ba2af72b97055e601186052fc8c6c2f698d46361834636161460d0c,0x12c4b616a6eb8c2231b0c5ad8af72b97855c6362b8c2dcab96755cbaa5c977310989463618a5b0c32fe61d7f2f897a55cc72aeff74a300964460d5c31fcbf258d,0x1f1d35f2ac2c39ee7a53173f98858312965586c6c6c372c68c2d6bfbf9854618c55dfd5cbcad85bd2eccdbfbbb14db1ffa31ffb7d88f3fb85633fda247f8c585,0xdc3777a12bae326bcae793c8ca30f2487bcad43dfc2c468cfe97f8d189200af28cfad8dc4687ebf5fafd7ebfb76e79d35fcf3a79cf79cf76e78c7bcf19075faf,0x10867133aabd89b6201a1187d28f311087dd71974a5c52e1eb8a7050a1984ccafdd62e7f7f6bfdcc0df10092976bdd108794e0a141e2852ca2ee956175052ed7,0xbe6b5389b79c364be6d17d36f4c70d7af9b15fb24e0ef7f91f58b0b1f342f209e2e4348be6957e284d2788d12f9a35f4dee22c385870b18b98ff04b820433c84,0xc74776365fae5e709386aad564e2f0178153a5e71102afd0929f550318153203871313d5f36ea67f79c4c70d724b136a9b04e1c38f939f972e5ef06fc52e5cb,0x6cb4b49fb203e03e3ec34c4e3e4c4b5c33e3ece4dd9f1f771e98bd31d94bf0ce2bec4c4e02602b8531c74085ecf42549e015ba08e4d1d1c98bcbcbf0cbc88bfb,0x4204772fa61021eb4261f6f93b0e6f0f0ce438988b5d35ce180e6a0c4ece7be84a8438171202898a144c5e98bcec386f911e7489fc3a650a1ea4a3fdeb978da6,0x51d1d1df0b85a3ad15ad1d323a3a3a3b9662bb244b9a155958ee10780a4acac244a41dba0940a4d02449d7aec175883c059d9922549181caa008725c32fc32f,0x25e9f825d8f63c13412cbc05f42f5d36beb9797a62fc32f222fa7afae7b9d72feca17c717d96666591781f013bb4ce291e291e296475a296478a478a478a478a,0x5e507583c825dcae507101782d97825abf0ce92ee74d2f2fc32f57842fed5fdbe5e98bc617e19d16cece0aa6c12f01d6400b674105b05bc32f222fef5f6f97a6,0x1c37c7e3fb2c303e0e43b4e24d864445874f12dadfef78391f2f3b897c2361232e143095969349cb4c0969b8341341071050b3aee1911161f7afb7c9cfd0ba160,0x30d94c76d026026026271126c3a7c196d699f7c1b8326e0c981f0e0dc19f2f4c5f2d334cf126c49812e0e9b0f0d367263e4d4e0e7bdcec3edd30e0f865e7752f,0xa6224d87d8d8df63698be386c6d3144c5e98bcef277dd0d0])) (by decide +kernel)) (f6 n16d6_1 (Y n16h 297 2048 [0x18836cfffb2cb5b5b8497ff07a5b2190c87b26e6e1f38f0db2432190cf644321ec9aa8f05b2432190c864321f0e1477ae441997f5b5b5b8477fffffffffc1dbff,0x27c239575cc759c8a6260e8ccb65ec90e20db3ffffe6667096fbeff2190c86433f4fdd9e1e3b66b9bab6787d2d9afb2433db6c92e8f15b3b3d679aeb2190fff,0x4f2dfaffaff3c74c14295f00dbd5f03af7f6f7b7b5e62bf3b4f8db2efb3d7b3d7dbda792fcc7cf1530bb5dc268dadffecfd3f596cb65b2ebcc57e1c5a62638cb,0x2cb3e532d9672e98983a932d96cb65b2d97c3871dfb910621fcccccce145fffffffffffaf85afad7d6b6bae135ebecd76b6b6bae732ebafd73074a6b6b88557,0xd7af5ebd7af5ebd7ef7a72625f1f18e9d5ebd7af5ebd7ae7b23db619f28f85867ae7af86764af875ced55f0ebd7af86742c33af61b2d9666cb38d4c4c7196cb,0x42500c96540916a753403751e454b4871517dc54ea712ab98afd9fe89f496fdf1c71c6884d117a3afdbf7de383f8d149fdb414ffda0fec5d0906d07fcaa76fd7,0x1d144e38d091684d1a22f468ed138ea44b425e8e345253f07d1a1dcd09098409844b4b4b42e85c24252d2dca5f7a1212962094beb5a5a30b425f1c7097a2a753,0xc23bbba0b9064acbdebbbba5a9de13a8ea4b4b84d1c71a0b08ee584ed2f4151797a06903c90a8441145a55a2d04d09d2f2fef997471c682f2962afa6da2205b8,0xc1c71c1fc708469342549d28528107d269727c71c71020e905d2684e9382042941270206a4d2e4f8e13050707f1c71c70cd9372e4e993e49c64f4380fc70777,0x6134684ad45e8d1d3cfef1c71a2943d68e38d1a0a8cad087ae38d1c6843723b8ba1235a3e73ffe56eb7e082042b4102593f92d085041041c71c71c71c70986,0xe83d11450644720ca4a2aa49e7a2c8f927a07a4a5c94312218f3f8e24e8449684324cc93e4f24c649e7fe4b31be7a1f8a04882e3471a383f83f8e38d1c70872,0x1e289c7085ed097a38d1442f1c71a38e0f3cf45b1e7a59438a148ba4b44d1e79e7a1990d5a115c8a6d079e79e79fc71c227a4a28a49e8b23d12d252e4e892876,0x12c15815d3457de138d1c70fbf1c68e38ef5f77dd2dcfbe8ea16b425e8e34528dad1c682a39b4236b471d47b174247b47cff2b8abf4446971a289c71a213445e8,0x1ec5acd671716b359c22ce2d6682a59a5396683a44535e8166bd67082cd66b382cd66b3599efbd41b152cbb3d9a5eb846f2239da4589767b373d47d24ca10a94a,0x84a5f7ae5ca5f9cc2770c2397284244d71a38d10892e72932842a508a5e9262f2f40742202a2d2bd1692284e9797f7cca5e5e83e44b71a38d05e52952ca96dbd,0x309d6d6de9605b5b784be34708ce4bd09696da54b2f4b2b6a5192e2d2e13adadbd6d6d2c0b6b6f097c68e118c97a12d2e36d2a597a594a572e5cc2394b84844b,0x1d1c68d0cd0ceded425228a11de10a52f695595dddd2cd08eeefd77ea5aa11dfa512844b3f525c218618671a38d0eeee84644f14b08584edb1dcada94e4b8b4b,0x2968ba4b4412548a965d9ecdad2f45dfdbdbd8b8bedef6c5a5c5a5a4fb8d1c68eded42722aa2dde05ed2977f6f7b7b1717dbdeded8b8bed4b8b4b49b45a4bb8,0x12536f68dadef5ded1ac852decfedbda2c90f5614a52969e3a52963294b00700654bc2d7d6beb5b5c5b5a584a5a5c225b5b5f097c68e11c497a20bc176b6b4b,0x316d7c5b5f088566bcff4d7a2d90fc96a8b59c5c5acd2cd08b38b8b59a4996694659a348c5cc5d67a961a2cb1458e8bd52e497640314592f49324016baa4ab7b,0x78d0a9279ce8073cf3f918208c104080809be8100f4066b96e5b35922f9824f8bb29339e807a01ce81d4dd722f735d438b8e877bd8b8b8b8b848b8b846be2daf,0x4255e501669636973ad7c40e41acd246ca40e0132075e1a38d8c9b2e460a978e5e2c69b0b881c2b69a28d7dc89e7c4f3cfe70f3d3847f101010993284f89e7c9,0x30555836c5f302da81a1979969b78e1b7e739a68fff9bca387bd6b6b4189b26b6b8c609904c6b6b884c106438d71c03431b7b00d6cec6555e2ecdadd6b41881c,0xf4d6e085b37918b364d9abb6933f4fa674f3415d60b2e8278a0a9fff82bcbe9daea87941dd32c15445bed3ac7f23f829ebeda9ce6d8b6b6a749b758c5b5b631,0x53fc79fd3e99e79e85a45c4318c50a19285a1d27e85995f4fb27eba705791f9cfffc1bb5f4f975445f832ebf040cd82fbbee0813dd027aba7d3e9f4d47d074cf,0x5adadad474d6a2abeefb6b6bbeefb5035f69f6c37de16b85f77ddf70d9ecca1451974d424eae8c60a1a82bd513160e4229e7a13efb42a06437d9e7a828f50121,0x34da8293f5def5ffd659616cb23b23b2cb3d6fadb15b0b25659628aacb2cb3bd4f32769464a1a4f5280a9b4f15369f2ef4a5b2c2c7196cb2c296cef6fb096b,0xf6ab0909dbdaa52edd7b7b5494a4e5bdfdbd3ed57918f3437784ede38edf9cffb0b2d659659659628eacb13bc65e51b28ba9bb29bb29b327536a164f75369d6,0x120f23054bf7317e4bf6a66e450c3eb92fb5aad716b6b52d35a959adae315bc2d7d36b8be425ad00baea5f9ce69e3ffe702]) (by decide +kernel))) (A (f6 n16d6_2 (Y n16h 297 2048 [0x4ae2ef96794dc9d67ecfedc146a38d4d4fdc6fdd34d34b7b1bedb77e337d5bf5fb7efb4d27d2dcf67fa7557d5f9eea6fabf3259a52f4787f67517f5f95beadcf,0x3ccb4ea2d21acadb439cead56f60607bbbb480b42d12a193b5025818e3818e060638ec2ed97ccbd2c09607b02da56f1372d34d256eb374f1552acfadde85fcff,0x6063818e060638d56d1aabac8f6e3f38fa5818e07bd816d8dba4de3a69a636e5a655d6b18d005ac6ab2f32f7cfbd816e752ad8156ab5514ad79818179b4b4b4,0x849ecf753a98484c89012127b3db9727bef5acf67b3dab0b098562019d2d1d631f4b1ea56df53057e7fc597df91057e7fc55edf2d52af93bd0280281d638e381,0x79812131b7985f487939cf224742427a51e6d1e6105685aeb2cb024242500c136471c6131800000484c71b98df551eb1f63098c27bd096b8db84de3a69a636f0,0x9e9a4fdef6894c01a88dfaf926f1b7a5ba058ff73f7d5fc15ebcd8ff2980e7afc7f054c7caea5771ff86e7679139cbf1fe1f644809099013cc79797990f24c6,0x1f9cff40d2bfa327193040458d2c38122080808bba66f1cb5f3397c66c1c5e5410127bb89c1010faea9e2a2178a22bba96f49cede894d2ddf2d6376fb6ddb9e9,0x17657752f4bd5cd5055045a906a641a9f1615ce14f573314ea75355cd5a90483c944a35e4503cb068c98c9e738b120404e71a2487865acc67884fe34e8f932631,0xf38b16e720e6ad607abb2a07b3d9b61b1cebfafd5054e6e555d60af5e7409c839a95d4bcbca5894bc10123086aaaaaeb0e9797f600bbb8821ce085f1d78e66,0x562dcc0439c13a5e5fd80b4ddbcebaa798bca5fac63a97c65e5eafe5833e3acd76dfe5b7ad9de9797b6c7bde9797c028bf5ef995bd34b74136ad8d9b6366b02,0x979791203bd046d8fce7fd4bd4bc08241871644559314bc595738b1ee72108009420c3bc76774a52826ecbf39fe085e09c2f2f79b479b483f731615d4450ba8,0x50b3abef782a7b36b91f9cfffc1c65f66c9b364d05cb4a7bbdd6dcb667ba17bbddef1b27040cd66afb979ccd83918b3576cd3bddee72f2f8c4bcbe3182aac343,0x177778073bd9d71f471d8de9a5bab05ad3dd6ac7267254630ebcf9c75142850c94325064b5242b4e35d2da9eef79324f3d0a16b734f909ecf2e218c628509943f,0xf7576b760231048c7e73fdeeeef75b1732d39968eeef1b68f739defdebbbbc539df99d8213cbcf3177ccb35b2cb1dcaeeeeb5a77775a52d49597bd7777edb3bd,0xc93324f92d423cf2627ffff25098eeeeb865557759bbbbbbbbadf97051bdebdf43777783bea44e463af6abf39feaecd5d9a0db58c4e64b7a8c63766aaaaaaf7,0x305e8d931b1b1b1a78d3c9ae9a4e4e326cd9372e4e0824e4d7e4bd29380124d5b27010103e81b4049808080803c01ca3cb9a92b9ee49fffeba256ab7fffc9fa1,0x191182066b357ecbe266c002cd4212ff99b26bbe938dc6e371b865430a3718dc6cf1b3bcb7964120c9c9b364e4d754f793824d7bd0724e3269b271b1b1b1b06a,0x57716287f2eccaed9a5b272cb6ce5af599abda4f54127c4791e411ad28994c0a5d54044810a5049c102bfa38d74d49e93d34c56a0a4fa69a69a72c6588b3631,0x69a603366f4d9b041045cb8f0f67b80f6b7e9372e4d0ad020ea082167859e170b85c2e2cd042cf85c9a6a92a072e08b971e335eecd9366c9a139814bb3aecebb,0x4e0250fde3b6bb1bf975d4a0273809c07e6722dd16f981cc0260327ba0820820429710465228d7fd1998a35fd410411c10534d34d34d34d34d34c60a0a69a4f,0x1fee303086643131998ac31cfeffdf831ffb1fbe3122448fffec76ffc610b14861895cfeec62fef2188c8589c87ec86fc21c60d216983df01f808080ffe03f01,0x191221fde4421087e44891224211862f0c7f729321e31890ff7428499cc5a4286a6357fec8643fffd9052247d8f5ff9e85a8c79ce86318a13c942d1693f4231c,0x9593c52fc101013ff04f82415561de3b9bb01f3826ece0873821c13e31cfee303087243731c98dc31cfeffdf923f22448912244891f9123f224489031080c48,0x1f9ff054bf7417cb84cb24f91365e09b65b1dbd2726e9a5bd8df6db801913a4dd3d64f378dbd2dd66caafabf3ff0194df8fe0a990995ccb63ff0d945f8ffaf46,0x1c08c884300a60603e28a601943f1fe7fc2d935f57f057af4e3fcff5db23beafe0a97199a51e21e8ff3fe9a5bd2dd8dcf0261f7f5ff5e9456fab76677231b1a7,0x696f4b7a5bd27d27d34d2de9a58e56376eff6db6edd884df56fde9e7c048f6fda69a5bc4053ec64cb339104ce63943e0143e014298050a14c029805350a6014,0x25ca67127e8f43d7052a6732ab99bc7c74b7]) (by decide +kernel)) (A (f6 n16d6_3 (G 1122 n16g (Y n16j 297 2048 [0x1077818367ede07bc1b5577ac75f060fb03060c1de67a9b060c367660c0d1903b367d9c1b3b4183f01de079e0ce0306d796a483dfe03060dfb281ce666037c912,0x16beb586f6fcff2f2265b2b781b4b41deb28628fc7e48914b5a3b7aa57b7a685abbbd607e2c8916c4d94b63ab1e65cb842e8680300304b2789ea75e67cdea703,0xc5b77b5c49173b19b131af54af6f6ba83794c5b03bd6deb3fbd6720daba0ce36d77b5c58fac819712188acbde701bc0722a2974208428083106f2f76ec72f5e,0x7c072e5cb3870e2dae5cbbc5cdcf2e8e7b536f3545403bc1ef29ab617c558f8ec694b495fdfc2d449a2da967eef388b1de0ce2c14799dac556acb0d40d5d01c,0x188cc8484b520efcfde9fddccfdcf16e65bccff16dfb3ea552df9f5b883cf06b4da933d514ada5bc0642de04b97115851c39e67f6ec70e5e079e0ce1c39e03,0x1397b7dede73ccf199867d48c37982e041e78345aef4449c64a833c0c5dcf39171ded757bbdc183526efcfdfe678cea57af5e07781a2a5b52c89067818b39e6d5,0x1648f8c61bd5952ac5f8dbb5917d6c0afcb99ac68ed62917733f737e8567efcfee3fbf6e2dd6a4d01dc456a215b62d59dc7f7edf9f642cbdc9712106e7342a5cb,0x3c365556bc199786c8b63779ce0e31958d319b62da58cc398cda18c70e46177b6d4e5a24f33fb1d7874a05bc75523aeddaf67d499f378e917288d6dcb614ebc,0x1964a5aac1466a8cd79476ed9aed9a8b8bcd230517adc16dee6bb7604bf603352e24a0cd2c852c94b966752ea9765b5ad996cea82779c388b139c14f4a72db9,0x2de579f6ecf3ecf3b81dc0de68cd06de9b9e7e03f01cb96f39712d03cd6d0964b4012d41b366eecdbb769b769b6ad536d4de18e6dab54b972e6d2e25209b2cab,0x49aae057009c3873b76972e2b79c38b451c5b7cb965e16fca8553f46aa7e9fb7f61e489fda87b119fe20489f9230863711a1e5dd6faa35416a20b5aec91422f3,0x2d288e0d8792442896a1e48c2d8d746ee8944ed83b1b88d0f43b834923b0c41e03b7a8b067c43a367d220c2905c08e35d18930941e00e1cf0a83dbb1c38b55,0x1712b88415dbb42a5cb054b89e8014b734b252e583353e553c19ac019a9efb8669fab553f538763a7ead4e6e72e5d3e5c4e414f608825cb96e602f2ffa888d9,0x5f820d933c6c89122fab8d5433af1ebf6d7e188dfe38e8e9ebebc0575cc8523d7d75d2b3b61f0f8bae563951d276f5dbc0a940aedd815d8157ac2f0291c28dd,0x2e4da725d2eefda725d2e97b3a759d9d38e93065a75399f34e666c290eef4e728ad163f0c8f69590f966e013a6c5bee39474b8f6ec38773191f776f716abb0cc,0x377833b047edc090c4978989e988b6262624a60bf2c3bb0af57c6eec3935ddca212318648dde377eddd64b1f11a0640caf5d4b3f61f0f57d38ce9b1a725d2e97,0x2e59a443dcb5d8f77833a1742c16ae40a1772b902e4b5c96ee85dcae57205cb13b59f698dbbba157a14582406eb9fb03aac1b575ad05244ae7f135d9f6989bbb,0xddd81a00d2d2f4d25b4b4b4bb7390eee5373763dde0ce2e6e6e8093736bb5686922436036a443dc86c6ec7ed57a1d8d8ddcfdc506c6d762d095ae244ae050b,0xf6244b8efd3b8fc78be3d14ea719f8e90933be36ee3dc67a719e9c67a0cf023b0bf07d8171d77302a7409a22fc0a8815102ba0467a443f6999bbbd2d798905,0x1b3b3b3b3b3b3b3b3a443d3b27babc15fef4809117c8dd72cab5b33325e666664bcc5b316cc2599980a1cccf21445f699dbbbd2ed99419e833a436eedd8ecb081,0xa696eed655e82c919bae7c1a5a12f43401a0b682d2f4343401a15d3ee75aeaba8baea2e2eba48ac487cadd5d5d122e89167122cececc167676767676767660b3,0x1d2eca776fa1d9429644896be8783c28d7d3740ee6787699ebd279d46bf0f87d7d93486c96f4f473905bb4d4ddddde0ce2d23b7031012121e920b4848485221fb,0x18eef5da4b8b9135221d33c4b6b49a4cb01c987c3a4c093024f124f124c09349cb49ac935bbc49349ad892693024c050a45bf2ac1fa133285127af19429aade3,0xd92cf9224f810f9cac1a2ea3b7b8a4c588f0fafafafc5221d33d7d78f5df4994bb5f5ee1ebbbe157debf799afaf64d29b22448bfae8dbae748c7771a4a6ebbb,0x155d198fc346c8912b042d63fa764f7d78cbfd8701272fb9c3e1c7f2c7e3f1fcb1fac3f587e487e1c83914ac0a48452b0b01ff6fbc57b8f53ed756947a11bf0cd,0x1ed572b42545a526e8bb9f3bac3849125deb4b60e6160619d07304230ee9e70fd3383d19cfa4dd2541f0f8783d912256085a87f4ec9f02f1d7fbb049ebef6eba8,0x492e1e8461ce628a317062f05a6217d77e089407b8cc6787c382010ff9043c942e02417582eb05c0080b85c2e170792bc75ca737b4a6bddbcbe39c879da726e,0x73a29d1f74c3e1f5f0017479892247a5747f5ebc569a85c6364ddf8c61b250c6c8c62b2650cc663136af2918c47728dded0cb4d918c8dffa3231848df3e90e5,0x3af6a3ad47471d1c74779192376fa43a49474776a4438228a8be2c58b24fe1e61f0ff0f82dbc058b162c580f816161616002ee9af8fbfd7ebe53a4a74783c133,0xc015e573401268b3459a01e40f0781a03c19dcef73ea0fbc3ea3c3e2c8f499f7987c3a584f91e27c7c48dc3e90ed247c7dda910ea1d8e8e3a38b06d271de5ca3,0x4f5a10e7b14d089a08bcd69ed221ca3ce6e2899ebc5147ca146851a5b8dd8e50a4024a5d6f6e4891ea4a3e50a2f25a734887793cd41686633581e0f5ac77934,0xbbf3bdc25012809404198cc226e5e7a122c23408d0de6ec708969091780684b8212249a])) (by decide +kernel)) (f6 n16d6_4 (G 1122 n16g (Y n16j 297 2048 [0x18ed27e4ad2d696b404fc90901680497e07bfbf8b8b8b0381c0e078b8b0381c0e070381df53ebaf5fbf03dfdfdfdfdf81efefefefefefefefc17f7e0bfbfbfbf,0x50fbde9a02c2a4be25335a2967f7e1f0e72023bde931408a045128a5a2963915140df1515be2a28115be281140a443a8853f034198cd3f7a2dcad2d689168d3f,0xdad7d78f5e380aebc7af1f04896e8f73aefc5d75f75aebd16a4adcef75a8a2002e3319d11ea387c3a5b6888f5a25100f724f759eeb3dc1447bbddeef796f7a4,0x31716eeaf57d14c7757abd5eafba9975309e827a09ddd5e4eeebd52752e93b5359a24f713d328b02bcca8b774a8975debbaf1eba66522b5f5dfe35ee51c75ad7,0x5aab41806e18c3b991826cdcefd8ceddd2ead8601a63bd31dd57375ce8d777b2bbabc9b2eeaf4b8bbd315f72a16e71a93dc4edf557af65aa24f713b2c55eaf,0xb3de33dd99e574b3ccadbbb3be50ea55ed45387e237f726a5e6d3885b0a139dddeeeeafa1dd5f1bbd0efd198cddded31d1728c65a77b4ef1bbc6af24495ebdd,0x183be619d87c3e725f7391f3025ce7b8e71225a23dee73f179ced1672f85ac39d07a33a0f4799d0783c1e2e2e0f07810e73db60fdbb33d433d433d9d0767b3bc,0x3f7fbfdfeefaa05d82ff3f3f3f3fdf9f9fefcfcfcfcfcfcfcfce0e7e7e7e7e7f2578f1143f785c0a641c0a7c53ee7ce7be741e8ce83d107a338c22cc133748a,0xddd44bcab2f2acbd8585977de4365dcdcdcf1cacbe395d65eec72bb1c9cdcdcdcc0e6e6e6e6e6e6e6e6e6e6e6e6e7cfcfcff7b0b0fbfdfeef85fbfdec2c3eff7,0x1df9f8542810a042a150a85039a150a955b955b2925ca52ab6f94ab7292e524bd6d2aa977f8dd5bb92e524bcaea4aea58750f3afc507a95b5f2f50a5d46b2bfd4,0x1552a6b5e5ae85623d5a866a7feead5a97252e30b86fd37ac52571bdabe95c530ae35a59aab91ae472b7256e6fdcd0adc7f7edcb0b0dc4aca3b5feaf01dc7f7e,0xee9af2feea3dd471709171716aa93f2bd05d1317178b8bdc9698b9b9b84ba2f745d35426a84d1a9534df15f6a694ca9a6b6b36535726a2ec4ab06c566b12ac18,0x23ce91e16b24dd814b94788f88c7a3a63c3c3c8e8e3d5f2bb6be65a99f4afa5817b0bd55eb3c3fc3faeff0fead5afaa02b1ead5c6add3fba7f74fee9f5f8eeb8,0xa3a3981818181841e88b30a0c28cec2cc1f8b8b5a09925ef2e457cc0c1fd151a2a344fe89f5fae88c344d7d7f44fe89f1e7b6b1c18370b304e16f65e35711d3,0x1879845f32a2dd7494ebf175dc6bebbe875f861fdfd88ee29ebebc0575df3bd94bb5f5d7f2a696c8b6359bb0f87d330308b303030a0c0c0c30b30a6b85c2e2f17,0x18c6f87fe18eca70374c6fb4e88df037d8d8f5dc0df11c70d8ddae2d441bd3c461e30affa0f07498e771fee33b83ee158ac5cc5383c097398edd1883aff5b2b0f,0x49c9524ec43e1eaf602b67461884c4a97157b0eeaf57aaf6eb9f32c19a5f92c3babe032af27b89dbf24e65527609ddd5e4eeec012753693b6659c375ca311b,0xb1c5d7705146a369d1e06ee1be2387aee06f8b5c5a88382788c36363cc18858312b170460631fe57abd5e975778d877eddfb77ed82a6bf358e0cdbc30ef01d,0x16388f8f8fe2d716a20e25e232108447c78f36e78672c632809dcdf737dd0ff45ca517f9bee6fb9bed89b8e6f87fe1f7b3702987c3e6e6d812da9e0c8afe3cfe5,0xd41bfbc57dc57c3c31fc6301187f62e528bfcdb1366f74df0ffc3f066e05b0f87cdcdb035b5bc3a5c3cfd97f7e6a96788fee3fb8fed472c47c7c7a5e63f83e1e,0xbd09bd6d9eb827accd7994f5f5e2ebaef5de93d2adeb81e1e810b03c67931698c605b01980ef118f405781e1eee98f0f3e878af895b5f38378afb8af87aa0651,0x5649eb852f26f96b5d270c2660abc9c9c8f93ac952b0897ececd5f66efb6832d9c165e9eb6cf4afc47ab3d767dabfb594bd09bd39bd666be66640c731fd7d77a,0x1db3d4385e8e1c132a8bf0b9137ce1c38ad156abf0b5858be70e1c5b5ad849cb0ad82c9c3871f5448989c0c6c95230a97f939133e99fc5c9c89b915b2fc275fe4,0x3159c5c8b0d2740d7406c4f8213db686bd05a1bba027d8d8df7a026f4ab1b1b13d2137a137a1f8fe0e3fce13db6d84c7efa1098ff58fe9c1e2f39db6ec3b6d07,0x138b11131381c9f74aca569880c3c61eaa3dc5c9165c5c8b6b4c5554d0c1c5bcd9b8b939137b89362e45b293a61fb05d5989ab61f3045e44c2e24c0e28c0e2,0x113e084e1a3210addb626d9eb6cf537366a12bac47621bbce45c4e00e099584ab317d13862ef5a2b7ac7138270e2da49db119830acf4d031118289c39185df16d,0x566a6b18aec1256324e81e89872dccb732d13513e68547f71fdc7c7f34789a10989ed84e150b9e6138f8f5bcbd09bd7050658f8f7a735a416909bee6fb909b,0x4fc256d2b8c5a62a31554c55d4d0c9c46d94d0a55b693c62c3069])) (by decide +kernel)))))
  have e6:300 = n16d6.length:=by decide +kernel
  have f7:=S n16cfg (nx:=n16x6) q6 e6 rfl
  have q7:L n16T 7 n16d7:=(f7 n16d7 (Y n16h 297 1024 [0x61fdabfdc15561fdf12ebfb82aac3fb4aa4a64be4b6fef895c965c39ce73fce7f9ce739ce73fce739ce739fbfdfff105feff70ddfffe3fffcbfffe08bfff9fe7,0x1294a5297794a9cc5de5294a9a9aaa6a6c1353193093a9377a6b26a6726a6f26d269534aa94bde97794b1d510c52f77c3514a5894a5294b005f294e9a739537e5,0x18c7802a80c0053bb8a3c0385408053fa202a1ca14a0dc01e00f2318f70aaac452bdc30840aaaaac132a557ea9c04e03f561bf7abbf7a6941555586f4ca4e2df0,0x4e7e9ce7f9ce7f9ce7f9ce7f9e29a1fffff1b4afffff9ce785affff1fffe5ffff055fffcfd3c30e1570e1846318c21853eb8a2d1c305558614f64f251a512c3c,0xf7bdef7aaccab4b44b0cb4cb55f5ba5aef9ce7932596facf2a97d62beb25fef7bd55ee2bf73bdeac177aad4984af4ae5def7bdef15595db873fce73fce739ce7,0x94a5e129b85fae3bdef1d5dee170b85ee5e6e385d22f1c14b0294aa94a5e97b0ac529625297bdefca7e0fc7cbdef7aac49dcb6cb35def56fbbd56e4c65b258e,0x1ef7bc25570bfdc77bde3abc5c2e370be4bd4c3c56222f58bbac1c56162afb71c17bdeb0577ab949e4c0cc05def7abb45295898a52f7bd62ee97bdeaeb14a561a,0x3def7bc8c7881c40e2077bd40eb1d2045018fb881c40e419395e2aca50e763def7a564253ee417325179fe1cea9480740552faa773bdeb1977ab9c9ecc54c25d,0xf4e1d3874fbdef4face5d3662e9b3f33d74d9aba6ceddef7b0ec2942308c2102c2108328161f81fa67e9fe1def7b14fae32d479def63def58d932995991bbd,0x9ce739fe739ce739ce7f9ce739e1fffd5ffffd7efff88eff5fb39ce5ffff06dfffdef8ff3f7bd877bd8420d150877bdec210877bdeb4975a3bbd66e666686682,0x18ab62ad8c55a55696052955294bd81296248bd81894a5295f7be529d5a73955bf2b313f6d5cfdc53fa318c5fb8c5fb69e4ce6aa6a27ed719709ac9a99fb8c631,0x190da508c7a1318c4b47a1318c4b18c60fa258bed7e313c839e323f1666816ba818c631818c604a529604a56be2c0c4a5294a556a572b5ad95aab4aacd84ad81,0xffb44ffe26bfda24217fff8ffff39ce7f9e10096da804c2318c631098c42609a50842012b9cb94dbcdac1318c632244244884856255e6e2901319119118c86ce,0x2e0dd2f294b18c7fc3821c13fab35511bba88d9dc6eae5138dcd44d4ba9688ba456f2d689a97529ce73fce7f9ce739ce73fce739ce7f9e11a1fffff1bcaffff,0x3f833717b8917c791e17f225fa975297aeb15c6b52f894b1894a09c04e022b371c7810bdbd812208df5c04d410b07506fe7025758e255c59c3a1af4bd4fb589e,0x2e6cef029610295dd768ae75abbea5d4af783de0f756e56a73e7bbbb953dda79eee64e5cf7d5ee5294bdec1de108ee8a2843aef02508c2308415843f03bdcef7,0x2ef5fffe3fffce739fe767281d8a08a8145d5a063a8c0e549acebcea502f12ef3b33ad40ded18ba71ce739ce73ca94a11ce77be39ce739e0ef0778421077636,0x1ff4f39ce5ffff095fffcff3b3b136f0c4db6971e0b84df1df89b294a526ca578a29365294a739ce7f9ce739ce73fce73fce739e1fffd5ffffd26fff8aaff49b,0x3f67a3de68f8a8371e7a3c3f913dcb9369e59e38f5ea5e67a27923f918f0e7f9ce7f9ce7f9ce73ce739cff39ce739fe739fe777687ffffc732bfffffd3fff8ae,0x1ffe3fffcbfffe13bfff9fe767e3df28f8a872853e945ec8f63e89ee649bcf8cf547af92f73eb3dd1edf518bd33b73b97df39f0be7aa97e519ed8f39cee95f7ae,0x17a6e401600a780f94f01f2c1f783ef08420fbf1fe9f7842107dd7f97e9ff9fd9f7e35b3f970e7f9ce739fe739ce739cff39fe739ce739fafbfff165febeeed5f,0x253c6fca78df95a0bce02bce3c8f3cf91f3294a5f3296038be65294b1296052955294bde97cca58f28b6297be6e145294a580e40720161b925501e6e9d01180,0xab82b57084206a1056c8d02caca5296052ab296078aaca5296052f5594b18c5eab722294b1294a5296363611b1b08d58e57292e8d56ea51ad451af54f1d1a58d,0x3173c8b98c63dec1cc211f51a50875cab08421083961260290686673c8c79081610f502c23708dc236b35c93a8db97568dc636f65c3c6ff03c6ff08df237c82b,0x318c62db18b694a5d4ba95b5868b215ab6c5c2a31894b129776965bb7f2ddad12bb49f6edb4f13eeff13eedf8a3f8c7771ddc63bbd776583973072e63184211,0x1ef7bdeb1774bdef7ae35ab5f1642b580e2d296d4bfb1e9fea7a7efcd4f7bda7aeb54b5352f74f254d2de5ad34bc515a19b61f9b63156318c23d6d65e8c63d6d,0x1eac177ac9dec5922c918b2373323bf435522554994a95d62ea117d184d1ddef7bd2f7adaca251950cd16c653ed63ac3142f77bd8f6ef5ceb54e62c8d6b03c5,0xa9b2b18c6319d08c7bdec7f77b1ef62a2d18c63def7bd8f7bdeb9b27146b40b39344b18c4b1ef7bd926ec7b77b18c62c8974c8ff4789d93f13b23f747f1645be,0x61daaf6c555558ab0e4ac15561dacad1addb084210296052f6b131646b5edd4ba94ebbfaa75dfd55daabb82ed6c95ea52977daebcbb6aa5dbe33cb2ef55d9631,0xba144b18c4b182aaab03506b62a60691e8ca6b8c6313c4e53f13948068fe250a2a50a40a2db2bf4a7146b8948c4a3e945e7a251ba8a3c114a569657bdaaabded,0x3def7bd7126ba87e80a3c2fea9e17f5616ac2e10bef7b0bebb142daba16f94f350b6ee85bc34558b4d47ad718f5ada2a0d6aaad718c6318c6118b5b2d46316b,0xf7bd926ef694bea5ffa953aa5faa9ef7b4f5d9a96b2a5f59e8bbdec3bd877bdef7b1555562ac3b2adb50555561def63fbbd74654aaaaa95582aac3ac65d60a,0x1ef7a7e9db8947a53a4e8e739e4d8fdef7ae7c9d529525c739cfdef7bdeb8f36149f4952a329729949148748934977bdef58bbbd6de51a91e9066ca542916902,0x2739cfd]) (by decide +kernel))
  have e7:31 = n16d7.length:=by decide +kernel
  have f8:=S n16cfg (nx:=n16x7) q7 e7 rfl
  have q8:L n16T 8 n16d8:=(f8 n16d8 (U 512 56 [0x2621fa287e692ba24fc3f30a107e6f2aa1cf83f2f9751a821f9b4ce813d004a4013c004b659470007e700099002773a004d40139]) (by decide +kernel))
  exact hh6 n16B q8 (by decide +kernel)
def n17T:=0x6c006c5f6c0f2c
def n17R:List Nat:=[0,1,2,3,4,5]
def n17E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,6,22),(5,6,38)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0xffff0000ffff,9,[0,1,2,3,5],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:hh1 n17R n17T n17Z :=
  (show hh1 n17R n17T n17z0 from zCons (mkMap (m:=0xa08642) n16B n16L (by decide +kernel)) (zNil))
def n17C:=(IC 16 (BC (JC 16 16 0x2018f18e18d18a18818618416716618318114314010651)) (IC 16 (BC (JC 16 16 0x641471461451441821801631621611601421411231221211)) (BC (JC 16 9 0x8c18b18916b16a1691681871851))))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[2,3,5,8,9,21,22,25,28,30,35,37,38,51,53,54],[0,1,4,6,7,12,13,14,16,17,20,23,29,31,39,55])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 41 16 16 n17X:=hh5 n17B n17tp (hh3 _ _) (by decide +kernel)
def n17w:Code:=K 13 0x1c98 512 455 [0x78793539dbf5bbf2]
def n17h:Code:=K 83 0x6f2638c9f264e4c9e4c64 64 682 [0x481c61440c00a93289e69648e28607de75c6da6585d65544d24503ce34b289]
def n17d9:=F Wd 482 (Y n17w 498 512 [0x7ba72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 10:=by
  have f9:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 8) rfl rfl
  have q9:L n17T 9 n17d9:=(f9 n17d9 (Y n17h 41 64 [0xffffe4263094a71ff45088610fff07e7ae3800dbdf7fdd76db4a52956986e9a34dab5d4afffc92882555f1ce79b0cd14]) (by decide +kernel))
  exact hh6 n17B q9 (by decide +kernel)

def raw:Nat:=18416344310767415507
def wit:Circuit:=⟨[⟨.and,[5,3]⟩,⟨.and,[2,0]⟩,⟨.or,[3,1]⟩,⟨.not,[2]⟩,⟨.or,[5,4]⟩,⟨.or,[10,9]⟩,⟨.or,[7,6]⟩,⟨.and,[11,8]⟩,⟨.or,[13,12]⟩,⟨.not,[14]⟩,⟨.and,[12,8]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit,legal,by decide,hh6d legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):12 ≤ t:=by
  by_contra! hlt
  exact hh39 (T:=raw) (Tp:=n17T) (V:=12) (p0:=0) (p1:=2) (p2:=6) (p3:=22)
    (by decide +kernel) (by decide +kernel) n17B n17L h hlt
end PEqualNP.Outside.V_meta_132907__k12

theorem PEqualNP.Outside.V_meta_132907__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18416344310767415507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18416344310767415507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132907__k12.upper, PEqualNP.Outside.V_meta_132907__k12.lower⟩
