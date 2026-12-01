import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_122190
open PEqualNP.CircuitLowerBounds
def ofL:List Nat->Nat
  | []=>0
  | d :: ds=>d + 1152921504606846976 * ofL ds
abbrev Sig:=BitVec 256
abbrev Row:=Fin 256
def zero:Sig:=0
def one:Sig:=BitVec.allOnes 256
def neg (a:Sig):Sig := ~~~a
def bin (d:Nat) (a b:Sig):Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a:Sig):Prop:=a ≠ zero/\a ≠ one
def allowed (u:Bool) (d:Nat):Prop:=d < 2\/(u=true/\d < 4)
def flipOp (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h:allowed u d):d=0\/d=1\/(u=true/\d=2)\/(u=true/\d=3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d=0\/d=1\/d=2\/d=3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h:allowed u d) (a b:Sig):bin d a b=bin (flipOp d) b a:=by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h:allowed u d):allowed u (flipOp d)/\flipOp (flipOp d)=d:=by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u:Bool) (target:Sig):Nat->Finset Sig->Prop
  | 0,S=>S={target}/\proper target
  | k + 1,S => ∃ (U:Finset Sig) (a b:Sig) (d:Nat),allowed u d/\S=insert a (insert b U) /\
      proper a/\proper b/\a ≠ b /\
      bin d a b ∉ insert a (insert b U)/\Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target:Sig} (hp:proper target):Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
    (ha:proper a) (hb:proper b) (hab:a ≠ b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target:Sig} {motive:∀ (k:Nat) (S:Finset Sig),Live u target k S->Prop}
    (stop:∀ (hp:proper target),motive 0 {target} (Live.stop hp))
    (binary:∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
      (ha:proper a) (hb:proper b) (hab:a ≠ b)
      (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail ->
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset Sig} (h:Live u target k S):motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h:Live u target k S):S.card<=k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
private lemma bit_zero (i):bit i zero=false:=by simp [bit,zero]
private lemma bit_one (i):bit i one=true:=by unfold bit one;rw [BitVec.getLsbD_allOnes];simp
private lemma bit_neg (i) (a:Sig):bit i (neg a)=!(bit i a):=by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b:Sig):bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b:Sig} (h:∀ i,bit i a=bit i b):a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u && bit 0 a then neg a else a
theorem nrm_false (a:Sig):nrm false a=a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a)=false:=by
  cases h:bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a:Sig} (h:bit 0 a=false):nrm u a=a:=by simp [nrm,h]
theorem neg_neg' (a:Sig):neg (neg a)=a:=by simp [neg]
theorem nrm_neg (a:Sig):nrm true (neg a)=nrm true a:=by
  cases h:bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_, ?_⟩
  · rintro rfl;exact h.2 (by simp [neg,zero,one])
  · rintro rfl;exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem bit_prime (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> simp [prime,bit]
theorem nrm_prime (d:Bool) (a b:Sig) :
    ∃ e,e < 4/\nrm true (prime d a b)=bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx:bit i a <;> cases hy:bit i b <;> simp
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
def represented (w:List Sig) (v:Sig):Prop:=v ∈ w\/¬proper v
def Repr (u:Bool) (w:List Sig) (v:Sig):Prop:=represented w (nrm u v)
private lemma bin_laws (a:Sig) :
    bin 0 a one=a/\bin 1 a zero=a /\
    bin 0 a zero=zero/\bin 1 a one=one /\
    bin 0 a a=a/\bin 1 a a=a/\bin 2 a a=zero/\bin 3 a a=zero/\bin 2 a zero=a /\
    bin 3 zero a=a/\bin 2 zero a=zero/\bin 3 a zero=zero/\bin 0 zero a=zero/\bin 1 zero a=a /\
    bin 0 one a=a/\bin 1 one a=one:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws:neg zero=one/\neg one=zero:=by simp [neg,zero,one]
private lemma operand_cases {w:List Sig} {a:Sig} (h:represented w a) :
    a=zero\/a=one\/a ∈ w/\proper a:=by
  by_cases hz:a=zero
  · exact Or.inl hz
  by_cases ho:a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,allowed u d/\a ∈ w/\b ∈ w/\proper a/\proper b/\a ≠ b/\z=bin d a b
private lemma bin_rep {u w a b} (d:Nat) (hd:allowed u d) (ha:represented w a) (hb:represented w b)
    (no:u=true->a ≠ one/\b ≠ one) :
    represented w (bin d a b)\/witness u w (bin d a b):=by
  have rz:represented w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:represented w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he:a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b)\/witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b=bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v:Sig} (h:v=zero\/v=one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact repr_const (Or.inl rfl)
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
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil=>exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l=>simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil=>exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
    (hz:represented w z\/(c=1/\witness u w z)) (sub:∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k'<=k + c/\Live u target k' S'/\∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h, ?_⟩
      intro a ha
      have hu:a ∈ w\/a=z:=by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht:Live u target k (insert (bin d a b) U):=by simpa [U,Finset.insert_erase hm] using h
        have hu:∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf:bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h, ?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs:List Gate) (w:List Sig)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2)
    (mono:u=false->∀ g ∈ gs,isNot g=false)
    (hp:proper target) (hout:target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k<=gs.countP (fun g=>!isNot g)/\Live u target k S/\∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (by simp [ha]))
      (fun hu a ha=>mono hu a (by simp [ha])) hout
    have rep:=gate_rep u w g (legal g (by simp)) (fun hu=>mono hu g (by simp))
    rw [List.map_append] at hs
    have rep':represented (w.map (nrm u)) (nrm u (gv w g)) \/
        ((if isNot g then 0 else 1)=1/\witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=pull_gate ht rep' hs
    refine ⟨l,T, ?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:isNot g <;> simp [hn] at hl ⊢ <;> omega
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
      rw [bit_prime];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _)=(_ || _)
      rw [bit_prime];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero)=!false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma execute_bits (gs:List Gate) (i) (w:List Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _=_
    rw [ih _ (fun a ha=>hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R:Type):=R->Bool
def inv {R} (a:Wire R):Wire R:=fun r=>!(a r)
def combine {R} (isOr:Bool) (a b:Wire R):Wire R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def comb {R} (d:Nat) (a b:Wire R):Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a:Wire R):Prop := ∃ b:Bool,a=fun _=>b
noncomputable def cost {R} (a:Wire R):Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs:List (Wire R)):Nat:=(xs.map cost).sum
def Available {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool\/Constant v\/(u=true/\inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,Available u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat->List (Wire R)->Prop
  | 0,b=>b=roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank/\Available u bank a /\
      Available u bank b/\c=combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:Available u bank a) (hb:Available u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank->Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:Available u bank a)
      (hb:Available u bank b),motive p bank h ->
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h:Reach u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def kept {α:Type} (save:Bool) (x : α) (xs:List α):=if save then x :: xs else xs
def Run {R} (u:Bool) (goal:Wire R):Nat->List (Wire R)->Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:Wire R) (rest:List (Wire R)),allowed u op/\(a :: b :: rest).Perm zs /\
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:Wire R}:Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:Wire R} {s:Nat} {xs zs:List (Wire R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:Wire R} {s:Nat} {a b:Wire R} {rest:List (Wire R)} (op:Nat) (hd:allowed u op) (ka kb:Bool)
    (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))):Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:Wire R} {motive:∀ s ws,Run u goal s ws->Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h->motive s zs (Run.perm p h))
    (two:∀ {s a b rest} (op:Nat) (hd:allowed u op) (ka kb:Bool) (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h->motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a:Wire R) (xs):mass (a :: xs)=cost a + mass xs:=by simp [mass]
theorem mass_kept {R} (a:Wire R) (xs) (k:Bool):mass xs<=mass (kept k a xs):=by cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a)=a:=by funext r;simp [inv]
theorem cost_inv {R} (a:Wire R):cost (inv a)=cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h:Constant a
  · have h':=this.mpr h;simp only [cost,h,h', ↓reduceIte]
  · have h' : ¬Constant (inv a):=fun x=>h (this.mp x);simp only [cost,h,h', ↓reduceIte]
theorem avail_inv {R u} {bank:List (Wire R)} {a} (hu:u=true) (h:Available u bank a):Available u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b:Wire R} {bank}
    (h:Constant a\/Constant b) (ha:Available u bank a) (hb:Available u bank b):Available u bank (combine op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp [combine]⟩)
theorem available_cons {R u} {bank v} (w:Wire R) (h:Available u bank v):Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:Available u bank a) (hb:Available u bank b) :
    ∃ q next,Reach u roots q next/\Available u next (combine op a b) /\
      (∀ v,Available u bank v->Available u next v)/\q + cost a + cost b<=p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a\/Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h=>h, ?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a:=fun h=>c (Or.inl h)
    have cb : ¬Constant b:=fun h=>c (Or.inr h)
    exact ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h=>available_cons _ h,by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:Available u bank a) (hb:Available u bank b) :
    ∃ op x y,comb d a b=combine op x y/\Available u bank x/\Available u bank y/\cost x=cost a/\cost y=cost b:=by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:Available u bank a) (hb:Available u bank b) :
    ∃ q next,Reach u roots q next/\Available u next (comb d a b) /\
      (∀ v,Available u bank v->Available u next v)/\q + cost a + cost b<=p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a : α} {xs} (h:x ∈ kept k a xs):x=a\/x ∈ xs:=by cases k <;> simp_all [kept]
theorem contraction {R u} {goal:Wire R} (nc : ¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next/\Available u next goal/\q + mass ws<=p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=mass_kept a (kept kb b rest) ka
    have hlen':=mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv, ?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S:Type} (rows:S->R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem restrict_kept {R S:Type} (rows:S->R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (restrictRows rows)=kept k (restrictRows rows a) (ws.map (restrictRows rows)):=by cases k <;> simp [kept]
theorem restrict_comb {R S:Type} (rows:S->R) (d) (a b:Wire R) :
    restrictRows rows (comb d a b)=comb d (restrictRows rows a) (restrictRows rows b):=by unfold comb;split_ifs <;> rfl
theorem restrict_run {R S:Type} {u} (rows:S->R) {goal s ws} (h:Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢;exact Run.two op hd ka kb ih
theorem projected_bound {R S:Type} {u} (rows:S->R) {goal s ws} (h:Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (restrictRows rows)))
    (hl:∀ q bs,Reach u roots q bs->Available u bs (restrictRows rows goal)->L<=q) :
    L + mass (ws.map (restrictRows rows))<=p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=contraction nc (restrict_run rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f:Wire Row) (r:Row):bit r (table f)=f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn];simp [r.isLt]
theorem table_observe (v:Sig):table (observe v)=v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f:Wire Row):observe (table f)=f:=by funext r;exact bit_table f r
theorem obs_neg (a:Sig):observe (neg a)=inv (observe a):=by funext r;exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b)=comb d (observe a) (observe b):=by
  funext r;simp only [observe,bit_bin,comb];split_ifs <;> rfl
theorem map_kept {α β:Type} (f : α->β) (d:Bool) (a : α) (l:List α) :
    (kept d a l).map f=kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a : α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(kept k a l).Nodup:=by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k <;> simp [kept]
theorem list_run {u} {T:Sig} {k S} (h:Live u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset=S):Run u (observe T) k (v.map observe):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv;simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er:rest.toFinset=(U.erase a).erase b:=by simp [rest]
    have ar:a ∉ rest:=by simp [rest]
    have br:b ∉ rest:=by simp [rest]
    have hr:rest.Nodup:=Finset.nodup_toList _
    have bm:=kept_nd kb b rest hr br
    have am:a ∉ mid:=by cases h:kb <;> simp [mid,kept,h,hab,ar]
    have nd:=kept_nd ka a mid bm am
    have ht:tail.toFinset=U:=by
      change (kept ka a (kept kb b rest)).toFinset=U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa:a ∈ U <;> by_cases bb:b ∈ U <;> by_cases aj:j=a <;> by_cases bj:j=b <;> simp_all [ka,kb]
    have hf:bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm:(a :: b :: rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja:j=a <;> by_cases jb:j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f:Wire Row):table (inv f)=neg (table f):=by
  rw [← table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d:Bool) (f g:Wire Row):table (combine d f g)=prime d (table f) (table g):=by
  apply bit_ext;intro r;rw [bit_table,bit_prime,bit_table,bit_table];cases d <;> rfl
theorem available_rep {u} {bank:List (Wire Row)} {a} (h:Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i=>(bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(bit_table _ i).trans (bit_one i).symm)
  · have:=table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l<=p + k/\Live u T l V/\∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep:=prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩:=pull_gate (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all plainWord=true):w.map (nrm u)=w:=by
  have e:w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:plainWord T=true) (nR:roots.all plainWord=true)
    (h:Reach u (roots.map observe) p bank) (hit:Available u bank (observe T)) :
    ∃ k S,k<=p/\Live u T k S/\∀ a ∈ S,a ∈ roots:=by
  have hm:=available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr, ?_⟩
  have e:(roots.map observe).map table=roots:=by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h:Live u T k S) {r s:Row}
    (diff:bit r T ≠ bit s T):∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a=bit s a
      · refine ⟨b,by simp, ?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated:∀ v ∈ roots,v ≠ a->bit r v=bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=live_row_difference h diff
  by_cases veq:v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def rename (f:Row->Row) (a:Sig):=table fun r=>bit (f r) a
theorem bit_rename (f:Row->Row) (a:Sig) (r:Row):bit r (rename f a)=bit (f r) a:=bit_table _ _
theorem rename_bin (f:Row->Row) (d:Nat) (a b:Sig):rename f (bin d a b)=bin d (rename f a) (rename f b):=by
  apply bit_ext;intro r;simp only [bit_rename,bit_bin]
theorem rename_inj (f:Row->Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a=bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f:Row->Row):rename f zero=zero/\rename f one=one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h:Live u T k S) (f:Row->Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=rename_inj f onto
  obtain ⟨fz,fo⟩:=rename_constants f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h:Live u T k S) (none:u=false) {r s:Row}
    (pos:bit r T=true) (negRow:bit s T=false):∃ a ∈ S,bit r a=true/\bit s a=false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p:bit r a <;> cases q:bit s a <;> cases u:bit r b <;> cases z:bit s b <;> simp_all
      · cases p:bit r a <;> cases q:bit s a <;> cases u:bit r b <;> cases z:bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u:Bool) (roots:List Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank->Available u bank (observe T)->L<=p
def Impossible (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k<=cap->¬Live u T k S
def Essential (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T/\∀ v ∈ roots,v ≠ a->bit r v=bit s v
theorem lower_impossible {u roots T L} (hp:proper T) (nT:plainWord T=true) (nR:roots.all plainWord=true)
    (essential:∀ a ∈ roots,Essential T roots a)
    (noRun:Impossible u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=reach_live hp nT nR h ha
  have he:roots.toFinset=S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v:Sig} (hv:proper v) : ¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left (by simp)) hv
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l:List Sig} (h:l.Nodup) (a:Sig):(l.erase a).toFinset=l.toFinset.erase a:=by
  ext x;simp [h.mem_erase_iff]
theorem enum_step {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws, ∀ b ∈ ws, ∀ d,allowed u d->∀ ka kb,a ≠ b->bin d a b ∉ ws ->
      proper (bin d a b)->(childTwo ws a b d ka kb).length<=cap ->
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset=S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=live_proper tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset=(ws.toFinset.erase a).erase b:=by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,erase_fin hn a]
    have ke:(kept ka a (kept kb b rest)).toFinset=U:=by
      rw [kept_fin,kept_fin,er,he]
      ext j
      simp only [ka,kb,decide_eq_true_eq]
      by_cases ja:j=a
      · subst ja;by_cases haU:j ∈ U <;> split_ifs <;> simp [haU,hab]
      · by_cases jb:j=b
        · subst jb;by_cases hbU:j ∈ U <;> split_ifs <;> simp [hbU,ja]
        · split_ifs <;> simp [ja,jb]
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases kb <;> simp [kept,ar,hab]
    have nd:(childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(childTwo ws a b d ka kb).toFinset=insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset=_;simp [ke]
    have sc:=live_size tail
    have len:(childTwo ws a b d ka kb).length<=cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def W (a:Nat):Sig:=BitVec.ofNat 256 a
def full:Nat:=ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p:Nat):tbF w p=w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1)=(w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r:Nat):Nat.beq (Nat.mod r 2) 1=Nat.testBit r 0:=by
  rw [Nat.testBit_zero]
  show (r % 2 == 1)=decide (r % 2=1)
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def xN:Nat->Nat
  | 0=>ofL [768614336404564650,768614336404564650,768614336404564650,768614336404564650,43690]
  | 1=>ofL [922337203685477580,922337203685477580,922337203685477580,922337203685477580,52428]
  | 2=>ofL [67818912035696880,1085102592571150095,67818912035696880,1085102592571150095,61680]
  | 3=>ofL [1081144290312257280,4486075893411855,71777214294589695,1148435428713435120,65280]
  | 4=>ofL [1152640033925038080,1148417973697904655,1080865010063769855,17591917613055,65535]
  | 5=>ofL [1152921500311879680,1152921435887370255,1152920405095219455,1152903912420806655,65535]
  | 6=>ofL [0,1152921504606846960,255,1152921504606842880,65535]
  | _=>ofL [0,0,1152921504606846720,1152921504606846975,65535]
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r:Row) (a:Nat):bit r (W a)=a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp [r.isLt]
theorem tb_land (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b:Nat} (h:a ≠ b):Nat.beq a b=false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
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
  · unfold nb;rw [nbeq h0,nbeq h1,nbeq h2];simp only [h0,h1,h2, ↓reduceIte]
    change (Nat.xor b (Nat.land a b)).testBit r.val=_
    rw [tb_xor,tb_land];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u:Bool) (o:Nat) (h:(u || Nat.blt o 2)=true):∃ e,allowed u e/\∀ a b,bin o a b=bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp [bin,h0,h1,h2]
theorem W_zero:W 0=zero:=rfl
theorem full_lt:full < 2 ^ 256:=by decide
theorem full_eq_sub:full=2 ^ 256 - 1:=by decide
theorem full_tb (r:Row):full.testBit r.val=true:=by
  rw [full_eq_sub,Nat.testBit_two_pow_sub_one];simp [r.isLt]
theorem W_full:W full=one:=by
  apply bit_ext;intro r;rw [bit_W,bit_one];exact full_tb r
theorem W_inj {a b:Nat} (ha:a < 2 ^ 256) (hb:b < 2 ^ 256) (h:W a=W b):a=b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R:List Nat):List Sig:=R.map fun i=>W (xN i)
def LowN (u:Bool) (R:List Nat) (T L:Nat):Prop:=Lower u (rootsW R) (W T) L
abbrev SliceD:=Nat × Nat × List Nat × Bool
def SliceProp (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row->Row) (roots:List Sig),(∀ r,bit (f r) (W s.1)=true) /\
    (∀ a ∈ rootsW R,Available u (roots.map observe) (restrictRows f (observe a))) /\
    ¬Constant (restrictRows f (observe (W T))) /\
    ∀ p bank,Reach u (roots.map observe) p bank->Available u bank (restrictRows f (observe (W T)))->s.2.1<=p) /\
  ∀ v ∈ s.2.2.1,v ∈ R
def baseOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 256) && !(tbF T 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i=>!(tbF (xN i) 0)) &&
  E.all (fun e=>decide (e.2.1 < 256) && decide (e.2.2 < 256) && (tbF T e.2.1 != tbF T e.2.2) &&
    R.all (fun i=>i == e.1 || tbF (xN i) e.2.1 == tbF (xN i) e.2.2))
abbrev BaseP (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 256/\plainWord (W T)=true/\(rootsW R).Nodup/\(rootsW R).all plainWord=true /\
  (∀ a ∈ rootsW R,Essential (W T) (rootsW R) a)/\proper (W T)
theorem baseOK_ok {T R E} (h:baseOK T R E=true):BaseP T R:=by
  simp only [baseOK,tbF_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,Essential (W T) (rootsW R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩, ?_, ?_⟩
    · rw [bit_W,bit_W];simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [bit_W,bit_W]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_,nd, ?_,ess, ?_⟩
  · have:bit 0 (W T)=false:=(bit_W 0 T).trans h0;simp [plainWord,this]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i))=false:=(bit_W 0 _).trans (by simpa using pr i hi);simp [plainWord,this]
  · cases R with
    | nil=>simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh;rw [hh,bit_zero,bit_zero] at hd;exact hd rfl
      · intro hh;rw [hh,bit_one,bit_one] at hd;exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E=true) (h:Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K + 2<=R.length):LowN u R T (K + 1):=by
  apply lowOf hB
  intro k hk run
  have b:=baseOK_ok hB
  have:=live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1,rootsW,List.length_map] at this
  omega
theorem xN_tb:∀ (i:Fin 8) (q:Fin 256),(xN i.val).testBit q.val=q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def nodupB:List Nat->Bool
  | []=>true
  | x :: xs=>!(xs.contains x) && nodupB xs
theorem nodupB_ok {l:List Nat} (h:nodupB l=true):l.Nodup:=by
  induction l with
  | nil=>simp
  | cons x xs ih =>
    simp only [nodupB,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def rowOf:List Nat->Nat->Nat->Nat
  | [],w,_=>w
  | v :: vs,w,r=>rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i:Nat) (b:Bool) :
    (if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b && decide (i=v)):=by
  cases b
  · simp
  · simp only [↓reduceIte,Bool.true_and]
    by_cases h:i=v
    · subst h;simp
    · simp [h,Ne.symm h]
theorem rowOf_lt (vs:List Nat) (w r:Nat) (hw:w < 256) (hv:∀ v ∈ vs,v < 8) :
    rowOf vs w r < 256:=by
  induction vs generalizing w r with
  | nil=>exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx=>hv x (List.mem_cons_of_mem v hx))
    have hv8:v < 8:=hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0) < 2 ^ 8
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv8
    · decide
theorem rowOf_tb_not_mem (vs:List Nat) (w r i:Nat) (hi:i ∉ vs) :
    (rowOf vs w r).testBit i=w.testBit i:=by
  induction vs generalizing w r with
  | nil=>rfl
  | cons v vs ih =>
    have hne:i ≠ v:=fun h=>hi (h ▸ List.mem_cons_self ..)
    have hni:i ∉ vs:=fun h=>hi (List.mem_cons_of_mem v h)
    rw [rowOf,ih _ _ hni,tb_lor,tb_bit_add]
    simp [hne]
theorem rowOf_tb_get (vs:List Nat) (w r j:Nat) (hj:j < vs.length) (nd:vs.Nodup)
    (hw:∀ v ∈ vs,w.testBit v=false) :
    (rowOf vs w r).testBit vs[j]=r.testBit j:=by
  induction vs generalizing w r j with
  | nil=>simp at hj
  | cons v vs ih =>
    obtain ⟨hv_not,nd_vs⟩:=List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf,List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not,tb_lor,tb_bit_add,hw v (List.mem_cons_self ..),mod2_eq_tb]
      simp
    | succ j =>
      simp only [rowOf,List.getElem_cons_succ]
      have hj':j < vs.length:=by simp at hj;exact hj
      have hw':∀ x ∈ vs,(Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0)).testBit x=false:=by
        intro x hx
        have hxv:x ≠ v:=fun h=>hv_not (h ▸ hx)
        rw [tb_lor,tb_bit_add,hw x (List.mem_cons_of_mem v hx)]
        simp [hxv]
      rw [ih _ (r / 2) j hj' nd_vs hw']
      rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
def sliceChk (u:Bool) (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat) (vs:List Nat) (w:Nat) (flip:Bool):Bool :=
  (!flip || u) &&
  Nat.blt w 256 &&
  R.all (fun i=>Nat.blt i 8) &&
  vs.all (fun v=>R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j=>Nat.blt j 8 && R'.contains j) &&
  (List.range 256).all (fun r=>let q:=rowOf vs w r;tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB:baseOK T R E=true) (hB':baseOK G R' E' = true)
    (hL:LowN u R' G L) (h:sliceChk u R T R' G d vs w flip=true):SliceProp u R T (d,L,vs,flip):=by
  have b':=baseOK_ok hB'
  simp only [sliceChk,tbF_eq,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu,hw128⟩,hR7⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv8:∀ v ∈ vs,v < 8:=fun v hv'=>hR7 v (hvs v hv').1
  have nd_vs:vs.Nodup:=nodupB_ok hnd
  let f:Row->Row:=fun r=>⟨rowOf vs w r.val,rowOf_lt vs w r.val hw128 hv8⟩
  have fe (r:Row) (a:Nat):bit (f r) (W a)=a.testBit (f r).val:=bit_W _ _
  have hdom:∀ r,bit (f r) (W d)=true:=fun r=>(fe r d).trans (hr r.val r.isLt).1
  have hav:∀ a ∈ rootsW R,Available u ((rootsW R').map observe) (restrictRows f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have hi8:i < 8:=hR7 i hi
    by_cases hiv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hiv
      obtain ⟨hj8,hjR'⟩:=hR' j hj
      have e:restrictRows f (observe (W (xN vs[j])))=observe (W (xN j)):=by
        funext r
        change bit (f r) (W (xN vs[j]))=bit r (W (xN j))
        rw [fe,bit_W,xN_tb ⟨vs[j],hi8⟩ (f r),xN_tb ⟨j,hj8⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx=>(hvs x hx).2)
      rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e:restrictRows f (observe (W (xN i)))=fun _=>w.testBit i:=by
        funext r
        change bit (f r) (W (xN i))=w.testBit i
        rw [fe,xN_tb ⟨i,hi8⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i,e⟩)
  refine ⟨⟨f,rootsW R',hdom,hav, ?_, ?_⟩,fun v hv'=>(hvs v hv').1⟩
  · cases flip
    · have obs:restrictRows f (observe (W T))=observe (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,bit_W]
        exact (by simpa using (hr r.val r.isLt).2:T.testBit (rowOf vs w r.val)=G.testBit r.val)
      rw [obs];exact observe_proper b'.2.2.2.2.2
    · have hu:u=true:=by simpa using hfu
      have obs:restrictRows f (observe (W T))=inv (observe (W G)):=by
        funext r;change bit (f r) (W T)=!(bit r (W G));rw [fe,bit_W]
        have hq:=(hr r.val r.isLt).2
        cases ht:T.testBit (rowOf vs w r.val) <;> cases hg:G.testBit r.val <;> simp_all
      rw [obs];exact fun hc=>observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))];exact inv_constant hc)
  · cases flip
    · have obs:restrictRows f (observe (W T))=observe (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,bit_W]
        exact (by simpa using (hr r.val r.isLt).2:T.testBit (rowOf vs w r.val)=G.testBit r.val)
      rw [obs];exact hL
    · have hu:u=true:=by simpa using hfu
      have obs:restrictRows f (observe (W T))=inv (observe (W G)):=by
        funext r;change bit (f r) (W T)=!(bit r (W G));rw [fe,bit_W]
        have hq:=(hr r.val r.isLt).2
        cases ht:T.testBit (rowOf vs w r.val) <;> cases hg:G.testBit r.val <;> simp_all
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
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
abbrev RF (f:Row->Row) (v:Nat):Wire Row:=restrictRows f (observe (W v))
def PS (u:Bool) (f:Row->Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,Available u bank (RF f v)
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
      rw [← rf_land dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom];exact ⟨true,rfl⟩
    simp only [cost,c, ↓reduceIte];exact Nat.le_refl 1
theorem av_ok {u} {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v=true):Available u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e':=avail_inv hu e;rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row->Row} {roots bank p P} (o a b:Nat) (ho:opOK u o=true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:Available u bank (RF f a)) (hb:Available u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next/\PS u f next P/\Available u next (RF f (nb o a b))/\∀ v,Available u bank v->Available u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b)=comb e (RF f a) (RF f b):=by unfold RF;rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>available_cons _ (hP v hv), ?_,fun v hv=>available_cons _ hv⟩
  rw [hn,e1];exact Or.inl (by simp)
theorem getD_ps {u} {f:Row->Row} {bank P} (hP:PS u f bank P) (i:Nat):Available u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f:Row->Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P):∃ next,Reach u roots (p + cs.length) next/\PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big:∃ next,Reach u roots (p + 1) next/\PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1)=p + 1 + cs.length by omega];exact o1,o2⟩
abbrev CutV:=Nat × Nat × Nat × List Nat
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  let dm:=Nat.xor d m
  P.any (fun x=>Nat.beq x m || (u && Nat.beq x dm))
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
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem avD_ok {u} {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d))=true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av,avD] using h)
theorem cutRest_ok {u} {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),cutRest u d P l acc=some s0 ->
      (∀ v ∈ l,Available u bank (RF f v))/\acc + sumc d l=s0
  | [],acc,s0,h=>by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [sumc,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cutRest at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true, ↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true, ↓reduceIte] at h;cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs))=s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs))=s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (l:List Nat) :
    sumc d l<=mass (l.map (RF f)):=by
  induction l with
  | nil=>simp [sumc]
  | cons v l ih=>rw [List.map_cons,mass_cons];exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f:Row->Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l<=mass (kept ka (RF f a) l):=by
  cases ka
  · simp [keepC,kept]
  · simp only [kept,ite_true,mass_cons];exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row->Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row->Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1)=true) /\
    ¬Constant (restrictRows f (observe (W T)))/\Reach u (roots.map observe) c.2.2.1 bank/\PS u f bank c.2.2.2 /\
    ∀ p bank,Reach u (roots.map observe) p bank->Available u bank (restrictRows f (observe (W T)))->c.2.1<=p
theorem cut_sound {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o=true)
    (nd:(kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cutRest_ok dom hP rest 0 s0 hr0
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
      · rw [hx] at h;simp at h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma))=false by cases ka with | false=>rfl | true=>simp [hka rfl],Bool.false_eq_true, ↓reduceIte] at h
    have hkb:kb=true->(cb || avD u c.1 c.2.2.2 mb)=true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h;simp at h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb))=false by cases kb with | false=>rfl | true=>simp [hkb rfl],Bool.false_eq_true, ↓reduceIte] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b):=by
      have e1:(bif cz then 1 else 0)=cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0)=keepC c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0)=keepC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key:∃ q bank',Reach u (roots.map observe) q bank'/\PS u f bank' c.2.2.2/\Available u bank' (RF f (nb o a b)) /\
        (∀ v,Available u bank v->Available u bank' v) /\
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true, ↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h=>h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),Available u bank' v:=by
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
    have bound:=projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,mass_cons] at bound
    have m1:=mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=mass_keep dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
theorem disjoint_add_eq_xor (x y:Nat) (h:x &&& y=0):x + y=x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x=0
    · subst hx;simp
    · have h0:x.testBit 0=false\/y.testBit 0=false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x &&& y) / 2=(x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih':=ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv:(x ^^^ y) / 2=x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2=0\/x % 2=1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2=0\/y % 2=1:=Nat.mod_two_eq_zero_or_one y
      have hxm:(x ^^^ y) % 2=(x + y) % 2:=by
        have hb:(x ^^^ y).testBit 0=(x + y).testBit 0:=by
          simp only [Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1,h2,Nat.add_mod] at h0 ⊢
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        simp at hb ⊢
      have hc:(x + y) / 2=x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero,h1,h2] at h0 <;> omega
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b:Nat):b - (a &&& b)=(a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b)=0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b)=b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i=_
  rw [Nat.and_comm a b]
  have he:=and_sub_eq_xor b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v=v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp [hi]
  · have hv0:v.testBit i=false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi,hv0]
theorem sub_allM_tb {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i=!(v.testBit i):=by
  conv_lhs=>rw [← allM_land_eq hv]
  rw [sub_land_tb,Nat.testBit_two_pow_sub_one]
  simp [hi]
theorem exists_false_tb_of_lt_ne_all {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1)=false) :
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
  | m + 1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N:Nat):∀ (m x:Nat),x < 2 ^ N->Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp [mkRep]
  | m + 1,x,hx=>by
    have ih:=mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one, ← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1<=2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _=mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _=(x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _<=2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _=2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem mul_mkRep_tb (N:Nat):∀ (m x:Nat),x < 2 ^ N->∀ i j,i < m->j < N ->
    (Nat.mul x (mkRep N m)).testBit (i * N + j)=x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (mkRep N (m + 1))=2 ^ N * Nat.mul x (mkRep N m) + x:=by
      change x * (1 + mkRep N m * 2 ^ N)=_
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x, ← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp [hj]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1:N<=Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j, ← Nat.add_assoc,Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM N:Nat) (w:Nat):List Nat->Nat
  | []=>0
  | p :: ps=>Nat.lor (bif tbF w p then blkM else 0) (Nat.mul (packU blkM N w ps) (Nat.pow 2 N))
theorem packU_lt (N w:Nat):∀ P:List Nat,packU (Nat.sub (Nat.pow 2 N) 1) N w P < 2 ^ (P.length * N)
  | []=>by simp [packU]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    unfold packU
    rw [List.length_cons,Nat.succ_mul,tbF_eq]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w:Nat):∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) N w P).testBit (i * N + j)=w.testBit P[i]
  | [],_,_,hi,_=>by simp at hi
  | p :: ps,i,j,hi,hj=>by
    unfold packU
    rw [tb_lor,tbF_eq]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) N w ps) (Nat.pow 2 N)).testBit j=false:=by
        change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit j=false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N=packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft];simp [show ¬(j ≥ N) by omega]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp [Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j=true
        rw [Nat.testBit_two_pow_sub_one];simp [hj]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j)=false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
      rw [h1,Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit (Nat.succ i' * N + j)=_
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N=packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub:i' * N + N + j - N=i' * N + j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp at hi;exact hi) hj
def packVraw (w:Nat):List Nat->Nat
  | []=>0
  | q :: qs=>Nat.lor (bif tbF w q then 1 else 0) (Nat.mul (packVraw w qs) 2)
theorem packVraw_lt (w:Nat):∀ Q:List Nat,packVraw w Q < 2 ^ Q.length
  | []=>by simp [packVraw]
  | q :: qs=>by
    have ih:=packVraw_lt w qs
    unfold packVraw;rw [List.length_cons,Nat.pow_succ,tbF_eq]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w qs * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2=2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (packVraw w Q).testBit j=w.testBit Q[j]
  | [],_,hj=>by simp at hj
  | q :: qs,j,hj=>by
    unfold packVraw;rw [tb_lor,tbF_eq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (packVraw w qs) 2).testBit 0=false:=by
        change (packVraw w qs * 2).testBit 0=false
        rw [show packVraw w qs * 2=packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft];simp
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit q then 1 else 0).testBit (j' + 1)=false:=by
        apply Nat.testBit_eq_false_of_lt
        have:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (packVraw w qs * 2).testBit (j' + 1)=_
      rw [show packVraw w qs * 2=packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1)=true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp at hj;exact hj)
theorem killMask_sound {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 256 && T.testBit p)=true)
    (hQ:Q.all (fun q=>Nat.blt q 256 && !(T.testBit q))=true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1)=false)
    (hcov:∀ i j (hi:i < P.length) (hj:j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j)=false ->
      if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j])=true) :
    Impossible uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=exists_false_tb_of_lt_ne_all hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length=0:=by omega
    rw [he0,Nat.mul_zero] at hidx;omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j=idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0:∀ w ∈ l,if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j])=true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=mono_row_difference run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W];exact hpi.2) (by rw [bit_W];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp [hvp,hvq] at hwx
  · obtain ⟨v,hv,hne'⟩:=live_row_difference run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2];simp)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [bit_W,bit_W];exact hw0 x hx
def KWOwn (S:Finset Sig) (T:Sig) (owns:Sig->Row->Row->Prop):Prop :=
  (∀ p n,bit p T=true->bit n T=false->∃ v,owns v p n) /\
  (∀ v p n,owns v p n->v ∈ S/\bit p v=true/\bit n v=false) /\
  (∀ v w p n,owns v p n->owns w p n->v=w) /\
  (∀ v p n p' n',owns v p n->owns v p' n'->owns v p n')
abbrev KWRooms (S:Finset Sig) (T:Sig):={o:Sig->Row->Row->Prop // KWOwn S T o}
def KWRooms.owns {S T} (H:KWRooms S T):Sig->Row->Row->Prop:=H.1
theorem KWRooms.total {S T} (H:KWRooms S T):∀ p n,bit p T=true->bit n T=false->∃ v,H.owns v p n:=H.2.1
theorem KWRooms.valid {S T} (H:KWRooms S T) {v p n}:H.owns v p n->v ∈ S/\bit p v=true/\bit n v=false:=H.2.2.1 v p n
theorem KWRooms.unique {S T} (H:KWRooms S T) {v w p n}:H.owns v p n->H.owns w p n->v=w:=H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H:KWRooms S T) {v p n p' n'}:H.owns v p n->H.owns v p' n'->H.owns v p n':=H.2.2.2.2 v p n p' n'
theorem kwLeaf (T:Sig):Nonempty (KWRooms {T} T):=by
  refine ⟨⟨fun v p n=>v=T/\bit p T=true/\bit n T=false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn;exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩;exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩;rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩;exact ⟨rfl,hp,hn⟩
theorem kwFork {T:Sig} {U:Finset Sig} {a b:Sig} {d:Nat} (d01:d=0\/d=1) (hab:a ≠ b) (ha:a ∉ U) (hb:b ∉ U)
    (hz:bin d a b ∉ U) (H:KWRooms (insert (bin d a b) U) T):Nonempty (KWRooms (insert a (insert b U)) T):=by
  classical
  let z:=bin d a b
  let own:Sig->Row->Row->Prop:=fun v p n=>(v ∈ U/\H.owns v p n) \/
    (H.owns z p n/\v=(if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b)))
  have pickU:∀ (p n:Row),(if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b)) ∉ U:=by
    intro p n;split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩:=H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩;rw [show v=z from e] at hv;exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩:=H.valid hv
      change bit p (bin d a b)=true at hp
      change bit n (bin d a b)=false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa:bit p a <;> cases na:bit n a <;> cases pb:bit p b <;> cases nb':bit n b <;> simp_all
      · cases pa:bit p a <;> cases na:bit n a <;> cases pb:bit p b <;> cases nb':bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw];exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv];exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h:d=0
      · simp only [h, ↓reduceIte] at e2 ⊢;exact e2
      · simp only [h, ↓reduceIte] at e1 ⊢;exact e1
theorem kwTight {T:Sig} {k:Nat} {S:Finset Sig} (run:Live false T k S) (tight:S.card=k + 1) :
    Nonempty (KWRooms S T):=by
  induction k generalizing S with
  | zero=>obtain ⟨rfl,_⟩:=run;exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩:=run
    have fresh:bin d a b ∉ U:=fun h=>hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li:=live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1:=Finset.card_insert_le a (insert b U)
    have le2:=Finset.card_insert_le b U
    have ha:a ∉ U:=by intro h;rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h:a ∈ insert b U)] at tight;omega
    have hb:b ∉ U:=by intro h;rw [Finset.insert_eq_of_mem h] at tight le1;omega
    have eq:(insert (bin d a b) U).card=k + 1:=by rw [Finset.card_insert_of_notMem fresh];omega
    obtain ⟨H⟩:=ih tail eq
    have d01:d=0\/d=1:=by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l:List Nat) (p n a:Nat):Bool :=
  Nat.blt p 256 && Nat.blt n 256 && l.all (fun x=>!(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def kwOK (T:Nat) (q:KwD):Bool :=
  Nat.blt q.1 256 && Nat.blt q.2.1 256 && Nat.blt q.2.2.1 256 &&
  Nat.blt q.2.2.2.1 256 && Nat.blt q.2.2.2.2.1 256 && Nat.blt q.2.2.2.2.2 256 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 && !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def mkKwM (q:KwD):KwM :=
  let bp:=Nat.pow 2 q.1
  let bn:=Nat.pow 2 q.2.1
  let bq1:=Nat.pow 2 q.2.2.1
  let bp1:=Nat.pow 2 q.2.2.2.1
  let bq2:=Nat.pow 2 q.2.2.2.2.1
  let bp2:=Nat.pow 2 q.2.2.2.2.2
  (Nat.lor bp bq1,bp,Nat.lor bp1 bn,bp1,Nat.lor bp bq2,bp,Nat.lor bp2 bn,bp2,Nat.lor bp bn,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2:Nat):Nat->List Nat->Bool × Nat
  | a,[]=>(true,a)
  | a,w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false,0)
    else kwScan m1 e1 m2 e2 a ws
def kwFast (l:List Nat) (q:KwM):Bool :=
  let r1:=kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.2.1) q.2.1)
    else let r2:=kwScan q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l:List Nat} {T p n a:Nat} (H:KWRooms ((l.map W).toFinset) (W T))
    (h:only l p n a=true) (tp:T.testBit p=true) (tn:T.testBit n=false) :
    ∃ (hp:p < 256) (hn:n < 256),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩:=by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩:=h
  refine ⟨hp,hn, ?_⟩
  obtain ⟨v,hv⟩:=H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W];exact tp) (by rw [bit_W];exact tn)
  obtain ⟨hm,h1,h2⟩:=H.valid hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1;exact Bool.noConfusion h1
  · rw [h] at h2;exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv;exact hv
theorem shl1_tb_self (p:Nat):(Nat.pow 2 p).testBit p=true:=by
  change (2 ^ p).testBit p=true;rw [Nat.testBit_two_pow];simp
theorem shl1_tb_ne {p i:Nat} (h:i ≠ p):(Nat.pow 2 p).testBit i=false:=by
  change (2 ^ p).testBit i=false;rw [Nat.testBit_two_pow];simp [Ne.symm h]
theorem shl1_ne_zero (p:Nat):Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q:Nat} (hpq:p ≠ q) (w:Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)=(w.testBit p && !(w.testBit q)):=by
  cases hwp:w.testBit p <;> cases hwq:w.testBit q
  · simp only [Bool.false_and]
    by_contra h
    simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x=>x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e
    exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h
    simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x=>x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e
    exact Bool.noConfusion e
  · simp only [Bool.true_and,Bool.not_false]
    have heq:Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))=Nat.pow 2 p:=by
      apply Nat.eq_of_testBit_eq;intro i
      rw [tb_land,tb_lor]
      by_cases hip:i=p
      · subst hip;rw [hwp,shl1_tb_self];simp
      · by_cases hiq:i=q
        · subst hiq;rw [hwq,shl1_tb_ne hip];simp
        · rw [shl1_tb_ne hip,shl1_tb_ne hiq,Bool.or_false,Bool.and_false]
    rw [heq,Nat.beq_refl]
  · simp only [Bool.true_and,Bool.not_true]
    by_contra h
    simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x=>x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,tb_lor,hwq,shl1_tb_self,Bool.or_true,Bool.true_and,shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2:Nat} (he1:e1 ≠ 0) (he2:e2 ≠ 0) :
    ∀ (ws:List Nat) (a:Nat),
    (kwScan m1 e1 m2 e2 a ws).1=true ->
    (a ≠ 0->(kwScan m1 e1 m2 e2 a ws).2=a) /\
    (∀ w ∈ ws,(Nat.beq (Nat.land w m1) e1=true\/Nat.beq (Nat.land w m2) e2=true)->w=(kwScan m1 e1 m2 e2 a ws).2) /\
    ((kwScan m1 e1 m2 e2 a ws).2=0\/(kwScan m1 e1 m2 e2 a ws).2=a\/(kwScan m1 e1 m2 e2 a ws).2 ∈ ws):=by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _=>rfl,fun _ hw=>False.elim (by cases hw),Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc:(Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc,Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc':Nat.beq (Nat.land w m1) e1=false/\Nat.beq (Nat.land w m2) e2=false:=Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1,ih2,ih3⟩:=ih a h
      refine ⟨ih1,fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx;rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0:w ≠ 0:=by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e:=Nat.eq_of_beq_eq_true h1;rw [hw] at e;change (0 &&& m1)=e1 at e;rw [Nat.zero_and] at e;exact he1 e.symm
        · have e:=Nat.eq_of_beq_eq_true h2;rw [hw] at e;change (0 &&& m2)=e2 at e;rw [Nat.zero_and] at e;exact he2 e.symm
      cases ha0:Nat.beq a 0
      · simp only [ha0,Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw:Nat.beq a w
        · simp only [haw,Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw:a=w:=Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1,ih2,ih3⟩:=ih a h
          refine ⟨ih1,fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0=>by rw [h0,Nat.beq_refl] at ha0;exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0:a=0:=Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1,ih2,_⟩:=ih w h
        have hrw:(kwScan m1 e1 m2 e2 w ws).2=w:=ih1 hw0
        refine ⟨fun ha=>absurd ea0 ha,fun x hx hcx => ?_,Or.inr (Or.inr (by rw [hrw];exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a:Nat} (hp:p < 256) (hn:n < 256) (hpn:p ≠ n) (l:List Nat)
    (h:∀ w ∈ l,Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p)=true->w=a) :
    only l p n a=true:=by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨hp,hn⟩,fun w hw => ?_⟩
  cases hwp:w.testBit p
  · left;left;rfl
  · cases hwn:w.testBit n
    · right;rw [h w hw (by rw [bitPair_eq hpn,hwp,hwn];rfl),Nat.beq_refl]
    · left;right;rfl
theorem kw_sound {T k:Nat} {l:List Nat} (nd:(l.map W).Nodup) (size:l.length=k + 1) (lt:∀ x ∈ l,x < 2 ^ 256) (q:KwD)
    (hT:kwOK T q=true) (h:kwFast l (mkKwM q)=true):Impossible false (W T) k (l.map W).toFinset:=by
  intro k' hk run
  have lb:=live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩:=kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map];omega)
  simp only [kwOK,tbF_eq,Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,hq1⟩,hp1⟩,hq2⟩,hp2⟩,t1⟩,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩:=hT
  have ne_T:∀ x y,T.testBit x=true->T.testBit y=false->x ≠ y:=fun x y hx hy e=>by
    subst e;rw [hx] at hy;exact Bool.noConfusion hy
  have pq1:q.1 ≠ q.2.2.1:=ne_T _ _ t1 t5
  have p1n:q.2.2.2.1 ≠ q.2.1:=ne_T _ _ t2 t4
  have pq2:q.1 ≠ q.2.2.2.2.1:=ne_T _ _ t1 t6
  have p2n:q.2.2.2.2.2 ≠ q.2.1:=ne_T _ _ t3 t4
  have pn:q.1 ≠ q.2.1:=ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1,hrest⟩:=h
  obtain ⟨_,cov1,mem1_r⟩:=kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1:=only_of_cov hp hq1 pq1 l (fun w hw hc=>cov1 w hw (Or.inl hc))
  have ho2:=only_of_cov hp1 hn p1n l (fun w hw hc=>cov1 w hw (Or.inr hc))
  obtain ⟨_,_,o1⟩:=only_own H ho1 t1 t5
  obtain ⟨_,_,o2⟩:=only_own H ho2 t2 t4
  have own:=H.rect o1 o2
  have r1_lt:(kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 256:=by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0];exact Nat.two_pow_pos 256
    · rw [h0];exact Nat.two_pow_pos 256
    · exact lt _ hm
  cases hc:(Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false,Bool.and_eq_true,Bool.not_eq_true'] at hrest
    obtain ⟨hr2,hneq⟩:=hrest
    obtain ⟨_,cov2,mem2_r⟩:=kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3:=only_of_cov hp hq2 pq2 l (fun w hw hc=>cov2 w hw (Or.inl hc))
    have ho4:=only_of_cov hp2 hn p2n l (fun w hw hc=>cov2 w hw (Or.inr hc))
    obtain ⟨_,_,o3⟩:=only_own H ho3 t1 t6
    obtain ⟨_,_,o4⟩:=only_own H ho4 t3 t4
    have ee:=H.unique own (H.rect o3 o4)
    have r2_lt:(kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 256:=by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0];exact Nat.two_pow_pos 256
      · rw [h0];exact Nat.two_pow_pos 256
      · exact lt _ hm
    have:=W_inj r1_lt r2_lt ee
    rw [this,Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc,Bool.cond_true,Bool.not_eq_true',bitPair_eq pn] at hrest
    have v:=(H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at hrest
    exact Bool.noConfusion hrest
def sepFast (l:List Nat) (m:Nat):Bool :=
  l.all fun w=>let x:=Nat.land w m;Nat.beq x 0 || Nat.beq x m
theorem sep_sound {T k:Nat} {l:List Nat} (q:KwD) (hq:kwOK T q=true)
    (h:sepFast l (mkKwM q).1=true):Impossible true (W T) k (l.map W).toFinset:=by
  simp only [kwOK,tbF_eq,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hq
  have hp:q.1 < 256:=hq.1.1.1.1.1.1.1.1.1.1.1
  have hq1:q.2.2.1 < 256:=hq.1.1.1.1.1.1.1.1.1.2
  have tp:T.testBit q.1=true:=hq.1.1.1.1.1.2
  have tq:T.testBit q.2.2.1=false:=hq.1.2
  simp only [sepFast,List.all_eq_true,Bool.or_eq_true] at h
  intro k' _ run
  obtain ⟨v,hv,hdiff⟩:=live_row_difference run (r:=⟨q.1,hp⟩) (s:=⟨q.2.2.1,hq1⟩)
    (by rw [bit_W,bit_W,tp,tq];simp)
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hdiff;rw [bit_W,bit_W]
  have hm:(mkKwM q).1=Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1):=rfl
  rcases h w hw with h0 | h1
  · have hwe:=Nat.eq_of_beq_eq_true h0
    rw [hm] at hwe
    have e1:=congrArg (fun z=>z.testBit q.1) hwe
    have e2:=congrArg (fun z=>z.testBit q.2.2.1) hwe
    rw [tb_land,tb_lor,shl1_tb_self,Bool.true_or,Bool.and_true,Nat.zero_testBit] at e1
    rw [tb_land,tb_lor,shl1_tb_self,Bool.or_true,Bool.and_true,Nat.zero_testBit] at e2
    rw [e1,e2]
  · have hwe:=Nat.eq_of_beq_eq_true h1
    rw [hm] at hwe
    have e1:=congrArg (fun z=>z.testBit q.1) hwe
    have e2:=congrArg (fun z=>z.testBit q.2.2.1) hwe
    rw [tb_land,tb_lor,shl1_tb_self,Bool.true_or,Bool.and_true] at e1
    rw [tb_land,tb_lor,shl1_tb_self,Bool.or_true,Bool.and_true] at e2
    rw [e1,e2]
def hiM:Nat->Nat
  | 0=>ofL [153722867280912930,153722867280912930,153722867280912930,153722867280912930,8738]
  | 1=>ofL [723401728380766730,45212608023797920,723401728380766730,45212608023797920,2570]
  | 2=>ofL [47851476196393130,765623619142290080,720762860208171520,2990717262274570,170]
  | 3=>ofL [187647121205930,3002353939294880,48037663028718080,768602608459489280]
  | 4=>ofL [2863311530,45812984480,733007751680,11728124026880]
  | 5=>ofL [768614336404564650,10,768614336404564480,2730]
  | 6=>ofL [768614336404564650,768614336404564650,170]
  | 7=>ofL [868082074056920076,54255129628557504,868082074056920076,54255129628557504,3084]
  | 8=>ofL [57421771435671756,918748342970748096,864915432249805824,3588860714729484,204]
  | 9=>ofL [225176545447116,3602824727153856,57645195634461696,922323130151387136]
  | 10=>ofL [3435973836,54975581376,879609302016,14073748832256]
  | 11=>ofL [922337203685477580,12,922337203685477376,3276]
  | 12=>ofL [922337203685477580,922337203685477580,204]
  | 13=>ofL [67555025218437360,1080880403494997760,263886817259520,4222189076152335,240]
  | 14=>ofL [264913582878960,4238617326063360,67817877217013760,1085086035472220160]
  | 15=>ofL [4042322160,64677154560,1034834472960,16557351567360]
  | 16=>ofL [67818912035696880,15,67818912035696640,3855]
  | 17=>ofL [67818912035696880,1085102592571150095,240]
  | 18=>ofL [280375465148160,4486007442370560,71776119077928960,1148417905246863360]
  | 19=>ofL [4278255360,68452085760,1095233372160,17523733954560]
  | 20=>ofL [1081144290312257280,15,71777214294589440,4080]
  | 21=>ofL [1081144290312257280,4486075893411855,255]
  | 22=>ofL [4294901760,68718428160,1099494850560,17591917608960]
  | 23=>ofL [1152640033925038080,15,1080865010063769600,4095]
  | 24=>ofL [1152640033925038080,1148417973697904655,255]
  | 25=>ofL [1152921500311879680,15,1152920405095219200,4095]
  | 26=>ofL [1152921500311879680,1152921435887370255,255]
  | _=>ofL [0,1152921504606846960,255]
def loM:Nat->Nat
  | 0=>ofL [307445734561825860,307445734561825860,307445734561825860,307445734561825860,17476]
  | 1=>ofL [22606304011898960,361700864190383365,22606304011898960,361700864190383365,20560]
  | 2=>ofL [360381430104085760,1495358631137285,23925738098196565,382811809571145040,21760]
  | 3=>ofL [384213344641679360,382805991232634885,360288336687923285,5863972537685,21845]
  | 4=>ofL [384307166770626560,384307145295790085,384306801698406485,384301304140268885,21845]
  | 5=>ofL [0,384307168202282320,85,384307168202280960,21845]
  | 6=>ofL [0,0,384307168202282240,384307168202282325,21845]
  | 7=>ofL [13563782407139376,217020518514230019,13563782407139376,217020518514230019,12336]
  | 8=>ofL [216228858062451456,897215178682371,14355442858917939,229687085742687024,13056]
  | 9=>ofL [230528006785007616,229683594739580931,216173002012753971,3518383522611,13107]
  | 10=>ofL [230584300062375936,230584287177474051,230584081019043891,230580782484161331,13107]
  | 11=>ofL [0,230584300921369392,51,230584300921368576,13107]
  | 12=>ofL [0,0,230584300921369344,230584300921369395,13107]
  | 13=>ofL [1080880403494997760,263886817259520,4222189076152335,67555025218437360,3840]
  | 14=>ofL [1085086035472220160,67553998452817920,1080863975245086735,1034818683120,3855]
  | 15=>ofL [1085102592318504960,67818907993374720,1085102527893995535,67817877201223920,3855]
  | 16=>ofL [0,67818912035696880,15,67818912035696640,3855]
  | 17=>ofL [0,0,1085102592571150080,67818912035696880,3855]
  | 18=>ofL [71776119077928960,1148417905246863360,1080863914847109120,68451041295,255]
  | 19=>ofL [71777214277877760,1148435428446044160,1081144286034001920,4486007441326095,255]
  | 20=>ofL [0,1148435428713435120,0,4486075893411840,255]
  | 21=>ofL [0,0,1081144290312257280,4486075893411855,255]
  | 22=>ofL [281470681743360,4503530907893760,72056494526300160,1152903912420802560]
  | 23=>ofL [0,4503530908942320,0,1152903912689233920]
  | 24=>ofL [0,0,72056494543077120,1152903912689233920]
  | 25=>ofL [0,68719476720,0,17592186040320]
  | 26=>ofL [0,0,1099511627520,17592186040320]
  | _=>ofL [0,0,1152921504606846720,4095]
def keM:Nat->Nat
  | 0=>ofL [691752902764108185,691752902764108185,691752902764108185,691752902764108185,39321]
  | 1=>ofL [406913472214181285,746008032392665690,406913472214181285,746008032392665690,42405]
  | 2=>ofL [744688598306368085,385802526833419610,408232906300478890,767118977773427365,43605]
  | 3=>ofL [768520512843961685,767113159434917210,744595504890205610,384313032174820010,43690]
  | 4=>ofL [768614334972908885,768614313498072410,768613969900688810,768608472342551210,43690]
  | 5=>ofL [384307168202282325,768614336404564645,384307168202282410,768614336404563285,43690]
  | 6=>ofL [384307168202282325,384307168202282325,768614336404564565,768614336404564650,43690]
  | 7=>ofL [271275648142787523,881645856464059452,271275648142787523,881645856464059452,50115]
  | 8=>ofL [879270875108723763,233275946457416508,273650629498123212,919645558149430467,52275]
  | 9=>ofL [922168321276392243,919635085140112188,879103306959631308,230594856071937228,52428]
  | 10=>ofL [922337201108497203,922337162453791548,922336543978501068,922326648373853388,52428]
  | 11=>ofL [230584300921369395,922337203685477571,230584300921369548,922337203685475123,52428]
  | 12=>ofL [230584300921369395,230584300921369395,922337203685477427,922337203685477580,52428]
  | 13=>ofL [4486075893411855,71777214294589695,1148435428713435120,1081144290312257280,61455]
  | 14=>ofL [67570555551747855,1081128888827965695,4239652144746480,67834434315943695,61680]
  | 15=>ofL [67818908246019855,1085102531936317695,67817941878378480,1085087070054055695,61680]
  | 16=>ofL [1085102592571150095,1085102592571150080,1085102592571150320,1085102592571146480,61680]
  | 17=>ofL [1085102592571150095,67818912035696880,67818912035696655,1085102592571150095,61680]
  | 18=>ofL [1080865010063769855,17591917613055,281470681808895,4503530908942320,65280]
  | 19=>ofL [1081144286050713855,4486007708717055,71776123339472895,1148417973431566320,65280]
  | 20=>ofL [71777214294589695,4486075893411840,1081144290312257535,1148435428713431055,65280]
  | 21=>ofL [71777214294589695,1148435428713435120,71777214294589440,1148435428713435120,65280]
  | 22=>ofL [1152640029630201855,1148417904980525055,1080863910585696255,268435455,65535]
  | 23=>ofL [281470681808895,1148417973697904640,72056494543077375,17591917608960,65535]
  | 24=>ofL [281470681808895,4503530908942320,1080865010063769600,17591917613055,65535]
  | 25=>ofL [4294967295,1152921435887370240,1099511627775,1152903912420802560,65535]
  | 26=>ofL [4294967295,68719476720,1152920405095219200,1152903912420806655,65535]
  | _=>ofL [1152921504606846975,15,0,1152921504606842880,65535]
def shM:Nat->Nat
  | 0=>1
  | 1=>3
  | 2=>7
  | 3=>15
  | 4=>31
  | 5=>63
  | 6=>127
  | 7=>2
  | 8=>6
  | 9=>14
  | 10=>30
  | 11=>62
  | 12=>126
  | 13=>4
  | 14=>12
  | 15=>28
  | 16=>60
  | 17=>124
  | 18=>8
  | 19=>24
  | 20=>56
  | 21=>120
  | 22=>16
  | 23=>48
  | 24=>112
  | 25=>32
  | 26=>96
  | _=>64
def powM:Nat->Nat
  | 0=>2
  | 1=>8
  | 2=>128
  | 3=>32768
  | 4=>ofL [2147483648]
  | 5=>ofL [0,8]
  | 6=>ofL [0,0,128]
  | 7=>4
  | 8=>64
  | 9=>16384
  | 10=>ofL [1073741824]
  | 11=>ofL [0,4]
  | 12=>ofL [0,0,64]
  | 13=>16
  | 14=>4096
  | 15=>ofL [268435456]
  | 16=>ofL [0,1]
  | 17=>ofL [0,0,16]
  | 18=>256
  | 19=>ofL [16777216]
  | 20=>ofL [72057594037927936]
  | 21=>ofL [0,0,1]
  | 22=>65536
  | 23=>ofL [281474976710656]
  | 24=>ofL [0,4503599627370496]
  | 25=>ofL [4294967296]
  | 26=>ofL [0,68719476736]
  | _=>ofL [0,16]
theorem powM_eq:∀ i,i < 28->powM i=2 ^ shM i:=by
  have h:(List.range 28).all (fun i=>Nat.beq (powM i) (2 ^ shM i))=true:=by decide
  intro i hi
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
def swapN (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.mul (Nat.land v (hiM i)) (powM i))) (Nat.div (Nat.land v (loM i)) (powM i))
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 256 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 256 (r.val - shM i) else r
def swapFacts (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val=true/\(sig i r).val=r.val/\(decide (shM i<=r.val) && (hiM i).testBit (r.val - shM i))=false/\(loM i).testBit (shM i + r.val)=false) \/
  ((keM i).testBit r.val=false/\shM i<=r.val/\(sig i r).val=r.val - shM i/\(hiM i).testBit (r.val - shM i)=true/\(loM i).testBit (shM i + r.val)=false) \/
  ((keM i).testBit r.val=false/\(sig i r).val=shM i + r.val/\(decide (shM i<=r.val) && (hiM i).testBit (r.val - shM i))=false/\(loM i).testBit (shM i + r.val)=true)
def sigStep (h l s r:Nat):Nat :=
  if h.testBit r then (r + s) % 256 else if l.testBit r then (r - s) % 256 else r
theorem sig_val (i:Nat) (r:Row):(sig i r).val=sigStep (hiM i) (loM i) (shM i) r.val:=by
  unfold sig sigStep
  cases (hiM i).testBit r.val <;> cases (loM i).testBit r.val <;> simp [Fin.ofNat]
def swapRowChk (k h l s r:Nat):Bool :=
  let sg:=sigStep h l s r
  Nat.beq (sigStep h l s sg) r &&
  ((k.testBit r && Nat.beq sg r && !(Nat.ble s r && h.testBit (r - s)) && !(l.testBit (s + r))) ||
   (!k.testBit r && Nat.ble s r && Nat.beq sg (r - s) && h.testBit (r - s) && !(l.testBit (s + r))) ||
   (!k.testBit r && Nat.beq sg (s + r) && !(Nat.ble s r && h.testBit (r - s)) && l.testBit (s + r)))
def swapChk (i:Nat):Bool :=
  (List.range 256).all (swapRowChk (keM i) (hiM i) (loM i) (shM i))
set_option maxHeartbeats 0 in
private theorem swap_chk_0:([0,1,2,3,4,5,6]:List Nat).all swapChk=true:=by decide +kernel
set_option maxHeartbeats 0 in
private theorem swap_chk_1:([7,8,9,10,11,12,13]:List Nat).all swapChk=true:=by decide +kernel
set_option maxHeartbeats 0 in
private theorem swap_chk_2:([14,15,16,17,18,19,20]:List Nat).all swapChk=true:=by decide +kernel
set_option maxHeartbeats 0 in
private theorem swap_chk_3:([21,22,23,24,25,26,27]:List Nat).all swapChk=true:=by decide +kernel
theorem swap_chk_ok:(List.range 28).all swapChk=true:=by
  rw [List.all_eq_true]
  intro i hi
  have hi28:i < 28:=List.mem_range.mp hi
  have m0:=List.all_eq_true.mp swap_chk_0 i
  have m1:=List.all_eq_true.mp swap_chk_1 i
  have m2:=List.all_eq_true.mp swap_chk_2 i
  have m3:=List.all_eq_true.mp swap_chk_3 i
  rcases (by omega:i=0\/i=1\/i=2\/i=3\/i=4\/i=5\/i=6 \/
      i=7\/i=8\/i=9\/i=10\/i=11\/i=12\/i=13 \/
      i=14\/i=15\/i=16\/i=17\/i=18\/i=19\/i=20 \/
      i=21\/i=22\/i=23\/i=24\/i=25\/i=26\/i=27) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact m0 (by decide) | exact m1 (by decide) | exact m2 (by decide) | exact m3 (by decide)
theorem swap_facts:∀ (i:Fin 28) (r:Row),swapFacts i.val r/\sig i.val (sig i.val r)=r:=by
  intro i r
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp swap_chk_ok i.val (List.mem_range.mpr i.isLt)) r.val (List.mem_range.mpr r.isLt)
  simp only [swapRowChk,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Nat.ble_eq] at hc
  rw [← sig_val i.val r] at hc
  rcases hc with ⟨hinv,hc⟩
  refine ⟨?_,Fin.ext (by rw [sig_val,Nat.eq_of_beq_eq_true hinv])⟩
  rcases hc with (⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ | ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩) | ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
  · exact Or.inl ⟨h1,Nat.eq_of_beq_eq_true h2,h3,h4⟩
  · exact Or.inr (Or.inl ⟨h1,h2,Nat.eq_of_beq_eq_true h3,h4,h5⟩)
  · exact Or.inr (Or.inr ⟨h1,Nat.eq_of_beq_eq_true h2,h3,h4⟩)
theorem swap_ok (i:Nat) (hi:i < 28) (v:Nat):W (swapN i v)=rename (sig i) (W v):=by
  apply bit_ext;intro r;rw [bit_W,bit_rename,bit_W]
  have e:(swapN i v).testBit r.val=(((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i<=r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))):=by
    have s1:((Nat.mul (Nat.land v (hiM i)) (powM i)).testBit r.val) =
        (decide (shM i<=r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      rw [powM_eq i hi];change ((Nat.land v (hiM i) * 2 ^ shM i).testBit r.val)=_
      rw [← Nat.shiftLeft_eq];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2:((Nat.div (Nat.land v (loM i)) (powM i)).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val):=by
      rw [powM_eq i hi];change ((Nat.land v (loM i) / 2 ^ shM i).testBit r.val)=_
      rw [← Nat.shiftRight_eq_div_pow];exact Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN;rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val=r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i<=r.val)
    · simp
    · rw [hd,Bool.true_and] at h3;rw [h3];simp
  · change (sig i r).val=r.val - shM i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2];simp
  · change (sig i r).val=shM i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i<=r.val)
    · simp
    · rw [hd,Bool.true_and] at h3;rw [h3];simp
def permN (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>swapN i v) v
theorem permN_inj:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 28) {a b:Nat},W (permN l a)=W (permN l b)->W a=W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 28:=hl i (by simp)
    have hl':∀ j ∈ l,j < 28:=fun j hj=>hl j (by simp [hj])
    have e:W (swapN i a)=W (swapN i b):=permN_inj l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext;intro r
    have e':=congrArg (bit (sig i r)) e
    rw [bit_rename,bit_rename,(swap_facts ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 28) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l:List Nat) (hT:symOK T l=true) (s:List Nat)
    (h:Impossible u (W T) k ((s.map (permN l)).map W).toFinset):Impossible u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 28) (T:Nat) (s:List Nat)
      (h:Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;simpa [show (permN []:Nat->Nat)=id from rfl] using hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 28:=hl i (by simp)
      have hl':∀ j ∈ l,j < 28:=fun j hj=>hl j (by simp [hj])
      have hs':Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1:(s.map (swapN i)).map (permN l)=s.map (permN (i :: l)):=by rw [List.map_map];rfl
        have e2:permN l (swapN i T)=permN (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
      have r2:=live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e:((s.map (swapN i)).map W).toFinset=(s.map W).toFinset.image (rename (sig i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset=(kidW rest a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp [kidRaw,kidW,kept]
theorem kidRaw_len (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length=(kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp [kidRaw,kidW,kept]
theorem mem_kidRaw {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x=z\/(ka=true/\x=a)\/(kb=true/\x=b)\/x ∈ rest:=by
  cases ka <;> cases kb <;> simp [kidRaw] at hx <;> tauto
theorem kidRaw_nd {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((kidRaw rest a b z ka kb).map W).toFinset.card=(kidW rest a b z ka kb).length:=by
    rw [kidRaw_fin,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,kidRaw_len]
def nth:List α->Nat->Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>nth xs n
theorem nth_mem:∀ {l:List α} {n:Nat} {x : α},nth l n=some x->x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (nth_mem h)
def grp16:Nat->List α->List α->List (List α)
  | _,acc,[]=>bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x :: xs=>acc.reverse :: grp16 15 [x] xs
  | n + 1,acc,x :: xs=>grp16 n (x :: acc) xs
def toC16 (l:List α):List (List α):=grp16 16 [] l
theorem grp16_mem {l:List α}:∀ {k:Nat} {acc:List α} {b:List α} {x : α},
    b ∈ grp16 k acc l->x ∈ b->x ∈ acc\/x ∈ l:=by
  induction l with
  | nil =>
    intro k acc b x hb hx;unfold grp16 at hb
    cases he:acc.isEmpty
    · rw [he,Bool.cond_false,List.mem_singleton] at hb;subst hb;exact Or.inl (List.mem_reverse.mp hx)
    · rw [he,Bool.cond_true] at hb;cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h;subst h;exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b:List α} {x : α} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs:List (List α)) (i:Nat):Option α :=
  match nth cs (Nat.div i 16) with
  | some blk=>nth blk (Nat.mod i 16)
  | none=>none
theorem get16_mem {l:List α} {i:Nat} {x : α} (h:get16 (toC16 l) i=some x):x ∈ l:=by
  unfold get16 at h
  cases hb:nth (toC16 l) (Nat.div i 16) with
  | none=>rw [hb] at h;cases h
  | some blk=>rw [hb] at h;exact toC16_mem (nth_mem hb) (nth_mem h)
def get16D (cs:List (List Nat)) (i:Nat):Nat :=
  match get16 cs i with | some v=>v | none=>0
def unpack16:List Nat->List Nat
  | []=>[]
  | w :: ws =>
    let w1:=Nat.div w 16;let w2:=Nat.div w1 16;let w3:=Nat.div w2 16
    let w4:=Nat.div w3 16;let w5:=Nat.div w4 16;let w6:=Nat.div w5 16
    let w7:=Nat.div w6 16;let w8:=Nat.div w7 16;let w9:=Nat.div w8 16
    let w10:=Nat.div w9 16;let w11:=Nat.div w10 16;let w12:=Nat.div w11 16
    let w13:=Nat.div w12 16;let w14:=Nat.div w13 16;let w15:=Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v:Nat):Nat->List Nat->List Nat
  | 0,acc=>acc
  | n + 1,acc=>pushRep v n (v :: acc)
def rdNib (pal:List (List Nat)) (prev:Nat):Nat->List Nat->List Nat->List Nat
  | 0,_,acc=>acc.reverse
  | _ + 1,[],acc=>acc.reverse
  | n + 1,b :: bs,acc =>
    if Nat.blt b 11 then
      let h:=get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h:=get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | []=>acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _=>acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | []=>acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 =>
            let h:=get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | []=>acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h:=Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _=>acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h:=Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _=>acc.reverse
      | []=>acc.reverse
def decHints (pal:List (List Nat)) (tokens:Nat) (ws:List Nat):List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def bl (b:Bool):Nat:=bif b then 1 else 0
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2.1) c.2)
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List CutV:=t.1
def Tabs.kws (t:Tabs):List KwD:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c=>cutEval u k rest a b z ka kb c
    | none=>false)
  else bif Nat.blt i n1 then
    match get16 kwms (Nat.sub i n0) with
    | some q =>
      bif u then sepFast (kidRaw rest a b z ka kb) q.1
      else Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k && kwFast (kidRaw rest a b z ka kb) q
    | none=>false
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
def chkBr (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs'=>if hintOK u k n0 n1 nl cuts kwms perms nx rest a b z ka kb h then some hs' else none
    | []=>none
def chkOpKill (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a b z kaM kbM kRest kz:Nat) (rest hs:List Nat):Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else
    let m0:=Nat.lor kRest kz
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none=>none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
    | none=>none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false false m0 hs3
def pairKill (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM b ub vb kbM kRest:Nat) (rest hs:List Nat):Option (List Nat) :=
  bif u then
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none=>none
    | some hs1 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
    | none=>none
    | some hs2 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
    | none=>none
    | some hs3 =>
    chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) rest hs3
  else
    match chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none=>none
    | some hs1 =>
    chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) rest hs1
def goBK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)->List Nat->List Nat->Nat->List Nat->Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest (prefWs ++ bsWs) hs with
    | none=>none
    | some hs'=>goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def goAK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)->List Nat->List Nat->Nat->List Nat->Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs'=>goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def asc:List Nat->Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 256)
  | x :: y :: l=>Nat.blt x y && asc (y :: l)
theorem asc_ok {l:List Nat} (h:asc l=true):l.Pairwise (· < ·)/\∀ x ∈ l,x < 2 ^ 256:=by
  induction l with
  | nil=>simp
  | cons x l ih =>
    cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h;simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l:List Nat} (h:asc l=true):l.Nodup/\(l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def stOK (u:Bool) (T:Nat) (k n0 n1 nl blkM _M N repM allM:Nat) (P Q:List Nat)
    (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat))) (s hs:List Nat):Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map fun w =>
      let uw:=packU blkM N w P
      let vw:=Nat.mul (packVraw w Q) repM
      let vw':=bif u then vw else Nat.sub allM vw
      (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
    let sfs:=suffOr winfo
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s sfs 0 hs
def levelLoop (u:Bool) (T k n0 n1 nl blkM M N repM allM:Nat) (P Q:List Nat)
    (cuts:List (List CutV)) (kwms:List (List KwM)) (perms:List (List Nat)) (nx:List (List (List Nat))) :
    List (List Nat)->List Nat->Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx s hs with
    | none=>false
    | some hs'=>levelLoop u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c)/\t.kws.all (kwOK T)=true/\t.perms.all (symOK T)=true /\
  t.mts.all (fun p=>Nat.blt p 256 && T.testBit p)=true /\
  t.xts.all (fun n=>Nat.blt n 256 && !(T.testBit n))=true
def tabsRestOK (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 256 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 256 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:tabsRestOK T t=true):TabsP u R T t:=by
  simp only [tabsRestOK,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,SliceProp u R T s)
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
  obtain ⟨bank,b1,b2⟩:=mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc, ?_,b2,lo⟩
  simpa [mkCut] using b1
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht:TabsP u R T t)
    (hn:∀ s ∈ next,Impossible u (W T) k (s.map W).toFinset)
    (ho4:opOK u o=true) (nk:(kidW rest a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 256)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2:Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1] at hi;exact Bool.noConfusion hi
      | some l =>
        cases hn1:get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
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
              have hl0:l=[]:=by cases l with | nil=>rfl | cons _ _=>simp at hel
              subst hl0;exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt21:∀ j ∈ l,j < 28:=by
            simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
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
              | nil=>intro _;simp
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,permN_inj l hlt21 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard:(s.map W).toFinset.card<=(((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2,Bool.cond_true] at hi
      cases hg:get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
      | none=>rw [hg] at hi;exact Bool.noConfusion hi
      | some qm =>
        rw [hg] at hi
        dsimp only at hi
        rw [← kidRaw_fin]
        obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (get16_mem hg)
        have hqok:kwOK T q=true:=List.all_eq_true.mp ht.2.1 q hq
        cases u
        · rw [Bool.cond_false,Bool.and_eq_true] at hi
          obtain ⟨hlen,hmg⟩:=hi
          have hlen':(kidRaw rest a b (nb o a b) ja jb).length=k + 1:=by
            rw [kidRaw_len];simp only [kidW,kept,List.length_cons]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp [bl] at e ⊢ <;> omega
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hmg
        · rw [Bool.cond_true] at hi
          exact sep_sound q hqok hi
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 (toC16 t.cuts) i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) /\
  x.2.2.1 < 2 ^ (P.length * Q.length) /\
  x.2.2.2 < 2 ^ (P.length * Q.length) /\
  x.1 < 2 ^ 256 /\
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j)=x.1.testBit P[i] /\
    x.2.2.1.testBit (i * Q.length + j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) /\
    x.2.2.2.testBit (i * Q.length + j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) /\
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j)=false ->
    if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j])=true
theorem kmCov_zero (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1:KMaskCov u P Q m1 l1) (h2:KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx:WInv u P Q x):KMaskCov u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp [hu] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;> simp_all
  · exact htb
theorem wInv_mk (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 256) :
    let vw:=Nat.mul (packVraw w Q) (mkRep Q.length P.length)
    let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P,
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=packU (Nat.sub (Nat.pow 2 N) 1) N w P
  set vw:=Nat.mul (packVraw w Q) (mkRep N M)
  set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=packU_lt N w P
  have hvw:vw < 2 ^ (M * N):=mul_mkRep_lt N M (packVraw w Q) (packVraw_lt w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1=2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact sub_allM_lt
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j)=w.testBit Q[j]:=by
    rw [mul_mkRep_tb N M (packVraw w Q) (packVraw_lt w Q) i j hi hj,packVraw_tb w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _=(i + 1) * N:=by rw [Nat.succ_mul]
      _<=M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j)=(if u=true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true, ↓reduceIte]
      rw [hall,sub_allM_tb hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true, ↓reduceIte];exact etv
  refine ⟨etu,etv', ?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) ->
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>kmCov_zero u P Q
  | x :: xs,hxs=>by
    have ih:=suffOr_ok u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs:suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
theorem kz_cov_raw {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u=true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;> simp [h1,h2] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;> simp [h1,h2] at eb ⊢
theorem kz_cov {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j)=z.testBit P[i]/\vz.testBit (i * Q.length + j)=z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _=(i + 1) * Q.length:=by rw [Nat.succ_mul]
      _<=P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true] at hm ⊢
  · rw [tb_land,sub_allM_tb hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;> simp_all
  · rw [tb_xor,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;> simp_all
theorem kidW_append_fin (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset=(kidW rest a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp [kidW,kept,or_left_comm]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {rest hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hn:∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o=true) (nk:(kidW rest a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 256)
    (rlen_eq:s.length - 2=rest.length) (hfit:rest.length + (bl ja + bl jb)<=k)
    (hmc:KMaskCov u t.mts t.xts m (rest ++ extra))
    (hefin:((rest ++ extra).map W).toFinset=(kidW rest a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb m hs=some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {rest hs hs':List Nat}
    (ht:TabsP u R T0 t) (hn:∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 256) (ho4:allowed u o)
    (hperm:(a :: b :: rest).Perm s)
    (hfit:rest.length + (bl ja + bl jb)<=k)
    (ha_lt:a < 2 ^ 256) (hb_lt:b < 2 ^ 256)
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hkR:KMaskCov u t.mts t.xts kRest rest)
    (hka:KMaskCov u t.mts t.xts kaM [a]) (hkb:KMaskCov u t.mts t.xts kbM [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a b (nb o a b) kaM kbM kRest kz rest hs=some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:opOK u o=true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: rest).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(kidW rest a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) (rest.map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: rest).map W:=by
      rcases mem_kept hm with h | h
      · rw [h];simp
      · rcases mem_kept h with h | h
        · rw [h];simp
        · simp [h]
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ kidRaw rest a b z ja jb,x < 2 ^ 256:=by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 256:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  cases hskip:Nat.beq z 0 || Nat.beq z full || mem1 z s
  · simp only [hskip,Bool.false_eq_true, ↓reduceIte] at hchk
    have rlen_eq:s.length - 2=rest.length:=by
      have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
    set allM:=2 ^ (t.mts.length * t.xts.length) - 1
    set n0:=t.cuts.length
    set n1:=t.cuts.length + t.kws.length
    set nl:=next.length
    set cuts:=toC16 t.cuts
    set kwms:=toC16 (t.kws.map mkKwM)
    set nx:=toC16 next
    set m0:=Nat.lor kRest kz
    cases h1:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none=>rw [h1] at hchk;cases hchk
    | some hs1 =>
      rw [h1] at hchk;dsimp only at hchk
      cases h2:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
      | none=>rw [h2] at hchk;cases hchk
      | some hs2 =>
        rw [h2] at hchk;dsimp only at hchk
        cases h3:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
        | none=>rw [h3] at hchk;cases hchk
        | some hs3 =>
          rw [h3] at hchk;dsimp only at hchk
          cases ja <;> cases jb
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin rest a b z false false) hchk
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h:=kmCov_lor (kmCov_lor hkR hkz) hkb;rwa [List.append_assoc] at h) (kidW_append_fin rest a b z false true) h3
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h:=kmCov_lor (kmCov_lor hkR hkz) hka;rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true false) h2
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h:=kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb);rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true true) h1
  · simp only [Bool.or_eq_true] at hskip
    rcases hskip with (hz0 | hzf) | hzs
    · exfalso;apply hnot0;rw [Nat.eq_of_beq_eq_true hz0];rfl
    · exfalso;apply hnot1;rw [Nat.eq_of_beq_eq_true hzf];exact W_full
    · exfalso;obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs;apply hfresh;rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy
theorem pairKill_ok {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {rest hs hs_out:List Nat}
    (ht:TabsP u R T t) (hn:∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 256) (ho4:allowed u o)
    (hperm:(a :: b :: rest).Perm s) (hfit:rest.length + (bl ja + bl jb)<=k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest rest)
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest rest hs=some hs_out) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  have hka:=kmCov_single ha
  have hkb:=kmCov_single hb
  have chk1:=fun (hs' hs_r:List Nat) (kz:Nat) (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
      (hchk:chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (nb o a b) kaM kbM kRest kz rest hs' = some hs_r) =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hnot0 hnot1 hkR hka hkb hkz hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0:chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o=0\/o=1:=by omega
        rcases ho01 with rfl | rfl
        · have hkz:=kz_cov_raw (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hkz:=kz_cov_raw (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o=0\/o=1\/o=2\/o=3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.land a b).testBit _/\_=(Nat.land a b).testBit _
              rw [tb_land,tb_land];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.lor a b).testBit _/\_=(Nat.lor a b).testBit _
              rw [tb_lor,tb_lor];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj=>by
              rw [sub_land_tb,sub_land_tb,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.xor a (Nat.land a b)).testBit _/\_=(Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj=>by
              rw [sub_land_tb,sub_land_tb,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _=(Nat.xor b (Nat.land a b)).testBit _/\_=(Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List CutV)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst ->
    (∀ x ∈ ws,WInv u P Q x)->KMaskCov u P Q prefK prefWs ->
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs=some hs_out ->
    ∀ w ∈ ws, ∃ (rest:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
      (w.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) /\
      KMaskCov u P Q kRest rest /\
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest rest hs' = some hs_r:=by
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
      have hsuf:=suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          (cases l <;> simp [suffOr];cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl)=(Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:KMaskCov u P Q sf (tl.map Prod.fst):=by simpa [hst] using hsuf
        have hkR:=kmCov_lor hkP hsf_cov
        cases hpk_eq:pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) (prefWs ++ tlWs) hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs ++ tlWs,Nat.lor prefK sf,hs,hs1, ?_, ?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨rest,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨rest,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List CutV)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst ->
    (∀ x ∈ ws,WInv u P Q x)->KMaskCov u P Q prefK prefWs ->
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs=some hs_out ->
    ∀ x ∈ ws, ∀ y ∈ ws,x.1 ≠ y.1 ->
      (∃ (rest:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) /\
        KMaskCov u P Q kRest rest /\
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest rest hs' = some hs_r) \/
      (∃ (rest:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) /\
        KMaskCov u P Q kRest rest /\
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest rest hs' = some hs_r):=by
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
          (cases l <;> simp [suffOr];cases suffOr _ <;> simp)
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
          · obtain ⟨rest,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨rest,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨rest,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨rest,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨rest,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨rest,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨rest,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨rest,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB:baseOK T R E=true) (ht:TabsP u R T t)
    (hn:∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs=some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false, ↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=asc_nodup ha
    have lt:=(asc_ok ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e;subst this
      have:mem1 x s=true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    let mkInfo:Nat->Nat × Nat × Nat × Nat:=fun w =>
      let uw:=packU (Nat.sub (Nat.pow 2 t.xts.length) 1) t.xts.length w t.mts
      let vw:=Nat.mul (packVraw w t.xts) (mkRep t.xts.length t.mts.length)
      let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) vw
      (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
    let winfo:=s.map mkInfo
    have hwinfo:∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1=2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo':goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs=some hs_out:=by rw [← allM_eq];exact h
    have hfst:winfo.map Prod.fst=s:=by simp [winfo,List.map_map,Function.comp_def,mkInfo]
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' (mkInfo a) (List.mem_map_of_mem ham) (mkInfo c) (List.mem_map_of_mem hcm) hac
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1)->WInv u t.mts t.xts (p2,u2,v2,k2) ->
        (p1 :: p2 :: rest).Perm s ->
        KMaskCov u t.mts t.xts kRest rest ->
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest rest hs' = some hs_r ->
        allowed u o->W (nb o p1 p2)=bin d (W a) (W c) ->
        (rest.length + (bl ja + bl jb)<=k) ->
        Impossible u (W T) k (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨rest,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨rest,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm (rest.map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=rest.length:=by rw [rp.length_eq,List.length_map]
      have fits:rest.length + (bl ka + bl kb)<=k:=by
        have h:=hlen;unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
      have r:=runPair (hwinfo _ (List.mem_map_of_mem ham)) (hwinfo _ (List.mem_map_of_mem hcm)) hperm hkR hpk hd (W_nb d a c) fits
      have e:(childTwo (s.map W) (W a) (W c) d ka kb).toFinset=(kidW rest a c (nb d a c) ka kb).toFinset:=by
        unfold childTwo kidW;rw [W_nb];ext v;cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm (rest.map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=rest.length:=by rw [rp.length_eq,List.length_map]
      have fits:rest.length + (bl kb + bl ka)<=k:=by
        have h:=hlen;unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
      have hfl:=flip_flip hd
      have r:=runPair (hwinfo _ (List.mem_map_of_mem hcm)) (hwinfo _ (List.mem_map_of_mem ham)) hperm hkR hpk hfl.1 (by rw [W_nb];exact (bin_flip hd _ _).symm) fits
      have e:(childTwo (s.map W) (W a) (W c) d ka kb).toFinset=(kidW rest c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW;rw [W_nb,bin_flip hd];ext v;cases ka <;> cases kb <;> simp [kept,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem levelLoop_ok {u R T E t k next} (hB:baseOK T R E=true) (ht:TabsP u R T t)
    (hn:∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs=true ->
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold levelLoop at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
        (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
        t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t:Tabs) (n0 n1 blkM M N repM allM:Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
def DagCfg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 blkM M N repM allM:Nat) (cuts:List (List CutV)) (kwms:List (List KwM)):Prop :=
  baseOK T R E=true/\TabsP u R T t /\
  n0=t.cuts.length/\n1=t.cuts.length + t.kws.length /\
  M=t.mts.length/\N=t.xts.length /\
  blkM=Nat.sub (Nat.pow 2 t.xts.length) 1 /\
  repM=mkRep t.xts.length t.mts.length /\
  allM=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 /\
  cuts=toC16 t.cuts/\kwms=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N repM allM} (hB:baseOK T R E=true) (ht:TabsP u R T t)
    (hc:cfgChk t n0 n1 blkM M N repM allM=true) :
    DagCfg u R T E t n0 n1 blkM M N repM allM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true] at hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true hc.1.1.1.1.1.1,Nat.eq_of_beq_eq_true hc.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.1.1.2,Nat.eq_of_beq_eq_true hc.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.2,Nat.eq_of_beq_eq_true hc.1.2,
    Nat.eq_of_beq_eq_true hc.2,rfl,rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N repM allM cuts kwms nx}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N repM allM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl=next.length) (hnx:nx=toC16 next)
    (h:levelLoop u T k n0 n1 nl blkM M N repM allM t.mts t.xts cuts kwms t.perms nx Wpart hs=true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,eM,eN,eblk,erep,eall,ecuts,ekwms⟩:=hC
  subst e0 e1 eM eN eblk erep eall ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN)=true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def fOf (T:Nat) (x:Fin 8->Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def fOfF (T:Nat) (x:Fin 8->Bool):Bool:=tbF T (PEqualNP.MetaComplexity.tableIndex x)
theorem fOfF_eq (T:Nat) (x:Fin 8->Bool):fOfF T x=fOf T x:=tbF_eq _ _
def plainOf (T:Nat):Nat:=if T.testBit 0 then T ^^^ full else T
def theInputs:List Sig:=rootsW [0,1,2,3,4,5,6,7]
def sample (r:Row) (i:Fin 8):Bool:=bit r (theInputs.getD i.val zero)
theorem theList:List.ofFn (fun i:Fin 8=>theInputs.getD i.val zero)=theInputs:=rfl
theorem sampled (r:Row):List.ofFn (sample r)=theInputs.map (bit r):=by rw [← theList,List.map_ofFn];rfl
theorem sample_eq (r:Row):sample r=fun i:Fin 8=>r.val.testBit i.val:=by
  funext i;unfold sample theInputs rootsW
  fin_cases i <;> exact (bit_W r _).trans (xN_tb ⟨_,by decide⟩ r)
theorem tableIndex_eq (x:Fin 8->Bool) :
    PEqualNP.MetaComplexity.tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
      (if x 6 then 64 else 0) + (if x 7 then 128 else 0):=by
  unfold PEqualNP.MetaComplexity.tableIndex
  simp [Fin.sum_univ_succ];omega
theorem ti_row:∀ p:Fin 256,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 8=>(p:Nat).testBit i)=p:=by
  intro p;rw [tableIndex_eq];revert p;decide +kernel
theorem sample_ti:∀ r:Row,PEqualNP.MetaComplexity.tableIndex (sample r)=r.val:=by
  intro r;rw [sample_eq];exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T)=fOf T (sample r):=by
  intro r;rw [bit_W];simp only [fOf,sample_ti]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates theInputs).getD i zero)=(C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,execute_bits _ _ _ (fun g hg=>(h g hg).1),sampled];rfl
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5,6,7] E=true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u=false->∀ g ∈ C.gates,isNot g=false)
    (h0:T_raw.testBit 0=false\/u=true)
    (computes:∀ x:Fin 8->Bool,C.eval (List.ofFn x)=fOf T_raw x) :
    ∃ k,k<=C.gates.countP (fun g=>!isNot g)/\Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=baseOK_ok hB
  have goalEq:(execute C.gates theInputs).getD C.output zero=W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm:nrm u (W T_raw)=W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp=T_raw:=by simp [Tp,hb0]
      have hbw:bit 0 (W T_raw)=false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu:u=true:=h0.resolve_left (by simp [hb0])
      subst hu
      have ht:Tp=T_raw ^^^ full:=by simp [Tp,hb0]
      have hbw:bit 0 (W T_raw)=true:=(bit_W 0 T_raw).trans hb0
      rw [ht];unfold nrm;simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext;intro r;rw [bit_neg,bit_W,bit_W]
      rw [Nat.testBit_xor,full_tb r];cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq:S=theInputs.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5,6,7] E=true) (low:LowN u [0,1,2,3,4,5,6,7] T L) :
    ∀ k,k < L->¬Live u (W T) k theInputs.toFinset:=by
  intro k small run
  have nd:theInputs.Nodup:=(baseOK_ok hB).2.2.1
  have steps:=list_run run theInputs nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem gate_mono (g:Gate) (hg:g.op=GateOp.and\/g.op=GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false=true->b.getD i false=true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false)=true ->
    g.op.eval (g.inputs.map fun i=>b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem wires_mono (gs:List Gate) (hgs:∀ g ∈ gs,g.op=GateOp.and\/g.op=GateOp.or)
    (a b:List Bool) (hlen:a.length=b.length) (hle:∀ i,a.getD i false=true->b.getD i false=true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false=true ->
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false=true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg'=>hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j=a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp;omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
theorem countP_not_split (l:List Gate):l.countP (fun g=>!isNot g) + l.countP isNot=l.length:=by
  induction l with
  | nil=>rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    cases isNot g <;> simp <;> omega
theorem split_one_not (l:List Gate) (h:l.countP isNot=1) :
    ∃ pre g suf,l=pre ++ g :: suf/\isNot g=true/\(∀ x ∈ pre,isNot x=false)/\(∀ x ∈ suf,isNot x=false):=by
  induction l with
  | nil=>simp at h
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hn:isNot g
    · simp only [hn,Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre,g',suf,heq,hg,hpre,hsuf⟩:=ih h
      refine ⟨g :: pre,g',suf,by simp [heq],hg, ?_,hsuf⟩
      intro x hx;rcases List.mem_cons.mp hx with rfl | hx
      · exact hn
      · exact hpre x hx
    · simp only [hn, ↓reduceIte] at h
      have h0:gs.countP isNot=0:=by omega
      have ha:∀ x ∈ gs,isNot x=false:=by
        intro x hx
        by_contra hc
        have hpos:0 < gs.countP isNot:=List.countP_pos_iff.mpr ⟨x,hx,by cases hx':isNot x <;> simp_all⟩
        omega
      exact ⟨[],g,gs,rfl,hn,fun _ h=>by simp at h,ha⟩
theorem foldl_step_len (gs:List Gate) (w:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) w).length=w.length + gs.length:=by
  induction gs generalizing w with
  | nil=>simp
  | cons g gs ih=>simp only [List.foldl_cons,List.length_cons];rw [ih];simp;omega
theorem onenot_edges_of_fnot {T:Nat} {E} {M:Nat}
    {wGates:List Gate} {wOut:Nat}
    (hT0:T.testBit 0=false)
    (hB:baseOK T [0,1,2,3,4,5,6,7] E=true)
    (hf:LowN true [0,1,2,3,4,5,6,7] T (M - 1))
    (hwLegal:∀ g ∈ wGates,(g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length<=2)
    (hwLen:wGates.length=M)
    (hwEval:∀ x:Fin 8->Bool,Circuit.eval ⟨wGates,wOut⟩ (List.ofFn x)=fOf T x)
    (ff:(Fin 8->Bool)->Bool)
    (hff:∀ x:Fin 8->Bool,fOf T x=ff x) :
    ∀ (gates:List Gate) (o : ℕ),
      (∀ g ∈ gates,(g.op=GateOp.and\/g.op=GateOp.or\/g.op=GateOp.not)/\g.inputs.length<=2) ->
      (∀ i j:Fin gates.length,(gates.get i).op=GateOp.not->(gates.get j).op=GateOp.not->i=j) ->
      (∀ x:Fin 8->Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn x)=ff x) ->
      ∃ (gates':List Gate) (o' : ℕ),
        (∀ g ∈ gates',(g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length<=2) /\
        gates'.length<=gates.length /\
        ∀ x:Fin 8->Bool,Circuit.eval ⟨gates',o'⟩ (List.ofFn x)=ff x:=by
  intro gates o hleg _hone hcomp
  by_cases hnot:∃ g ∈ gates,g.op=GateOp.not
  · refine ⟨wGates,wOut,hwLegal, ?_,fun x=>(hwEval x).trans (hff x)⟩
    have hpos:0 < gates.countP isNot:=by
      obtain ⟨g,hg,ho⟩:=hnot
      exact List.countP_pos_iff.mpr ⟨g,hg,by simp [isNot,ho]⟩
    have hsum:=countP_not_split gates
    by_contra hlt
    have hlt':gates.length < M:=by omega
    have hlegal:PEqualNP.MetaComplexity.FanInTwo ⟨gates,o⟩:=by
      intro g hg;obtain ⟨h1,h2⟩:=hleg g hg
      refine ⟨?_,h2⟩;rcases h1 with h1 | h1 | h1 <;> simp [h1]
    have hcompT:∀ x:Fin 8->Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn x)=fOf T x :=
      fun x=>(hcomp x).trans (hff x).symm
    have hB':baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5,6,7] E=true:=by
      simpa [hT0] using hB
    obtain ⟨k,hk,run⟩:=physical hB' true ⟨gates,o⟩ hlegal (by simp) (Or.inr rfl) hcompT
    change k<=gates.countP (fun q=>!isNot q) at hk
    have hTpEq:(if T.testBit 0 then T ^^^ full else T)=T:=by simp [hT0]
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
  · refine ⟨gates,o, ?_,le_rfl,hcomp⟩
    intro g hg;obtain ⟨h1,h2⟩:=hleg g hg
    refine ⟨?_,h2⟩
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso;exact hnot ⟨g,hg,h1⟩

def q0:=ofL [768614336404564650,768614336404564650,768614336404564650,768614336404564650,43690]
def q1:=ofL [1081144290312257280,4486075893411855,71777214294589695,1148435428713435120,65280]
def q2:=ofL [922337203685477580,922337203685477580,922337203685477580,922337203685477580,52428]
def q3:=ofL [1152921500311879680,1152921435887370255,1152920405095219455,1152903912420806655,65535]
def q4:=ofL [67818912035696880,1085102592571150095,67818912035696880,1085102592571150095,61680]
def q5:=ofL [1152640033925038080,1148417973697904655,1080865010063769855,17591917613055,65535]
def q6:=ofL [1152904947507917040,1152656591023968015,1148682887280783615,1085103627389833215,65535]
def q7:=ofL [1152921504606781440,1152921504605798415,1152921504590070015,1152921504338415615,65535]
def q8:=ofL [1152920409390186240,1152903981140275215,1152641129141698815,1148435497164476415,65535]
def q9:=ofL [1152921504590135040,1152921504339456015,1152921500328591615,1152921436154761215,65535]
def qa:=ofL [1138566061747929036,923234418864159951,936692646544395519,1152024289428164604,65484]
def qb:=ofL [1152921503747853516,1152921490862951631,1152921284704521471,1152917986169638911,65535]
def qc:=ofL [1152921503175191210,1152921481700354735,1152921138102971135,1152915640544833535,65535]
def qd:=ofL [1152827681046244010,1151420327637199535,1128902673092487935,768620200377102335,65535]
def qe:=ofL [1128995766508650410,770109695035701935,792540074502761215,1151426145975709690,65450]
def qf:=ofL [1148699315530694640,1085366479388409615,72041101111849215,1152657617789587455,65520]
def qg:=ofL [1152921504354201840,1152921500564524815,1152921439929692415,1152920469772374015,65535]
def qh:=ofL [1152921504606846720,1152921504606842895,1152921504606781695,1152921504605802495,65535]
def qi:=ofL [384307168202282325,384307168202282325,384307168202282325,384307168202282325,21845]
def qj:=ofL [1152921504606843120,1152921504606785295,1152921504605860095,1152921504591056895,65535]
def qk:=ofL [230584300921369395,230584300921369395,230584300921369395,230584300921369395,13107]
def ql:=ofL [1085102592571150095,67818912035696880,1085102592571150095,67818912035696880,3855]
def qn:=ofL [1152921440182337520,1152920473814695695,1152905011932426495,1152657621816119295,65535]
def qo:=ofL [281470681787050,4503530908592800,72056494537484800,1152903912599756800]
def qp:=ofL [935900986092616956,1139357722199707599,935900986092616956,1139357722199707599,64764]
def qq:=ofL [71777214294589695,1148435428713435120,1081144290312257280,4486075893411855,255]
def qr:=ofL [281470681808895,4503530908942320,72056494543077120,1152903912689233920]
def qt:=ofL [3435973836,54975581376,879609302016,14073748832256]
def qu:=ofL [384307166770626560,384307145295790085,384306801698406485,384301304140268885,21845]
def qv:=ofL [1152865210470485196,1152020798425058511,1138510205698231551,922340722069000191,65535]
def qw:=ofL [4294967295,68719476720,1099511627520,17592186040320]
def qx:=ofL [71777149870080240,1148434397921283840,1081127797637836800,4222193102684175,255]
def qy:=ofL [281470681743360,4503530907893760,72056494526300160,1152903912420802560]
def qz:=ofL [71777214294589440,1148435428713431040,1081144290312192000,4486075892367375,255]
def qA:=ofL [187647121205930,3002353939294880,48037663028718080,768602608459489280]
def qB:=ofL [1152915985573870330,1152833200079220655,1151508632164825855,1130315545534509055,65535]
def qC:=ofL [384307168196711680,384307168113152005,384307166776197205,384307145384920405,21845]
def qD:=ofL [1152921504601276330,1152921504517716655,1152921503180761855,1152921481789485055,65535]
def qE:=ofL [16557098926080,264913582817280,4238617325076480,67817877201223680]
def qF:=ofL [1105070028404883200,387297885375426575,432158642972590335,1149930764527210485,65365]
def qG:=ofL [384307168202282240,384307168202280965,384307168202260565,384307168201934165,21845]
def qH:=ofL [1152921504606825130,1152921504606497455,1152921504601254655,1152921504517369855,65535]
def qI:=ofL [217020518514230019,13563782407139376,217020518514230019,13563782407139376,771]
def qJ:=ofL [56294136361779,900706181788464,14411298908615424,230580782537846784]
def qK:=ofL [16557098929935,264913582878960,4238617326063360,67817877217013760]
def qL:=ofL [858993459,13743895344,219902325504,3518437208064]
def qM:=ofL [252645135,4042322160,64677154560,1034834472960]
def qN:=ofL [71777214293606640,1148435428697706240,1081144290060595200,4486071866818575,255]
def qO:=ofL [4294963440,68719415040,1099510640640,17592170250240]
def qP:=ofL [1085102592571146240,67818912035635200,1085102592570163215,67818912019906800,3855]
def qQ:=ofL [281470681808640,4503530908938240,72056494543011840,1152903912688189440]
def qR:=ofL [768708159965145770,770115513373862570,792633167913331370,1152915640544832170,43690]
def qS:=ofL [1152921504603504588,1152921504553368783,1152921503751195903,1152921490916429823,65535]
def qT:=ofL [47851476196393130,765623619142290080,720762860208171520,2990717262274570,170]
def qU:=ofL [1085099281151364108,67765929319121088,1084254869105937423,54255336592294128,3855]
def qV:=ofL [4293984240,68703747840,1099259965440,17588159447040]
def qW:=ofL [1152921504605863920,1152921504591118095,1152921504355184895,1152921500580253695,65535]
def qX:=ofL [230580989501583408,230531318204793603,229736577456156723,217020725477966643,13107]
def qY:=ofL [1152921504606833868,1152921504606637263,1152921504603491583,1152921504553160703,65535]
def qZ:=ofL [1085102592571149324,67818912035684544,1085102592570952719,67818912032538864,3855]
def q00:=ofL [1152921139534626730,1152915663451323055,1152828046118464255,1151426168792723455,65535]
def q01:=ofL [93823560602965,1501176969647440,24018831514359040,384301304229744640]
def q02:=ofL [361700864190383365,22606304011898960,361700864190383365,22606304011898960,1285]
def q03:=ofL [4222189076152335,67555025218437360,1080880403494997760,263886817259520,15]
def q04:=ofL [1095216660735,17523466571760,280375465148160,4486007442370560]
def q05:=ofL [16711935,267390960,4278255360,68452085760]
def q06:=ofL [4294967040,68719472640,1099511562240,17592184995840]
def q07:=ofL [768614336404564480,768614336404561930,768614336404521130,768614336403868330,43690]
def q08:=ofL [23925738098196565,382811809571145040,360381430104085760,1495358631137285,85]
def q09:=ofL [4294954188,68719267008,1099508272128,17592132354048]
def q0a:=ofL [4294967244,68719475904,1099511614464,17592185831424]
def q0b:=ofL [1152641129141698560,1148435497164472335,1081145385528852735,4503599358939135,65535]
def q0c:=ofL [1152733857485619200,1149919150667202575,1104883841572536575,384318896057880575,65535]
def q0d:=ofL [1152921285563514828,1152917999913532623,1152865429513817343,1152024303118372863,65535]
def q0e:=ofL [0,1152921504606846960,255,1152921504606842880,65535]
def q0f:=ofL [2863311530,45812984480,733007751680,11728124026880]
def q0g:=ofL [1152918193187060988,1152868521890271183,1152073781141634303,1139357929163444223,65535]
def q0h:=ofL [1152921504556317948,1152921503798382543,1152921491671416063,1152921297639952383,65535]
def q0i:=ofL [1095216660650,17523466570400,280375465126400,4486007442022400]
def q0j:=ofL [1152920774462406400,1152909822295797775,1152734587630059775,1149930832978251775,65535]
def q0k:=ofL [1148136356987207662,1076359142692617967,1080845218586029823,1152622432880619518,65518]
def q0l:=ofL [281397667364846,4502362677837536,72037802845400576,1152604845526409216]
def q0m:=ofL [1085102592570953484,67818912032551104,1085102592520817679,67818911230378224,3855]
def q0n:=ofL [1152921504606846975,1073741823]
def q0o:=ofL [18049651735527937,2101256]
def q0p:=ofL [868082074056920076,54255129628557504,868082074056920076,54255129628557504,3084]
def q0q:=ofL [225176545447116,3602824727153856,57645195634461696,922323130151387136]
def q0r:=ofL [1431655765,22906492240,366503875840,5864062013440]
def q0s:=ofL [1152921504606846975,1152921504606846975,134217727]
def q0t:=ofL [72624976668147841,580999813345182728,1056832]
def q0u:=ofL [1152921504606846960,1152921504606846735,1152921504606843135,1152921504606785535,65535]
def q0v:=ofL [230584300921368624,230584300921357059,230584300921172019,230584300918211379,13107]
def q0w:=ofL [71777214291247308,1148435428659956928,1081144289456606208,4486062202994703,255]
def q0x:=ofL [1076060070966390510,1076060070966390510,1076060070966390510,1076060070966390510,61166]
def q0y:=ofL [1099511627775]
def q0z:=ofL [65535,1048560,16776960,268431360]
def q0A:=ofL [14355442858917939,229687085742687024,216228858062451456,897215178682371,51]
def q0B:=ofL [16557098929932,264913582878912,4238617326062592,67817877217001472]
def q0C:=ofL [281470681808810,4503530908940960,72056494543055360,1152903912688885760]
def q0D:=ofL [768619855437540010,768702640932170410,770027208846256810,791220295471639210,43690]
def q0E:=ofL [71777214289019050,1148435428624304800,1081144288886172160,4486053076049935,255]
def q0F:=ofL [1081145385528917930,4503599359982255,72057589759716095,1152921436155457520,65280]
def q0G:=ofL [4293853166,68701650656,1099226410496,17587622567936]
def q0H:=ofL [16557098929920,264913582878720,4238617326059520,67817877216952320]
def q0I:=ofL [281470681808844,4503530908941504,72056494543064064,1152903912689025024]
def q0J:=ofL [1081144354736766720,4487106685562895,71793706969006335,1148699311504101360,65280]
def q0K:=ofL [188012193426090,3008195094817440,48131121517079040,770097944273264640]
def q0L:=ofL [1152921500311923370,1152921435888069295,1152920405106404095,1152903912599760895,65535]
def q0M:=ofL [1081145385528917760,4503599359979535,72057589759672575,1152921436154761200,65280]
def q0N:=ofL [1152921504606846975,15,1152921504606846720,4095]
def q0O:=ofL [642019033937930472,1048932506152111758,642019033937930472,1048932506152111758,59624]
def q0P:=ofL [1072136953616465632,1013290193367592463,71742029385621758,1147872470169948142,65248]
def q0Q:=ofL [1063129616920673984,869172806234926095,71706844476653822,1147309511626461164,65216]
def q0R:=ofL [1073741823]
def q0S:=ofL [17043521]
def q0T:=ofL [1152634261488990912,1148325614721149967,1079387266435694847,1129295198475259903,65534]
def q0U:=ofL [1152921504606846975,4095]
def q0V:=ofL [72340172838076673,16]
def q0W:=ofL [1146447481356746728,1049337132605243023,648493057188030719,1152516878153715710,65512]
def q0X:=ofL [774894842655341248,869102436416990223,70580927389679866,1129294838234877868,64192]
def q0Y:=ofL [1151510560605142208,1130346400579570703,791719840170426623,1138302396658356223,65530]
def q0Z:=ofL [229739863106138928,217073295877681923,14408220222369843,230531523557917491,13104]
def q10:=ofL [1152053719349390016,1139036940487535631,930768478697865471,1057237603883683839,65532]
def q11:=ofL [1085086035472220160,67553998452817920,1080863975245086735,1034818683120,3855]
def q12:=ofL [1152921405822599144,1152919924058881679,1152896215839402239,1152516884327731199,65535]
def q13:=ofL [134217727]
def q14:=ofL [19173961]
def q15:=ofL [1152921483131808448,1152921161006230543,1152916006996984063,1152833542849040383,65535]
def q16:=ofL [1152921500328591600,1152921436154760975,1152920409373470975,1152903980872830975,65535]
def q17:=ofL [1152921436746363696,1152920418839114511,1152904132323127551,1152643548067336191,65535]
def q18:=ofL [281406257299440,4502500116791040,72040001868656640,1152640029898506240]
def q19:=ofL [1085102528146640640,67817881243545600,1085086099896729615,67555029244969200,3855]
def q1a:=ofL [768614336403909280,768614336394078730,768614336236789930,768614333720169130,43690]
def q1b:=ofL [230584288036467504,230584094762939139,230581002386485299,230531524363223859,13107]
def q1c:=ofL [4294967280,68719476480,1099511623680,17592185978880]
def q1d:=ofL [1152640033925103600,1148417973698952975,1080865010080542975,17592185982975,65535]
def q1e:=ofL [4222189076152320,67555025218437120,1080880403494993920,263886817198080,15]
def q1f:=ofL [1152921501170872368,1152921449631253263,1152920624997347583,1152907430854856703,65535]
def q1g:=ofL [1139357722199510988,935900986089471180,1139357722149375183,935900985287298300,53199]
def q1h:=ofL [792540053027924730,1151425802378325930,1128990268950510250,770021734105459375,43775]
def q1i:=ofL [720762903157844490,2991404457042090,47862471312673450,765799541002775200,43520]
def q1j:=ofL [1152656591023968000,1148682887280783375,1085103627389829375,67835469134565375,65535]
def q1k:=ofL [16711920,267390720,4278251520,68452024320]
def q1l:=ofL [1152904947491205120,1152656590756577295,1148682883002532095,1085103558937808895,65535]
def q1m:=ofL [71777214294589680,1148435428713434880,1081144290312253440,4486075893350415,255]
def q1n:=ofL [67835469134626800,1085367506154028815,72057529361756400,1152920469788102415,61680]
def q1o:=ofL [1152641129141698800,1148435497164476175,1081145385528914175,4503599359922175,65535]
def q1p:=ofL [67818912288342000,1085102596613472015,67818976712847600,1085103627405561615,61680]
def q1q:=ofL [72041101111849200,1152657617789587215,1148699315530690800,1085366479388348175,61695]
def q1r:=ofL [230584300918027008,230584300867891203,230584300065718323,230584287230952243,13107]
def q1s:=ofL [791220640416463610,1130315200594948015,791220640416463610,1130315200594948015,64250]
def q1t:=ofL [1074388787790413544,1049319540150759055,648211577916287230,1148013209805819886,65256]
def q1u:=ofL [16777215]
def q1v:=ofL [1118481]
def q1w:=ofL [71495735022846206,1143931760365539296,1009085596745924096,4468483438927887,254]
def q1x:=ofL [1080581331768770302,1148400243804467183,1080581331768770302,1148400243804467183,65278]
def q1y:=ofL [66992066674950382,1071873066799206112,1009068004291440128,4187004167184398,238]
def q1z:=ofL [1152920306310971112,1152902331872833167,1152614740862626047,1148013284699312127,65535]
def q1A:=ofL [73300775185]
def q1B:=ofL [1152638659535503040,1148395983465344015,1080513166342799615,1147309596988936191,65534]
def q1C:=ofL [1152921504606846975,7]
def q1D:=ofL [72624976668147841]
def q1E:=ofL [1152921491721743040,1152921298445184015,1152918206020239615,1152868727221129215,65535]
def q1F:=ofL [1152921504606846975,1152921504606846975,8388607]
def q1G:=ofL [36046397799139329,1126449931223104,4098]
def q1H:=ofL [1152921504606846204,1152921504606834639,1152921504606649599,1152921504603688959,65535]
def q1I:=ofL [4294966524,68719464384,1099511430144,17592182882304]
def q1J:=ofL [217020518514229248,13563782407127040,217020518514032643,13563782403981360,771]
def q1K:=ofL [1152656591023967244,1148682887280771279,1085103627389635839,67835469131468799,65535]
def q1L:=ofL [922337203685474496,922337203685428236,922337203684688076,922337203672845516,52428]
def q1M:=ofL [922337204544470268,922337217429360588,922337423587605708,922340722119527628,52428]
def q1N:=ofL [1139357722199706828,935900986092604620,1139357722199510223,935900986089458940,53199]
def q1O:=ofL [1148130661860571840,1076268020666444815,1079387266167259391,1129295194180292606,65518]
def q1P:=ofL [1152921504606846975,2097151]
def q1Q:=ofL [18049651735527937,4104]
def q1R:=ofL [1152921500310764224,1152921435869522959,1152920404809662719,1152903907851898879,65535]
def q1S:=ofL [384307168202281040,384307168202261765,384307168201953365,384307168197018965,21845]
def q1T:=ofL [1085102592571084558,67818912034648288,1085102592554372623,67818911767257328,3855]
def q1U:=ofL [281470681808878,4503530908942048,72056494543072768,1152903912689164288]
def q1V:=ofL [1084539634027597580,58811575338856640,940985205421706255,67783726858289392,3853]
def q1W:=ofL [1152921504606846924,1152921504606846159,1152921504606833919,1152921504606638079,65535]
def q1X:=ofL [1152640252968370176,1148421478391218191,1080921085156786431,914793405878271,65535]
def q1Y:=ofL [384307168202282308,384307168202282053,384307168202277973,384307168202212693,21845]
def q1Z:=ofL [1085102592571150092,67818912035696832,1085102592571149327,67818912035684592,3855]
def q20:=ofL [1152733857485640960,1149919150667550735,1104883841578107135,384318896147009535,65535]
def q21:=ofL [1084258167640821516,54308113150439616,868929810407033871,67818911230378224,3852]
def q22:=ofL [1095499733171175216,234173161636098831,288006072357040383,1149332643892105203,65331]
def q23:=ofL [1152921483132010490,1152921161009463215,1152916007048706815,1152833543676604415,65535]
def q24:=ofL [1152921504606846890,1152921504606845615,1152921504606825215,1152921504606498815,65535]
def q25:=ofL [4294967210,68719475360,1099511605760,17592185692160]
def q26:=ofL [1128996131580870570,770115536191224495,792633532991122175,1152921481789485050,65450]
def q27:=ofL [1152921504606845690,1152921504606826415,1152921504606518015,1152921504601583615,65535]
def q28:=ofL [16557098928650,264913582858400,4238617325734400,67817877211750400]
def q29:=ofL [1152910466540892400,1152744895551573775,1150095759722475775,1107709586456907775,65535]
def q2a:=ofL [1152921491721945084,1152921298448416719,1152918206071962879,1152868728048701439,65535]
def q2b:=ofL [384307095187838276,384305999971177541,384288476504605781,384008101039457621,21845]
def q2c:=ofL [1152905011932426480,1152657621816119055,1148699379955200255,1085367510180499455,65535]
def q2d:=ofL [384307168201168196,384307168184456261,384307167917065301,384307163638809941,21845]
def q2e:=ofL [1105070028410453760,387297885464555535,432158644398653695,1149930787344224245,65365]
def q2f:=ofL [768708159965167530,770115513374210730,792633167918901930,1152915640633961130,43690]
def q2g:=ofL [791220640248033520,1130315197900066575,791220597298360570,1130314510705299375,64250]
def q2h:=ofL [1152827681046200320,1151420327636500495,1128902673081303295,768620200198148095,65535]
def q2i:=ofL [768614333541253120,768614290591580170,768613603396812970,768602608280537770,43690]
def q2j:=ofL [1152621204788408032,1148116707511823887,1076044751086477567,1075814952887783423,65534]
def q2k:=ofL [35468117025]
def q2l:=ofL [1152921431592074432,1152920336370486287,1152902812825075967,1152622436098510847,65535]
def q2m:=ofL [1152921504606846975,144115188075855871]
def q2n:=ofL [18049651735527937,282025808367624]
def q2o:=ofL [1152640008155097792,1148417561378860047,1080858412959056127,1152833542849040383,65534]
def q2p:=ofL [1152921504606846975,1152921504606846975,68719476735]
def q2q:=ofL [281543712968705,281543712968705,16781313]
def q2r:=ofL [1152921504606846696,1152921504606842511,1152921504606775551,1152921504605704191,65535]
def q2s:=ofL [72057594037927935]
def q2t:=ofL [4803839602528529]
def q2u:=ofL [1152639956598844576,1152921504606846703,1080845214558232831,1152921504606777343,65535]
def q2v:=ofL [1152921504606846975,1152921504606846975,1048575]
def q2w:=ofL [1127000493261825,1127000493261825,1025]
def q2x:=ofL [67818912035696880,1152921504606846975,67818912035696895,1152921504606846735,65535]
def q2y:=ofL [1081144290312257280,1152921504606846975,71777214294589695,1152921504606846960,65535]
def q2z:=ofL [1152640025318173184,1152921435887366127,1152921504606781183,1152921504606846975,65535]
def q2A:=ofL [1152921504606846975,1152921504606846975,8589934591]
def q2B:=ofL [18049651735527937,144397213884223496,16810048]
def q2C:=ofL [0,0,1152921504606846720,1152921504606846975,65535]

def sb0_T:Nat:=q0O
def sb0_R:List Nat:=[0,1,2]
def sb0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem sb0_B:baseOK sb0_T sb0_R sb0_E=true:=by decide +kernel
def sb0_Z:List SliceD:=[]
theorem sb0_hZ:∀ s ∈ sb0_Z,SliceProp true sb0_R sb0_T s:=fun _ h=>by cases h
def sb0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def sb0_t:Tabs:=(sb0_C.map (mkCut true sb0_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem sb0_tp:TabsP true sb0_R sb0_T sb0_t:=mkTabsP (cutsGood sb0_hZ (by decide)) (by decide +kernel)
def sb0_d_0:List (List Nat):=[]
theorem sb0_l_0:LevelN true sb0_T 0 sb0_d_0:=LevelN_nil true sb0_T 0
def sb0_C16:=toC16 sb0_t.cuts
def sb0_K16:=toC16 (sb0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb0_cfg:DagCfg true sb0_R sb0_T sb0_E sb0_t 0 0 7 3 3 73 511 sb0_C16 sb0_K16:=mkDagCfg sb0_B sb0_tp (by decide +kernel)
def sb0_P:List (List Nat):=[]
def sb0_d_1:List (List Nat):=[]
theorem sb0_l_1:LevelN true sb0_T 1 sb0_d_1:=LevelN_nil true sb0_T 1
def sb0_d_2:List (List Nat):=[]
theorem sb0_l_2:LevelN true sb0_T 2 sb0_d_2:=LevelN_nil true sb0_T 2
def sb0_x_2:=toC16 sb0_d_2
theorem sb0_n_2:0=sb0_d_2.length:=rfl
def sb0_d_3:=[[q0,q2,q4]]
set_option maxHeartbeats 0 in
theorem sb0_l_3:LevelN true sb0_T 3 sb0_d_3:=levelStep_fast (nl:=0) (nx:=sb0_x_2) (decHints sb0_P 0 []) sb0_cfg sb0_l_2 sb0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb0_low : LowN true sb0_R sb0_T 4 :=
  lowSearch sb0_B sb0_l_3 (by decide +kernel)
def sb1_T:Nat:=q0P
def sb1_R:List Nat:=[0,1,2,3]
def sb1_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem sb1_B:baseOK sb1_T sb1_R sb1_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb1_s_0:SliceProp true sb1_R sb1_T (qi,4,[1,2,3],false):=mkSlice (w:=0) sb1_B sb0_B sb0_low (by decide +kernel)
def sb1_Z:List SliceD:=[(qi,4,[1,2,3],false)]
theorem sb1_hZ:∀ s ∈ sb1_Z,SliceProp true sb1_R sb1_T s:=by
 intro s hs
 unfold sb1_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb1_s_0
 exact absurd hs (by simp)
def sb1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb1_t:Tabs:=(sb1_C.map (mkCut true sb1_Z),[],[],[5,6,9,10,12],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem sb1_tp:TabsP true sb1_R sb1_T sb1_t:=mkTabsP (cutsGood sb1_hZ (by decide +kernel)) (by decide +kernel)
def sb1_d_0:List (List Nat):=[]
theorem sb1_l_0:LevelN true sb1_T 0 sb1_d_0:=LevelN_nil true sb1_T 0
def sb1_C16:=toC16 sb1_t.cuts
def sb1_K16:=toC16 (sb1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb1_cfg:DagCfg true sb1_R sb1_T sb1_E sb1_t 1 1 15 5 4 69905 1048575 sb1_C16 sb1_K16:=mkDagCfg sb1_B sb1_tp (by decide +kernel)
def sb1_P:List (List Nat):=[[0]]
def sb1_d_1:List (List Nat):=[]
theorem sb1_l_1:LevelN true sb1_T 1 sb1_d_1:=LevelN_nil true sb1_T 1
def sb1_d_2:List (List Nat):=[]
theorem sb1_l_2:LevelN true sb1_T 2 sb1_d_2:=LevelN_nil true sb1_T 2
def sb1_d_3:List (List Nat):=[]
theorem sb1_l_3:LevelN true sb1_T 3 sb1_d_3:=LevelN_nil true sb1_T 3
def sb1_x_3:=toC16 sb1_d_3
theorem sb1_n_3:0=sb1_d_3.length:=rfl
def sb1_d_4:=[[q0,q2,q4,q1]]
set_option maxHeartbeats 0 in
theorem sb1_l_4:LevelN true sb1_T 4 sb1_d_4:=levelStep_fast (nl:=0) (nx:=sb1_x_3) (decHints sb1_P 2 [736]) sb1_cfg sb1_l_3 sb1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb1_low : LowN true sb1_R sb1_T 5 :=
  lowSearch sb1_B sb1_l_4 (by decide +kernel)
def sb2_T:Nat:=q0Q
def sb2_R:List Nat:=[0,1,2,3]
def sb2_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem sb2_B:baseOK sb2_T sb2_R sb2_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb2_s_0:SliceProp true sb2_R sb2_T (qi,4,[1,2,3],false):=mkSlice (w:=0) sb2_B sb0_B sb0_low (by decide +kernel)
def sb2_Z:List SliceD:=[(qi,4,[1,2,3],false)]
theorem sb2_hZ:∀ s ∈ sb2_Z,SliceProp true sb2_R sb2_T s:=by
 intro s hs
 unfold sb2_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb2_s_0
 exact absurd hs (by simp)
def sb2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb2_t:Tabs:=(sb2_C.map (mkCut true sb2_Z),[],[],[6,7,9,10,12],[1,2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem sb2_tp:TabsP true sb2_R sb2_T sb2_t:=mkTabsP (cutsGood sb2_hZ (by decide +kernel)) (by decide +kernel)
def sb2_d_0:List (List Nat):=[]
theorem sb2_l_0:LevelN true sb2_T 0 sb2_d_0:=LevelN_nil true sb2_T 0
def sb2_C16:=toC16 sb2_t.cuts
def sb2_K16:=toC16 (sb2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb2_cfg:DagCfg true sb2_R sb2_T sb2_E sb2_t 1 1 63 5 6 q0S q0R sb2_C16 sb2_K16:=mkDagCfg sb2_B sb2_tp (by decide +kernel)
def sb2_P:List (List Nat):=[[0]]
def sb2_d_1:List (List Nat):=[]
theorem sb2_l_1:LevelN true sb2_T 1 sb2_d_1:=LevelN_nil true sb2_T 1
def sb2_d_2:List (List Nat):=[]
theorem sb2_l_2:LevelN true sb2_T 2 sb2_d_2:=LevelN_nil true sb2_T 2
def sb2_d_3:List (List Nat):=[]
theorem sb2_l_3:LevelN true sb2_T 3 sb2_d_3:=LevelN_nil true sb2_T 3
def sb2_x_3:=toC16 sb2_d_3
theorem sb2_n_3:0=sb2_d_3.length:=rfl
def sb2_d_4:=[[q0,q2,q4,q1]]
set_option maxHeartbeats 0 in
theorem sb2_l_4:LevelN true sb2_T 4 sb2_d_4:=levelStep_fast (nl:=0) (nx:=sb2_x_3) (decHints sb2_P 2 [992]) sb2_cfg sb2_l_3 sb2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb2_low : LowN true sb2_R sb2_T 5 :=
  lowSearch sb2_B sb2_l_4 (by decide +kernel)
def sb3_T:Nat:=q0T
def sb3_R:List Nat:=[0,1,2,3,4]
def sb3_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem sb3_B:baseOK sb3_T sb3_R sb3_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb3_s_0:SliceProp true sb3_R sb3_T (qi,5,[1,3,2,4],false):=mkSlice (w:=0) sb3_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb3_s_1:SliceProp true sb3_R sb3_T (ql,5,[1,0,3,4],false):=mkSlice (w:=0) sb3_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb3_s_2:SliceProp true sb3_R sb3_T (qk,5,[0,2,3,4],false):=mkSlice (w:=0) sb3_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb3_s_3:SliceProp true sb3_R sb3_T (qq,5,[0,1,2,4],false):=mkSlice (w:=0) sb3_B sb2_B sb2_low (by decide +kernel)
def sb3_Z:List SliceD:=[(qi,5,[1,3,2,4],false),(ql,5,[1,0,3,4],false),(qk,5,[0,2,3,4],false),(qq,5,[0,1,2,4],false)]
theorem sb3_hZ:∀ s ∈ sb3_Z,SliceProp true sb3_R sb3_T s:=by
 intro s hs
 unfold sb3_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb3_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb3_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb3_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb3_s_3
 exact absurd hs (by simp)
def sb3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def sb3_t:Tabs:=(sb3_C.map (mkCut true sb3_Z),[],[],[6,7,9,11,12,17,18,20,24],[1,2,3,4,5,8,10,16])
set_option maxHeartbeats 0 in
theorem sb3_tp:TabsP true sb3_R sb3_T sb3_t:=mkTabsP (cutsGood sb3_hZ (by decide +kernel)) (by decide +kernel)
def sb3_d_0:List (List Nat):=[]
theorem sb3_l_0:LevelN true sb3_T 0 sb3_d_0:=LevelN_nil true sb3_T 0
def sb3_C16:=toC16 sb3_t.cuts
def sb3_K16:=toC16 (sb3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb3_cfg:DagCfg true sb3_R sb3_T sb3_E sb3_t 4 4 255 9 8 q0V q0U sb3_C16 sb3_K16:=mkDagCfg sb3_B sb3_tp (by decide +kernel)
def sb3_P:List (List Nat):=[[0,1,2,3]]
def sb3_d_1:List (List Nat):=[]
theorem sb3_l_1:LevelN true sb3_T 1 sb3_d_1:=LevelN_nil true sb3_T 1
def sb3_d_2:List (List Nat):=[]
theorem sb3_l_2:LevelN true sb3_T 2 sb3_d_2:=LevelN_nil true sb3_T 2
def sb3_d_3:List (List Nat):=[]
theorem sb3_l_3:LevelN true sb3_T 3 sb3_d_3:=LevelN_nil true sb3_T 3
def sb3_d_4:List (List Nat):=[]
theorem sb3_l_4:LevelN true sb3_T 4 sb3_d_4:=LevelN_nil true sb3_T 4
def sb3_d_5:List (List Nat):=[]
theorem sb3_l_5:LevelN true sb3_T 5 sb3_d_5:=LevelN_nil true sb3_T 5
def sb3_x_5:=toC16 sb3_d_5
theorem sb3_n_5:0=sb3_d_5.length:=rfl
def sb3_d_6:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb3_l_6:LevelN true sb3_T 6 sb3_d_6:=levelStep_fast (nl:=0) (nx:=sb3_x_5) (decHints sb3_P 16 [5630381471804953568,1979873]) sb3_cfg sb3_l_5 sb3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb3_low : LowN true sb3_R sb3_T 7 :=
  lowSearch sb3_B sb3_l_6 (by decide +kernel)
def sb4_T:Nat:=q0W
def sb4_R:List Nat:=[0,1,2,3]
def sb4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem sb4_B:baseOK sb4_T sb4_R sb4_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb4_s_0:SliceProp true sb4_R sb4_T (qq,4,[0,1,2],false):=mkSlice (w:=0) sb4_B sb0_B sb0_low (by decide +kernel)
def sb4_Z:List SliceD:=[(qq,4,[0,1,2],false)]
theorem sb4_hZ:∀ s ∈ sb4_Z,SliceProp true sb4_R sb4_T s:=by
 intro s hs
 unfold sb4_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb4_s_0
 exact absurd hs (by simp)
def sb4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb4_t:Tabs:=(sb4_C.map (mkCut true sb4_Z),[],[],[3,5,6,9,10,12],[1,2,4])
set_option maxHeartbeats 0 in
theorem sb4_tp:TabsP true sb4_R sb4_T sb4_t:=mkTabsP (cutsGood sb4_hZ (by decide +kernel)) (by decide +kernel)
def sb4_d_0:List (List Nat):=[]
theorem sb4_l_0:LevelN true sb4_T 0 sb4_d_0:=LevelN_nil true sb4_T 0
def sb4_C16:=toC16 sb4_t.cuts
def sb4_K16:=toC16 (sb4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb4_cfg:DagCfg true sb4_R sb4_T sb4_E sb4_t 1 1 7 6 3 37449 262143 sb4_C16 sb4_K16:=mkDagCfg sb4_B sb4_tp (by decide +kernel)
def sb4_P:List (List Nat):=[[0]]
def sb4_d_1:List (List Nat):=[]
theorem sb4_l_1:LevelN true sb4_T 1 sb4_d_1:=LevelN_nil true sb4_T 1
def sb4_d_2:List (List Nat):=[]
theorem sb4_l_2:LevelN true sb4_T 2 sb4_d_2:=LevelN_nil true sb4_T 2
def sb4_d_3:List (List Nat):=[]
theorem sb4_l_3:LevelN true sb4_T 3 sb4_d_3:=LevelN_nil true sb4_T 3
def sb4_x_3:=toC16 sb4_d_3
theorem sb4_n_3:0=sb4_d_3.length:=rfl
def sb4_d_4:=[[q0,q2,q4,q1]]
set_option maxHeartbeats 0 in
theorem sb4_l_4:LevelN true sb4_T 4 sb4_d_4:=levelStep_fast (nl:=0) (nx:=sb4_x_3) (decHints sb4_P 2 [992]) sb4_cfg sb4_l_3 sb4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb4_low : LowN true sb4_R sb4_T 5 :=
  lowSearch sb4_B sb4_l_4 (by decide +kernel)
def sb5_T:Nat:=q0X
def sb5_R:List Nat:=[0,1,2,3]
def sb5_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem sb5_B:baseOK sb5_T sb5_R sb5_E=true:=by decide +kernel
def sb5_Z:List SliceD:=[]
theorem sb5_hZ:∀ s ∈ sb5_Z,SliceProp true sb5_R sb5_T s:=fun _ h=>by cases h
def sb5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def sb5_t:Tabs:=(sb5_C.map (mkCut true sb5_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem sb5_tp:TabsP true sb5_R sb5_T sb5_t:=mkTabsP (cutsGood sb5_hZ (by decide)) (by decide +kernel)
def sb5_d_0:List (List Nat):=[]
theorem sb5_l_0:LevelN true sb5_T 0 sb5_d_0:=LevelN_nil true sb5_T 0
def sb5_C16:=toC16 sb5_t.cuts
def sb5_K16:=toC16 (sb5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb5_cfg:DagCfg true sb5_R sb5_T sb5_E sb5_t 0 0 31 4 5 33825 1048575 sb5_C16 sb5_K16:=mkDagCfg sb5_B sb5_tp (by decide +kernel)
def sb5_P:List (List Nat):=[]
def sb5_d_1:List (List Nat):=[]
theorem sb5_l_1:LevelN true sb5_T 1 sb5_d_1:=LevelN_nil true sb5_T 1
def sb5_d_2:List (List Nat):=[]
theorem sb5_l_2:LevelN true sb5_T 2 sb5_d_2:=LevelN_nil true sb5_T 2
def sb5_x_2:=toC16 sb5_d_2
theorem sb5_n_2:0=sb5_d_2.length:=rfl
def sb5_d_3:=[[q0,q2,q4,q1]]
set_option maxHeartbeats 0 in
theorem sb5_l_3:LevelN true sb5_T 3 sb5_d_3:=levelStep_fast (nl:=0) (nx:=sb5_x_2) (decHints sb5_P 0 []) sb5_cfg sb5_l_2 sb5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb5_low : LowN true sb5_R sb5_T 4 :=
  lowSearch sb5_B sb5_l_3 (by decide +kernel)
def sb6_T:Nat:=q0Y
def sb6_R:List Nat:=[0,1,2,3,4]
def sb6_E:List (Nat×Nat×Nat):=[(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem sb6_B:baseOK sb6_T sb6_R sb6_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb6_s_0:SliceProp true sb6_R sb6_T (q0,5,[1,2,3,4],false):=mkSlice (w:=1) sb6_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_1:SliceProp true sb6_R sb6_T (qi,5,[1,4,2,3],false):=mkSlice (w:=0) sb6_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_2:SliceProp true sb6_R sb6_T (qk,5,[0,2,3,4],false):=mkSlice (w:=0) sb6_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_3:SliceProp true sb6_R sb6_T (q01,4,[1,2,3],false):=mkSlice (w:=0) sb6_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_4:SliceProp true sb6_R sb6_T (ql,4,[0,1,3,4],false):=mkSlice (w:=0) sb6_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_5:SliceProp true sb6_R sb6_T (qq,4,[0,1,2,4],false):=mkSlice (w:=0) sb6_B sb5_B sb5_low (by decide +kernel)
def sb6_Z:List SliceD:=[(q0,5,[1,2,3,4],false),(qi,5,[1,4,2,3],false),(qk,5,[0,2,3,4],false),(q01,4,[1,2,3],false),(ql,4,[0,1,3,4],false),(qq,4,[0,1,2,4],false)]
theorem sb6_hZ:∀ s ∈ sb6_Z,SliceProp true sb6_R sb6_T s:=by
 intro s hs
 unfold sb6_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_5
 exact absurd hs (by simp)
def sb6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def sb6_t:Tabs:=(sb6_C.map (mkCut true sb6_Z),[],[[]],[6,7,10,12,13,17,19,20,21,24],[1,2,3,4,5,8,9,16,18])
set_option maxHeartbeats 0 in
theorem sb6_tp:TabsP true sb6_R sb6_T sb6_t:=mkTabsP (cutsGood sb6_hZ (by decide +kernel)) (by decide +kernel)
def sb6_d_0:List (List Nat):=[]
theorem sb6_l_0:LevelN true sb6_T 0 sb6_d_0:=LevelN_nil true sb6_T 0
def sb6_C16:=toC16 sb6_t.cuts
def sb6_K16:=toC16 (sb6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb6_cfg:DagCfg true sb6_R sb6_T sb6_E sb6_t 6 6 511 10 9 q0o q0n sb6_C16 sb6_K16:=mkDagCfg sb6_B sb6_tp (by decide +kernel)
def sb6_P:List (List Nat):=[[0,2,3,1,4,6,5]]
def sb6_d_1:List (List Nat):=[]
theorem sb6_l_1:LevelN true sb6_T 1 sb6_d_1:=LevelN_nil true sb6_T 1
def sb6_d_2:List (List Nat):=[]
theorem sb6_l_2:LevelN true sb6_T 2 sb6_d_2:=LevelN_nil true sb6_T 2
def sb6_d_3:List (List Nat):=[]
theorem sb6_l_3:LevelN true sb6_T 3 sb6_d_3:=LevelN_nil true sb6_T 3
def sb6_x_3:=toC16 sb6_d_3
theorem sb6_n_3:0=sb6_d_3.length:=rfl
def sb6_d_4:=[[q0Z,q0,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb6_l_4:LevelN true sb6_T 4 sb6_d_4:=levelStep_fast (nl:=0) (nx:=sb6_x_3) (decHints sb6_P 0 []) sb6_cfg sb6_l_3 sb6_n_3 rfl (by decide +kernel)
def sb6_x_4:=toC16 sb6_d_4
theorem sb6_n_4:1=sb6_d_4.length:=rfl
def sb6_d_5:=[[q0,q2,q4,q1,qf,q5]]
set_option maxHeartbeats 0 in
theorem sb6_l_5:LevelN true sb6_T 5 sb6_d_5:=levelStep_fast (nl:=1) (nx:=sb6_x_4) (decHints sb6_P 5 [282928]) sb6_cfg sb6_l_4 sb6_n_4 rfl (by decide +kernel)
def sb6_x_5:=toC16 sb6_d_5
theorem sb6_n_5:1=sb6_d_5.length:=rfl
def sb6_d_6:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb6_l_6:LevelN true sb6_T 6 sb6_d_6:=levelStep_fast (nl:=1) (nx:=sb6_x_5) (decHints sb6_P 23 [16221406207223543264,103518463660327]) sb6_cfg sb6_l_5 sb6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_low : LowN true sb6_R sb6_T 7 :=
  lowSearch sb6_B sb6_l_6 (by decide +kernel)
def sb7_T:Nat:=q10
def sb7_R:List Nat:=[0,1,2,3,4]
def sb7_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem sb7_B:baseOK sb7_T sb7_R sb7_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb7_s_0:SliceProp true sb7_R sb7_T (q0,5,[1,2,4,3],false):=mkSlice (w:=1) sb7_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb7_s_1:SliceProp true sb7_R sb7_T (qi,5,[3,1,2,4],false):=mkSlice (w:=0) sb7_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb7_s_2:SliceProp true sb7_R sb7_T (ql,4,[0,1,4,3],false):=mkSlice (w:=0) sb7_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb7_s_3:SliceProp true sb7_R sb7_T (qk,4,[0,2,4,3],false):=mkSlice (w:=0) sb7_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb7_s_4:SliceProp true sb7_R sb7_T (qT,4,[1,2,4],false):=mkSlice (w:=1) sb7_B sb0_B sb0_low (by decide +kernel)
def sb7_Z:List SliceD:=[(q0,5,[1,2,4,3],false),(qi,5,[3,1,2,4],false),(ql,4,[0,1,4,3],false),(qk,4,[0,2,4,3],false),(qT,4,[1,2,4],false)]
theorem sb7_hZ:∀ s ∈ sb7_Z,SliceProp true sb7_R sb7_T s:=by
 intro s hs
 unfold sb7_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb7_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb7_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb7_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb7_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb7_s_4
 exact absurd hs (by simp)
def sb7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def sb7_t:Tabs:=(sb7_C.map (mkCut true sb7_Z),[],[[],[7]],[6,7,9,11,13,14,18,20,21,24],[1,2,3,4,5,8,10,12,16])
set_option maxHeartbeats 0 in
theorem sb7_tp:TabsP true sb7_R sb7_T sb7_t:=mkTabsP (cutsGood sb7_hZ (by decide +kernel)) (by decide +kernel)
def sb7_d_0:List (List Nat):=[]
theorem sb7_l_0:LevelN true sb7_T 0 sb7_d_0:=LevelN_nil true sb7_T 0
def sb7_C16:=toC16 sb7_t.cuts
def sb7_K16:=toC16 (sb7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb7_cfg:DagCfg true sb7_R sb7_T sb7_E sb7_t 5 5 511 10 9 q0o q0n sb7_C16 sb7_K16:=mkDagCfg sb7_B sb7_tp (by decide +kernel)
def sb7_P:List (List Nat):=[[0,2,4,3,1,5,6,10,9,7]]
def sb7_d_1:List (List Nat):=[]
theorem sb7_l_1:LevelN true sb7_T 1 sb7_d_1:=LevelN_nil true sb7_T 1
def sb7_d_2:List (List Nat):=[]
theorem sb7_l_2:LevelN true sb7_T 2 sb7_d_2:=LevelN_nil true sb7_T 2
def sb7_d_3:List (List Nat):=[]
theorem sb7_l_3:LevelN true sb7_T 3 sb7_d_3:=LevelN_nil true sb7_T 3
def sb7_x_3:=toC16 sb7_d_3
theorem sb7_n_3:0=sb7_d_3.length:=rfl
def sb7_d_4:=[[qU,q0,q2,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb7_l_4:LevelN true sb7_T 4 sb7_d_4:=levelStep_fast (nl:=0) (nx:=sb7_x_3) (decHints sb7_P 0 []) sb7_cfg sb7_l_3 sb7_n_3 rfl (by decide +kernel)
def sb7_x_4:=toC16 sb7_d_4
theorem sb7_n_4:1=sb7_d_4.length:=rfl
def sb7_d_5:=[[q0,q2,q4,qp,q1,q5],[q0,q2,q4,q1,q5,qv],[q11,q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb7_l_5:LevelN true sb7_T 5 sb7_d_5:=levelStep_fast (nl:=1) (nx:=sb7_x_4) (decHints sb7_P 5 [263441]) sb7_cfg sb7_l_4 sb7_n_4 rfl (by decide +kernel)
def sb7_x_5:=toC16 sb7_d_5
theorem sb7_n_5:3=sb7_d_5.length:=rfl
def sb7_d_6:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb7_l_6:LevelN true sb7_T 6 sb7_d_6:=levelStep_fast (nl:=3) (nx:=sb7_x_5) (decHints sb7_P 29 [3616730319763293920,2173294761074964018]) sb7_cfg sb7_l_5 sb7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb7_low : LowN true sb7_R sb7_T 7 :=
  lowSearch sb7_B sb7_l_6 (by decide +kernel)
def sb8_T:Nat:=q12
def sb8_R:List Nat:=[0,1,2,3,4]
def sb8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem sb8_B:baseOK sb8_T sb8_R sb8_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb8_s_0:SliceProp true sb8_R sb8_T (qr,5,[0,1,2,3],false):=mkSlice (w:=0) sb8_B sb4_B sb4_low (by decide +kernel)
def sb8_Z:List SliceD:=[(qr,5,[0,1,2,3],false)]
theorem sb8_hZ:∀ s ∈ sb8_Z,SliceProp true sb8_R sb8_T s:=by
 intro s hs
 unfold sb8_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb8_s_0
 exact absurd hs (by simp)
def sb8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb8_t:Tabs:=(sb8_C.map (mkCut true sb8_Z),[],[],[3,5,6,9,10,12,17,18,20],[1,2,4])
set_option maxHeartbeats 0 in
theorem sb8_tp:TabsP true sb8_R sb8_T sb8_t:=mkTabsP (cutsGood sb8_hZ (by decide +kernel)) (by decide +kernel)
def sb8_d_0:List (List Nat):=[]
theorem sb8_l_0:LevelN true sb8_T 0 sb8_d_0:=LevelN_nil true sb8_T 0
def sb8_C16:=toC16 sb8_t.cuts
def sb8_K16:=toC16 (sb8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb8_cfg:DagCfg true sb8_R sb8_T sb8_E sb8_t 1 1 7 9 3 q14 q13 sb8_C16 sb8_K16:=mkDagCfg sb8_B sb8_tp (by decide +kernel)
def sb8_P:List (List Nat):=[[0]]
def sb8_d_1:List (List Nat):=[]
theorem sb8_l_1:LevelN true sb8_T 1 sb8_d_1:=LevelN_nil true sb8_T 1
def sb8_d_2:List (List Nat):=[]
theorem sb8_l_2:LevelN true sb8_T 2 sb8_d_2:=LevelN_nil true sb8_T 2
def sb8_d_3:List (List Nat):=[]
theorem sb8_l_3:LevelN true sb8_T 3 sb8_d_3:=LevelN_nil true sb8_T 3
def sb8_d_4:List (List Nat):=[]
theorem sb8_l_4:LevelN true sb8_T 4 sb8_d_4:=LevelN_nil true sb8_T 4
def sb8_x_4:=toC16 sb8_d_4
theorem sb8_n_4:0=sb8_d_4.length:=rfl
def sb8_d_5:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb8_l_5:LevelN true sb8_T 5 sb8_d_5:=levelStep_fast (nl:=0) (nx:=sb8_x_4) (decHints sb8_P 2 [3808]) sb8_cfg sb8_l_4 sb8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb8_low : LowN true sb8_R sb8_T 6 :=
  lowSearch sb8_B sb8_l_5 (by decide +kernel)
def sb9_T:Nat:=q15
def sb9_R:List Nat:=[0,1,2,3,4,5]
def sb9_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem sb9_B:baseOK sb9_T sb9_R sb9_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb9_s_0:SliceProp true sb9_R sb9_T (qk,7,[0,2,4,3,5],false):=mkSlice (w:=0) sb9_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_1:SliceProp true sb9_R sb9_T (qi,7,[1,3,5,2,4],false):=mkSlice (w:=0) sb9_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_2:SliceProp true sb9_R sb9_T (ql,7,[1,0,3,5,4],false):=mkSlice (w:=0) sb9_B sb6_B sb6_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_3:SliceProp true sb9_R sb9_T (qq,7,[0,1,2,4,5],false):=mkSlice (w:=0) sb9_B sb6_B sb6_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_4:SliceProp true sb9_R sb9_T (qr,7,[1,0,3,2,5],false):=mkSlice (w:=0) sb9_B sb7_B sb7_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_5:SliceProp true sb9_R sb9_T (qw,7,[0,1,2,3,4],false):=mkSlice (w:=0) sb9_B sb7_B sb7_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_6:SliceProp true sb9_R sb9_T (q0f,5,[1,2,4,3],false):=mkSlice (w:=1) sb9_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_7:SliceProp true sb9_R sb9_T (q2,6,[0,3,5,2,4],false):=mkSlice (w:=2) sb9_B sb8_B sb8_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_8:SliceProp true sb9_R sb9_T (q0p,5,[0,3,5,4],false):=mkSlice (w:=2) sb9_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_9:SliceProp true sb9_R sb9_T (qT,5,[1,2,4,5],false):=mkSlice (w:=1) sb9_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_10:SliceProp true sb9_R sb9_T (q0q,5,[0,3,5,2],false):=mkSlice (w:=2) sb9_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_11:SliceProp true sb9_R sb9_T (qI,5,[0,4,3,5],false):=mkSlice (w:=0) sb9_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_12:SliceProp true sb9_R sb9_T (q02,5,[1,3,5,4],false):=mkSlice (w:=0) sb9_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_13:SliceProp true sb9_R sb9_T (qJ,5,[2,0,3,5],false):=mkSlice (w:=0) sb9_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_14:SliceProp true sb9_R sb9_T (q03,4,[0,1,4,5],false):=mkSlice (w:=0) sb9_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_15:SliceProp true sb9_R sb9_T (qK,4,[0,3,5],false):=mkSlice (w:=0) sb9_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_16:SliceProp true sb9_R sb9_T (q04,4,[0,1,2,5],false):=mkSlice (w:=0) sb9_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_17:SliceProp true sb9_R sb9_T (q0r,5,[3,1,2,4],false):=mkSlice (w:=0) sb9_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_18:SliceProp true sb9_R sb9_T (qL,4,[0,2,4,3],false):=mkSlice (w:=0) sb9_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_19:SliceProp true sb9_R sb9_T (qM,4,[0,1,4,3],false):=mkSlice (w:=0) sb9_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_s_20:SliceProp true sb9_R sb9_T (q05,4,[1,2,4],false):=mkSlice (w:=0) sb9_B sb0_B sb0_low (by decide +kernel)
def sb9_Z:List SliceD:=[(qk,7,[0,2,4,3,5],false),(qi,7,[1,3,5,2,4],false),(ql,7,[1,0,3,5,4],false),(qq,7,[0,1,2,4,5],false),(qr,7,[1,0,3,2,5],false),(qw,7,[0,1,2,3,4],false),(q0f,5,[1,2,4,3],false),(q2,6,[0,3,5,2,4],false),(q0p,5,[0,3,5,4],false),(qT,5,[1,2,4,5],false),(q0q,5,[0,3,5,2],false),(qI,5,[0,4,3,5],false),(q02,5,[1,3,5,4],false),(qJ,5,[2,0,3,5],false),(q03,4,[0,1,4,5],false),(qK,4,[0,3,5],false),(q04,4,[0,1,2,5],false),(q0r,5,[3,1,2,4],false),(qL,4,[0,2,4,3],false),(qM,4,[0,1,4,3],false),(q05,4,[1,2,4],false)]
theorem sb9_hZ:∀ s ∈ sb9_Z,SliceProp true sb9_R sb9_T s:=by
 intro s hs
 unfold sb9_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_5
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_6
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_7
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_8
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_9
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_10
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_11
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_12
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_13
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_14
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_15
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_16
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_17
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_18
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_19
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb9_s_20
 exact absurd hs (by simp)
def sb9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(1,0,3)]),(3,[(1,1,2)]),(5,[(1,1,2)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(2,[(1,0,3)]),(3,[(1,1,4)]),(4,[(1,0,4)]),(1,[(2,0,2)]),(4,[(2,0,4)]),(2,[(2,0,3)]),(3,[(2,1,4)]),(1,[(1,0,4)]),(3,[(1,1,3)]),(5,[(1,1,4)]),(13,[]),(0,[(1,1,3)]),(1,[(1,1,3)]),(14,[]),(5,[(1,2,3)]),(4,[(1,2,3)]),(0,[(1,1,2)]),(1,[(1,3,4)]),(3,[(1,2,3)]),(5,[(1,2,4)]),(15,[]),(0,[(1,2,3)]),(2,[(1,2,4)]),(1,[(1,1,4)]),(16,[]),(5,[(1,3,4)]),(17,[]),(2,[(1,3,4)]),(3,[(1,3,4)]),(18,[]),(2,[(1,1,4),(1,0,3)]),(3,[(1,0,3),(1,1,4)]),(0,[(1,0,2),(1,2,4)]),(2,[(2,0,3),(1,1,4)]),(3,[(2,1,4),(1,0,3)]),(6,[(1,1,3)]),(1,[(1,1,3),(1,0,2)]),(1,[(1,0,2),(1,2,3)]),(4,[(1,0,4),(1,3,4)]),(3,[(1,1,4),(1,2,4)]),(19,[]),(6,[(1,2,3)]),(2,[(1,0,3),(1,3,4)]),(1,[(1,0,2),(1,2,4)]),(3,[(1,1,4),(1,3,4)]),(0,[(2,0,2)]),(2,[(2,0,3),(2,1,4)]),(3,[(2,1,4),(2,0,3)]),(5,[(2,0,4)]),(1,[(2,0,2),(1,1,3)]),(20,[]),(0,[(1,1,3),(1,3,4)]),(2,[(1,2,3)]),(0,[(1,1,3),(1,2,3)]),(2,[(3,2,4)]),(10,[(1,1,3)]),(4,[(2,1,3)]),(2,[(2,1,4)]),(0,[(1,3,4)]),(1,[(1,3,4),(2,5,0)]),(3,[(1,2,3),(2,5,1)]),(5,[(1,2,4),(2,5,1)]),(4,[(1,2,4)]),(4,[(3,2,3)]),(4,[(3,3,4)]),(4,[(1,3,4)]),(10,[(1,2,3)]),(5,[(3,2,4)]),(4,[(2,3,4)]),(2,[(3,3,4)]),(6,[(2,1,3)]),(4,[(3,2,4)]),(3,[(3,3,4)]),(1,[(1,2,4),(2,5,1)]),(6,[(2,2,3)]),(5,[(3,3,4)]),(2,[(1,1,4),(1,0,3),(1,3,4)]),(3,[(1,0,3),(1,1,4),(1,3,4)]),(0,[(1,0,2),(1,2,3)]),(1,[(1,1,3),(1,0,2),(1,2,3)]),(4,[(1,0,4),(3,3,4)]),(5,[(3,2,3)]),(1,[(3,1,4)]),(1,[(0,1,4)]),(5,[(3,3,4),(1,0,4)]),(3,[(1,3,4),(1,0,3)]),(5,[(2,3,4)]),(1,[(1,1,3),(1,3,4)]),(2,[(3,2,4),(1,1,4)])]
def sb9_t:Tabs:=(sb9_C.map (mkCut true sb9_Z),[(36,32,32,36,32,36),(40,32,32,40,32,40),(48,32,32,48,32,48),(33,1,1,33,1,33),(18,16,16,18,16,18),(20,16,16,20,16,20),(33,32,32,33,32,33),(36,4,4,36,4,36),(42,2,2,42,2,42),(6,4,4,6,4,6),(6,32,32,6,32,6),(9,8,8,9,8,9),(18,3,3,18,3,18),(24,0,0,24,0,24),(40,8,8,40,8,40),(13,1,1,13,1,13),(18,32,32,18,32,18),(36,0,0,36,0,36),(48,0,0,48,0,48)],[[],[0,13,22]],[7,9,11,13,14,19,21,24,25,26,28,33,35,36,37,38,42,44,48,49,50],[3,5,10,12,16,17,34])
set_option maxHeartbeats 0 in
theorem sb9_tp:TabsP true sb9_R sb9_T sb9_t:=mkTabsP (cutsGood sb9_hZ (by decide +kernel)) (by decide +kernel)
def sb9_d_0:List (List Nat):=[]
theorem sb9_l_0:LevelN true sb9_T 0 sb9_d_0:=LevelN_nil true sb9_T 0
def sb9_C16:=toC16 sb9_t.cuts
def sb9_K16:=toC16 (sb9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb9_cfg:DagCfg true sb9_R sb9_T sb9_E sb9_t 107 126 127 21 7 q0t q0s sb9_C16 sb9_K16:=mkDagCfg sb9_B sb9_tp (by decide +kernel)
def sb9_P:List (List Nat):=[[6,4,0,5,10,2,1,7,8,3,20,18,19,42,9,32],[38,58,37,21,22,43,31,17,29,59,107,108,52,56,109,34],[110,68,28,36,111,135,46,45,112,113,39,33,133,134,139,142],[60,16,80,126,132,138,140,149,178,63,35,50,127,84,130,131],[57,47,137,143,11,44,53,155,48,128,141,55,145,62,146,61],[148,54,151,24,23,30,40,83,91,129,166,136,173,144,147,150],[164,77,153,154,170,13,157,25,81,94,159,158,160,114,102,162],[183,212,156,167,176,177,192,198,86,206,41,89,115,95,165,172],[92,69,161,163,168,152,180,51,64,169,171,72,78,190,194,204],[93,14,26,117,85,174,105,120,182,119,118,116,210,121,215,65],[66,216,70,217,175,254,261,256,251,181,76,79,186,189,185,193],[196,285,197,87,205,201,15,27,96,97,98,99,123,100,101,103],[104,122,106,124,125,49,214,220,230,231,234,235,67,245,239,247],[249,252,71,73,258,179,242,221,250,74,75,222,268,269,271,272],[275,267,248,195,276,224,277,281,82,283,200,202,187,287,228,88],[244,184,227,232,270,291,229,90,208,236,207,209,12,191,199]]
def sb9_d_1:List (List Nat):=[]
theorem sb9_l_1:LevelN true sb9_T 1 sb9_d_1:=LevelN_nil true sb9_T 1
def sb9_d_2:List (List Nat):=[]
theorem sb9_l_2:LevelN true sb9_T 2 sb9_d_2:=LevelN_nil true sb9_T 2
def sb9_d_3:List (List Nat):=[]
theorem sb9_l_3:LevelN true sb9_T 3 sb9_d_3:=LevelN_nil true sb9_T 3
def sb9_x_3:=toC16 sb9_d_3
theorem sb9_n_3:0=sb9_d_3.length:=rfl
def sb9_d_4:=[[qf,qd,q8,qb,qg]]
set_option maxHeartbeats 0 in
theorem sb9_l_4:LevelN true sb9_T 4 sb9_d_4:=levelStep_fast (nl:=0) (nx:=sb9_x_3) (decHints sb9_P 0 []) sb9_cfg sb9_l_3 sb9_n_3 rfl (by decide +kernel)
def sb9_x_4:=toC16 sb9_d_4
theorem sb9_n_4:1=sb9_d_4.length:=rfl
def sb9_d_5:=[[q4,qf,qd,q8,q3,qb],[q4,q1,qf,qd,qb,q7],[q4,q1,qd,q8,qb,qg],[q4,q1,qd,qb,q7,qj],[qz,q4,q1,qd,qb,q7],[qt,q4,qf,qd,q8,q3],[q0,q1,qf,q6,qb,q7],[q0,q1,qf,q5,qb,qj],[q0,qf,q5,q8,qb,qg],[q0,q1,q5,qn,qb,qg],[qV,q2,q4,qd,q8,q3],[q06,q2,q4,qf,qd,q3],[q0,q4,qf,q8,qb,q7],[q0,q4,q1,qn,qb,q7],[qx,q0,q1,q5,qb,qg],[q0,q4,q1,q5,q16,qb],[qx,q0,q4,q1,qb,q7],[qz,q2,q4,qd,q9,q7],[qz,q2,q4,qd,q3,qh],[qN,q2,q4,q1,qd,q7],[qz,q0,q4,q8,qb,q7],[q0,q4,q1,q5,q17,q3],[q0,q2,qf,q6,q9,q7],[q0,q2,q4,qn,q9,q7],[q0,q2,qf,q8,qg,q7],[q0,q2,q4,q8,qW,q7],[qX,qC,q4,q1,q5,q3],[qN,q0,q2,q1,q6,q7],[qx,q0,q2,q1,qg,q7]]
set_option maxHeartbeats 0 in
theorem sb9_l_5:LevelN true sb9_T 5 sb9_d_5:=levelStep_fast (nl:=1) (nx:=sb9_x_4) (decHints sb9_P 13 [638864638416489869,827314672]) sb9_cfg sb9_l_4 sb9_n_4 rfl (by decide +kernel)
def sb9_x_5:=toC16 sb9_d_5
theorem sb9_n_5:29=sb9_d_5.length:=rfl
def sb9_d_6_0:=[[qX,q0,q4,q1,qe,q5,q3],[q4,q1,qf,q5,qd,q3,qb],[q4,q1,q5,qd,qb,qg],[q4,q1,qd,qb,q7],[qt,q4,q1,qf,q5,qd,q3],[qt,q4,q1,qd,q8,q3],[q0,q1,qf,q5,q6,q3,qb],[q0,q1,qf,q5,qb,qg],[q0,q4,qf,q5,q8,q3,qb],[q0,q4,q1,q5,qn,q3,qb],[qV,q2,q4,q1,q5,qd,q3],[q0,q4,q1,qf,q5,qb,q7],[q0,q1,q5,q6,qb,qg],[qx,q0,q4,q1,q5,q3,qb],[q0,q4,q1,q6,qb,q7],[q0,q4,q1,q5,q6,qb,qj],[q0,q4,q1,q5,qb,qj],[q0,q4,q1,q5,q8,qb,qg],[q0,q4,q1,q5,qb,qg,qW],[q0,q4,q1,q5,qb,qg,qj],[q06,q2,q4,q1,qd,q3],[qN,q2,q4,q1,q5,qd,q3],[q0,q4,q1,q8,qb,q7],[q0,q4,q1,q5,qb,q7,qj],[qz,q2,q4,q1,qd,q3,q7],[qz,q2,q4,q1,qd,q3],[q0,q4,q1,q5,qb,q7,qh],[qz,q0,q4,q1,q5,qb,q7],[qt,qA,q4,q1,qf,q5,q3],[qt,q0,q1,qf,q5,q6,q3],[qt,q0,q4,qf,q5,q8,q3],[qt,q0,q4,q1,q5,qn,q3],[qt,q18,q0,q4,q1,q5,q3],[qt,qx,q0,q4,q1,q5,q3],[qt,q19,q0,q4,q1,q5,q3],[qX,q0,q4,q1,q5,q3,qc],[q0,q2,qf,q5,q6,q3,q9],[qx,q0,q2,qf,q5,q6,q3],[q0,q2,q4,q5,qn,q3,q9],[qV,q0,q2,q1,q5,q6,q3],[q0,q2,q4,qf,q5,q9,q7],[q0,q2,q4,qf,q5,q3,qh],[qO,q0,q2,q1,qf,q5,q3],[q0,q2,qf,q5,q8,q3,qg],[q0,q2,q4,q5,q8,q3,qW],[qV,q0,q2,q4,q5,q8,q3],[q0,q2,q4,qf,q8,q3,q7],[q06,q0,q2,q4,qf,q5,q3],[q1a,q2,q4,q1,q5,q3,qW],[q1b,q0,q4,q1,q5,qn,q3],[qx,q0,q2,q4,q5,qn,q3],[q0,q2,q4,q1,q5,qW,q7],[q0,q2,q4,q1,q5,q3,q0u],[q1c,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q1d,q3],[q1e,q0,q2,q4,q1,q5,q3],[q0,q4,q1,q5,q3,q1f],[qX,q0,q4,q1,q5,q3,q9],[qN,q0,q2,q1,q5,q6,q3],[qx,q0,q2,q1,q5,q3,qg],[q0,q2,q4,q8,q9,q7],[qO,q0,q2,q1,q5,q6,qg],[q0,q1g,q4,q1,q5,q3,q9],[qx,q1h,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb9_l_6_0:LevelN true sb9_T 6 sb9_d_6_0:=levelStep_fast (nl:=29) (nx:=sb9_x_5) (decHints sb9_P 350 [18162754483238444188,148567042156342480,15056310634883637488,166601236217524239,3450599677424165918,2661696807685594639,15561079812379247375,12992517420786623516,2133892176456827342,1440042477417729883,7732953810564090635,860734893292998572,6986168011601402072,11806980106550706935,9802941923164433452,1138006872181926700,6745548765459758399,5022872393242985642,12907586697289478980,3175870985946710725,14041677322363712107,10805559412006187194,3164881623648219535,2593706916057124587,17569139924216705599,3694132510327089829,1172544150122659359,10370420990525109007,17622360986752202994,17312382596834082644,1509584595205852961,6643639049332212955,6868541728932540508,5906276380362982843,17712012341832301517,3393215285391469956,3296759133918919376,1666294019109382386,3420277699979145734,13837362344011736310,18218257589467002566,4123381021766262741,7062743947545]) sb9_cfg sb9_l_5 sb9_n_5 rfl (by decide +kernel)
def sb9_d_6_1:=[[qx,q1i,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q1j,q3],[q1k,q0,q2,q4,q1,q5,q3],[qx,q0,q2,q4,q1,q3,q7],[q0,q2,q4,q1,q6,q9,q7],[q0,q2,q4,q1,q5,q1l,q3],[qz,q0,q2,q4,q5,q9,q7],[qO,q0,q2,q4,q1,q6,q7],[qO,q0,q2,q4,q1,q5,qj],[q07,q2,q4,q1,q5,q3,qh],[q0v,q0,q4,q1,q5,q3,qj],[qz,q0,q2,q4,q5,q3,qh],[q1m,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1n,q1,q5,q3],[q0,q2,q4,q1,q5,q1o,q3],[qN,q0,q2,q4,q1,q5,q7],[q0,q2,q4,q1,q8,qg,q7],[qz,q0,q2,q4,q8,q3,q7],[q0,q2,q4,q1p,q1,q5,q3],[q0,q2,q4,q1q,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb9_l_6_1:LevelN true sb9_T 6 sb9_d_6_1:=levelStep_fast (nl:=29) (nx:=sb9_x_5) (decHints sb9_P 45 [17883597333630777584,1086635192104115537,6904564052949241634,18185484658448408830,13039098991862547988,7864674359071]) sb9_cfg sb9_l_5 sb9_n_5 rfl (by decide +kernel)
def sb9_d_6:=(sb9_d_6_0 ++ sb9_d_6_1)
theorem sb9_l_6:LevelN true sb9_T 6 sb9_d_6:=(LevelN_append sb9_l_6_0 sb9_l_6_1)
def sb9_x_6:=toC16 sb9_d_6
set_option maxHeartbeats 0 in
theorem sb9_n_6:84=sb9_d_6.length:=by decide +kernel
def sb9_d_7:=[[q0,q2,q4,qp,q1,qe,q5,q3],[q0,q2,q4,qp,q1,q5,q3,qc],[q0,q2,q4,qp,q1,q5,q3,q9],[q0w,q0,q2,q4,q1,q5,q3],[q4,q1,q5,qd,q3,qb],[qt,q4,q1,q5,qd,q3],[q0,q4,q1,qf,q5,q3,qb],[q0,q4,q1,q5,q6,q3,qb],[q0,q4,q1,q5,qb,qg],[q0,q4,q1,q5,q8,q3,qb],[q0w,q0,q4,q1,q5,q3,qb],[q0,q4,q1,q5,qb,q7],[qt,qA,q4,q1,q5,q3],[qt,q0,q4,q1,qf,q5,q3],[qt,q0,q4,q1,q5,q6,q3],[qt,q0,q4,q1,q5,q8,q3],[q0,q2,q4,q1,q5,qv,q3,qc],[q0,q2,q4,q1,q5,qv,q3,q9],[q0,q2,q4,qf,q5,q3,q9],[q0,q2,q4,qf,q5,q8,q3],[q0,q2,q4,q1,qf,q5,qn,q3],[q0,q2,q4,q1,q5,qn,q3],[qV,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,qf,q5,q3,q7],[q0,q2,q4,q1,q5,q6,qB,q3],[q1r,q0,q2,q4,q1,q5,q3,q9],[qX,q0,q4,q1,q5,q3],[q0,q2,q4,q5,q8,q3,q9],[q0,q2,q4,q1,q5,q6,qn,q3],[qx,q0,q2,q4,q1,q5,q6,q3],[qx,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q6,q3,q9],[q0,q2,q4,q1,q5,q9,q7],[q0,q2,q4,q1,q5,q6,q3,qj],[q0,q2,q4,q1,q5,q3,qj],[qO,q0,q2,q4,q1,q5,q6,q3],[qO,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q8,qn,q3],[qN,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q8,q3,qg],[q0,q2,q4,q1,q5,qg,q7],[q0,q2,q4,q1,q5,q8,q3,qh],[q06,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q3,q7,qj],[qz,q0,q2,q4,q1,q5,q3,q7],[qz,q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb9_l_7:LevelN true sb9_T 7 sb9_d_7:=levelStep_fast (nl:=84) (nx:=sb9_x_6) (decHints sb9_P 1339 [652748100732321631,1097819397444877424,871158661688094730,8723233825930099724,1959964905021274383,3612753595947386962,8192530525773390071,15056731704404275636,17573079463905784079,12296585832466219232,2236600228480173536,7854546572169321998,5102595338652798991,1136297176025010029,6774756316219753715,11199899992489785780,915953775237200096,12803980836778078411,16190955990717944240,13266279707441826688,8661746667127549089,12311957982504488839,11581602426964979915,13956857602801236747,12303125687135621562,3709694290791822248,51962401858631771,198160513940586672,2236046025829776911,3317777483754905344,17874554044557429677,5832776492100627536,7722632200516135019,18080557395622280591,800282891317389923,1016594711417129900,12367132740433977786,13003936853646812447,13189785517916474185,8377172164817339553,13194169636595729935,2235429601477411249,2278832424265981700,4751370107001768622,12383388381003970000,17939478735645435050,2242311759857361055,3693772423806559474,5039195830559744675,2163391093197282203,8058338517592345483,4671628570657528644,11169005095822334875,17345854954125843204,10018452669724299184,17357374463732035824,2266428286348894144,5418960628998255800,2716404278426387275,15914607852127568460,10519299359626730395,14640952230279399496,13097413964185793265,18169807864720766407,13381337555163369410,3425022099432605881,13453452875015470987,14099551322847166922,562879283120230089,18157149255871770480,12752803776952011788,14276212061535366912,14289751153718567414,8017526195106394304,5977577803306284215,17533416304809391519,1025582020572433393,17735001556880224013,11057448521870843825,12825775836287536397,5733910606144844219,15785952593576262047,6976306427023717048,8246823134687785056,12029874071688477039,13526778288943975199,28052930327066363,5697991633655723814,3436522558797323195,12920628645671451120,11478474491226799035,5718850002279690492,4197103543842238964,6561707060809686459,18157229055290133595,9182682164272172044,7129735285006336254,5720402637660499853,1581296313595552503,9073379136626881855,14324459133547827375,12633428506524565702,1727895552146772721,3112747857066699691,13280089850179031827,1584505080358631618,9180809115045574073,1248191053477904386,4565228445181449205,3403890142580911931,14785042645055702527,18406047849246574584,3889230967494426451,9007209904984676527,868069293844585135,9022394295508024380,14682156438218537535,12616783056883979067,14920244537322476348,13975729537351004036,8884893021273877535,17868866219204878863,13807431073176472790,1249849793828009648,4573389750808566581,8600593419686930364,6132130222819184946,8889212849167778801,13294494129869060956,3110667669779239927,3830155764850998575,6138805715227863891,18157207422705028083,7752930157240721003,10589553710017345471,17293940405245305849,14109706923464507329,18167464601719440451,18068262232081091739,12784340003224035299,4320073265689219894,2738297610510790735,10462164655450051191,12876670033080298265,3103818772973036542,13150454045697031982,8283297915315016694,2738307090905300927,12369125273827758711,5751656509537981233,6193943745262454005,3313239710823775]) sb9_cfg sb9_l_6 sb9_n_6 rfl (by decide +kernel)
def sb9_x_7:=toC16 sb9_d_7
theorem sb9_n_7:46=sb9_d_7.length:=rfl
def sb9_d_8:=[[q0,q2,q0x,q4,q1,q5,q3],[q0,q2,q4,q1s,q1,q5,q3],[q0,q2,q4,qp,q1,q5,q3],[q0,q2,q4,q1,q5,qd,q3],[q0,q4,q1,q5,q3,qb],[qt,q0,q4,q1,q5,q3],[q0,q2,q4,q1,q5,qv,q3],[q0,q2,q4,q1,qf,q5,q3],[q0,q2,q4,q1,q5,q6,q3],[q0,q2,q4,q1,q5,q8,q3],[q0,q2,q4,q1,q5,q3,q7]]
set_option maxHeartbeats 0 in
theorem sb9_l_8:LevelN true sb9_T 8 sb9_d_8:=levelStep_fast (nl:=46) (nx:=sb9_x_7) (decHints sb9_P 948 [16575188393686884834,153692906960609828,364713483017631227,1170935974255591433,136266899447275568,208949426362803806,13979706946197807206,9491839546229262793,7367335459163273275,40626200583058774,72566667938956208,5900381824016920067,17007675801525315358,4487379232285667308,6044595935043975727,16518683562421921058,8753044356584498499,8175093512588738876,17752941531260483443,6946347110232383456,6946345468085821542,1612621193157173350,7874214563227764326,504966116840392404,360293475819600702,648818766705985903,1157819149770754304,14631263676198301713,738532274970758320,12734438879106216419,12912714256363933873,12818266787912616816,11759867241782254449,12721271137397253287,781572512028855048,11205511260446781923,18379079158442041277,9411435375343410049,16246168509921111838,3408594831024354931,2408905929868363772,1261309059343524370,13814921013063824753,8969331496370380431,1306826707164002143,13298482601723901726,13376238352728307037,13411451094361455467,17560858430546247123,11067764711958596513,10212153464272159451,6166524669323761883,10656973514980324697,1997796285098824185,5409055560587997983,12919510097549308915,15876535058949004500,16252644044676914261,12715903639461261267,5500395246032070647,2716317161559786696,15599243109580557432,16236974600964789441,2167732515951010129,18162903786291657100,1247804654208646003,17383880214229095519,2304792959363858292,1418935051029312443,8016129942685096783,14194409189819461675,8368446640110213455,5697049870565065468,5715826459588763545,18064341812362818296,11037787353819848500,1253110211310884655,13352939678299271857,17339123139392601146,16236586068477014176,29852841985121841,1423497866450027644,8943646448444183489,13604474852385212226,3692704523657436945,17757513840815568332,3476553585834004870,3430562312073362483,4806039209899257]) sb9_cfg sb9_l_7 sb9_n_7 rfl (by decide +kernel)
def sb9_x_8:=toC16 sb9_d_8
theorem sb9_n_8:11=sb9_d_8.length:=rfl
def sb9_d_9:=[[q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb9_l_9:LevelN true sb9_T 9 sb9_d_9:=levelStep_fast (nl:=11) (nx:=sb9_x_8) (decHints sb9_P 64 [10825920546812881106,7498318889798853110,3013632373015056163,5896676526728920353,11151252640993979673,862219307917105]) sb9_cfg sb9_l_8 sb9_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb9_low : LowN true sb9_R sb9_T 10 :=
  lowSearch sb9_B sb9_l_9 (by decide +kernel)
def sb10_T:Nat:=q1t
def sb10_R:List Nat:=[0,1,2,3]
def sb10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem sb10_B:baseOK sb10_T sb10_R sb10_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb10_s_0:SliceProp true sb10_R sb10_T (qi,4,[1,2,3],false):=mkSlice (w:=0) sb10_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb10_s_1:SliceProp true sb10_R sb10_T (qk,4,[0,2,3],false):=mkSlice (w:=0) sb10_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb10_s_2:SliceProp true sb10_R sb10_T (ql,4,[0,1,3],false):=mkSlice (w:=0) sb10_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb10_s_3:SliceProp true sb10_R sb10_T (qq,4,[0,1,2],false):=mkSlice (w:=0) sb10_B sb0_B sb0_low (by decide +kernel)
def sb10_Z:List SliceD:=[(qi,4,[1,2,3],false),(qk,4,[0,2,3],false),(ql,4,[0,1,3],false),(qq,4,[0,1,2],false)]
theorem sb10_hZ:∀ s ∈ sb10_Z,SliceProp true sb10_R sb10_T s:=by
 intro s hs
 unfold sb10_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb10_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb10_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb10_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb10_s_3
 exact absurd hs (by simp)
def sb10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def sb10_t:Tabs:=(sb10_C.map (mkCut true sb10_Z),[],[[],[13],[7],[7,8],[8,7],[8],[0,1],[1,0],[1,2,0],[1,8],[2,1,0],[2,0]],[3,5,6,9,10,12],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem sb10_tp:TabsP true sb10_R sb10_T sb10_t:=mkTabsP (cutsGood sb10_hZ (by decide +kernel)) (by decide +kernel)
def sb10_d_0:List (List Nat):=[]
theorem sb10_l_0:LevelN true sb10_T 0 sb10_d_0:=LevelN_nil true sb10_T 0
def sb10_C16:=toC16 sb10_t.cuts
def sb10_K16:=toC16 (sb10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb10_cfg:DagCfg true sb10_R sb10_T sb10_E sb10_t 4 4 15 6 4 q1v q1u sb10_C16 sb10_K16:=mkDagCfg sb10_B sb10_tp (by decide +kernel)
def sb10_P:List (List Nat):=[[0,1,2,3,16,5,6,34,37,19,9,8,4,7,11,12],[13]]
def sb10_d_1:List (List Nat):=[]
theorem sb10_l_1:LevelN true sb10_T 1 sb10_d_1:=LevelN_nil true sb10_T 1
def sb10_d_2:List (List Nat):=[]
theorem sb10_l_2:LevelN true sb10_T 2 sb10_d_2:=LevelN_nil true sb10_T 2
def sb10_x_2:=toC16 sb10_d_2
theorem sb10_n_2:0=sb10_d_2.length:=rfl
def sb10_d_3:=[[q0,qp,qa,qf],[q1w,q0,q2,q4]]
set_option maxHeartbeats 0 in
theorem sb10_l_3:LevelN true sb10_T 3 sb10_d_3:=levelStep_fast (nl:=0) (nx:=sb10_x_2) (decHints sb10_P 3 [274]) sb10_cfg sb10_l_2 sb10_n_2 rfl (by decide +kernel)
def sb10_x_3:=toC16 sb10_d_3
theorem sb10_n_3:2=sb10_d_3.length:=rfl
def sb10_d_4:=[[q0,q2,q4,qe,qa],[q0,q2,q4,q1x,q1],[q1y,q0,q2,q4,q1]]
set_option maxHeartbeats 0 in
theorem sb10_l_4:LevelN true sb10_T 4 sb10_d_4:=levelStep_fast (nl:=2) (nx:=sb10_x_3) (decHints sb10_P 6 [5439748]) sb10_cfg sb10_l_3 sb10_n_3 rfl (by decide +kernel)
def sb10_x_4:=toC16 sb10_d_4
theorem sb10_n_4:3=sb10_d_4.length:=rfl
def sb10_d_5:=[[q0,q2,q0x,q4,q1]]
set_option maxHeartbeats 0 in
theorem sb10_l_5:LevelN true sb10_T 5 sb10_d_5:=levelStep_fast (nl:=3) (nx:=sb10_x_4) (decHints sb10_P 23 [1807069384960643552,14507256402]) sb10_cfg sb10_l_4 sb10_n_4 rfl (by decide +kernel)
def sb10_x_5:=toC16 sb10_d_5
theorem sb10_n_5:1=sb10_d_5.length:=rfl
def sb10_d_6:=[[q0,q2,q4,q1]]
set_option maxHeartbeats 0 in
theorem sb10_l_6:LevelN true sb10_T 6 sb10_d_6:=levelStep_fast (nl:=1) (nx:=sb10_x_5) (decHints sb10_P 24 [12767752231286014384,885872191541779]) sb10_cfg sb10_l_5 sb10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb10_low : LowN true sb10_R sb10_T 7 :=
  lowSearch sb10_B sb10_l_6 (by decide +kernel)
def sb11_T:Nat:=q1z
def sb11_R:List Nat:=[0,1,2,3,4]
def sb11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem sb11_B:baseOK sb11_T sb11_R sb11_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb11_s_0:SliceProp true sb11_R sb11_T (qr,7,[0,1,2,3],false):=mkSlice (w:=0) sb11_B sb10_B sb10_low (by decide +kernel)
def sb11_Z:List SliceD:=[(qr,7,[0,1,2,3],false)]
theorem sb11_hZ:∀ s ∈ sb11_Z,SliceProp true sb11_R sb11_T s:=by
 intro s hs
 unfold sb11_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb11_s_0
 exact absurd hs (by simp)
def sb11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb11_t:Tabs:=(sb11_C.map (mkCut true sb11_Z),[],[],[3,5,6,9,10,12,17,18,20,24],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem sb11_tp:TabsP true sb11_R sb11_T sb11_t:=mkTabsP (cutsGood sb11_hZ (by decide +kernel)) (by decide +kernel)
def sb11_d_0:List (List Nat):=[]
theorem sb11_l_0:LevelN true sb11_T 0 sb11_d_0:=LevelN_nil true sb11_T 0
def sb11_C16:=toC16 sb11_t.cuts
def sb11_K16:=toC16 (sb11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb11_cfg:DagCfg true sb11_R sb11_T sb11_E sb11_t 1 1 15 10 4 q1A q0y sb11_C16 sb11_K16:=mkDagCfg sb11_B sb11_tp (by decide +kernel)
def sb11_P:List (List Nat):=[[0]]
def sb11_d_1:List (List Nat):=[]
theorem sb11_l_1:LevelN true sb11_T 1 sb11_d_1:=LevelN_nil true sb11_T 1
def sb11_d_2:List (List Nat):=[]
theorem sb11_l_2:LevelN true sb11_T 2 sb11_d_2:=LevelN_nil true sb11_T 2
def sb11_d_3:List (List Nat):=[]
theorem sb11_l_3:LevelN true sb11_T 3 sb11_d_3:=LevelN_nil true sb11_T 3
def sb11_d_4:List (List Nat):=[]
theorem sb11_l_4:LevelN true sb11_T 4 sb11_d_4:=LevelN_nil true sb11_T 4
def sb11_d_5:List (List Nat):=[]
theorem sb11_l_5:LevelN true sb11_T 5 sb11_d_5:=LevelN_nil true sb11_T 5
def sb11_d_6:List (List Nat):=[]
theorem sb11_l_6:LevelN true sb11_T 6 sb11_d_6:=LevelN_nil true sb11_T 6
def sb11_x_6:=toC16 sb11_d_6
theorem sb11_n_6:0=sb11_d_6.length:=rfl
def sb11_d_7:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb11_l_7:LevelN true sb11_T 7 sb11_d_7:=levelStep_fast (nl:=0) (nx:=sb11_x_6) (decHints sb11_P 2 [126944]) sb11_cfg sb11_l_6 sb11_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb11_low : LowN true sb11_R sb11_T 8 :=
  lowSearch sb11_B sb11_l_7 (by decide +kernel)
def sb12_T:Nat:=q1B
def sb12_R:List Nat:=[0,1,2,3,4]
def sb12_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem sb12_B:baseOK sb12_T sb12_R sb12_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb12_s_0:SliceProp true sb12_R sb12_T (qi,7,[1,2,3,4],false):=mkSlice (w:=0) sb12_B sb10_B sb10_low (by decide +kernel)
def sb12_Z:List SliceD:=[(qi,7,[1,2,3,4],false)]
theorem sb12_hZ:∀ s ∈ sb12_Z,SliceProp true sb12_R sb12_T s:=by
 intro s hs
 unfold sb12_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb12_s_0
 exact absurd hs (by simp)
def sb12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb12_t:Tabs:=(sb12_C.map (mkCut true sb12_Z),[],[],[6,7,9,10,12,17,18,20,24],[1,2,3,4,5,8,16])
set_option maxHeartbeats 0 in
theorem sb12_tp:TabsP true sb12_R sb12_T sb12_t:=mkTabsP (cutsGood sb12_hZ (by decide +kernel)) (by decide +kernel)
def sb12_d_0:List (List Nat):=[]
theorem sb12_l_0:LevelN true sb12_T 0 sb12_d_0:=LevelN_nil true sb12_T 0
def sb12_C16:=toC16 sb12_t.cuts
def sb12_K16:=toC16 (sb12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb12_cfg:DagCfg true sb12_R sb12_T sb12_E sb12_t 1 1 127 9 7 q1D q1C sb12_C16 sb12_K16:=mkDagCfg sb12_B sb12_tp (by decide +kernel)
def sb12_P:List (List Nat):=[[0]]
def sb12_d_1:List (List Nat):=[]
theorem sb12_l_1:LevelN true sb12_T 1 sb12_d_1:=LevelN_nil true sb12_T 1
def sb12_d_2:List (List Nat):=[]
theorem sb12_l_2:LevelN true sb12_T 2 sb12_d_2:=LevelN_nil true sb12_T 2
def sb12_d_3:List (List Nat):=[]
theorem sb12_l_3:LevelN true sb12_T 3 sb12_d_3:=LevelN_nil true sb12_T 3
def sb12_d_4:List (List Nat):=[]
theorem sb12_l_4:LevelN true sb12_T 4 sb12_d_4:=LevelN_nil true sb12_T 4
def sb12_d_5:List (List Nat):=[]
theorem sb12_l_5:LevelN true sb12_T 5 sb12_d_5:=LevelN_nil true sb12_T 5
def sb12_d_6:List (List Nat):=[]
theorem sb12_l_6:LevelN true sb12_T 6 sb12_d_6:=LevelN_nil true sb12_T 6
def sb12_x_6:=toC16 sb12_d_6
theorem sb12_n_6:0=sb12_d_6.length:=rfl
def sb12_d_7:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb12_l_7:LevelN true sb12_T 7 sb12_d_7:=levelStep_fast (nl:=0) (nx:=sb12_x_6) (decHints sb12_P 2 [110560]) sb12_cfg sb12_l_6 sb12_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb12_low : LowN true sb12_R sb12_T 8 :=
  lowSearch sb12_B sb12_l_7 (by decide +kernel)
def sb13_T:Nat:=q1E
def sb13_R:List Nat:=[0,1,2,3,4,5]
def sb13_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem sb13_B:baseOK sb13_T sb13_R sb13_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb13_s_0:SliceProp true sb13_R sb13_T (q0,8,[1,2,4,5,3],false):=mkSlice (w:=1) sb13_B sb11_B sb11_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_1:SliceProp true sb13_R sb13_T (qi,8,[3,1,2,4,5],false):=mkSlice (w:=0) sb13_B sb12_B sb12_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_2:SliceProp true sb13_R sb13_T (ql,7,[0,1,4,5,3],false):=mkSlice (w:=0) sb13_B sb6_B sb6_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_3:SliceProp true sb13_R sb13_T (qk,7,[0,2,4,5,3],false):=mkSlice (w:=0) sb13_B sb6_B sb6_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_4:SliceProp true sb13_R sb13_T (q08,7,[1,2,4,5],false):=mkSlice (w:=0) sb13_B sb10_B sb10_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_5:SliceProp true sb13_R sb13_T (qr,7,[0,1,2,3,5],false):=mkSlice (w:=0) sb13_B sb7_B sb7_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_6:SliceProp true sb13_R sb13_T (qw,7,[0,1,2,3,4],false):=mkSlice (w:=0) sb13_B sb7_B sb7_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_7:SliceProp true sb13_R sb13_T (qI,5,[0,4,5,3],false):=mkSlice (w:=0) sb13_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_8:SliceProp true sb13_R sb13_T (qJ,4,[0,2,5,3],false):=mkSlice (w:=0) sb13_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_9:SliceProp true sb13_R sb13_T (qK,4,[0,1,5,3],false):=mkSlice (w:=0) sb13_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_10:SliceProp true sb13_R sb13_T (qM,4,[0,1,4,3],false):=mkSlice (w:=0) sb13_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_s_11:SliceProp true sb13_R sb13_T (qL,4,[0,2,4,3],false):=mkSlice (w:=0) sb13_B sb5_B sb5_low (by decide +kernel)
def sb13_Z:List SliceD:=[(q0,8,[1,2,4,5,3],false),(qi,8,[3,1,2,4,5],false),(ql,7,[0,1,4,5,3],false),(qk,7,[0,2,4,5,3],false),(q08,7,[1,2,4,5],false),(qr,7,[0,1,2,3,5],false),(qw,7,[0,1,2,3,4],false),(qI,5,[0,4,5,3],false),(qJ,4,[0,2,5,3],false),(qK,4,[0,1,5,3],false),(qM,4,[0,1,4,3],false),(qL,4,[0,2,4,3],false)]
theorem sb13_hZ:∀ s ∈ sb13_Z,SliceProp true sb13_R sb13_T s:=by
 intro s hs
 unfold sb13_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_5
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_6
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_7
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_8
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_9
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_10
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb13_s_11
 exact absurd hs (by simp)
def sb13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(1,0,1)]),(1,[(1,1,2)]),(4,[(1,0,1)]),(5,[(1,1,2)]),(7,[]),(6,[(1,1,2)]),(0,[(1,0,2)]),(1,[(1,1,3)]),(8,[]),(4,[(1,0,2)]),(6,[(1,1,4)]),(1,[(1,1,4),(1,3,4)]),(0,[(1,0,3),(1,2,3)]),(2,[(1,2,3)]),(1,[(1,3,4)]),(0,[(1,2,3)]),(3,[(1,2,3)]),(4,[(1,2,3)]),(4,[(1,0,3),(1,2,3)]),(1,[(1,1,2),(1,2,3)]),(0,[(1,0,1),(1,1,2)]),(9,[]),(4,[(1,1,2),(1,0,1)]),(1,[(1,1,2),(1,5,3)]),(0,[(1,0,1),(1,5,2)]),(4,[(1,0,1),(1,4,2)]),(1,[(1,2,3),(1,2,4)]),(0,[(1,1,2),(1,1,3)]),(5,[(1,2,4)]),(6,[(1,2,4)]),(4,[(1,1,3),(1,1,2)]),(10,[]),(1,[(1,1,4),(1,2,4)]),(0,[(1,0,3),(1,1,3)]),(4,[(1,0,3),(1,1,3)]),(11,[]),(4,[(1,0,2),(2,4,1)]),(0,[(1,0,2),(2,5,1)]),(6,[(1,1,4),(2,5,2)]),(5,[(1,1,4)]),(5,[(3,1,4)]),(1,[(1,1,3),(1,5,4)]),(0,[(1,0,2),(1,5,3)]),(4,[(1,0,2),(1,4,3)]),(4,[(1,0,2),(2,4,3)]),(0,[(1,2,3),(2,5,1)]),(1,[(1,3,4),(2,5,2)]),(5,[(3,2,4)]),(4,[(1,2,3),(2,4,1)]),(3,[(1,2,3),(2,5,1)]),(6,[(3,2,4)]),(1,[(1,1,2),(1,1,4),(1,2,4)]),(0,[(1,0,1),(1,0,3),(1,1,3)]),(4,[(1,0,3),(1,1,3),(1,0,1)]),(2,[(1,2,3),(2,5,1)]),(0,[(1,0,1),(1,5,2),(2,6,3)]),(1,[(1,2,3),(1,2,4),(1,3,4)]),(0,[(1,1,2),(1,1,3),(1,2,3)]),(4,[(1,1,3),(1,2,3),(1,1,2)]),(1,[(1,1,3),(1,5,4),(3,2,6)]),(0,[(1,0,2),(1,5,3),(3,1,6)])]
def sb13_t:Tabs:=(sb13_C.map (mkCut true sb13_Z),[(19,17,17,19,17,19),(19,3,3,19,3,19),(28,12,12,28,12,28),(49,17,17,49,17,49),(7,3,3,7,3,7),(42,10,10,42,10,42),(21,5,5,21,5,21),(26,10,10,26,10,26),(44,12,12,44,12,44),(7,5,5,7,5,7),(21,17,17,21,17,21),(35,3,3,35,3,35),(35,33,33,35,33,35),(49,33,33,49,33,49),(22,2,2,22,2,22),(22,16,16,22,16,22)],[[],[7],[22],[7,22]],[6,9,11,13,14,18,20,24,34,36,37,40,48],[1,2,3,4,5,8,10,12,16,32,33])
set_option maxHeartbeats 0 in
theorem sb13_tp:TabsP true sb13_R sb13_T sb13_t:=mkTabsP (cutsGood sb13_hZ (by decide +kernel)) (by decide +kernel)
def sb13_d_0:List (List Nat):=[]
theorem sb13_l_0:LevelN true sb13_T 0 sb13_d_0:=LevelN_nil true sb13_T 0
def sb13_C16:=toC16 sb13_t.cuts
def sb13_K16:=toC16 (sb13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb13_cfg:DagCfg true sb13_R sb13_T sb13_E sb13_t 68 84 2047 13 11 q1G q1F sb13_C16 sb13_K16:=mkDagCfg sb13_B sb13_tp (by decide +kernel)
def sb13_P:List (List Nat):=[[5,3,2,6,11,0,15,4,1,68,69,7,10,20,23,71],[70,9,13,18,19,16,45,25,17,94,91,73,72,24,85,86],[42,88,74,76,75,84,97,90,28,35,43,46,52,53,87,103],[65,56,77,78,8,37,80,79,81,51,102,106,61,89,118,99],[92,66,67,144,93,33,34,38,126,50,54,58,59,104,113,63],[64,100,101,82,26,27,145,30,31,32,148,116,117,152,36,96],[39,40,41,123,95,115,48,49,134,107,109,98,111,105,112,55],[57,14,122,21,22,60,62,83,142,143,29,173,174,124,182,156],[185,157,44,155,125,131,159,158,47,184,135,108,139,160,161,129],[114,12,137]]
def sb13_d_1:List (List Nat):=[]
theorem sb13_l_1:LevelN true sb13_T 1 sb13_d_1:=LevelN_nil true sb13_T 1
def sb13_d_2:List (List Nat):=[]
theorem sb13_l_2:LevelN true sb13_T 2 sb13_d_2:=LevelN_nil true sb13_T 2
def sb13_d_3:List (List Nat):=[]
theorem sb13_l_3:LevelN true sb13_T 3 sb13_d_3:=LevelN_nil true sb13_T 3
def sb13_d_4:List (List Nat):=[]
theorem sb13_l_4:LevelN true sb13_T 4 sb13_d_4:=LevelN_nil true sb13_T 4
def sb13_x_4:=toC16 sb13_d_4
theorem sb13_n_4:0=sb13_d_4.length:=rfl
def sb13_d_5:=[[q0,q1,q5,q0g,qb,qg],[q0,qp,q1,q5,qb,qj],[q09,q0,qp,q1,q6,q3],[q0,qp,q1,qv,qg,q7],[q0,q2,q1,q6,q0h,q7],[q0,q1,qv,q6,qb,qg],[q0,q2,q1,q6,qg,qY],[qU,q0,q4,q1,qb,q7],[qP,q0,q4,q1,qv,qb]]
set_option maxHeartbeats 0 in
theorem sb13_l_5:LevelN true sb13_T 5 sb13_d_5:=levelStep_fast (nl:=0) (nx:=sb13_x_4) (decHints sb13_P 3 [97]) sb13_cfg sb13_l_4 sb13_n_4 rfl (by decide +kernel)
def sb13_x_5:=toC16 sb13_d_5
theorem sb13_n_5:9=sb13_d_5.length:=rfl
def sb13_d_6:=[[q0,qp,q1,q5,qb,qg],[q0,qp,q1,q5,qv,q3,qg],[q0,q2,q1,q5,q6,q3,q0h],[q0,q2,qp,q1,q5,qg,q7],[q0,q2,qp,q1,q5,q3,qj],[q09,q0,q4,qp,q1,q5,q3],[q0,q2,q4,q1,q5,q0h,q7],[q0,q2,q4,q1,q5,q3,q1H],[q1I,q0,q2,q4,q1,q5,q3],[q1J,q0,q2,q4,q1,q5,q3],[q0,q2,q1,q5,q6,qb,qg],[qU,q0,q4,q1,q5,q3,qb],[q0,q2,q1,q6,qg,q7],[q0,q2,q4,q1,q5,qb,qj],[q09,q0,q2,q4,q1,q6,q3],[q0,q2,q4,q1,q5,q1K,q3],[qU,q0,q2,q4,q1,q3,q7],[q0,q2,q4,q1,qv,qg,q7],[qP,q0,q2,q1,q5,qg,q7],[qP,q0,q2,q4,q1,q5,qb],[qZ,q0,q2,q1,q5,qv,q3],[qP,q0,q2,q1,q5,q3,qj],[q0,q1L,q4,q1,q5,q3,qj],[qZ,q0,q2,q4,q1,q5,q3],[qZ,q0,q2,q1,q5,q3,qY],[qZ,q0,q2,q1,q5,q3],[q0,q2,q1M,q4,q1,q5,q3],[qZ,q0,q2,q1,q5,q3,q7],[q0,q2,q1N,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb13_l_6:LevelN true sb13_T 6 sb13_d_6:=levelStep_fast (nl:=9) (nx:=sb13_x_5) (decHints sb13_P 132 [4584698582733549599,18353033879379815498,5565641144733219873,14992460331879487211,1080983466555806660,12403178422748314545,5427387442522733516,7809787177158909771,6582888667025294095,17564073882030374960,13813863574972711232,6129237696586695643,6987777293975822189,13527610831362041615,13118828435793298869,12305403]) sb13_cfg sb13_l_5 sb13_n_5 rfl (by decide +kernel)
def sb13_x_6:=toC16 sb13_d_6
theorem sb13_n_6:29=sb13_d_6.length:=rfl
def sb13_d_7:=[[q0,q2,qp,q1,q5,q6,q3],[q0,q2,q4,q1,q5,q0g,q3],[q0,q2,q4,qp,q1,q5,q3,q7],[q0,q2,q1,q5,q6,q3,qg],[q0,q2,q4,q1,q5,qb,qg],[q0,q2,q4,q1,q5,qv,q0g,q3],[qU,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,qv,q3,qg],[q0,q2,q4,q1,q5,qb,q7],[q0,q2,q4,q1,q5,qv,q3,qY],[q0,q2,q4,q1,q5,q3,qY],[q09,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q3,q7,qY],[qP,q0,q2,q4,q1,q5,q3,q7],[qP,q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb13_l_7:LevelN true sb13_T 7 sb13_d_7:=levelStep_fast (nl:=29) (nx:=sb13_x_6) (decHints sb13_P 499 [8980733045867642237,10518754085274655515,1243304778464867362,1170965930294788060,12822352551421411600,13975164190207208475,15129145351427829023,5192479122761993247,17589901224389860187,15038842216165612529,12822050436891865785,5743282224194808893,17855382331696724239,15625819109861232560,3452894187147240184,10136948944164680899,4824252317084528012,15870065026967596268,17667548483217785603,4957844874153097826,4698178204172502188,6639472343581180145,4971146108111457331,2622462917900324796,8573852817641604440,18229613850589864210,14164652401517110890,14294976853137704527,17474232838314230515,1112308006345265009,15616721925688777692,215285174455547069,12950469121727515451,13896788645022208819,868102686707074300,5692849078665217472,18099853886339817293,5466203690611301058,4268252409118021720,5705424175303556399,11309365908900870959,6692621591862054044,1581344017878640220,11086560533958022950,7066108076803943917,13144258839764690669,4551963792647373556,2320207826664148401,3108609446820781387,4546527676598161167,4558759012487762163,2025662295163744884,3250891039241411885,17671929160095722795,14467169157147208688,8]) sb13_cfg sb13_l_6 sb13_n_6 rfl (by decide +kernel)
def sb13_x_7:=toC16 sb13_d_7
theorem sb13_n_7:15=sb13_d_7.length:=rfl
def sb13_d_8:=[[q0,q2,q4,qp,q1,q5,q3],[q0,q2,q4,q1,q5,qv,q3],[q0,q2,q4,q1,q5,q3,q7]]
set_option maxHeartbeats 0 in
theorem sb13_l_8:LevelN true sb13_T 8 sb13_d_8:=levelStep_fast (nl:=15) (nx:=sb13_x_7) (decHints sb13_P 314 [2027213716722908433,11316227240092547083,837873836660243979,4472885950662024478,2387489531653657615,8552936394872499262,122797598967279211,1972131559068857396,8883651054808275788,720609455686268027,16696366072507951646,12334818484364731377,12975186984209286881,1090997022867106634,61730657841333186,12350856632679006364,17537017446928552238,11076801039162600336,17920588974967593867,995305686446087043,5418732721322319134,9509503828623997067,3187188694975732152,1095219165502950203,17382745859514118965,17297396749663674163,2500399267956392053,1121236309700927,14396656926936006700,14883179118506690,3]) sb13_cfg sb13_l_7 sb13_n_7 rfl (by decide +kernel)
def sb13_x_8:=toC16 sb13_d_8
theorem sb13_n_8:3=sb13_d_8.length:=rfl
def sb13_d_9:=[[q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb13_l_9:LevelN true sb13_T 9 sb13_d_9:=levelStep_fast (nl:=3) (nx:=sb13_x_8) (decHints sb13_P 55 [6171028264787990869,1662420634457496152,2821262310591511575,342377420477825644,3]) sb13_cfg sb13_l_8 sb13_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb13_low : LowN true sb13_R sb13_T 10 :=
  lowSearch sb13_B sb13_l_9 (by decide +kernel)
def sb14_T:Nat:=q1O
def sb14_R:List Nat:=[0,1,2,3,4]
def sb14_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem sb14_B:baseOK sb14_T sb14_R sb14_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb14_s_0:SliceProp true sb14_R sb14_T (qk,5,[2,0,4,3],false):=mkSlice (w:=0) sb14_B sb2_B sb2_low (by decide +kernel)
def sb14_Z:List SliceD:=[(qk,5,[2,0,4,3],false)]
theorem sb14_hZ:∀ s ∈ sb14_Z,SliceProp true sb14_R sb14_T s:=by
 intro s hs
 unfold sb14_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb14_s_0
 exact absurd hs (by simp)
def sb14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb14_t:Tabs:=(sb14_C.map (mkCut true sb14_Z),[],[],[6,7,9,11,12,17,18,21,24],[1,2,3,4,5,8,10,16,20])
set_option maxHeartbeats 0 in
theorem sb14_tp:TabsP true sb14_R sb14_T sb14_t:=mkTabsP (cutsGood sb14_hZ (by decide +kernel)) (by decide +kernel)
def sb14_d_0:List (List Nat):=[]
theorem sb14_l_0:LevelN true sb14_T 0 sb14_d_0:=LevelN_nil true sb14_T 0
def sb14_C16:=toC16 sb14_t.cuts
def sb14_K16:=toC16 (sb14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb14_cfg:DagCfg true sb14_R sb14_T sb14_E sb14_t 1 1 511 9 9 q1Q q1P sb14_C16 sb14_K16:=mkDagCfg sb14_B sb14_tp (by decide +kernel)
def sb14_P:List (List Nat):=[[0]]
def sb14_d_1:List (List Nat):=[]
theorem sb14_l_1:LevelN true sb14_T 1 sb14_d_1:=LevelN_nil true sb14_T 1
def sb14_d_2:List (List Nat):=[]
theorem sb14_l_2:LevelN true sb14_T 2 sb14_d_2:=LevelN_nil true sb14_T 2
def sb14_d_3:List (List Nat):=[]
theorem sb14_l_3:LevelN true sb14_T 3 sb14_d_3:=LevelN_nil true sb14_T 3
def sb14_d_4:List (List Nat):=[]
theorem sb14_l_4:LevelN true sb14_T 4 sb14_d_4:=LevelN_nil true sb14_T 4
def sb14_x_4:=toC16 sb14_d_4
theorem sb14_n_4:0=sb14_d_4.length:=rfl
def sb14_d_5:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb14_l_5:LevelN true sb14_T 5 sb14_d_5:=levelStep_fast (nl:=0) (nx:=sb14_x_4) (decHints sb14_P 2 [480]) sb14_cfg sb14_l_4 sb14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb14_low : LowN true sb14_R sb14_T 6 :=
  lowSearch sb14_B sb14_l_5 (by decide +kernel)
def sb15_T:Nat:=q1R
def sb15_R:List Nat:=[0,1,2,3,4,5]
def sb15_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem sb15_B:baseOK sb15_T sb15_R sb15_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb15_s_0:SliceProp true sb15_R sb15_T (qk,8,[2,0,4,3,5],false):=mkSlice (w:=0) sb15_B sb12_B sb12_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_1:SliceProp true sb15_R sb15_T (ql,8,[1,0,3,4,5],false):=mkSlice (w:=0) sb15_B sb12_B sb12_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_2:SliceProp true sb15_R sb15_T (qq,7,[0,2,1,4,5],false):=mkSlice (w:=0) sb15_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_3:SliceProp true sb15_R sb15_T (qr,7,[0,1,2,3,5],false):=mkSlice (w:=0) sb15_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_4:SliceProp true sb15_R sb15_T (q01,5,[1,3,2,5],false):=mkSlice (w:=0) sb15_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_5:SliceProp true sb15_R sb15_T (q08,5,[2,4,1,5],false):=mkSlice (w:=0) sb15_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_6:SliceProp true sb15_R sb15_T (qM,5,[1,0,3,4],false):=mkSlice (w:=0) sb15_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_7:SliceProp true sb15_R sb15_T (q02,5,[1,3,4,5],false):=mkSlice (w:=0) sb15_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_8:SliceProp true sb15_R sb15_T (qK,5,[1,0,3,5],false):=mkSlice (w:=0) sb15_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_9:SliceProp true sb15_R sb15_T (qL,5,[2,0,4,3],false):=mkSlice (w:=0) sb15_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_10:SliceProp true sb15_R sb15_T (q0z,4,[0,1,2,3],false):=mkSlice (w:=0) sb15_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_11:SliceProp true sb15_R sb15_T (q05,4,[0,2,1,4],false):=mkSlice (w:=0) sb15_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_12:SliceProp true sb15_R sb15_T (qI,7,[0,3,4,5],false):=mkSlice (w:=0) sb15_B sb10_B sb10_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_13:SliceProp true sb15_R sb15_T (q04,5,[0,1,2,5],false):=mkSlice (w:=0) sb15_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_14:SliceProp true sb15_R sb15_T (q03,5,[0,1,4,5],false):=mkSlice (w:=0) sb15_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_15:SliceProp true sb15_R sb15_T (qJ,5,[0,2,3,5],false):=mkSlice (w:=0) sb15_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_16:SliceProp true sb15_R sb15_T (q0A,5,[2,0,4,5],false):=mkSlice (w:=0) sb15_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_s_17:SliceProp true sb15_R sb15_T (qw,6,[0,1,2,3,4],false):=mkSlice (w:=0) sb15_B sb14_B sb14_low (by decide +kernel)
def sb15_Z:List SliceD:=[(qk,8,[2,0,4,3,5],false),(ql,8,[1,0,3,4,5],false),(qq,7,[0,2,1,4,5],false),(qr,7,[0,1,2,3,5],false),(q01,5,[1,3,2,5],false),(q08,5,[2,4,1,5],false),(qM,5,[1,0,3,4],false),(q02,5,[1,3,4,5],false),(qK,5,[1,0,3,5],false),(qL,5,[2,0,4,3],false),(q0z,4,[0,1,2,3],false),(q05,4,[0,2,1,4],false),(qI,7,[0,3,4,5],false),(q04,5,[0,1,2,5],false),(q03,5,[0,1,4,5],false),(qJ,5,[0,2,3,5],false),(q0A,5,[2,0,4,5],false),(qw,6,[0,1,2,3,4],false)]
theorem sb15_hZ:∀ s ∈ sb15_Z,SliceProp true sb15_R sb15_T s:=by
 intro s hs
 unfold sb15_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_5
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_6
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_7
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_8
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_9
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_10
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_11
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_12
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_13
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_14
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_15
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_16
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb15_s_17
 exact absurd hs (by simp)
def sb15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,1,3)]),(0,[(1,0,2),(1,1,3)]),(1,[(1,1,2)]),(5,[]),(5,[(1,0,1)]),(6,[]),(0,[(2,1,2)]),(7,[]),(8,[]),(0,[(1,0,2),(2,1,2)]),(0,[(0,1,4)]),(9,[(3,0,3)]),(10,[]),(11,[]),(0,[(1,1,4)]),(0,[(1,0,2),(1,1,4)]),(1,[(1,1,4)]),(1,[(1,1,4),(2,5,3)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(1,0,2),(3,1,4)]),(1,[(3,1,4),(1,5,3)]),(0,[(1,0,2)]),(2,[(1,1,3)]),(12,[(1,1,2)]),(13,[]),(0,[(1,0,2),(1,3,4)]),(0,[(1,3,4)]),(14,[]),(1,[(1,2,4)]),(0,[(3,2,4)]),(15,[]),(0,[(1,1,2),(1,1,3)]),(1,[(1,1,2),(1,1,3)]),(0,[(1,1,4),(1,1,3)]),(1,[(1,1,4),(1,1,2)]),(0,[(1,1,2),(1,2,3)]),(1,[(1,2,3),(1,1,3)]),(0,[(1,1,2),(1,2,4)]),(1,[(1,3,4),(1,1,3)]),(0,[(1,1,2),(1,5,3)]),(1,[(1,1,2),(1,5,3)]),(1,[(1,1,2),(1,5,4)]),(0,[(1,1,3),(1,5,4)]),(0,[(2,1,2),(1,5,4)]),(0,[(1,1,4),(2,1,2)]),(0,[(1,1,4),(1,3,4)]),(1,[(1,1,4),(1,2,4)]),(0,[(3,2,4),(1,1,4)]),(0,[(1,1,4),(2,5,2)]),(0,[(3,1,4),(1,5,3)]),(13,[(3,0,3)]),(0,[(3,1,4),(1,3,4)]),(12,[(1,0,2)]),(4,[(1,0,1)]),(16,[(1,0,2)]),(8,[(1,0,2)]),(3,[(1,1,3)]),(1,[(1,0,2)]),(17,[(1,1,3)]),(1,[(1,0,2),(3,3,4)]),(0,[(1,0,2),(1,2,4)]),(1,[(1,3,4)]),(0,[(1,0,2),(1,5,4)]),(0,[(1,0,2),(3,5,4)]),(0,[(1,2,3),(1,2,4)]),(1,[(1,3,4),(1,2,3)]),(0,[(1,2,3),(1,5,4)]),(1,[(1,2,3),(1,5,4)]),(0,[(1,3,4),(2,5,1)]),(1,[(1,2,4),(2,5,1)]),(3,[(1,3,4),(2,5,0)]),(0,[(1,3,4),(1,2,4)]),(1,[(1,2,4),(1,3,4)]),(1,[(1,2,4),(3,3,4)]),(0,[(3,2,4),(1,3,4)]),(0,[(1,3,4),(2,5,2)]),(1,[(1,2,4),(2,5,3)]),(0,[(3,2,4),(1,5,1)]),(0,[(3,2,4),(1,5,3)]),(0,[(1,1,2),(1,2,3),(1,1,3)]),(1,[(1,1,2),(1,2,3),(1,1,3)]),(0,[(1,1,2),(1,1,4),(1,2,4)]),(1,[(1,1,4),(1,3,4),(1,1,3)]),(1,[(1,1,2),(2,1,3)]),(0,[(1,0,2),(1,2,3),(1,1,3)]),(1,[(1,1,2),(2,5,3)]),(0,[(1,0,2),(2,1,2),(1,6,4)]),(0,[(1,0,2),(1,1,4),(2,1,2)]),(0,[(1,0,2),(1,1,4),(1,2,4)]),(0,[(1,0,2),(1,1,4),(2,6,2)]),(1,[(1,1,3),(1,5,4)]),(0,[(3,1,4),(1,5,2),(1,0,2)]),(1,[(1,1,3),(3,5,4)]),(0,[(1,0,2),(1,2,4),(3,1,4)]),(0,[(1,0,2),(2,1,3)]),(1,[(2,1,2),(2,5,3)]),(0,[(2,1,2),(2,5,3)]),(1,[(2,1,3),(2,5,4)]),(0,[(2,1,3),(2,5,4)]),(0,[(1,0,2),(2,5,3)]),(1,[(1,0,2),(2,5,3)]),(0,[(1,0,2),(3,3,4)]),(1,[(1,0,2),(1,3,4)]),(0,[(1,0,2),(1,3,4),(1,2,3)]),(1,[(1,2,3),(3,5,4)]),(0,[(1,0,2),(1,2,3),(1,6,4)]),(1,[(2,2,3),(2,5,4)]),(0,[(1,0,2),(1,3,4),(1,2,4)]),(0,[(1,0,2),(3,3,4),(1,6,2)]),(1,[(1,0,2),(1,2,4),(3,3,4)]),(0,[(3,2,4),(3,3,4)]),(1,[(1,0,2),(1,2,4),(2,6,3)]),(1,[(1,0,2),(1,5,4)]),(2,[(1,2,4),(2,5,1)]),(0,[(1,3,4),(2,5,0)]),(0,[(1,3,4),(1,2,4),(1,2,3)]),(1,[(1,2,4),(1,3,4),(1,2,3)]),(0,[(1,0,2),(2,1,2),(2,6,3)]),(1,[(1,0,2),(1,2,3),(1,6,4)]),(0,[(1,0,2),(1,2,4),(2,6,3)]),(0,[(1,0,2),(1,2,4),(3,3,4)]),(1,[(1,0,2),(1,2,4),(1,3,4)])]
def sb15_t:Tabs:=(sb15_C.map (mkCut true sb15_Z),[(40,8,8,40,8,40),(9,8,8,9,8,9),(17,16,16,17,16,17),(24,8,8,24,8,24),(56,8,8,56,8,56),(24,16,16,24,16,24),(12,4,4,12,4,12),(6,4,4,6,4,6),(12,8,8,12,8,12),(33,1,1,33,1,33),(36,0,0,36,0,36),(41,32,32,41,32,41),(49,32,32,49,32,49),(17,1,1,17,1,17),(17,32,32,17,32,17),(24,32,32,24,32,24)],[[],[7,18]],[6,7,11,12,13,14,18,19,21,22,26,28,33,34,35,36,37,40,42,48,52],[2,3,5,10,16,20,32])
set_option maxHeartbeats 0 in
theorem sb15_tp:TabsP true sb15_R sb15_T sb15_t:=mkTabsP (cutsGood sb15_hZ (by decide +kernel)) (by decide +kernel)
def sb15_d_0:List (List Nat):=[]
theorem sb15_l_0:LevelN true sb15_T 0 sb15_d_0:=LevelN_nil true sb15_T 0
def sb15_C16:=toC16 sb15_t.cuts
def sb15_K16:=toC16 (sb15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb15_cfg:DagCfg true sb15_R sb15_T sb15_E sb15_t 128 144 127 21 7 q0t q0s sb15_C16 sb15_K16:=mkDagCfg sb15_B sb15_tp (by decide +kernel)
def sb15_P:List (List Nat):=[[4,3,30,2,17,9,28,13,8,18,10,1,0,12,27,59],[60,29,61,14,7,36,22,128,129,130,62,20,19,144,145,152],[154,146,160,64,147,162,150,33,149,151,153,155,26,31,66,148],[159,131,76,169,6,25,21,34,161,165,173,175,195,16,68,32],[132,158,163,164,172,177,185,186,194,58,225,232,5,156,166,171],[174,179,180,189,192,193,211,212,218,73,133,134,237,240,167,170],[182,181,188,196,202,203,206,207,214,217,221,230,78,236,43,52],[24,35,111,241,87,246,135,157,168,176,269,94,95,187,278,190],[56,197,200,201,205,208,209,216,223,224,210,213,178,40,47,184],[53,54,215,136,67,69,70,77,83,11,23,242,249,250,257,92],[93,265,271,277,268,279,286,198,292,199,293,295,294,204,297,305],[109,222,229,113,79,326,234,55,119,261,220,121,122,231,301,49],[50,183,191,71,72,139,123,124,245,252,253,140,266,274,97,280],[99,287,289,303,137,308,138,313,110,82,226,117,260,315,316,327],[275,41,45,46,48,300,323,51,335,343,345,353,354,356,228,235],[239,243,244,65,376,262,74,75,80,81,84,125,126,127,85,86],[142,88,248,247,89,90,91,254,255,273,272,276,96,267,281,283],[284,98,288,100,101,290,102,103,104,306,105]]
def sb15_d_1:List (List Nat):=[]
theorem sb15_l_1:LevelN true sb15_T 1 sb15_d_1:=LevelN_nil true sb15_T 1
def sb15_d_2:List (List Nat):=[]
theorem sb15_l_2:LevelN true sb15_T 2 sb15_d_2:=LevelN_nil true sb15_T 2
def sb15_d_3:List (List Nat):=[]
theorem sb15_l_3:LevelN true sb15_T 3 sb15_d_3:=LevelN_nil true sb15_T 3
def sb15_x_3:=toC16 sb15_d_3
theorem sb15_n_3:0=sb15_d_3.length:=rfl
def sb15_d_4:=[[q2,qe,q6,qc,qh],[qo,q2,qe,q6,q9],[q0,qa,q6,qc,qh],[q0i,q0,qa,q6,q3],[qo,q0,qa,q6,q9],[q0,qa,q6,q0j,q3],[q0,qF,qa,q6,q7],[qu,q0,qa,q6,qh],[q0B,q0,qa,q8,q3],[q07,qa,q6,q3,qh],[qG,qa,q6,q3,qh],[q0a,q0,qa,q6,q9]]
set_option maxHeartbeats 0 in
theorem sb15_l_4:LevelN true sb15_T 4 sb15_d_4:=levelStep_fast (nl:=0) (nx:=sb15_x_3) (decHints sb15_P 3 [1365]) sb15_cfg sb15_l_3 sb15_n_3 rfl (by decide +kernel)
def sb15_x_4:=toC16 sb15_d_4
theorem sb15_n_4:12=sb15_d_4.length:=rfl
def sb15_d_5_0:=[[q2,q4,qe,q8,q3,qH],[q2,q4,qe,qd,q3,qh],[q2,q4,qe,qd,q9,q7],[q2,q4,q1,qd,qD,q7],[q2,qe,q6,q8,q3,qc],[q2,qe,q5,q6,qc,q9],[q2,q1,qe,q6,qc,q7],[qo,q2,q1,qe,q6,q3],[q2,q4,qe,q8,qc,q7],[q2,q4,q1,qd,qc,qh],[q2,q4,q1,q00,qc,q7],[qo,q2,q4,qe,q5,q9],[qQ,q2,q4,qe,q5,qc],[q2,q4,q1,q0b,qd,qc],[q2,qe,q6,qB,q8,q3],[q0,q2,q6,q8,q3,qD],[q0,q2,qe,q6,q3,qh],[q0,q2,qe,q6,q9,q7],[q0,q2,q1,q6,qD,q7],[q0C,q0,q2,q1,q6,q3],[q0,q2,q4,q8,q9,qH],[q0,q2,q4,q00,q9,q7],[qR,q2,q4,qe,q5,q9],[qA,q1S,q2,q1,q6,q3],[qA,q0v,q0,q1,q6,q3],[qA,q0D,q2,q1,q6,q3],[q2,q1,q6,qB,qc,q7],[q0,qa,q6,q8,q3,qc],[q0,q1,qa,q6,qc,q7],[qo,q0,q1,qa,q6,q3],[q0,q2,q6,q8,qc,q9],[q0,q2,q1,q6,qc,qh],[q0i,q0,q2,q1,q6,q3],[qo,q0,q2,q1,q6,q9],[q0,q2,q1,q0b,q6,qc],[qy,q0E,q0,q4,qa,q5],[qo,q0,q4,qa,q5,q9],[qQ,q0,q4,qa,q5,qc],[q0,q2,q1,q0F,q6,q3],[q1T,q0,q1,qa,q5,q3],[q1U,q0,q4,q1,qa,q3],[q0,q1,qa,q0c,q6,q3],[q0,q2,q1,q6,q0j,q3],[q0,q2,q1,q0c,q6,q9],[q0,q2,qF,q6,q8,q3],[q0,q2,q1,qF,q6,q7],[q0,q2,q4,qF,q8,q7],[q1V,q0,q1,qa,q5,q3],[qu,q0,qa,q6,q8,q3],[qu,q0,q1,qa,q6,q7],[qu,q0,q2,q6,q8,q9],[qu,q0,q2,q1,q6,qh],[q0,qa,q0k,q6,q8,q3],[q0,q1,q0k,q6,q0d,q3],[q0l,q0,q1,qa,q6,q3],[q0l,q0,q4,qa,q8,q3],[q0G,q0,q4,qa,q5,q9],[q0,qa,q6,q8,q3,qS],[qE,q0,qa,q6,q8,q3],[q0,qa,q6,q3,qh],[q0,qa,q6,q0d,q3,q9],[q0,q1,q6,q0d,q3,qS],[q0,q1,qa,q6,q3,q1W],[q0a,q0,q1,qa,q6,q3]]
set_option maxHeartbeats 0 in
theorem sb15_l_5_0:LevelN true sb15_T 5 sb15_d_5_0:=levelStep_fast (nl:=12) (nx:=sb15_x_4) (decHints sb15_P 79 [2446513164356234459,5796417224971398972,5448325065210446444,14183193989966736461,5970833005379177165,13515103877097897196,5834071320953589588,15398411605578738796,240482480249520]) sb15_cfg sb15_l_4 sb15_n_4 rfl (by decide +kernel)
def sb15_d_5_1:=[[q0,qa,q6,q3,q9,q7],[q0,qa,q6,q9,q7],[q0,qa,q6,q3,q9,qh],[q0,q1,qa,q6,qS,q7],[qE,q0,qa,q5,q6,q9],[q0H,q0,qa,q5,q6,q3],[q0B,q0,q1,qa,q5,q3],[q0,q1,qa,q1X,q6,q3],[qC,q0,q2,q6,q8,q3],[q0,q2,q6,q8,q9,qj],[qE,q0,q2,q6,q8,q9],[q0m,q0,qa,q5,q8,q3],[q0I,q0,q4,qa,q8,q3],[q0,q2,q0J,q6,q8,q3],[q07,q2,q1,q6,q3,qh],[qG,q2,q1,q6,q3,qh],[q0,q2,q6,qn,q9,q7],[q0,q2,q5,qn,q9,qj],[q0a,q0,q4,qa,q5,q9],[q1Y,q4,q1,qa,q5,q3],[q1Z,q0,q1,qa,q5,q3],[q0,q2,q1,q20,q6,q3],[qC,q0,q2,q1,q6,q7],[q0K,q0,q2,q1,q6,q3],[q0,qR,q4,qa,q5,q9],[q21,q0,q1,qa,q5,q3],[qG,q2,q1,q6,q3,q7],[q0,q1,q22,q5,q6,q3],[qC,q0,q2,q4,q8,q7]]
set_option maxHeartbeats 0 in
theorem sb15_l_5_1:LevelN true sb15_T 5 sb15_d_5_1:=levelStep_fast (nl:=12) (nx:=sb15_x_4) (decHints sb15_P 17 [5532939115162301010,969893484612577087]) sb15_cfg sb15_l_4 sb15_n_4 rfl (by decide +kernel)
def sb15_d_5:=(sb15_d_5_0 ++ sb15_d_5_1)
theorem sb15_l_5:LevelN true sb15_T 5 sb15_d_5:=(LevelN_append sb15_l_5_0 sb15_l_5_1)
def sb15_x_5:=toC16 sb15_d_5
set_option maxHeartbeats 0 in
theorem sb15_n_5:93=sb15_d_5.length:=by decide +kernel
def sb15_d_6_0:=[[q2,q4,qe,qd,q8,q3],[q2,q4,q1,qe,qd,q3,q7],[q2,q4,q1,qe,q5,q3,qH],[q2,q1,qe,q5,q6,q3,qc],[q2,q4,q1,qd,q8,q3,qc],[q2,q4,q1,qd,q3,qc,q7],[q2,q4,q1,qd,qc,q7],[qo,q2,q4,q1,qd,q3,qc],[q2,q4,q1,q5,q00,q3,qc],[q2,q4,q1,qe,q5,qc,q7],[qy,q2,q4,q1,qe,q5,qc],[qo,q2,q4,q1,qe,q5,q3],[q2,q1,qe,q5,q6,qB,q3],[q0,q2,qe,q6,q8,q3],[q0,q2,qe,q5,q6,q3,q9],[q0,q2,q1,q5,q6,q23,q3],[q0,q2,q1,q5,q6,q3,qD],[q0,q2,q1,qe,q6,q3,q7],[q0,q2,q4,qe,q8,q3,q7],[q0,q2,q4,q1,q8,q3,qH],[q0,q2,q4,q1,qd,q3,qh],[q0,q2,q4,q1,q00,q3,q7],[q0,q2,q4,q1,qd,q9,q7],[qy,q0,q2,q4,qe,q5,q9],[qQ,q0,q2,q4,qe,q5,q3],[q0,q2,q4,q1,q5,q3,q24],[q25,q0,q2,q4,q1,q5,q3],[qo,q0,q2,q4,q1,q3,qH],[q0,q2,q4,q1,q5,q9,qH],[qy,q0,q2,q4,q1,q5,qD],[q0C,q0,q2,q4,q1,q5,q3],[qR,q2,q4,q1,qe,q5,q3],[q0,q2,q4,q1,q0b,qd,q3],[q0,q2,q4,q1,q26,q5,q3],[q0,q2,q1,q6,q3,q0L],[qA,q2,q1,q6,q3,qc],[qA,q0,q2,q1,q6,q3,qj],[qE,qA,q0,q2,q1,q6,q3],[q2,q1,q5,q6,qB,q3,qc],[q0,q1,qa,q5,q6,q3,qc],[q0,q2,q1,q6,q8,q3,qc],[q0,q2,q1,q5,q6,qc,q9],[qy,q0,q4,q1,qa,q5,qc],[qo,q0,q4,q1,qa,q5,q3],[q0,q2,q1,q6,q3,qc,q7],[q0,q2,q1,q6,qc,q7],[qo,q0,q2,q1,q6,q3,qc],[qo,q0,q2,q1,q6,q3],[q0,q2,q1,q5,q6,q3,q27],[q28,q0,q2,q1,q5,q6,q3],[q0,q2,q4,q1,q8,qc,q7],[q0,q2,q4,q1,q5,qc,qh],[q0i,q0,q2,q4,q1,q5,q3],[qo,q0,q2,q4,q1,q3,q7],[qo,q0,q2,q4,q1,qc,q7],[qo,q0,q2,q4,q1,q5,q9],[qQ,q0,q2,q4,q1,q5,qc],[q0,q2,q4,q1,q0M,q5,qc],[qy,q0E,q0,q2,q4,q1,q5],[q0,q2,q4,q1,q0F,q5,q3],[q0,q2,q1,q0c,q6,q3],[q0,q2,q1,qF,q5,q6,q3],[q0,q2,q4,q1,q0c,q8,q3],[q0,q2,q4,q1,q5,q0j,q3]]
set_option maxHeartbeats 0 in
theorem sb15_l_6_0:LevelN true sb15_T 6 sb15_d_6_0:=levelStep_fast (nl:=93) (nx:=sb15_x_5) (decHints sb15_P 361 [346755094569255887,3472417351835587347,3232348940894715948,4606263664566940207,17299554322164472056,17960236500460846854,1657262882385412204,10155634821699748097,14010518825029321820,15842428694688755934,6543454084085976934,15875888344454991991,17414396508039339269,5500384741914885232,4039568238047358764,14323115169575599164,4574850124574739705,17451256080057218043,14119663578075631580,6129680589377175599,6264515267431691375,16525665741203169360,3670444630495725425,3121259030345760651,17755146996357202991,17590784028925562649,17716285662706425169,13217889051596889958,513407385200714228,18842038712598788,18068688337349378052,72357173005389804,16426086982898094352,18433492765191965451,8025659984714534676,3959472609919105976,18392419470162250303,2448286329475439587,1526546514051528239,13903801668118573121,3401608672557933812,16086278011907850487,828835331380]) sb15_cfg sb15_l_5 sb15_n_5 rfl (by decide +kernel)
def sb15_d_6_1:=[[q0,q2,q4,q1,qF,q5,q7],[q0,q2,q1,q5,q6,q29,q3],[qu,q0,q1,qa,q5,q6,q3],[qu,q0,q2,q1,q6,q8,q3],[qu,q0,q2,q1,q5,q6,q9],[qu,q0,q2,q1,q6,q7],[qu,q0,q2,q4,q1,q8,q7],[qu,q0,q2,q4,q1,q5,qh],[q0,q1,qa,q0k,q5,q6,q3],[q0,q2,q1,q6,qB,q8,q3],[q0,q2,q1,q5,qB,qn,q3],[q0l,q0,q4,q1,qa,q5,q3],[q0,q2,q1,q6,qB,q3,q7],[q0,q2,q1,q5,qB,q3,qj],[q0G,q0,q4,q1,qa,q5,q3],[q0,qa,q6,q8,q3],[q0,q1,qa,q6,q0d,q3],[q0,q1,qa,q6,q3,q7],[q0,q1,qa,q5,q6,q2a,q3],[q0,q1,qa,q5,q6,q3,qS],[qE,q0,q1,qa,q5,q6,q3],[q0,q2,q6,q8,q3,q9],[q0,q2,q1,q6,q8,q3,qj],[qE,q0,q2,q1,q6,q8,q3],[q0,q2,q1,q6,q3,qh],[q2b,q0,q4,q1,qa,q5,q3],[q0,q2,q5,q6,qn,q3,q9],[q0,q2,q1,q6,qn,q3,q7],[q0,q2,q1,q5,qn,q3,qj],[q0,q2,q1,q5,q6,q3,q0u],[q0a,q0,q4,q1,qa,q5,q3],[qC,q0,q2,q1,q5,q6,q3],[q0,q2,q1,q6,q3,q9,q7],[q0,q2,q1,q6,q9,q7],[q0,q2,q1,q6,q3,q9,qh],[q0,q2,q1,q5,q6,q9,qj],[qE,q0,q2,q1,q5,q6,q9],[q0H,q0,q2,q1,q5,q6,q3],[q0,qR,q4,q1,qa,q5,q3],[q0,q2,q1,q0b,q6,q3],[q0,q2,q1,q5,q6,q2c,q3],[qy,q0,q4,qa,q5,q9],[qy,q0,q4,q1,qa,q5,qS],[q0,q2,q1,q6,q3,q7,qH],[q0,q2,q1,q6,q3,q7,qh],[qQ,q0,q4,qa,q5,q3],[q2d,q0,q4,q1,qa,q5,q3],[q0m,q0,q1,qa,q5,q3,qS],[q0m,q0,q1,qa,q5,q3],[q0I,q0,q4,q1,qa,q5,q3],[q0,q0D,q2,q1,q5,q6,q3],[q0,q2,q1,q0J,q5,q6,q3],[qC,q0,q2,q4,q5,q8,q3],[q0,q2,q4,q8,q3,q9,q7],[q0,q2,q4,q8,q9,q7],[q07,q2,q4,q1,q5,q3,qh],[qG,q0,q2,q4,q1,q5,q3],[qG,q2,q4,q1,q5,q3,qh],[qG,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q2e,q5,q3],[qC,q0,q2,q4,q1,q5,q7],[q0,qR,q2,q4,q1,q5,q9],[qG,q2,q4,q1,q5,q3,q9],[q0,q2f,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb15_l_6_1:LevelN true sb15_T 6 sb15_d_6_1:=levelStep_fast (nl:=93) (nx:=sb15_x_5) (decHints sb15_P 473 [16095288599045600415,13184603794055771382,17951069667513793055,1139687160504455120,2163826247473950785,6121604934352370207,10229164664892098207,17321121721803405359,7701007888347522937,5117267745723891187,16082440097766526831,6313859440671290621,10517385025942607227,5430210146055449435,13149215721411596123,2495823402220853239,6582949131356255410,13092667442010479467,8888798984864577461,11671376725375384367,13040822679391351381,9201401776694751778,13021228031532839668,11500498417706860022,18095345635181954297,1078236065690241970,1103940047255187398,9208677225006953949,1234680991649322997,16354684740813553510,7935183319761078774,17298088421080824111,17470585895251341328,795805024021062306,9155788341750483746,17244056401998050175,2229403928483524720,11462820983730204420,17660725175411256126,3301459879082868676,9161083545780764588,5843264266379954168,1144741352560545615,2292890895717406719,8800623999518206,4910092438886159856,18275510477982314676,14246496145809312769,12969028840250617384,5233103533448032303,3645019243881887058,1942115708975014643,2229861700808609659,1090150934861655940,9189330046605397746,18266863013423413181,16284787184713698807,1510974108597549009,2231550262444502739,14684840839258083220,4846191065042985359,17323081327235502915,17858977384066010938,4540745331740999080,321856156146]) sb15_cfg sb15_l_5 sb15_n_5 rfl (by decide +kernel)
def sb15_d_6_2:=[[q0K,q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb15_l_6_2:LevelN true sb15_T 6 sb15_d_6_2:=levelStep_fast (nl:=93) (nx:=sb15_x_5) (decHints sb15_P 1 [655]) sb15_cfg sb15_l_5 sb15_n_5 rfl (by decide +kernel)
def sb15_d_6:=(sb15_d_6_0 ++ (sb15_d_6_1 ++ sb15_d_6_2))
theorem sb15_l_6:LevelN true sb15_T 6 sb15_d_6:=(LevelN_append sb15_l_6_0 (LevelN_append sb15_l_6_1 sb15_l_6_2))
def sb15_x_6:=toC16 sb15_d_6
set_option maxHeartbeats 0 in
theorem sb15_n_6:129=sb15_d_6.length:=by decide +kernel
def sb15_d_7:=[[q2,q4,q1,qe,q5,qd,q3],[q2,q4,q1,qe,q5,q3,qc],[q0,q2,q1,qe,q5,q6,q3],[q0,q2,q4,q1,qd,q8,q3],[q0,q2,q4,q1,qd,q3,q7],[q0,q2,q4,q1,q5,q00,q3],[q0,q2,q4,q1,q5,q3,qD],[q0,q2,q4,q1,qe,q5,q3,q7],[qy,q0,q2,q4,q1,qe,q5,q3],[q0,q2,q4,q1,q5,q3,q0L],[qA,q2,q4,q1,q5,q3,qc],[qA,q0,q2,q1,q6,q3],[q0,q2,q2g,q1,q5,q3],[q0,q2,q4,q1,q2h,q3],[q0,q2,q1,q5,q6,q3,qc],[q0,q2,q4,q1,q5,q8,q3,qc],[q0,q2,q4,q1,q5,q3,qc,q9],[q0,q2,q4,q1,q5,qc,q9],[qy,q0,q2,q4,q1,q5,qc],[q0,q2,q4,q1,q5,q3,qc,qD],[qo,q0,q2,q4,q1,q5,q3,qc],[qo,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,qF,q5,q3],[qu,q0,q2,q1,q5,q6,q3],[qu,q0,q2,q4,q1,q5,q8,q3],[qu,q0,q2,q4,q1,q5,q9],[q0,q2,q1,q5,q6,qB,q3],[q0,q1,qa,q5,q6,q3],[q0,q2,q1,q6,q8,q3],[q0,q2,q1,q5,q6,qn,q3],[q0,q2,q1,q5,q6,q3,q9],[qy,q0,q4,q1,qa,q5,q3],[q0,q2,q1,q6,q3,q7],[q0,q2,q1,q5,q6,q3,qj],[qE,q0,q2,q1,q5,q6,q3],[q0,q2,q4,q1,q8,q3,q7],[q0,q2,q4,q1,q5,q3,qh],[q0,q2,q4,q1,q5,q3,q9,qD],[qC,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q3,q9,q7],[q0,q2,q4,q1,q5,q9,q7],[qy,q0,q2,q4,q1,q5,q9],[q0,q2,q4,q1,q5,q3,q9,qh],[qQ,q0,q2,q4,q1,q5,q3],[q0,qR,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q0M,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb15_l_7:LevelN true sb15_T 7 sb15_d_7:=levelStep_fast (nl:=129) (nx:=sb15_x_6) (decHints sb15_P 1684 [16999922954317917986,12387098101346048,3680308479536333571,17906430881787566833,17998677682526122510,8013302901860470309,4991541742029781130,12682372695757960099,2446894985376067005,708538062873168320,1226774559999329798,312935806995091536,13983323557949660571,2787451994355339266,18383678246418000751,3611589003027980814,4550903946451890946,13608753343259994883,4540542341733106400,3598636738616964083,288234222311186927,12617716184838640670,17345806426605023671,10178396086272458890,9843045449464759343,12925186460498898715,12648595894230005232,14219305589954918650,17793862508160143299,68777567302131411,3672057993065875440,85014258643956989,3119008499751421953,9811948492652811760,400538896171041667,17694511270560038955,16783766823201942360,16180026159541587969,6845483528242716754,33179218834304513,8135952337781917215,2186310091835673483,45053452681179639,2163278199244579504,3117582012860680868,11556201758315119659,396896795325805024,4891000122823582750,13970242550859311915,2163187293754530816,12737217736928195588,8962919382900928707,36582053427297014,10518008445439901953,11458499785791676919,1139678810395854332,3816852536575463191,4215152291783610521,12031516230038516488,12650770342404550536,4898997995517898636,4051193408604057848,5697333283750847663,767950615068291847,1099406469964848896,10455440773591487996,4971623245485026040,7345847081048865903,3400424133462439519,7345652537043944186,7885070613977497808,12979090928831099067,11276900850806031951,12185553057796145647,15777317398279594169,11885055498639053897,7247688434864861257,8409618056596680769,2236840817580851936,1675663510347531,17304170021948177839,15203782570892455764,3761801788845016927,3526037687525003759,18068997686753882009,2445701959692601834,12611538491531096064,1097718285892313343,15455543641998685118,9163465176086867813,5904098115797843983,6176059022243915343,17688837168072840373,18426027136754447720,7357741486096770772,6627974134661887158,6574708954519420831,5472734463646851567,3168211692970512379,14120585490050826107,144150402750678630,7876627206961562719,2717555531051349790,1231504041779312050,8506022111346130790,8224138009005486143,7756921425894035957,13285484723471518710,13256177477177554611,4568467239137474422,7354183998560728178,15402037775099957077,4308760818996068194,13255896349010639661,9507713632616989158,13772325427688186146,17683059542603561974,14086006792315571363,10889411099017985832,14704004620079618956,18157294544242248696,14175293609717725378,15036115974153548984,9365005657511494157,2594283456242409280,8841647042452197181,12957933912586441684,4549467345335565642,2314824870965212200,13206657883227758324,17807075770560386544,3170377934156269554,1094646499128701711,3527359811160175539,4571222994611896815,17731505949269999474,8609377777406650398,17559607523190207604,17818002651328263333,18041204560808014997,2951166142007605157,13400307271912946679,17802679836342145708,17448741486146312222,17435359245103395509,2384813821040066335,4774452510589714047,17474233696618033987,17333518245705506576,17233462790781370398,17982622180817643873,17347336947353383649,18190583810915189985,800404603891418535,14420228264994512063,11091217492767617049,10497833512757794776,5656278077394622831,17440173280024142900,9362861551313809969,3197311811874637309,4548987243150572639,17447295786309664545,10561259173935588011,10951835900705846035,11516323212683330377,10951025801917574591,2233224593396744930,681996356146982871,837281450794336027,5705285654609998883,4623294866459115415,17416578644549700959,1094579908790542293,17365898855158718202,5183831135784624035,17508862325842120450,804615736170062491,3612806240043962554,2691889]) sb15_cfg sb15_l_6 sb15_n_6 rfl (by decide +kernel)
def sb15_x_7:=toC16 sb15_d_7
theorem sb15_n_7:46=sb15_d_7.length:=rfl
def sb15_d_8:=[[q0,q2,q4,q1,qe,q5,q3],[qA,q0,q2,q4,q1,q5,q3],[q2i,q0,q2,q4,q1,q5,q3],[q0,q2,q4,q1,q5,q3,qc],[q0f,q0,q2,q4,q1,q5,q3],[qu,q0,q2,q4,q1,q5,q3],[q0,q2,q1,q5,q6,q3],[q0,q2,q4,q1,q5,q8,q3],[q0,q2,q4,q1,q5,q3,q9],[qy,q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb15_l_8:LevelN true sb15_T 8 sb15_d_8:=levelStep_fast (nl:=46) (nx:=sb15_x_7) (decHints sb15_P 952 [11212570788979932592,3170584921869236656,11356844092849389696,11318092454463529883,18001060410967586075,16839158148016086289,700792194400473264,17502010642749660827,11894153797989250000,1230820718200511432,49569282956132784,1369103095710089259,16568754024476573712,2252809131962848,13186546031150563601,12817623370787682482,1249515243387479544,16225188213341344043,17294299620215117905,12689766190863609870,49735172101419008,4559803740291075,1144090231807460336,9371859234858328224,16164178504297225733,16160486794040388419,851936845582418370,17296202944072432573,13487893898831708280,13889803959213427740,14559042533259853953,12808731780127506864,13671627728465148891,13536642609702480816,15549249859173994683,17549339241168042637,12439156554879148020,1069621475091894032,793108527566560078,3458905457651876528,1107604153616752656,2174021325404777262,12637089534019182213,2162258558305088181,18022070672408225157,15729561343963800659,4684757650478678193,12467440541544107039,766703272812413616,429319235158285728,15726760474807975853,11660716226880609610,10201789861774613056,7053686227411929673,8089291835742183532,12979157776548782320,1251502690986430691,7286656452139227407,8147543825399725871,7712045385549576719,1268908106727764848,4541264643734904833,4404299103948467069,7719647047356698910,17527762573933552050,13195011510838039537,3942738136705493792,1242499881714790718,11683025668120057375,4379976914438459181,8976384681753956595,10415636468550441181,1095443629117064495,10533146512122609460,4679725570480934859,4382904103835194383,15749877124300591667,13604491363407994060,11761834593948519824,1086125044253288690,11530115704889176572,11845586439860012847,3750225575658593195,4540157981821796857,2166799595288439558,7201953695452408992,4585823384905625615,5163163746888731318,1878311393329496545,331537]) sb15_cfg sb15_l_7 sb15_n_7 rfl (by decide +kernel)
def sb15_x_8:=toC16 sb15_d_8
theorem sb15_n_8:10=sb15_d_8.length:=rfl
def sb15_d_9:=[[q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb15_l_9:LevelN true sb15_T 9 sb15_d_9:=levelStep_fast (nl:=10) (nx:=sb15_x_8) (decHints sb15_P 38 [13920858183666703899,4475412880617640901,5623795534370052988,1927946305748942531,252]) sb15_cfg sb15_l_8 sb15_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb15_low : LowN true sb15_R sb15_T 10 :=
  lowSearch sb15_B sb15_l_9 (by decide +kernel)
def sb16_T:Nat:=q2j
def sb16_R:List Nat:=[0,1,2,3,4]
def sb16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem sb16_B:baseOK sb16_T sb16_R sb16_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb16_s_0:SliceProp true sb16_R sb16_T (qi,5,[2,3,1,4],false):=mkSlice (w:=0) sb16_B sb1_B sb1_low (by decide +kernel)
def sb16_Z:List SliceD:=[(qi,5,[2,3,1,4],false)]
theorem sb16_hZ:∀ s ∈ sb16_Z,SliceProp true sb16_R sb16_T s:=by
 intro s hs
 unfold sb16_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb16_s_0
 exact absurd hs (by simp)
def sb16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb16_t:Tabs:=(sb16_C.map (mkCut true sb16_Z),[],[],[5,6,9,10,17,18,20,24],[1,2,4,8,16])
set_option maxHeartbeats 0 in
theorem sb16_tp:TabsP true sb16_R sb16_T sb16_t:=mkTabsP (cutsGood sb16_hZ (by decide +kernel)) (by decide +kernel)
def sb16_d_0:List (List Nat):=[]
theorem sb16_l_0:LevelN true sb16_T 0 sb16_d_0:=LevelN_nil true sb16_T 0
def sb16_C16:=toC16 sb16_t.cuts
def sb16_K16:=toC16 (sb16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb16_cfg:DagCfg true sb16_R sb16_T sb16_E sb16_t 1 1 31 8 5 q2k q0y sb16_C16 sb16_K16:=mkDagCfg sb16_B sb16_tp (by decide +kernel)
def sb16_P:List (List Nat):=[[0]]
def sb16_d_1:List (List Nat):=[]
theorem sb16_l_1:LevelN true sb16_T 1 sb16_d_1:=LevelN_nil true sb16_T 1
def sb16_d_2:List (List Nat):=[]
theorem sb16_l_2:LevelN true sb16_T 2 sb16_d_2:=LevelN_nil true sb16_T 2
def sb16_d_3:List (List Nat):=[]
theorem sb16_l_3:LevelN true sb16_T 3 sb16_d_3:=LevelN_nil true sb16_T 3
def sb16_d_4:List (List Nat):=[]
theorem sb16_l_4:LevelN true sb16_T 4 sb16_d_4:=LevelN_nil true sb16_T 4
def sb16_x_4:=toC16 sb16_d_4
theorem sb16_n_4:0=sb16_d_4.length:=rfl
def sb16_d_5:=[[q0,q2,q4,q1,q5]]
set_option maxHeartbeats 0 in
theorem sb16_l_5:LevelN true sb16_T 5 sb16_d_5:=levelStep_fast (nl:=0) (nx:=sb16_x_4) (decHints sb16_P 2 [2016]) sb16_cfg sb16_l_4 sb16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb16_low : LowN true sb16_R sb16_T 6 :=
  lowSearch sb16_B sb16_l_5 (by decide +kernel)
def sb17_T:Nat:=q2l
def sb17_R:List Nat:=[0,1,2,3,4,5]
def sb17_E:List (Nat×Nat×Nat):=[(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem sb17_B:baseOK sb17_T sb17_R sb17_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb17_s_0:SliceProp true sb17_R sb17_T (qk,7,[0,2,3,5,4],false):=mkSlice (w:=0) sb17_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb17_s_1:SliceProp true sb17_R sb17_T (ql,7,[0,1,3,4,5],false):=mkSlice (w:=0) sb17_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb17_s_2:SliceProp true sb17_R sb17_T (qi,6,[1,4,2,5,3],false):=mkSlice (w:=0) sb17_B sb16_B sb16_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb17_s_3:SliceProp true sb17_R sb17_T (q0,6,[1,2,3,4,5],false):=mkSlice (w:=1) sb17_B sb8_B sb8_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb17_s_4:SliceProp true sb17_R sb17_T (qr,7,[0,2,1,3,5],false):=mkSlice (w:=0) sb17_B sb6_B sb6_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb17_s_5:SliceProp true sb17_R sb17_T (qw,7,[0,1,2,3,4],false):=mkSlice (w:=0) sb17_B sb6_B sb6_low (by decide +kernel)
def sb17_Z:List SliceD:=[(qk,7,[0,2,3,5,4],false),(ql,7,[0,1,3,4,5],false),(qi,6,[1,4,2,5,3],false),(q0,6,[1,2,3,4,5],false),(qr,7,[0,2,1,3,5],false),(qw,7,[0,1,2,3,4],false)]
theorem sb17_hZ:∀ s ∈ sb17_Z,SliceProp true sb17_R sb17_T s:=by
 intro s hs
 unfold sb17_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb17_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb17_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb17_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb17_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb17_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb17_s_5
 exact absurd hs (by simp)
def sb17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,0,2)]),(4,[(1,0,3)]),(1,[(1,0,2)]),(5,[(1,0,3)]),(0,[(2,0,2)]),(4,[(2,0,3)]),(1,[(2,0,2)]),(5,[(2,0,3)])]
def sb17_t:Tabs:=(sb17_C.map (mkCut true sb17_Z),[],[[]],[6,7,10,11,12,19,20,24,33,34,37,40,48],[2,3,4,5,8,16,18,32,36])
set_option maxHeartbeats 0 in
theorem sb17_tp:TabsP true sb17_R sb17_T sb17_t:=mkTabsP (cutsGood sb17_hZ (by decide +kernel)) (by decide +kernel)
def sb17_d_0:List (List Nat):=[]
theorem sb17_l_0:LevelN true sb17_T 0 sb17_d_0:=LevelN_nil true sb17_T 0
def sb17_C16:=toC16 sb17_t.cuts
def sb17_K16:=toC16 (sb17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb17_cfg:DagCfg true sb17_R sb17_T sb17_E sb17_t 14 14 511 13 9 q2n q2m sb17_C16 sb17_K16:=mkDagCfg sb17_B sb17_tp (by decide +kernel)
def sb17_P:List (List Nat):=[[2,3,0,6,10,1,7,11,8,12,4,9,13,5,14,15]]
def sb17_d_1:List (List Nat):=[]
theorem sb17_l_1:LevelN true sb17_T 1 sb17_d_1:=LevelN_nil true sb17_T 1
def sb17_d_2:List (List Nat):=[]
theorem sb17_l_2:LevelN true sb17_T 2 sb17_d_2:=LevelN_nil true sb17_T 2
def sb17_d_3:List (List Nat):=[]
theorem sb17_l_3:LevelN true sb17_T 3 sb17_d_3:=LevelN_nil true sb17_T 3
def sb17_d_4:List (List Nat):=[]
theorem sb17_l_4:LevelN true sb17_T 4 sb17_d_4:=LevelN_nil true sb17_T 4
def sb17_d_5:List (List Nat):=[]
theorem sb17_l_5:LevelN true sb17_T 5 sb17_d_5:=LevelN_nil true sb17_T 5
def sb17_d_6:List (List Nat):=[]
theorem sb17_l_6:LevelN true sb17_T 6 sb17_d_6:=LevelN_nil true sb17_T 6
def sb17_x_6:=toC16 sb17_d_6
theorem sb17_n_6:0=sb17_d_6.length:=rfl
def sb17_d_7:=[[q2,q4,q1,qe,q5,q3],[qT,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb17_l_7:LevelN true sb17_T 7 sb17_d_7:=levelStep_fast (nl:=0) (nx:=sb17_x_6) (decHints sb17_P 58 [1290367287934457315,6917679114073794078,1720408480574999358,2193791015922320864,16653778289765718937,1]) sb17_cfg sb17_l_6 sb17_n_6 rfl (by decide +kernel)
def sb17_x_7:=toC16 sb17_d_7
theorem sb17_n_7:2=sb17_d_7.length:=rfl
def sb17_d_8:=[[q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb17_l_8:LevelN true sb17_T 8 sb17_d_8:=levelStep_fast (nl:=2) (nx:=sb17_x_7) (decHints sb17_P 35 [1158744771861041634,9103149957502734352,137955909134800171]) sb17_cfg sb17_l_7 sb17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb17_low : LowN true sb17_R sb17_T 9 :=
  lowSearch sb17_B sb17_l_8 (by decide +kernel)
def sb18_T:Nat:=q2o
def sb18_R:List Nat:=[0,1,2,3,4,5]
def sb18_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem sb18_B:baseOK sb18_T sb18_R sb18_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb18_s_0:SliceProp true sb18_R sb18_T (qi,6,[1,3,5,2,4],false):=mkSlice (w:=0) sb18_B sb14_B sb14_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb18_s_1:SliceProp true sb18_R sb18_T (q0,6,[1,2,4,3,5],false):=mkSlice (w:=1) sb18_B sb8_B sb8_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb18_s_2:SliceProp true sb18_R sb18_T (qr,7,[1,0,3,2,5],false):=mkSlice (w:=0) sb18_B sb7_B sb7_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb18_s_3:SliceProp true sb18_R sb18_T (ql,7,[1,0,5,4,3],false):=mkSlice (w:=0) sb18_B sb7_B sb7_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb18_s_4:SliceProp true sb18_R sb18_T (qq,7,[0,1,4,5,2],false):=mkSlice (w:=0) sb18_B sb7_B sb7_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb18_s_5:SliceProp true sb18_R sb18_T (qw,7,[0,1,2,3,4],false):=mkSlice (w:=0) sb18_B sb7_B sb7_low (by decide +kernel)
def sb18_Z:List SliceD:=[(qi,6,[1,3,5,2,4],false),(q0,6,[1,2,4,3,5],false),(qr,7,[1,0,3,2,5],false),(ql,7,[1,0,5,4,3],false),(qq,7,[0,1,4,5,2],false),(qw,7,[0,1,2,3,4],false)]
theorem sb18_hZ:∀ s ∈ sb18_Z,SliceProp true sb18_R sb18_T s:=by
 intro s hs
 unfold sb18_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb18_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb18_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb18_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb18_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb18_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb18_s_5
 exact absurd hs (by simp)
def sb18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def sb18_t:Tabs:=(sb18_C.map (mkCut true sb18_Z),[(49,48,48,49,48,49),(50,34,34,50,34,50),(50,48,48,50,48,50)],[],[6,7,11,13,14,18,19,20,24,33,36,42,49],[1,2,3,4,5,8,10,12,16,17,32,34])
set_option maxHeartbeats 0 in
theorem sb18_tp:TabsP true sb18_R sb18_T sb18_t:=mkTabsP (cutsGood sb18_hZ (by decide +kernel)) (by decide +kernel)
def sb18_d_0:List (List Nat):=[]
theorem sb18_l_0:LevelN true sb18_T 0 sb18_d_0:=LevelN_nil true sb18_T 0
def sb18_C16:=toC16 sb18_t.cuts
def sb18_K16:=toC16 (sb18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb18_cfg:DagCfg true sb18_R sb18_T sb18_E sb18_t 6 9 4095 13 12 q2q q2p sb18_C16 sb18_K16:=mkDagCfg sb18_B sb18_tp (by decide +kernel)
def sb18_P:List (List Nat):=[[2,3,0,1,4,5,6,8,7]]
def sb18_d_1:List (List Nat):=[]
theorem sb18_l_1:LevelN true sb18_T 1 sb18_d_1:=LevelN_nil true sb18_T 1
def sb18_d_2:List (List Nat):=[]
theorem sb18_l_2:LevelN true sb18_T 2 sb18_d_2:=LevelN_nil true sb18_T 2
def sb18_d_3:List (List Nat):=[]
theorem sb18_l_3:LevelN true sb18_T 3 sb18_d_3:=LevelN_nil true sb18_T 3
def sb18_d_4:List (List Nat):=[]
theorem sb18_l_4:LevelN true sb18_T 4 sb18_d_4:=LevelN_nil true sb18_T 4
def sb18_d_5:List (List Nat):=[]
theorem sb18_l_5:LevelN true sb18_T 5 sb18_d_5:=LevelN_nil true sb18_T 5
def sb18_d_6:List (List Nat):=[]
theorem sb18_l_6:LevelN true sb18_T 6 sb18_d_6:=LevelN_nil true sb18_T 6
def sb18_d_7:List (List Nat):=[]
theorem sb18_l_7:LevelN true sb18_T 7 sb18_d_7:=LevelN_nil true sb18_T 7
def sb18_x_7:=toC16 sb18_d_7
theorem sb18_n_7:0=sb18_d_7.length:=rfl
def sb18_d_8:=[[q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb18_l_8:LevelN true sb18_T 8 sb18_d_8:=levelStep_fast (nl:=0) (nx:=sb18_x_7) (decHints sb18_P 50 [432400755399471666,5899748780155220486,16149364968072246645,34493963841]) sb18_cfg sb18_l_7 sb18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb18_low : LowN true sb18_R sb18_T 9 :=
  lowSearch sb18_B sb18_l_8 (by decide +kernel)
def sb19_T:Nat:=q2r
def sb19_R:List Nat:=[0,1,2,3,4,5]
def sb19_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem sb19_B:baseOK sb19_T sb19_R sb19_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb19_s_0:SliceProp true sb19_R sb19_T (qw,8,[0,1,2,3,4],false):=mkSlice (w:=0) sb19_B sb11_B sb11_low (by decide +kernel)
def sb19_Z:List SliceD:=[(qw,8,[0,1,2,3,4],false)]
theorem sb19_hZ:∀ s ∈ sb19_Z,SliceProp true sb19_R sb19_T s:=by
 intro s hs
 unfold sb19_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb19_s_0
 exact absurd hs (by simp)
def sb19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb19_t:Tabs:=(sb19_C.map (mkCut true sb19_Z),[],[],[3,5,6,9,10,12,17,18,20,24,33,34,36,40],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem sb19_tp:TabsP true sb19_R sb19_T sb19_t:=mkTabsP (cutsGood sb19_hZ (by decide +kernel)) (by decide +kernel)
def sb19_d_0:List (List Nat):=[]
theorem sb19_l_0:LevelN true sb19_T 0 sb19_d_0:=LevelN_nil true sb19_T 0
def sb19_C16:=toC16 sb19_t.cuts
def sb19_K16:=toC16 (sb19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb19_cfg:DagCfg true sb19_R sb19_T sb19_E sb19_t 1 1 15 14 4 q2t q2s sb19_C16 sb19_K16:=mkDagCfg sb19_B sb19_tp (by decide +kernel)
def sb19_P:List (List Nat):=[[0]]
def sb19_d_1:List (List Nat):=[]
theorem sb19_l_1:LevelN true sb19_T 1 sb19_d_1:=LevelN_nil true sb19_T 1
def sb19_d_2:List (List Nat):=[]
theorem sb19_l_2:LevelN true sb19_T 2 sb19_d_2:=LevelN_nil true sb19_T 2
def sb19_d_3:List (List Nat):=[]
theorem sb19_l_3:LevelN true sb19_T 3 sb19_d_3:=LevelN_nil true sb19_T 3
def sb19_d_4:List (List Nat):=[]
theorem sb19_l_4:LevelN true sb19_T 4 sb19_d_4:=LevelN_nil true sb19_T 4
def sb19_d_5:List (List Nat):=[]
theorem sb19_l_5:LevelN true sb19_T 5 sb19_d_5:=LevelN_nil true sb19_T 5
def sb19_d_6:List (List Nat):=[]
theorem sb19_l_6:LevelN true sb19_T 6 sb19_d_6:=LevelN_nil true sb19_T 6
def sb19_d_7:List (List Nat):=[]
theorem sb19_l_7:LevelN true sb19_T 7 sb19_d_7:=LevelN_nil true sb19_T 7
def sb19_x_7:=toC16 sb19_d_7
theorem sb19_n_7:0=sb19_d_7.length:=rfl
def sb19_d_8:=[[q0,q2,q4,q1,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb19_l_8:LevelN true sb19_T 8 sb19_d_8:=levelStep_fast (nl:=0) (nx:=sb19_x_7) (decHints sb19_P 2 [262112]) sb19_cfg sb19_l_7 sb19_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb19_low : LowN true sb19_R sb19_T 9 :=
  lowSearch sb19_B sb19_l_8 (by decide +kernel)
def sb20_T:Nat:=q2u
def sb20_R:List Nat:=[0,1,2,3,4,5,6]
def sb20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17),(5,1,33),(6,1,65)]
set_option maxHeartbeats 0 in
theorem sb20_B:baseOK sb20_T sb20_R sb20_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb20_s_0:SliceProp true sb20_R sb20_T (qk,10,[2,3,5,4,6,0],false):=mkSlice (w:=0) sb20_B sb9_B sb9_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_s_1:SliceProp true sb20_R sb20_T (qi,10,[2,3,5,4,1,6],false):=mkSlice (w:=0) sb20_B sb13_B sb13_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_s_2:SliceProp true sb20_R sb20_T (ql,10,[3,0,4,1,5,6],false):=mkSlice (w:=0) sb20_B sb15_B sb15_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_s_3:SliceProp true sb20_R sb20_T (qr,10,[2,1,3,0,5,6],false):=mkSlice (w:=0) sb20_B sb13_B sb13_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_s_4:SliceProp true sb20_R sb20_T (qw,10,[2,3,1,0,6,4],false):=mkSlice (w:=0) sb20_B sb9_B sb9_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_s_5:SliceProp true sb20_R sb20_T (qq,9,[2,1,5,6,0,4],false):=mkSlice (w:=0) sb20_B sb17_B sb17_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_s_6:SliceProp true sb20_R sb20_T (q0N,9,[2,3,1,0,5,4],false):=mkSlice (w:=0) sb20_B sb18_B sb18_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_s_7:SliceProp true sb20_R sb20_T (q4,9,[1,3,5,6,0,4],false):=mkSlice (w:=4) sb20_B sb19_B sb19_low (by decide +kernel)
def sb20_Z:List SliceD:=[(qk,10,[2,3,5,4,6,0],false),(qi,10,[2,3,5,4,1,6],false),(ql,10,[3,0,4,1,5,6],false),(qr,10,[2,1,3,0,5,6],false),(qw,10,[2,3,1,0,6,4],false),(qq,9,[2,1,5,6,0,4],false),(q0N,9,[2,3,1,0,5,4],false),(q4,9,[1,3,5,6,0,4],false)]
theorem sb20_hZ:∀ s ∈ sb20_Z,SliceProp true sb20_R sb20_T s:=by
 intro s hs
 unfold sb20_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_5
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_6
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb20_s_7
 exact absurd hs (by simp)
def sb20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(1,0,4)]),(1,[(1,0,5)]),(3,[(1,0,5)]),(4,[(1,0,4)]),(5,[(1,0,3)]),(7,[]),(0,[(1,1,4)]),(1,[(1,1,5)]),(3,[(1,2,5)]),(4,[(1,1,4)]),(2,[(1,0,5)])]
def sb20_t:Tabs:=(sb20_C.map (mkCut true sb20_Z),[(25,9,9,25,9,25),(7,3,3,7,3,7),(7,6,6,7,6,7),(11,9,9,11,9,11),(52,36,36,52,36,52),(52,48,48,52,48,52),(56,24,24,56,24,56),(11,3,3,11,3,11),(14,12,12,14,12,14),(56,48,48,56,48,56),(70,6,6,70,6,70),(73,9,9,73,9,73),(76,12,12,76,12,76),(76,68,68,76,68,76),(88,24,24,88,24,88)],[[]],[5,10,13,17,18,20,33,34,44,65,66,72,80,96],[1,2,4,8,9,12,16,32,36,64])
set_option maxHeartbeats 0 in
theorem sb20_tp:TabsP true sb20_R sb20_T sb20_t:=mkTabsP (cutsGood sb20_hZ (by decide +kernel)) (by decide +kernel)
def sb20_d_0:List (List Nat):=[]
theorem sb20_l_0:LevelN true sb20_T 0 sb20_d_0:=LevelN_nil true sb20_T 0
def sb20_C16:=toC16 sb20_t.cuts
def sb20_K16:=toC16 (sb20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb20_cfg:DagCfg true sb20_R sb20_T sb20_E sb20_t 18 33 1023 14 10 q2w q2v sb20_C16 sb20_K16:=mkDagCfg sb20_B sb20_tp (by decide +kernel)
def sb20_P:List (List Nat):=[[6,5,0,13,2,1,7,14,8,15,3,9,16,4,10,18],[21,20,19,24,22,23,25,28,27,12,26,17,11,29,31,30],[32,33,34]]
def sb20_d_1:List (List Nat):=[]
theorem sb20_l_1:LevelN true sb20_T 1 sb20_d_1:=LevelN_nil true sb20_T 1
def sb20_d_2:List (List Nat):=[]
theorem sb20_l_2:LevelN true sb20_T 2 sb20_d_2:=LevelN_nil true sb20_T 2
def sb20_d_3:List (List Nat):=[]
theorem sb20_l_3:LevelN true sb20_T 3 sb20_d_3:=LevelN_nil true sb20_T 3
def sb20_d_4:List (List Nat):=[]
theorem sb20_l_4:LevelN true sb20_T 4 sb20_d_4:=LevelN_nil true sb20_T 4
def sb20_d_5:List (List Nat):=[]
theorem sb20_l_5:LevelN true sb20_T 5 sb20_d_5:=LevelN_nil true sb20_T 5
def sb20_d_6:List (List Nat):=[]
theorem sb20_l_6:LevelN true sb20_T 6 sb20_d_6:=LevelN_nil true sb20_T 6
def sb20_d_7:List (List Nat):=[]
theorem sb20_l_7:LevelN true sb20_T 7 sb20_d_7:=LevelN_nil true sb20_T 7
def sb20_d_8:List (List Nat):=[]
theorem sb20_l_8:LevelN true sb20_T 8 sb20_d_8:=LevelN_nil true sb20_T 8
def sb20_d_9:List (List Nat):=[]
theorem sb20_l_9:LevelN true sb20_T 9 sb20_d_9:=LevelN_nil true sb20_T 9
def sb20_x_9:=toC16 sb20_d_9
theorem sb20_n_9:0=sb20_d_9.length:=rfl
def sb20_d_10:=[[q0,q2,q1,q5,q3,q0e,q2x],[q0,q2,q4,q1,q5,q3,q0e,q2y]]
set_option maxHeartbeats 0 in
theorem sb20_l_10:LevelN true sb20_T 10 sb20_d_10:=levelStep_fast (nl:=0) (nx:=sb20_x_9) (decHints sb20_P 227 [13513151178630454118,2197757168011754376,7473280135050824166,13668633452825589686,2083790167795283120,836274918487952363,2162256342634135691,3766323459281075003,1233552761404437939,8268611939608236311,18104391007410157429,216276346948622259,1241886508578972416,13452738834285586748,12737319167171280897,1493307291780006094,10381086179957230353,414340758990600377,121607749545661888,1953202202980588288,273]) sb20_cfg sb20_l_9 sb20_n_9 rfl (by decide +kernel)
def sb20_x_10:=toC16 sb20_d_10
theorem sb20_n_10:2=sb20_d_10.length:=rfl
def sb20_d_11:=[[q0,q2,q4,q1,q5,q3,q0e]]
set_option maxHeartbeats 0 in
theorem sb20_l_11:LevelN true sb20_T 11 sb20_d_11:=levelStep_fast (nl:=2) (nx:=sb20_x_10) (decHints sb20_P 66 [12962867324216105762,12897037346521462107,5383116013575502639,13022911162737281860,106980156542475181,12820212850360028074,482]) sb20_cfg sb20_l_10 sb20_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb20_low : LowN true sb20_R sb20_T 12 :=
  lowSearch sb20_B sb20_l_11 (by decide +kernel)
def fT:Nat:=q2z
def fR:List Nat:=[0,1,2,3,4,5,6,7]
def fE:List (Nat×Nat×Nat):=[(0,8,9),(1,16,18),(2,16,20),(3,1,9),(4,2,18),(5,1,33),(6,1,65),(7,1,129)]
set_option maxHeartbeats 0 in
theorem fB:baseOK fT fR fE=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem fs_0:SliceProp true fR fT (qk,12,[0,2,3,4,5,6,7],false):=mkSlice (w:=0) fB sb20_B sb20_low (by decide +kernel)
def fZ:List SliceD:=[(qk,12,[0,2,3,4,5,6,7],false)]
theorem fhZ:∀ s ∈ fZ,SliceProp true fR fT s:=by
 intro s hs
 unfold fZ at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact fs_0
 exact absurd hs (by simp)
def fC:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def ft:Tabs:=(fC.map (mkCut true fZ),[(142,14,14,142,14,142),(112,48,48,112,48,112),(15,14,14,15,14,15),(74,72,72,74,72,74),(76,72,72,76,72,76),(88,72,72,88,72,88),(25,24,24,25,24,25),(36,4,4,36,4,36),(49,17,17,49,17,49),(104,72,72,104,72,104),(104,96,96,104,96,104),(112,96,96,112,96,112),(130,128,128,130,128,130),(132,128,128,132,128,132),(144,16,16,144,16,144)],[],[9,11,13,19,21,25,33,34,35,36,40,65,78,129,144,160,192],[1,3,5,8,14,17,32,64,128])
set_option maxHeartbeats 0 in
theorem ftp:TabsP true fR fT ft:=mkTabsP (cutsGood fhZ (by decide +kernel)) (by decide +kernel)
def fd_0:List (List Nat):=[]
theorem fl_0:LevelN true fT 0 fd_0:=LevelN_nil true fT 0
def fC16:=toC16 ft.cuts
def fK16:=toC16 (ft.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem fcfg:DagCfg true fR fT fE ft 1 16 511 17 9 q2B q2A fC16 fK16:=mkDagCfg fB ftp (by decide +kernel)
def fP:List (List Nat):=[[0,1,2,3,4,5,6,7,13,8,14,11,9,12,15,10]]
def fd_1:List (List Nat):=[]
theorem fl_1:LevelN true fT 1 fd_1:=LevelN_nil true fT 1
def fd_2:List (List Nat):=[]
theorem fl_2:LevelN true fT 2 fd_2:=LevelN_nil true fT 2
def fd_3:List (List Nat):=[]
theorem fl_3:LevelN true fT 3 fd_3:=LevelN_nil true fT 3
def fd_4:List (List Nat):=[]
theorem fl_4:LevelN true fT 4 fd_4:=LevelN_nil true fT 4
def fd_5:List (List Nat):=[]
theorem fl_5:LevelN true fT 5 fd_5:=LevelN_nil true fT 5
def fd_6:List (List Nat):=[]
theorem fl_6:LevelN true fT 6 fd_6:=LevelN_nil true fT 6
def fd_7:List (List Nat):=[]
theorem fl_7:LevelN true fT 7 fd_7:=LevelN_nil true fT 7
def fd_8:List (List Nat):=[]
theorem fl_8:LevelN true fT 8 fd_8:=LevelN_nil true fT 8
def fd_9:List (List Nat):=[]
theorem fl_9:LevelN true fT 9 fd_9:=LevelN_nil true fT 9
def fd_10:List (List Nat):=[]
theorem fl_10:LevelN true fT 10 fd_10:=LevelN_nil true fT 10
def fd_11:List (List Nat):=[]
theorem fl_11:LevelN true fT 11 fd_11:=LevelN_nil true fT 11
def fx_11:=toC16 fd_11
theorem fn_11:0=fd_11.length:=rfl
def fd_12:=[[q0,q2,q4,q1,q5,q3,q0e,q2C]]
set_option maxHeartbeats 0 in
theorem fl_12:LevelN true fT 12 fd_12:=levelStep_fast (nl:=0) (nx:=fx_11) (decHints fP 114 [526361517868909312,289512423957134855,5621905207676928256,11574532538877644809,792831310682259472,3106076436722618368,9113173279572656,337810318979432507,24066]) fcfg fl_11 fn_11 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem flow : LowN true fR fT 13 :=
  lowSearch fB fl_12 (by decide +kernel)
def wGates:List Gate:=[⟨GateOp.or,[5,6]⟩,⟨GateOp.or,[7,8]⟩,⟨GateOp.or,[1,2]⟩,⟨GateOp.or,[0,10]⟩,⟨GateOp.and,[9,11]⟩,⟨GateOp.or,[4,8]⟩,⟨GateOp.or,[7,10]⟩,⟨GateOp.and,[13,14]⟩,⟨GateOp.or,[0,5]⟩,⟨GateOp.and,[3,16]⟩,⟨GateOp.and,[4,6]⟩,⟨GateOp.or,[12,15]⟩,⟨GateOp.or,[17,18]⟩,⟨GateOp.or,[19,20]⟩]
def ff (x:Fin 8→Bool):Bool:=decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
theorem hwLegal:∀ g ∈ wGates,(g.op=GateOp.and∨g.op=GateOp.or)∧g.inputs.length≤2:=by
 intro g hg
 simp only [wGates,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp
set_option maxHeartbeats 0 in
theorem hwEval8:∀ b0 b1 b2 b3 b4 b5 b6 b7:Bool,Circuit.eval ⟨wGates,21⟩ (List.ofFn ![b0,b1,b2,b3,b4,b5,b6,b7])=fOfF fT ![b0,b1,b2,b3,b4,b5,b6,b7]:=by decide +kernel
theorem hwEval:∀ x:Fin 8→Bool,Circuit.eval ⟨wGates,21⟩ (List.ofFn x)=fOf fT x:=by
 intro x;have hx:x=![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7]:=by funext i;fin_cases i<;>rfl
 rw [hx];exact (hwEval8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)).trans (fOfF_eq _ _)
set_option maxHeartbeats 0 in
theorem hff8:∀ b0 b1 b2 b3 b4 b5 b6 b7:Bool,fOfF fT ![b0,b1,b2,b3,b4,b5,b6,b7]=ff ![b0,b1,b2,b3,b4,b5,b6,b7]:=by decide +kernel
theorem hff:∀ x:Fin 8→Bool,fOf fT x=ff x:=by
 intro x;have hx:x=![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7]:=by funext i;fin_cases i<;>rfl
 rw [hx];exact (fOfF_eq _ _).symm.trans (hff8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7))
theorem hT0:fT.testBit 0=false:=by decide
theorem main:∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true):=
 onenot_edges_of_fnot (M:=14) (wGates:=wGates) (wOut:=21) hT0 fB flow hwLegal rfl hwEval ff hff
end PEqualNP.Outside.L_meta_122190

theorem PEqualNP.Outside.L_meta_122190 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
 PEqualNP.Outside.L_meta_122190.main
