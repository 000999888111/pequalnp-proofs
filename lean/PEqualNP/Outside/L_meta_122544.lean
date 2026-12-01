import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_122544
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
def q1:=ofL [922337203685477580,922337203685477580,922337203685477580,922337203685477580,52428]
def q2:=ofL [67818912035696880,1085102592571150095,67818912035696880,1085102592571150095,61680]
def q3:=ofL [1152640033925038080,1148417973697904655,1080865010063769855,17591917613055,65535]
def q4:=ofL [1152921500311879680,1152921435887370255,1152920405095219455,1152903912420806655,65535]
def q5:=ofL [1081144290312257280,4486075893411855,71777214294589695,1148435428713435120,65280]
def q6:=ofL [1152921504606781440,1152921504605798415,1152921504590070015,1152921504338415615,65535]
def q7:=ofL [1152921504590135040,1152921504339456015,1152921500328591615,1152921436154761215,65535]
def q8:=ofL [71777214294589610,1148435428713433760,1081144290312235520,4486075893063695,255]
def q9:=ofL [71777214294589440,1148435428713431040,1081144290312192000,4486075892367375,255]
def qa:=ofL [1152920409390186240,1152903981140275215,1152641129141698815,1148435497164476415,65535]
def qb:=ofL [1152827681046244010,1151420327637199535,1128902673092487935,768620200377102335,65535]
def qc:=ofL [384307168202282325,384307168202282325,384307168202282325,384307168202282325,21845]
def qd:=ofL [1152921504606846720,1152921504606842895,1152921504606781695,1152921504605802495,65535]
def qe:=ofL [1076060070966390510,1076060070966390510,1076060070966390510,1076060070966390510,61166]
def qf:=ofL [1152902739894726382,1152621269212917487,1148117738303975167,1076061243760898047,65535]
def qg:=ofL [1152921504606825130,1152921504606497455,1152921504601254655,1152921504517369855,65535]
def qh:=ofL [1138566061747929036,923234418864159951,936692646544395519,1152024289428164604,65484]
def qi:=ofL [4294962926,68719406816,1099510509056,17592168144896]
def qj:=ofL [71777214294589678,1148435428713434848,1081144290312252928,4486075893342223,255]
def qk:=ofL [71777214294589644,1148435428713434304,1081144290312244224,4486075893202959,255]
def ql:=ofL [1152921504354201840,1152921500564524815,1152921439929692415,1152920469772374015,65535]
def qn:=ofL [1152921503747853516,1152921490862951631,1152921284704521471,1152917986169638911,65535]
def qo:=ofL [1152921504606842606,1152921504606777071,1152921504605728511,1152921504588951551,65535]
def qp:=ofL [230584300921369395,230584300921369395,230584300921369395,230584300921369395,13107]
def qq:=ofL [4222189076152320,67555025218437120,1080880403494993920,263886817198080,15]
def qr:=ofL [1152865210470485196,1152020798425058511,1138510205698231551,922340722069000191,65535]
def qt:=ofL [1152921504606833868,1152921504606637263,1152921504603491583,1152921504553160703,65535]
def qu:=ofL [1152904947507917040,1152656591023968015,1148682887280783615,1085103627389833215,65535]
def qv:=ofL [1085102592571150095,67818912035696880,1085102592571150095,67818912035696880,3855]
def qw:=ofL [71777214294589695,1148435428713435120,1081144290312257280,4486075893411855,255]
def qx:=ofL [1148699315530694640,1085366479388409615,72041101111849215,1152657617789587455,65520]
def qy:=ofL [1152921504606843120,1152921504606785295,1152921504605860095,1152921504591056895,65535]
def qz:=ofL [49258872555110570,788141960881769120,1081056328039836160,3078679534673930,175]
def qA:=ofL [1152921504320515822,1152921500025548527,1152921431306071807,1152920331794444287,65535]
def qB:=ofL [71776995251257548,1148431924020120768,1081088215219227648,3588874404937743,255]
def qC:=ofL [1152921285563514828,1152917999913532623,1152865429513817343,1152024303118372863,65535]
def qD:=ofL [1130315200594946730,791220640416443050,1130315200594619055,791220640411200250,44975]
def qE:=ofL [23925738098196565,382811809571145040,360381430104085760,1495358631137285,85]
def qF:=ofL [217020518514230019,13563782407139376,217020518514230019,13563782407139376,771]
def qG:=ofL [1152921504603504588,1152921504553368783,1152921503751195903,1152921490916429823,65535]
def qH:=ofL [1152077066791603404,1139410499562949839,936745423904492799,1152868727189721087,65532]
def qI:=ofL [1085102592571149324,67818912035684544,1085102592570952719,67818912032538864,3855]
def qJ:=ofL [1152921503175191210,1152921481700354735,1152921138102971135,1152915640544833535,65535]
def qK:=ofL [71776119077928960,1148417905246863360,1080863914847109120,68451041295,255]
def qL:=ofL [71776849222369450,1148429587557911200,1081050831823874560,2990740079288335,255]
def qM:=ofL [281470681808895,4503530908942320,72056494543077120,1152903912689233920]
def qN:=ofL [4294967295,68719476720,1099511627520,17592186040320]
def qO:=ofL [76861433640456465,76861433640456465,76861433640456465,76861433640456465,4369]
def qP:=ofL [93823560602965,1501176969647440,24018831514359040,384301304229744640]
def qQ:=ofL [1095216660735,17523466571760,280375465148160,4486007442370560]
def qR:=ofL [14355442858917939,229687085742687024,216228858062451456,897215178682371,51]
def qS:=ofL [56294136361779,900706181788464,14411298908615424,230580782537846784]
def qT:=ofL [16557098929935,264913582878960,4238617326063360,67817877217013760]
def qU:=ofL [16711935,267390960,4278255360,68452085760]
def qV:=ofL [858993459,13743895344,219902325504,3518437208064]
def qW:=ofL [1431655765,22906492240,366503875840,5864062013440]
def qX:=ofL [4222189076152335,67555025218437360,1080880403494997760,263886817259520,15]
def qY:=ofL [1148699315530629120,1085366479387361295,72041101095076095,1152657617521217535,65520]
def qZ:=ofL [1080581331768757452,1148400243804261583,1080581331765480702,1148400243751833583,65278]
def q00:=ofL [1151514108248129280,1130403162867363855,792628036775117055,1152833542333403135,65530]
def q01:=ofL [1085102592571149838,67818912035692768,1085102592571084303,67818912034644208,3855]
def q02:=ofL [1138566061747863552,923234418863112207,936692646527631615,1152024289159942140,65484]
def q03:=ofL [1085366479388409600,72041101111848975,1152657617789583615,1148699315530633200,65295]
def q04:=ofL [384307168202282240,384307168202280965,384307168202260565,384307168201934165,21845]
def q05:=ofL [23925738098196480,382811809571143680,360381430104064000,1495358630789125,85]
def q06:=ofL [1085102592571146240,67818912035635200,1085102592570163215,67818912019906800,3855]
def q07:=ofL [4008636142,64138178272,1026210852352,16419373637632]
def q08:=ofL [4294945450,68719127200,1099506035200,17592096563200]
def q09:=ofL [0,1152921504606846960,255,1152921504606842880,65535]
def q0a:=ofL [642019033937930472,1048932506152111758,642019033937930472,1048932506152111758,59624]
def q0b:=ofL [1074388787790413544,1049319540150759055,648211577916287230,1148013209805819886,65256]
def q0c:=ofL [16777215]
def q0d:=ofL [1118481]
def q0e:=ofL [935900986092616956,1139357722199707599,935900986092616956,1139357722199707599,64764]
def q0f:=ofL [71495735022846206,1143931760365539296,1009085596745924096,4468483438927887,254]
def q0g:=ofL [1128995766508650410,770109695035701935,792540074502761215,1151426145975709690,65450]
def q0h:=ofL [1080581331768770302,1148400243804467183,1080581331768770302,1148400243804467183,65278]
def q0i:=ofL [66992066674950382,1071873066799206112,1009068004291440128,4187004167184398,238]
def q0j:=ofL [1152638659535503040,1148395983465344015,1080513166342799615,1147309596988936191,65534]
def q0k:=ofL [1152921504606846975,7]
def q0l:=ofL [72624976668147841]
def q0m:=ofL [1063129616920673984,869172806234926095,71706844476653822,1147309511626461164,65216]
def q0n:=ofL [1073741823]
def q0o:=ofL [17043521]
def q0p:=ofL [1152616669302942400,1148044139744373775,1074883666807275775,1057237604420554751,65534]
def q0q:=ofL [1152921504606846975,1152921504606846975,63]
def q0r:=ofL [18049651735527937,144397213884223496]
def q0s:=ofL [1148135334784990976,1076342787457150991,1080583534818558207,1148435492601073662,65518]
def q0t:=ofL [71777141280145646,1148434260482330336,1081125598614580736,4187008730587151,255]
def q0u:=ofL [49258851080274090,788141617284385440,1081050830481697280,2990718604451850,175]
def q0v:=ofL [1075797364996702208,1071856775451377678,1008807342726185198,16419123105518,61166]
def q0w:=ofL [262705969688302,4203295515012832,67252728240205312,1076043651843284992]
def q0x:=ofL [4222124651642880,67553994426286080,1080863910820577280,4026531840,15]
def q0y:=ofL [1130309681561971370,791132335888837290,1128902328152926895,768614681344125690,44975]
def q0z:=ofL [1072136953616465632,1013290193367592463,71742029385621758,1147872470169948142,65248]
def q0A:=ofL [1152921500311808704,1152921435886234639,1152920405077049599,1152903912130088959,65535]
def q0B:=ofL [1152921504606846975,1152921504606846975,4095]
def q0C:=ofL [18300341342965825,18300341342965825,65]
def q0D:=ofL [49258872555110574,788141960881769184,1081056328039837184,3078679534690314,175]
def q0E:=ofL [1152921504606846924,1152921504606846159,1152921504606833919,1152921504606638079,65535]
def q0F:=ofL [1148136356987207424,1076359142692614159,1080845218585968895,1152622432879644670,65518]
def q0G:=ofL [1085102592571148810,67818912035676320,1085102592570821135,67818912030433520,3855]
def q0H:=ofL [936692646544395502,1152024289428164332,1138566061747924684,923234418864090319,52479]
def q0I:=ofL [4222189076152330,67555025218437280,1080880403494996480,263886817239040,15]
def q0J:=ofL [1152640033925099246,1148417973698883311,1080865010079428351,17592168148991,65535]
def q0K:=ofL [1076060070966329344,1076060070965411854,1076060070950732014,1076060070715854574,61166]
def q0L:=ofL [61166,978656,15658496,250535936]
def q0M:=ofL [1152641129141698764,1148435497164475599,1081145385528904959,4503599359774719,65535]
def q0N:=ofL [16711884,267390144,4278242304,68451876864]
def q0O:=ofL [768614337836216046,768614359310986986,768614702907322026,768620200448682666,43690]
def q0P:=ofL [936692646544395468,1152024289428163788,1138566061747915980,923234418863951055,52479]
def q0Q:=ofL [1152921500294883840,1152921504606846959,1152920400744284415,1152921504606842879,65535]
def q0R:=ofL [1152921504606846975,1152921504606846975,8589934591]
def q0S:=ofL [18049651735527937,144397213884223496,16810048]
def q0T:=ofL [1152640007868907520,1152921504606846959,1152921504606846719,1152921504606846975,65535]
def q0U:=ofL [1152921504606846975,1152921504606846975,4294967295]
def q0V:=ofL [72340172838076673,4521260802379792,16843009]
def q0W:=ofL [0,0,1152921504606846720,1152921504606846975,65535]

def sb0_T:Nat:=q0a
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
def sb0_d_3:=[[q0,q1,q2]]
set_option maxHeartbeats 0 in
theorem sb0_l_3:LevelN true sb0_T 3 sb0_d_3:=levelStep_fast (nl:=0) (nx:=sb0_x_2) (decHints sb0_P 0 []) sb0_cfg sb0_l_2 sb0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb0_low : LowN true sb0_R sb0_T 4 :=
  lowSearch sb0_B sb0_l_3 (by decide +kernel)
def sb1_T:Nat:=q0b
def sb1_R:List Nat:=[0,1,2,3]
def sb1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem sb1_B:baseOK sb1_T sb1_R sb1_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb1_s_0:SliceProp true sb1_R sb1_T (qc,4,[1,2,3],false):=mkSlice (w:=0) sb1_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb1_s_1:SliceProp true sb1_R sb1_T (qp,4,[0,2,3],false):=mkSlice (w:=0) sb1_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb1_s_2:SliceProp true sb1_R sb1_T (qv,4,[0,1,3],false):=mkSlice (w:=0) sb1_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb1_s_3:SliceProp true sb1_R sb1_T (qw,4,[0,1,2],false):=mkSlice (w:=0) sb1_B sb0_B sb0_low (by decide +kernel)
def sb1_Z:List SliceD:=[(qc,4,[1,2,3],false),(qp,4,[0,2,3],false),(qv,4,[0,1,3],false),(qw,4,[0,1,2],false)]
theorem sb1_hZ:∀ s ∈ sb1_Z,SliceProp true sb1_R sb1_T s:=by
 intro s hs
 unfold sb1_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb1_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb1_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb1_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb1_s_3
 exact absurd hs (by simp)
def sb1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def sb1_t:Tabs:=(sb1_C.map (mkCut true sb1_Z),[],[[],[13],[7],[7,8],[8,7],[8],[0,1],[1,0],[1,2,0],[1,8],[2,1,0],[2,0]],[3,5,6,9,10,12],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem sb1_tp:TabsP true sb1_R sb1_T sb1_t:=mkTabsP (cutsGood sb1_hZ (by decide +kernel)) (by decide +kernel)
def sb1_d_0:List (List Nat):=[]
theorem sb1_l_0:LevelN true sb1_T 0 sb1_d_0:=LevelN_nil true sb1_T 0
def sb1_C16:=toC16 sb1_t.cuts
def sb1_K16:=toC16 (sb1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb1_cfg:DagCfg true sb1_R sb1_T sb1_E sb1_t 4 4 15 6 4 q0d q0c sb1_C16 sb1_K16:=mkDagCfg sb1_B sb1_tp (by decide +kernel)
def sb1_P:List (List Nat):=[[0,1,2,3,16,5,6,34,37,19,9,8,4,7,11,12],[13]]
def sb1_d_1:List (List Nat):=[]
theorem sb1_l_1:LevelN true sb1_T 1 sb1_d_1:=LevelN_nil true sb1_T 1
def sb1_d_2:List (List Nat):=[]
theorem sb1_l_2:LevelN true sb1_T 2 sb1_d_2:=LevelN_nil true sb1_T 2
def sb1_x_2:=toC16 sb1_d_2
theorem sb1_n_2:0=sb1_d_2.length:=rfl
def sb1_d_3:=[[q0,q0e,qh,qx],[q0f,q0,q1,q2]]
set_option maxHeartbeats 0 in
theorem sb1_l_3:LevelN true sb1_T 3 sb1_d_3:=levelStep_fast (nl:=0) (nx:=sb1_x_2) (decHints sb1_P 3 [274]) sb1_cfg sb1_l_2 sb1_n_2 rfl (by decide +kernel)
def sb1_x_3:=toC16 sb1_d_3
theorem sb1_n_3:2=sb1_d_3.length:=rfl
def sb1_d_4:=[[q0,q1,q2,q0g,qh],[q0,q1,q2,q0h,q5],[q0i,q0,q1,q2,q5]]
set_option maxHeartbeats 0 in
theorem sb1_l_4:LevelN true sb1_T 4 sb1_d_4:=levelStep_fast (nl:=2) (nx:=sb1_x_3) (decHints sb1_P 6 [5439748]) sb1_cfg sb1_l_3 sb1_n_3 rfl (by decide +kernel)
def sb1_x_4:=toC16 sb1_d_4
theorem sb1_n_4:3=sb1_d_4.length:=rfl
def sb1_d_5:=[[q0,q1,qe,q2,q5]]
set_option maxHeartbeats 0 in
theorem sb1_l_5:LevelN true sb1_T 5 sb1_d_5:=levelStep_fast (nl:=3) (nx:=sb1_x_4) (decHints sb1_P 23 [1807069384960643552,14507256402]) sb1_cfg sb1_l_4 sb1_n_4 rfl (by decide +kernel)
def sb1_x_5:=toC16 sb1_d_5
theorem sb1_n_5:1=sb1_d_5.length:=rfl
def sb1_d_6:=[[q0,q1,q2,q5]]
set_option maxHeartbeats 0 in
theorem sb1_l_6:LevelN true sb1_T 6 sb1_d_6:=levelStep_fast (nl:=1) (nx:=sb1_x_5) (decHints sb1_P 24 [12767752231286014384,885872191541779]) sb1_cfg sb1_l_5 sb1_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb1_low : LowN true sb1_R sb1_T 7 :=
  lowSearch sb1_B sb1_l_6 (by decide +kernel)
def sb2_T:Nat:=q0j
def sb2_R:List Nat:=[0,1,2,3,4]
def sb2_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem sb2_B:baseOK sb2_T sb2_R sb2_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb2_s_0:SliceProp true sb2_R sb2_T (qc,7,[1,2,3,4],false):=mkSlice (w:=0) sb2_B sb1_B sb1_low (by decide +kernel)
def sb2_Z:List SliceD:=[(qc,7,[1,2,3,4],false)]
theorem sb2_hZ:∀ s ∈ sb2_Z,SliceProp true sb2_R sb2_T s:=by
 intro s hs
 unfold sb2_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb2_s_0
 exact absurd hs (by simp)
def sb2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb2_t:Tabs:=(sb2_C.map (mkCut true sb2_Z),[],[],[6,7,9,10,12,17,18,20,24],[1,2,3,4,5,8,16])
set_option maxHeartbeats 0 in
theorem sb2_tp:TabsP true sb2_R sb2_T sb2_t:=mkTabsP (cutsGood sb2_hZ (by decide +kernel)) (by decide +kernel)
def sb2_d_0:List (List Nat):=[]
theorem sb2_l_0:LevelN true sb2_T 0 sb2_d_0:=LevelN_nil true sb2_T 0
def sb2_C16:=toC16 sb2_t.cuts
def sb2_K16:=toC16 (sb2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb2_cfg:DagCfg true sb2_R sb2_T sb2_E sb2_t 1 1 127 9 7 q0l q0k sb2_C16 sb2_K16:=mkDagCfg sb2_B sb2_tp (by decide +kernel)
def sb2_P:List (List Nat):=[[0]]
def sb2_d_1:List (List Nat):=[]
theorem sb2_l_1:LevelN true sb2_T 1 sb2_d_1:=LevelN_nil true sb2_T 1
def sb2_d_2:List (List Nat):=[]
theorem sb2_l_2:LevelN true sb2_T 2 sb2_d_2:=LevelN_nil true sb2_T 2
def sb2_d_3:List (List Nat):=[]
theorem sb2_l_3:LevelN true sb2_T 3 sb2_d_3:=LevelN_nil true sb2_T 3
def sb2_d_4:List (List Nat):=[]
theorem sb2_l_4:LevelN true sb2_T 4 sb2_d_4:=LevelN_nil true sb2_T 4
def sb2_d_5:List (List Nat):=[]
theorem sb2_l_5:LevelN true sb2_T 5 sb2_d_5:=LevelN_nil true sb2_T 5
def sb2_d_6:List (List Nat):=[]
theorem sb2_l_6:LevelN true sb2_T 6 sb2_d_6:=LevelN_nil true sb2_T 6
def sb2_x_6:=toC16 sb2_d_6
theorem sb2_n_6:0=sb2_d_6.length:=rfl
def sb2_d_7:=[[q0,q1,q2,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb2_l_7:LevelN true sb2_T 7 sb2_d_7:=levelStep_fast (nl:=0) (nx:=sb2_x_6) (decHints sb2_P 2 [110560]) sb2_cfg sb2_l_6 sb2_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb2_low : LowN true sb2_R sb2_T 8 :=
  lowSearch sb2_B sb2_l_7 (by decide +kernel)
def sb3_T:Nat:=q0m
def sb3_R:List Nat:=[0,1,2,3]
def sb3_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem sb3_B:baseOK sb3_T sb3_R sb3_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb3_s_0:SliceProp true sb3_R sb3_T (qc,4,[1,2,3],false):=mkSlice (w:=0) sb3_B sb0_B sb0_low (by decide +kernel)
def sb3_Z:List SliceD:=[(qc,4,[1,2,3],false)]
theorem sb3_hZ:∀ s ∈ sb3_Z,SliceProp true sb3_R sb3_T s:=by
 intro s hs
 unfold sb3_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb3_s_0
 exact absurd hs (by simp)
def sb3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb3_t:Tabs:=(sb3_C.map (mkCut true sb3_Z),[],[],[6,7,9,10,12],[1,2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem sb3_tp:TabsP true sb3_R sb3_T sb3_t:=mkTabsP (cutsGood sb3_hZ (by decide +kernel)) (by decide +kernel)
def sb3_d_0:List (List Nat):=[]
theorem sb3_l_0:LevelN true sb3_T 0 sb3_d_0:=LevelN_nil true sb3_T 0
def sb3_C16:=toC16 sb3_t.cuts
def sb3_K16:=toC16 (sb3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb3_cfg:DagCfg true sb3_R sb3_T sb3_E sb3_t 1 1 63 5 6 q0o q0n sb3_C16 sb3_K16:=mkDagCfg sb3_B sb3_tp (by decide +kernel)
def sb3_P:List (List Nat):=[[0]]
def sb3_d_1:List (List Nat):=[]
theorem sb3_l_1:LevelN true sb3_T 1 sb3_d_1:=LevelN_nil true sb3_T 1
def sb3_d_2:List (List Nat):=[]
theorem sb3_l_2:LevelN true sb3_T 2 sb3_d_2:=LevelN_nil true sb3_T 2
def sb3_d_3:List (List Nat):=[]
theorem sb3_l_3:LevelN true sb3_T 3 sb3_d_3:=LevelN_nil true sb3_T 3
def sb3_x_3:=toC16 sb3_d_3
theorem sb3_n_3:0=sb3_d_3.length:=rfl
def sb3_d_4:=[[q0,q1,q2,q5]]
set_option maxHeartbeats 0 in
theorem sb3_l_4:LevelN true sb3_T 4 sb3_d_4:=levelStep_fast (nl:=0) (nx:=sb3_x_3) (decHints sb3_P 2 [992]) sb3_cfg sb3_l_3 sb3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb3_low : LowN true sb3_R sb3_T 5 :=
  lowSearch sb3_B sb3_l_4 (by decide +kernel)
def sb4_T:Nat:=q0p
def sb4_R:List Nat:=[0,1,2,3,4]
def sb4_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem sb4_B:baseOK sb4_T sb4_R sb4_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb4_s_0:SliceProp true sb4_R sb4_T (qp,5,[2,0,3,4],false):=mkSlice (w:=0) sb4_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb4_s_1:SliceProp true sb4_R sb4_T (qc,5,[3,1,2,4],false):=mkSlice (w:=0) sb4_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb4_s_2:SliceProp true sb4_R sb4_T (qv,5,[1,0,3,4],false):=mkSlice (w:=0) sb4_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb4_s_3:SliceProp true sb4_R sb4_T (qE,4,[1,2,4],false):=mkSlice (w:=0) sb4_B sb0_B sb0_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb4_s_4:SliceProp true sb4_R sb4_T (qw,5,[0,1,2,4],false):=mkSlice (w:=0) sb4_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb4_s_5:SliceProp true sb4_R sb4_T (qF,4,[0,3,4],false):=mkSlice (w:=0) sb4_B sb0_B sb0_low (by decide +kernel)
def sb4_Z:List SliceD:=[(qp,5,[2,0,3,4],false),(qc,5,[3,1,2,4],false),(qv,5,[1,0,3,4],false),(qE,4,[1,2,4],false),(qw,5,[0,1,2,4],false),(qF,4,[0,3,4],false)]
theorem sb4_hZ:∀ s ∈ sb4_Z,SliceProp true sb4_R sb4_T s:=by
 intro s hs
 unfold sb4_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb4_s_0
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb4_s_1
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb4_s_2
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb4_s_3
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb4_s_4
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb4_s_5
 exact absurd hs (by simp)
def sb4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def sb4_t:Tabs:=(sb4_C.map (mkCut true sb4_Z),[],[[],[0,13],[2],[0,2,1],[7],[1,8],[1,2,0],[2,7]],[6,7,9,11,13,14,17,18,19,20,21,24,26,28],[1,2,3,4,5,8,10,12,16])
set_option maxHeartbeats 0 in
theorem sb4_tp:TabsP true sb4_R sb4_T sb4_t:=mkTabsP (cutsGood sb4_hZ (by decide +kernel)) (by decide +kernel)
def sb4_d_0:List (List Nat):=[]
theorem sb4_l_0:LevelN true sb4_T 0 sb4_d_0:=LevelN_nil true sb4_T 0
def sb4_C16:=toC16 sb4_t.cuts
def sb4_K16:=toC16 (sb4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb4_cfg:DagCfg true sb4_R sb4_T sb4_E sb4_t 6 6 511 14 9 q0r q0q sb4_C16 sb4_K16:=mkDagCfg sb4_B sb4_tp (by decide +kernel)
def sb4_P:List (List Nat):=[[0,1,4,3,2,5,8,10,7,11,9,6,26,31,13,14],[36,60,76,42,48,22,25,50,45,18,24,17,21,16]]
def sb4_d_1:List (List Nat):=[]
theorem sb4_l_1:LevelN true sb4_T 1 sb4_d_1:=LevelN_nil true sb4_T 1
def sb4_d_2:List (List Nat):=[]
theorem sb4_l_2:LevelN true sb4_T 2 sb4_d_2:=LevelN_nil true sb4_T 2
def sb4_d_3:List (List Nat):=[]
theorem sb4_l_3:LevelN true sb4_T 3 sb4_d_3:=LevelN_nil true sb4_T 3
def sb4_x_3:=toC16 sb4_d_3
theorem sb4_n_3:0=sb4_d_3.length:=rfl
def sb4_d_4:=[[q0,q1,q2,q0s,q3],[q0t,q0,q1,q2,q3],[q0u,q0,q1,q2,q3]]
set_option maxHeartbeats 0 in
theorem sb4_l_4:LevelN true sb4_T 4 sb4_d_4:=levelStep_fast (nl:=0) (nx:=sb4_x_3) (decHints sb4_P 0 []) sb4_cfg sb4_l_3 sb4_n_3 rfl (by decide +kernel)
def sb4_x_4:=toC16 sb4_d_4
theorem sb4_n_4:3=sb4_d_4.length:=rfl
def sb4_d_5:=[[q0,q1,q2,qh,q3,qa],[q0,q1,q0v,q2,q5,q3],[q0,q1,q2,q5,q3,qf],[q0w,q0,q1,q2,q5,q3],[q0x,q0,q1,q2,q5,q3],[qK,q0,q1,q2,q3,qa],[qB,q0,q1,q2,q5,q3],[qL,q0,q1,q2,q3,qb],[qL,q0,q1,q2,q3],[q0,q0y,q1,q2,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb4_l_5:LevelN true sb4_T 5 sb4_d_5:=levelStep_fast (nl:=3) (nx:=sb4_x_4) (decHints sb4_P 17 [2524310755751890947,98]) sb4_cfg sb4_l_4 sb4_n_4 rfl (by decide +kernel)
def sb4_x_5:=toC16 sb4_d_5
theorem sb4_n_5:10=sb4_d_5.length:=rfl
def sb4_d_6:=[[q0,q1,qe,q2,q5,q3],[q0,q1,q2,q5,q3,qb],[qK,q0,q1,q2,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb4_l_6:LevelN true sb4_T 6 sb4_d_6:=levelStep_fast (nl:=10) (nx:=sb4_x_5) (decHints sb4_P 84 [72368966634307840,7503896677473169461,1347105366194894522,2538539919009144875,86431598462051107,3683426933833518011,141603]) sb4_cfg sb4_l_5 sb4_n_5 rfl (by decide +kernel)
def sb4_x_6:=toC16 sb4_d_6
theorem sb4_n_6:3=sb4_d_6.length:=rfl
def sb4_d_7:=[[q0,q1,q2,q5,q3]]
set_option maxHeartbeats 0 in
theorem sb4_l_7:LevelN true sb4_T 7 sb4_d_7:=levelStep_fast (nl:=3) (nx:=sb4_x_6) (decHints sb4_P 40 [9304772464310489264,13866619515150075057,7078296606078147648]) sb4_cfg sb4_l_6 sb4_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb4_low : LowN true sb4_R sb4_T 8 :=
  lowSearch sb4_B sb4_l_7 (by decide +kernel)
def sb5_T:Nat:=q0z
def sb5_R:List Nat:=[0,1,2,3]
def sb5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem sb5_B:baseOK sb5_T sb5_R sb5_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb5_s_0:SliceProp true sb5_R sb5_T (qc,4,[1,2,3],false):=mkSlice (w:=0) sb5_B sb0_B sb0_low (by decide +kernel)
def sb5_Z:List SliceD:=[(qc,4,[1,2,3],false)]
theorem sb5_hZ:∀ s ∈ sb5_Z,SliceProp true sb5_R sb5_T s:=by
 intro s hs
 unfold sb5_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb5_s_0
 exact absurd hs (by simp)
def sb5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb5_t:Tabs:=(sb5_C.map (mkCut true sb5_Z),[],[],[5,6,9,10,12],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem sb5_tp:TabsP true sb5_R sb5_T sb5_t:=mkTabsP (cutsGood sb5_hZ (by decide +kernel)) (by decide +kernel)
def sb5_d_0:List (List Nat):=[]
theorem sb5_l_0:LevelN true sb5_T 0 sb5_d_0:=LevelN_nil true sb5_T 0
def sb5_C16:=toC16 sb5_t.cuts
def sb5_K16:=toC16 (sb5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb5_cfg:DagCfg true sb5_R sb5_T sb5_E sb5_t 1 1 15 5 4 69905 1048575 sb5_C16 sb5_K16:=mkDagCfg sb5_B sb5_tp (by decide +kernel)
def sb5_P:List (List Nat):=[[0]]
def sb5_d_1:List (List Nat):=[]
theorem sb5_l_1:LevelN true sb5_T 1 sb5_d_1:=LevelN_nil true sb5_T 1
def sb5_d_2:List (List Nat):=[]
theorem sb5_l_2:LevelN true sb5_T 2 sb5_d_2:=LevelN_nil true sb5_T 2
def sb5_d_3:List (List Nat):=[]
theorem sb5_l_3:LevelN true sb5_T 3 sb5_d_3:=LevelN_nil true sb5_T 3
def sb5_x_3:=toC16 sb5_d_3
theorem sb5_n_3:0=sb5_d_3.length:=rfl
def sb5_d_4:=[[q0,q1,q2,q5]]
set_option maxHeartbeats 0 in
theorem sb5_l_4:LevelN true sb5_T 4 sb5_d_4:=levelStep_fast (nl:=0) (nx:=sb5_x_3) (decHints sb5_P 2 [736]) sb5_cfg sb5_l_3 sb5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb5_low : LowN true sb5_R sb5_T 5 :=
  lowSearch sb5_B sb5_l_4 (by decide +kernel)
def sb6_T:Nat:=q0A
def sb6_R:List Nat:=[0,1,2,3,4,5]
def sb6_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem sb6_B:baseOK sb6_T sb6_R sb6_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb6_s_0:SliceProp true sb6_R sb6_T (qc,8,[3,1,2,4,5],false):=mkSlice (w:=0) sb6_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_1:SliceProp true sb6_R sb6_T (qp,8,[2,0,3,4,5],false):=mkSlice (w:=0) sb6_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_2:SliceProp true sb6_R sb6_T (qv,8,[1,0,3,4,5],false):=mkSlice (w:=0) sb6_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_3:SliceProp true sb6_R sb6_T (qE,7,[1,2,4,5],false):=mkSlice (w:=0) sb6_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_4:SliceProp true sb6_R sb6_T (qw,8,[0,1,2,4,5],false):=mkSlice (w:=0) sb6_B sb2_B sb2_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_5:SliceProp true sb6_R sb6_T (qM,8,[0,1,2,3,5],false):=mkSlice (w:=0) sb6_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_6:SliceProp true sb6_R sb6_T (qN,8,[0,1,2,3,4],false):=mkSlice (w:=0) sb6_B sb4_B sb4_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_7:SliceProp true sb6_R sb6_T (qF,7,[0,3,4,5],false):=mkSlice (w:=0) sb6_B sb1_B sb1_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_8:SliceProp true sb6_R sb6_T (qO,5,[2,3,4,5],false):=mkSlice (w:=0) sb6_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_9:SliceProp true sb6_R sb6_T (qP,5,[3,1,2,5],false):=mkSlice (w:=0) sb6_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_10:SliceProp true sb6_R sb6_T (qQ,5,[0,1,2,5],false):=mkSlice (w:=0) sb6_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_11:SliceProp true sb6_R sb6_T (qR,5,[0,2,4,5],false):=mkSlice (w:=0) sb6_B sb5_B sb5_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_12:SliceProp true sb6_R sb6_T (qS,5,[2,0,3,5],false):=mkSlice (w:=0) sb6_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_13:SliceProp true sb6_R sb6_T (qT,5,[1,0,3,5],false):=mkSlice (w:=0) sb6_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_14:SliceProp true sb6_R sb6_T (qU,5,[0,1,2,4],false):=mkSlice (w:=0) sb6_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_15:SliceProp true sb6_R sb6_T (qV,5,[2,0,3,4],false):=mkSlice (w:=0) sb6_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_16:SliceProp true sb6_R sb6_T (qW,5,[3,1,2,4],false):=mkSlice (w:=0) sb6_B sb3_B sb3_low (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_s_17:SliceProp true sb6_R sb6_T (qX,5,[0,1,4,5],false):=mkSlice (w:=0) sb6_B sb5_B sb5_low (by decide +kernel)
def sb6_Z:List SliceD:=[(qc,8,[3,1,2,4,5],false),(qp,8,[2,0,3,4,5],false),(qv,8,[1,0,3,4,5],false),(qE,7,[1,2,4,5],false),(qw,8,[0,1,2,4,5],false),(qM,8,[0,1,2,3,5],false),(qN,8,[0,1,2,3,4],false),(qF,7,[0,3,4,5],false),(qO,5,[2,3,4,5],false),(qP,5,[3,1,2,5],false),(qQ,5,[0,1,2,5],false),(qR,5,[0,2,4,5],false),(qS,5,[2,0,3,5],false),(qT,5,[1,0,3,5],false),(qU,5,[0,1,2,4],false),(qV,5,[2,0,3,4],false),(qW,5,[3,1,2,4],false),(qX,5,[0,1,4,5],false)]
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
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_6
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_7
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_8
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_9
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_10
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_11
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_12
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_13
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_14
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_15
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_16
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb6_s_17
 exact absurd hs (by simp)
def sb6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(5,[(1,0,1)]),(8,[]),(6,[(1,0,1)]),(7,[(1,0,2)]),(9,[]),(6,[(1,0,4)]),(3,[(1,2,3)]),(7,[(1,2,3)]),(2,[(1,0,2),(1,2,3)]),(1,[(1,2,3)]),(5,[(1,1,3)]),(10,[]),(7,[(1,1,2)]),(11,[]),(6,[(1,3,4),(1,1,3)]),(3,[(1,0,2)]),(12,[]),(7,[(1,0,2),(2,4,3)]),(3,[(1,0,2),(2,0,3)]),(6,[(1,0,1),(1,5,4)]),(0,[(1,1,3)]),(7,[(2,0,3)]),(3,[(2,0,3)]),(5,[(1,0,1),(2,5,4)]),(3,[(1,1,2),(1,2,3)]),(7,[(1,1,3),(1,2,3)]),(13,[]),(7,[(1,1,3),(1,1,2)]),(5,[(1,3,4)]),(6,[(1,3,4)]),(14,[]),(6,[(1,0,4),(1,0,1)]),(7,[(3,1,2)]),(7,[(1,2,3),(3,1,2)]),(3,[(1,0,3)]),(5,[(1,1,4)]),(15,[]),(5,[(1,0,4)]),(7,[(1,0,3),(1,2,3)]),(16,[]),(5,[(3,0,4)]),(7,[(1,0,2),(1,4,3)]),(1,[(1,1,3),(2,5,4)]),(3,[(2,2,3)]),(5,[(3,3,4)]),(6,[(3,3,4)]),(7,[(1,2,3),(2,4,1)]),(3,[(1,1,2)]),(7,[(1,1,3)]),(5,[(1,3,4),(1,2,3)]),(17,[]),(6,[(1,2,3),(1,2,4)]),(5,[(1,1,3),(1,5,4)]),(5,[(0,1,4)]),(0,[(1,1,3),(1,1,4)]),(6,[(1,0,1),(1,1,4)]),(5,[(1,1,3),(1,3,4)]),(5,[(1,1,3),(3,5,4)]),(2,[(1,0,2),(1,2,3),(1,6,4)]),(1,[(1,2,3),(1,5,4)]),(7,[(1,1,2),(1,4,3)]),(5,[(1,0,1),(1,5,4)]),(1,[(1,3,4),(2,5,1)]),(0,[(1,3,4),(2,5,1)]),(3,[(1,0,3),(1,2,3)]),(0,[(1,1,3),(1,5,4)]),(3,[(1,0,2),(1,4,3)]),(3,[(1,0,2),(2,4,3)]),(7,[(2,0,3),(1,4,2)]),(3,[(2,0,3),(1,4,2)]),(5,[(1,0,1),(0,5,4)]),(6,[(1,0,1),(2,5,4)]),(4,[(1,2,3),(1,5,4)]),(3,[(1,2,3),(2,4,1)]),(5,[(1,2,3),(3,5,4)]),(0,[(1,0,2),(1,3,4),(3,5,6)]),(6,[(1,2,3),(3,5,4)]),(3,[(1,0,3),(1,0,2)]),(6,[(1,1,4),(2,5,3)]),(7,[(1,1,3),(1,2,3),(1,1,2)]),(5,[(1,1,4),(2,5,0)]),(0,[(1,1,4),(2,5,3)]),(7,[(3,1,3),(1,4,2)]),(3,[(1,2,3),(1,0,2)]),(1,[(1,1,3),(1,3,4)]),(7,[(1,0,2),(1,2,3)]),(6,[(1,1,3),(1,5,4)]),(5,[(3,3,4),(1,3,4)]),(16,[(3,0,3)]),(6,[(1,0,4),(2,5,3)]),(9,[(3,0,3)]),(5,[(1,0,4),(2,5,3)]),(1,[(1,1,3),(1,5,4),(3,2,6)]),(7,[(1,0,2),(1,4,3),(3,1,5)]),(5,[(1,1,4),(2,5,3)]),(7,[(2,2,3),(1,4,0)]),(5,[(3,2,4),(1,5,0)]),(6,[(3,2,4),(1,5,0)]),(0,[(1,0,2),(1,2,4),(1,3,4)]),(0,[(1,0,2),(1,2,3),(1,6,4)]),(0,[(1,0,1),(1,3,4),(0,5,6)]),(4,[(1,3,4),(2,5,1)]),(5,[(1,1,0),(0,5,4),(1,6,3)]),(5,[(1,1,0),(1,5,4),(3,3,6)]),(3,[(1,0,3),(1,2,3),(1,0,2)]),(5,[(3,2,4),(1,5,0),(2,6,3)]),(6,[(3,2,4),(1,5,0),(2,6,3)]),(0,[(1,0,2),(1,3,4),(0,5,6),(1,2,4)]),(2,[(1,0,1),(1,3,4),(0,5,6)]),(1,[(1,0,1),(1,3,4),(0,5,6),(1,2,7)]),(0,[(1,3,4),(2,5,0),(0,3,4),(1,7,2)]),(2,[(1,2,4),(1,0,2),(1,3,4),(0,6,7)]),(0,[(1,2,0),(1,2,4),(1,4,3),(0,5,7),(1,1,8)])]
def sb6_t:Tabs:=(sb6_C.map (mkCut true sb6_Z),[(45,5,5,45,5,45),(36,4,4,36,4,36),(25,1,1,25,1,25),(9,1,1,9,1,9),(11,1,1,11,1,11),(34,0,0,34,0,34),(40,8,8,40,8,40),(48,0,0,48,0,48),(33,0,0,33,0,33),(42,2,2,42,2,42),(48,8,8,48,8,48)],[[],[7],[0,13],[2],[0,2,1],[22],[2,22],[1,8],[0,2,1,22],[7,22],[1,2,0],[0,13,22],[1,2,0,22],[2,7],[1,8,22]],[7,9,11,13,14,17,18,19,20,21,24,26,28,33,34,35,36,37,40,42,44,48],[3,5,10,12,16,32])
set_option maxHeartbeats 0 in
theorem sb6_tp:TabsP true sb6_R sb6_T sb6_t:=mkTabsP (cutsGood sb6_hZ (by decide +kernel)) (by decide +kernel)
def sb6_d_0:List (List Nat):=[]
theorem sb6_l_0:LevelN true sb6_T 0 sb6_d_0:=LevelN_nil true sb6_T 0
def sb6_C16:=toC16 sb6_t.cuts
def sb6_K16:=toC16 (sb6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb6_cfg:DagCfg true sb6_R sb6_T sb6_E sb6_t 121 132 63 22 6 q0C q0B sb6_C16 sb6_K16:=mkDagCfg sb6_B sb6_tp (by decide +kernel)
def sb6_P:List (List Nat):=[[14,9,12,19,5,32,0,3,6,24,4,8,1,38,2,11],[49,21,54,44,33,10,72,26,23,42,15,101,17,25,46,34],[74,99,50,39,7,22,27,18,47,87,100,13,35,97,51,29],[81,16,31,142,60,20,36,45,134,146,68,96,98,55,56,75],[151,121,69,28,52,143,162,163,58,133,41,145,57,64,122,144],[40,86,92,93,53,139,141,135,152,132,150,83,123,166,148,167],[153,112,168,147,171,206,90,91,43,170,164,190,260,154,59,138],[201,67,70,136,76,77,156,324,157,82,85,95,175,176,140,181],[183,185,103,187,177,189,193,30,37,180,165,128,126,125,137,303],[278,172,211,113,194,445,65,66,456,321,397,400,127,217,386,158],[283,159,84,160,225,532,566,419,296,233,481,149,301,178,365,392],[124,184,364,248,247,589,427,188,173,179,174,104,313,345,451,630],[454,322,336,196,408,362,369,214,191,221,119,120,115,116,117,118],[131,106,129,107,108,109,275,262,110,111,114,878,880,61,62,63],[385,443,326,575,328,577,319,381,71,271,258,383,458,335,274,73],[338,277,461,695,199,510,342,634,404,281,78,282,79,80,821,263],[268,449,781,596,470,1030,412,222,693,782,718,197,906,288,661,476],[88,293,89,285,537,543,413,631,94,420,571]]
def sb6_d_1:List (List Nat):=[]
theorem sb6_l_1:LevelN true sb6_T 1 sb6_d_1:=LevelN_nil true sb6_T 1
def sb6_d_2:List (List Nat):=[]
theorem sb6_l_2:LevelN true sb6_T 2 sb6_d_2:=LevelN_nil true sb6_T 2
def sb6_d_3:List (List Nat):=[]
theorem sb6_l_3:LevelN true sb6_T 3 sb6_d_3:=LevelN_nil true sb6_T 3
def sb6_x_3:=toC16 sb6_d_3
theorem sb6_n_3:0=sb6_d_3.length:=rfl
def sb6_d_4:=[[q0,qH,qu,q7,q6],[q0,qH,q3,q7,qy],[q0,qH,q3,ql,qd]]
set_option maxHeartbeats 0 in
theorem sb6_l_4:LevelN true sb6_T 4 sb6_d_4:=levelStep_fast (nl:=0) (nx:=sb6_x_3) (decHints sb6_P 2 [655247]) sb6_cfg sb6_l_3 sb6_n_3 rfl (by decide +kernel)
def sb6_x_4:=toC16 sb6_d_4
theorem sb6_n_4:3=sb6_d_4.length:=rfl
def sb6_d_5:=[[q0,q1,qY,qu,q7,q6],[qq,q0,q1,qu,q7,q6],[q0,q1,qY,q3,ql,qd],[q0,qZ,q5,q3,ql,q6],[q0,q1,q00,q3,ql,q6],[qj,q01,q0,q1,q3,q4],[q0,qZ,q5,q3,q4,qy],[q0,q1,q00,q3,q4,qy],[q8,q0,q1,qu,ql,q6],[qz,q0,q1,q3,ql,q6],[qz,q0,q1,q3,q4,qy],[q8,q01,q0,q1,q3,q4],[q0D,qI,q0,q1,q3,q4],[q8,qI,q0,q1,q3,q4]]
set_option maxHeartbeats 0 in
theorem sb6_l_5:LevelN true sb6_T 5 sb6_d_5:=levelStep_fast (nl:=3) (nx:=sb6_x_4) (decHints sb6_P 17 [2296019947096244047,17930254812965740799,885506670057107241]) sb6_cfg sb6_l_4 sb6_n_4 rfl (by decide +kernel)
def sb6_x_5:=toC16 sb6_d_5
theorem sb6_n_5:14=sb6_d_5.length:=rfl
def sb6_d_6:=[[q0,q1,qx,qu,q7,q6],[q0,q1,q2,qh,qa,qG,q6],[qi,q0,qe,q2,q5,q3,qn],[q0,q1,q2,qa,qG,q6],[qi,q0,q2,q5,q3,qf,qn],[q0,q1,qx,q3,ql,q6,qd],[q0,q1,q2,q02,q3,q7,q6],[qq,q0,q1,q2,q3,q7,q6],[q8,q1,qe,q2,q3,qb,q4],[qk,q0,q2,qh,q3,qr,q4],[q8,q1,qe,q2,q3,q4,qg],[qk,q0,q2,qh,q3,q4,qt],[qq,q0,q1,q2,q3,q4,qd],[q0,q1,q2,q5,qf,qA,q6],[qi,q0,q1,q2,q5,q3,qA],[qj,q0,q1,qe,q2,q3,q4],[qi,q0,q1,q2,q5,qf,q6],[qk,q0,q1,q2,q3,qC,q4],[qj,q0,q1,q2,q3,qf,q4],[qi,q0,q1,q2,q5,q3,qo],[qk,q0,q1,q2,q3,q4,q0E],[qj,q0,q1,q2,q3,q4,qo],[qj,q0,q1,q2,q3,q4],[q0,q1,qx,q3,q4,qy,qd],[q0,q1,q2,q02,q3,q4,qd],[q0,q1,q2,q0F,q3,q4,q6],[qj,q0,q1,q2,q3,q4,q6],[qq,q0,q1,q2,q03,q3,q4],[q0,q1,q2,qa,qC,q7,q6],[qi,q0,q2,q5,q3,qr,qn],[qB,q0,q2,q5,qn,q6],[q0,q1,q2,qa,q7,q6,qt],[q9,q0,q1,q5,qu,ql,q6],[q0,q1,q2,qr,qC,q7,q6],[qi,q0,q1,q2,q5,qb,q6],[q8,q0,q1,q2,q3,qf,q4],[qi,q0,q1,q2,q5,q3,qg],[qj,q0,q1,q2,q3,qr,q4],[qj,q0,q1,q2,q3,qb,q4],[q9,q0,q1,q2,qr,q7,q6],[q0,qD,q1,q5,q3,ql,q6],[qk,q0,q1,q2,q3,q7,q6],[q8,q0,q1,q2,q3,qn,q6],[q9,q04,q1,q2,q3,qa,q4],[q05,q8,q1,q2,q3,qb,q4],[q0,qD,q1,q5,q3,q4,qy],[q9,q04,q1,q2,q3,q4,qd],[qk,q0,q1,q2,q3,q4,qd],[qj,q0,q1,q2,q3,q4,qt],[q8,q0,q1,q2,q3,q4,qo],[qj,q0,q1,q2,q3,q4,qg],[q8,q0G,q0,q1,q2,q3,q4],[q05,q8,q1,q2,q3,q4,qg],[q8,q0,q1,q0H,q2,q3,q4],[q0I,q8,q0,q1,q2,q3,q4],[q8,q0,q1,q2,q3,q4,qt],[q9,qI,q0,q1,q5,q3,q4],[q9,q0,q1,q2,q03,q3,q4],[qz,q0,q1,q2,q3,q4,q6],[qz,q06,q0,q1,q2,q3,q4],[qz,q0,qD,q1,q2,q3,q4],[qz,q0,q1,q2,q3,q4]]
set_option maxHeartbeats 0 in
theorem sb6_l_6:LevelN true sb6_T 6 sb6_d_6:=levelStep_fast (nl:=14) (nx:=sb6_x_5) (decHints sb6_P 188 [15059509186245800421,6481439303170051599,17017743027949325419,1471347462379263006,18362232254367651487,13819292024782663427,10403139977759355831,428228417006139010,17350787103392658886,11092980836702134069,5042517842691298291,5980533782369139615,14754689784473442801,11092640085565991834,18358413033033872943,1099868733783116658,9813086261677364022,17725161135176272671,1366092314312766816,7751522626272257551,14200113573830201100,1086200253336282608,10197821676710753782,58440196314677450]) sb6_cfg sb6_l_5 sb6_n_5 rfl (by decide +kernel)
def sb6_x_6:=toC16 sb6_d_6
theorem sb6_n_6:62=sb6_d_6.length:=rfl
def sb6_d_7:=[[q0,q1,qx,q3,qu,q4,q7],[q0,q1,q2,qh,q3,qa,q4,qG],[q0,q1,q2,q3,qa,q4,qG],[q07,q0,q2,q5,q3,qr,q4],[q0,q1,q2,qh,q3,q7,q6],[q0,q1,q2,qh,q3,qa,q4,qd],[q0,q1,q2,qh,q3,q4,qd],[q08,q1,qe,q2,q5,q3,q4],[q0,q1,q2,q5,q3,qf,q4,qA],[q0,q1,qe,q2,q5,q3,qA,q6],[q0,q1,qe,q2,q5,q3,q4,qo],[qi,q0,q1,qe,q2,q5,q3,q4],[q0,q1,q2,q5,q3,qA,q6],[q0,q1,q2,q5,q3,qf,q4,qo],[q0,q1,q2,q5,q3,q4,qo],[qi,q0,q1,q2,q5,q3,qf,q4],[qi,q0,q1,q2,q5,q3,q4],[q0,q1,q2,q5,q3,q0J,q4],[q0,q1,q2,qh,q3,q4,q6,qd],[q0,q1,q0K,q2,q5,q3,q4,q6],[q0,q1,q2,q5,q3,q4,q6,qo],[q0L,q0,q1,q2,q5,q3,q4,q6],[qq,q0,q1,q2,q5,qx,q3,q4],[qq,q0,q1,q2,q5,q3,q4,q6],[qq,q0,q1,q2,q5,q3,q4],[q0,q1,q2,q3,qa,qC,q4,q7],[qB,q0,q2,q5,q3,q4,qn],[q0,q1,q2,qa,q7,q6],[q0,q1,q2,q3,qr,qC,q4,q7],[q0,q1,q2,q5,q3,qJ,qA,q6],[q0,q1,q2,q5,q3,qf,q4,qg],[q0,q1,q2,q5,q3,qb,q4,qo],[qi,q0,q1,q2,q5,q3,qb,q4],[q0,q1,q2,q5,q3,q0M,q4],[qB,q0,q1,q2,q5,q4,q6],[q0,q1,q2,q5,qb,qn,q6],[q0N,q0,q1,q2,q5,q3,q4,q7],[q9,q0,q1,q2,q3,q7,q6],[q0,q1,q2,q5,q3,qJ,q6,qt],[q9,q0,q1,q2,q5,q3,qn,q6],[q9,q0,q1,q2,q3,qa,q4,qd],[qk,q0,q1,q2,q5,q3,qr,q4],[q8,q0,q1,q2,q3,qb,q4,qg],[q8,q0,q1,q2,q3,qb,q4],[q9,q0,q1,q2,q3,q4,qd],[q0,q1,q2,q5,q3,q4,qg,qo],[qk,q0,q1,q2,q5,q3,q4,qt],[qk,q0,q1,q2,q5,q3,q4],[q8,q0,q1,q2,q3,q4,qg],[q8,q0,q1,q2,q3,q4],[q0,q0O,q1,q2,q5,q3,q4],[q9,q0,q1,q2,q3,q4,q6,qd],[q0,q1,q2,q5,q3,q4,qg,qt],[q9,q0,q1,q2,q5,q3,q4,qt],[qk,q0,q1,q2,q5,q3,q4,q6],[q8,q0,q1,q2,q3,q4,q6,qg],[q8,q0,q1,q2,q3,q4,q6],[q0,qD,q1,q2,q5,q3,q4,q6],[q9,q06,q0,q1,q2,q5,q3,q4],[q9,q0,q1,q0P,q2,q5,q3,q4],[q0,qD,q1,q2,q5,q3,q4],[qq,q9,q0,q1,q2,q5,q3,q4]]
set_option maxHeartbeats 0 in
theorem sb6_l_7:LevelN true sb6_T 7 sb6_d_7:=levelStep_fast (nl:=62) (nx:=sb6_x_6) (decHints sb6_P 1207 [1111099510491570703,18234981230621700339,17374659707909389264,3743405113658449715,3344814647022463820,4533871158352465423,7740313495193492893,17626326751466466461,12805623494889559066,1346316890037490897,13030269494932853679,4470298157316644028,11211133064970476443,7707041828874955675,7748480482687709727,12442367335610102847,2033567767415420842,17829885910753393503,2446051854841044890,18278687802681699500,3144341235427121950,2504302324457681707,14110560220623300215,1026024859690105895,6848569797829931506,10068632921180134077,797567107548957871,16931783351146594059,12647245825963361015,8141307132295175647,14680530513907400287,16414988301259206899,12329716990892698545,17496307719740866987,9588089758989404987,6582956830350072667,17704694343575777391,3412784906196311915,1517569570826560501,3672754851119411737,13293637117632300303,5350544705324237507,14127559126734140433,2240243323950088443,1591487278801039859,4556254243196649233,1271135102039225273,13802389674427448764,14535983197268682489,13545771787085296314,14897658799463382865,14969811196541391860,1716381340556004596,18301833903759364028,6698206406657394820,16426268448230133627,8006128531252041174,9531948347353921461,17851775772520542255,3701245267136183158,11153111343273897835,9345446181118910271,2256865538430120632,7740449369888889237,238695093746189573,17005680175401467947,13316931662064841502,17054272790227557618,14830297445174266895,13745232340232097598,4840805315612777970,12439796094228246600,17651492892604408504,14106364248749291930,17722193733582876925,9348278151081635787,13249558181076846047,3426667686745164136,6657945925995754226,12896954234783304587,15734553121788735291,3434198924897516457,9910343369799713948,11052392241957907243,18379173559161283065,13506139133364805570,11383896024755076027,8212348752441884255,8213685827404807099,9366483860319684383,9839002584648432414,4600127994437951300,3683525272191102453,12704626993637028320,2230923519550501602,13355859664054467702,3318858499914997497,1508885315279847279,18052876700340138795,70194950301581233,4224663023587117,363314852741993168,18177372247938565829,5840900839839940879,1724881761741925381,16168824397524564527,3544098896117825617,17247386850293670131,17251899244159549489,1127166110906646225,6657953158022494138,13238247243195852380,12221266050181616115,17689993631095356252,17319825975183208279,637915828460777575,14145802546652692719,17348975099056688895,5766033532976589908,17978102516238667772,5967275467681344270,361700864190383365,7853271680032705788,7785716655383653884,10864582721922673932,9370737156958418169,1099153442350780219,10668860235885647012,6520987045315232665,14353516664614138751,13006284790943810805,1989246919725545398,2259936188980666106,365055518851985462,368738060664242191,18171452710746976005,14759122034768201807,14551393231621197558,3273040637884309232,4629479904446868588,17501532665320057052,11795907127425978213,8727685478829310351,10330610065843781403,13093566886184084914,1078008091625872225,4313476731019156748,17703807757728817723,8887566132867470862,1055]) sb6_cfg sb6_l_6 sb6_n_6 rfl (by decide +kernel)
def sb6_x_7:=toC16 sb6_d_7
theorem sb6_n_7:62=sb6_d_7.length:=rfl
def sb6_d_8:=[[q0,q1,q2,qh,q3,qa,q4],[q0,q1,qe,q2,q5,q3,qf,q4],[q0,q1,q2,q5,q3,qf,q4],[q07,q0,q1,q2,q5,q3,q4],[q0,q1,qe,q2,q5,q3,q4,q6],[q0,q1,q2,q3,qa,q4,q7],[q0,q1,q2,q5,q3,qb,qf,q4],[qB,q0,q1,q2,q5,q3,q4],[q0,q1,q2,q5,q3,qb,q4,qn],[q0,q1,q2,q5,q3,qJ,q6],[q0,q1,q2,q5,q3,qb,q4,qg],[q0,q1,q2,q5,q3,q4,qg],[q08,q0,q1,q2,q5,q3,q4],[q0,q1,q2,q5,q3,q4,q6,qg],[q9,q0,q1,q2,q5,q3,q4,q6],[q9,q0,q1,q2,q5,q3,q4]]
set_option maxHeartbeats 0 in
theorem sb6_l_8:LevelN true sb6_T 8 sb6_d_8:=levelStep_fast (nl:=62) (nx:=sb6_x_7) (decHints sb6_P 1399 [15479366454000807911,1954030951295920806,3382697838866271772,12496835501393583147,12514779664315346349,14756843364428731245,4733781065604013132,16001125978482000324,14756794785803990717,4554813843048177404,1246158006597578548,16257747237059890139,3382802601423516849,13596889623607054679,3814901693146665184,13248311070058728385,11599261292754309309,1086695784953459115,9291454607283393224,1088448270926190607,2140530525759176952,10325366508419271499,849821658734349076,5420975278366862366,14636148256494267467,15837994251120917946,6408816544189242315,17883773238035353099,1590246873331448882,1230838649916364312,17384353134317510971,1500791225689641223,3322618371593334638,14636324260515027999,13086147608850512975,13614925979545743593,17323864209891197104,1134824987940372344,18089565003499749296,18424712861537398699,14965953806669441054,12938633922623815604,12371942622490220784,10166048331939886111,18177353920284646687,14609590053790478247,8104984040961593273,8120195396358234288,17524029324865113854,13858402000807522259,15263243582985590010,3592697263475044829,17235791113915010803,17234057643190569475,11998696800703282114,13634207882459993002,3110654447383199148,13639225734751574067,15790941956645366851,2231975679351632050,10317220226612966005,13025734768322094265,9058758368905182644,827851927222029275,13905087886559157009,7834466446506250031,5906817919759981163,7717931925055453593,9915163995366073115,14689558457871087979,13597435533201290203,13360835853778009277,7730140049302960438,18378971908881101721,12914416299043393361,5470634613197232957,16938300658602130287,18045901092542868369,16954728696713184286,10347289187962400747,16771840507813081524,14174166015843547584,9130694986633753780,15289454459585738731,940563131488223440,17137391734365063976,10055343000408170226,11812665846626452753,18217066335216926814,454870539673011496,14782221703627104751,11596554417268969967,17565888955494973937,17279508028771482850,18433496319246190034,1077416202610687138,5766015272149269646,5603639042207909120,5792861160316191776,70437945565180966,7358582727484002384,13902935010012311791,14004802923597012721,5787135562524432116,5859174252282933248,10099537543513776645,4535212810454454824,5787219001223415051,5766048276942946384,6596747667934919890,12258500998642355995,15619147394321505151,17293276059037910448,6079826644539125968,723478672556688640,10097110290126604880,8962799061298187996,12833988049182323227,15177758712189284131,154290232494793251,2683901819488432764,14035400927081545006,15547125373867639767,2171811183819540416,15141732115762908460,4477654585661272563,5766100714383148943,4989702028949174512,6586503119908237261,12821637990286733807,12741424347104227058,17637558419767365365,361728357029596360,15619266326965714947,7301146499370355744,5520048587210969093,382608851053425135,4914702646413853760,1150370982635021112,17256497412325741305,2298798505276144880,17946563312751212473,693817752690949406,17488321994089099312,7286268201504256912,17361309626407000955,17238507356659977983,8913744406551395824,11782181929051549755,5787213869524191787,193713058949189680,1095219348721642320,14275754555291577,13238646850111213363,4116056082543080242,724578992]) sb6_cfg sb6_l_7 sb6_n_7 rfl (by decide +kernel)
def sb6_x_8:=toC16 sb6_d_8
theorem sb6_n_8:16=sb6_d_8.length:=rfl
def sb6_d_9:=[[q0,q1,qe,q2,q5,q3,q4],[q0,q1,q2,q5,q3,qb,q4],[q0,q1,q2,q5,q3,q4,q6]]
set_option maxHeartbeats 0 in
theorem sb6_l_9:LevelN true sb6_T 9 sb6_d_9:=levelStep_fast (nl:=16) (nx:=sb6_x_8) (decHints sb6_P 265 [6803186835093828582,16595218113325495911,3322374158255579571,11244955092083914895,838487186082798651,1444385608643240180,9996899480380444408,13276342726844596711,4980685311416101552,7275112638502564582,1955094532666472038,13529076208666268735,12834768448668775668,13343923480129643507,12052836860356703220,5660818463181481847,9283078997427454532,16211565710708605936,9849927107011474497,17263975269656557064,4904346803701265344,9839660984112591343,17229640866936593403,17600343905037316816,9861773744568324126,13817306564856627128,16000995144071902143,13040745053981017156,4937322342777490831,17480]) sb6_cfg sb6_l_8 sb6_n_8 rfl (by decide +kernel)
def sb6_x_9:=toC16 sb6_d_9
theorem sb6_n_9:3=sb6_d_9.length:=rfl
def sb6_d_10:=[[q0,q1,q2,q5,q3,q4]]
set_option maxHeartbeats 0 in
theorem sb6_l_10:LevelN true sb6_T 10 sb6_d_10:=levelStep_fast (nl:=3) (nx:=sb6_x_9) (decHints sb6_P 60 [8519522002140586486,4289171728449468070,2254645010378726300,5977323557141103034,15272748926872304187,15315142518749636667,2125]) sb6_cfg sb6_l_9 sb6_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb6_low : LowN true sb6_R sb6_T 11 :=
  lowSearch sb6_B sb6_l_10 (by decide +kernel)
def sb7_T:Nat:=q0Q
def sb7_R:List Nat:=[0,1,2,3,4,5,6]
def sb7_E:List (Nat×Nat×Nat):=[(0,8,9),(1,16,18),(2,16,20),(3,1,9),(4,2,18),(5,1,33),(6,1,65)]
set_option maxHeartbeats 0 in
theorem sb7_B:baseOK sb7_T sb7_R sb7_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem sb7_s_0:SliceProp true sb7_R sb7_T (qp,11,[0,2,4,3,5,6],false):=mkSlice (w:=0) sb7_B sb6_B sb6_low (by decide +kernel)
def sb7_Z:List SliceD:=[(qp,11,[0,2,4,3,5,6],false)]
theorem sb7_hZ:∀ s ∈ sb7_Z,SliceProp true sb7_R sb7_T s:=by
 intro s hs
 unfold sb7_Z at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact sb7_s_0
 exact absurd hs (by simp)
def sb7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def sb7_t:Tabs:=(sb7_C.map (mkCut true sb7_Z),[(15,14,14,15,14,15),(19,3,3,19,3,19),(25,17,17,25,17,25),(25,24,24,25,24,25),(26,10,10,26,10,26),(26,24,24,26,24,26),(28,24,24,28,24,28)],[],[9,15,18,19,20,21,33,34,36,40,48,65,66,68,72,80,96],[1,2,4,7,8,16,17,32,64])
set_option maxHeartbeats 0 in
theorem sb7_tp:TabsP true sb7_R sb7_T sb7_t:=mkTabsP (cutsGood sb7_hZ (by decide +kernel)) (by decide +kernel)
def sb7_d_0:List (List Nat):=[]
theorem sb7_l_0:LevelN true sb7_T 0 sb7_d_0:=LevelN_nil true sb7_T 0
def sb7_C16:=toC16 sb7_t.cuts
def sb7_K16:=toC16 (sb7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem sb7_cfg:DagCfg true sb7_R sb7_T sb7_E sb7_t 1 8 511 17 9 q0S q0R sb7_C16 sb7_K16:=mkDagCfg sb7_B sb7_tp (by decide +kernel)
def sb7_P:List (List Nat):=[[0,1,2,4,6,7,5,3]]
def sb7_d_1:List (List Nat):=[]
theorem sb7_l_1:LevelN true sb7_T 1 sb7_d_1:=LevelN_nil true sb7_T 1
def sb7_d_2:List (List Nat):=[]
theorem sb7_l_2:LevelN true sb7_T 2 sb7_d_2:=LevelN_nil true sb7_T 2
def sb7_d_3:List (List Nat):=[]
theorem sb7_l_3:LevelN true sb7_T 3 sb7_d_3:=LevelN_nil true sb7_T 3
def sb7_d_4:List (List Nat):=[]
theorem sb7_l_4:LevelN true sb7_T 4 sb7_d_4:=LevelN_nil true sb7_T 4
def sb7_d_5:List (List Nat):=[]
theorem sb7_l_5:LevelN true sb7_T 5 sb7_d_5:=LevelN_nil true sb7_T 5
def sb7_d_6:List (List Nat):=[]
theorem sb7_l_6:LevelN true sb7_T 6 sb7_d_6:=LevelN_nil true sb7_T 6
def sb7_d_7:List (List Nat):=[]
theorem sb7_l_7:LevelN true sb7_T 7 sb7_d_7:=LevelN_nil true sb7_T 7
def sb7_d_8:List (List Nat):=[]
theorem sb7_l_8:LevelN true sb7_T 8 sb7_d_8:=LevelN_nil true sb7_T 8
def sb7_d_9:List (List Nat):=[]
theorem sb7_l_9:LevelN true sb7_T 9 sb7_d_9:=LevelN_nil true sb7_T 9
def sb7_d_10:List (List Nat):=[]
theorem sb7_l_10:LevelN true sb7_T 10 sb7_d_10:=LevelN_nil true sb7_T 10
def sb7_x_10:=toC16 sb7_d_10
theorem sb7_n_10:0=sb7_d_10.length:=rfl
def sb7_d_11:=[[q0,q1,q2,q5,q3,q4,q09]]
set_option maxHeartbeats 0 in
theorem sb7_l_11:LevelN true sb7_T 11 sb7_d_11:=levelStep_fast (nl:=0) (nx:=sb7_x_10) (decHints sb7_P 40 [3624835853886488832,14844994678323020546,3449863350711616773,0]) sb7_cfg sb7_l_10 sb7_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem sb7_low : LowN true sb7_R sb7_T 12 :=
  lowSearch sb7_B sb7_l_11 (by decide +kernel)
def fT:Nat:=q0T
def fR:List Nat:=[0,1,2,3,4,5,6,7]
def fE:List (Nat×Nat×Nat):=[(0,16,17),(1,16,18),(2,32,36),(3,32,40),(4,1,17),(5,1,33),(6,1,65),(7,1,129)]
set_option maxHeartbeats 0 in
theorem fB:baseOK fT fR fE=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem fs_0:SliceProp true fR fT (qc,12,[1,2,3,4,5,6,7],false):=mkSlice (w:=0) fB sb7_B sb7_low (by decide +kernel)
def fZ:List SliceD:=[(qc,12,[1,2,3,4,5,6,7],false)]
theorem fhZ:∀ s ∈ fZ,SliceProp true fR fT s:=by
 intro s hs
 unfold fZ at hs
 rcases List.mem_cons.mp hs with rfl | hs
 · exact fs_0
 exact absurd hs (by simp)
def fC:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def ft:Tabs:=(fC.map (mkCut true fZ),[(29,28,28,29,28,29),(30,28,28,30,28,30),(42,10,10,42,10,42),(35,34,34,35,34,35),(50,34,34,50,34,50),(38,34,34,38,34,38),(42,34,34,42,34,42),(50,48,48,50,48,50),(52,20,20,52,20,52),(52,48,48,52,48,52),(56,48,48,56,48,56),(72,8,8,72,8,72),(136,8,8,136,8,136)],[],[17,18,29,33,36,40,65,66,68,72,80,96,129,130,132,136,144,160,192],[1,2,4,13,16,32,64,128])
set_option maxHeartbeats 0 in
theorem ftp:TabsP true fR fT ft:=mkTabsP (cutsGood fhZ (by decide +kernel)) (by decide +kernel)
def fd_0:List (List Nat):=[]
theorem fl_0:LevelN true fT 0 fd_0:=LevelN_nil true fT 0
def fC16:=toC16 ft.cuts
def fK16:=toC16 (ft.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem fcfg:DagCfg true fR fT fE ft 1 14 255 19 8 q0V q0U fC16 fK16:=mkDagCfg fB ftp (by decide +kernel)
def fP:List (List Nat):=[[0,1,2,3,4,5,6,7,8,10,11,12,13,9]]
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
def fd_12:=[[q0,q1,q2,q5,q3,q4,q09,q0W]]
set_option maxHeartbeats 0 in
theorem fl_12:LevelN true fT 12 fd_12:=levelStep_fast (nl:=0) (nx:=fx_11) (decHints fP 86 [16145423553456783360,144719932322545938,4049827262116294662,12457115517991268480,12682330077609853088,383562439574269952,803220229]) fcfg fl_11 fn_11 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem flow : LowN true fR fT 13 :=
  lowSearch fB fl_12 (by decide +kernel)
def wGates:List Gate:=[⟨GateOp.or,[2,3]⟩,⟨GateOp.or,[0,8]⟩,⟨GateOp.or,[6,7]⟩,⟨GateOp.or,[5,10]⟩,⟨GateOp.and,[9,11]⟩,⟨GateOp.or,[1,4]⟩,⟨GateOp.or,[5,13]⟩,⟨GateOp.and,[10,14]⟩,⟨GateOp.or,[0,1]⟩,⟨GateOp.and,[4,16]⟩,⟨GateOp.and,[6,7]⟩,⟨GateOp.or,[12,15]⟩,⟨GateOp.or,[17,18]⟩,⟨GateOp.or,[19,20]⟩]
def ff (x:Fin 8→Bool):Bool:=decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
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
theorem main:∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true):=
 onenot_edges_of_fnot (M:=14) (wGates:=wGates) (wOut:=21) hT0 fB flow hwLegal rfl hwEval ff hff
end PEqualNP.Outside.L_meta_122544

theorem PEqualNP.Outside.L_meta_122544 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
 PEqualNP.Outside.L_meta_122544.main
