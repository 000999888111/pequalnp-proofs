import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90737_aux
noncomputable section
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a≠zero∧a≠one
def allowed (u : Bool) (d : Nat) : Prop := d<2∨(u=true∧d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0∨d=1∨(u=true∧d=2)∨(u=true∧d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0∨d=1∨d=2∨d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b=bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d)∧flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S=>S={target}∧proper target
  | k+1,S=>∃ (U : Finset Sig) (a b : Sig) (d : Nat),allowed u d∧S=insert a (insert b U) ∧
      proper a∧proper b∧a≠b ∧
      bin d a b∉insert a (insert b U)∧Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a≠b)
    (hfresh : bin d a b∉insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig),Live u target k S → Prop}
    (stop : ∀ (hp : proper target),motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a≠b)
      (hfresh : bin d a b∉insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a∈S,proper a := by
  induction h using Live.ind with
  | stop hp=>simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp=>simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b∉U := fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero=false := by simp [bit,zero]
private lemma bit_one (i) : bit i one=true := by unfold bit one;rw [BitVec.getLsbD_allOnes];simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a)=!(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a&&bit i b else if d=1 then bit i a||bit i b else
      if d=2 then bit i a&&!(bit i b) else !(bit i a)&&bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i,bit i a=bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u&&bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a=a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a)=false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a=false) : nrm u a=a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a)=a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a)=nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a||bit i b else bit i a&&bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e,e<4∧nrm true (prime d a b)=bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g=>l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v∈w∨¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one=a∧bin 1 a zero=a ∧
    bin 0 a zero=zero∧bin 1 a one=one ∧
    bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a ∧
    bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a ∧
    bin 0 one a=a∧bin 1 one a=one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero=one∧neg one=zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a=zero∨a=one∨a∈w∧proper a := by
  by_cases hz : a=zero
  · exact Or.inl hz
  by_cases ho : a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b,allowed u d∧a∈w∧b∈w∧proper a∧proper b∧a≠b∧z=bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a≠one∧b≠one) :
    represented w (bin d a b)∨witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h=>h.1 rfl)
  have ro : represented w one := Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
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
theorem norm_ne_one (a : Sig) : nrm true a≠one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b)∨witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b=bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero∨v=one) : Repr u w v := by
  refine Or.inr fun hp=>?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none=>exact repr_const (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not=>true
  | _=>false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g)∨(isNot g=false∧witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one)=v := by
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
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z∨(c=1∧witness u w z)) (sub : ∀ a∈S,a∈w++[z]) :
    ∃ k' S',k' ≤ k+c∧Live u target k' S'∧∀ a∈S',a∈w := by
  by_cases hm : z∈S
  · by_cases hw : z∈w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a∈w∨a=z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v∈U,v∈w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b∉insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a≠z := fun hh=>hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono : u=false → ∀ g∈gs,isNot g=false)
    (hp : proper target) (hout : target∈(execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g=>!isNot g)∧Live u target k S∧∀ a∈S,a∈w.map (nrm u) := by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha=>legal a (by simp [ha]))
      (fun hu a ha=>mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu=>mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1∧witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g)=g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _)=(_&&_)
      rw [bit_prime];exact congrArg (fun x=>bit i (w.getD a zero)&&x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _)=(_||_)
      rw [bit_prime];exact congrArg (fun x=>bit i (w.getD a zero)||x) ih
  · cases l with
    | nil =>
      change bit i (neg zero)=!false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g=>l++[g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _=_
    rw [ih _ (fun a ha=>hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r=>!(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r=>a r||b r else fun r=>a r&&b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool,a=fun _=>b
def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v∈pool∨Constant v∨(u=true∧inv v∈pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a∈xs,Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b=roots
  | p+1,c=>∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank∧Available u bank a ∧
      Available u bank b∧c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b),motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs=>List.Perm [goal] zs
  | s+1,zs=>∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op∧(a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a+mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a)↔Constant a := ⟨fun h=>inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x=>h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a∨Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next∧Available u next (combine op a b) ∧
        (∀ v,Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a∨Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h=>h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h=>c (Or.inl h)
    have cb : ¬Constant b := fun h=>c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h=>available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y,comb d a b=combine op x y∧Available u bank x∧Available u bank y∧cost x=cost a∧cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next∧Available u next (comb d a b) ∧
        (∀ v,Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x∈kept k a xs) :
    x=a∨x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next∧Available u next goal∧q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r=>a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b)=comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs,Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L+mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r=>bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f)=f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn];simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v)=v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f)=f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a)=inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b)=comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f=kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a∉l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset=S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a∈U)
    let kb := decide (b∈U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset=(U.erase a).erase b := by simp [rest]
    have ar : a∉rest := by simp [rest]
    have br : b∉rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a∉mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset=U := by
      change (kept ka a (kept kb b rest)).toFinset=U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a∈U <;> by_cases bb : b∈U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b∉tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f)=neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g)=prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i=>(bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a∈S,a∈(bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p+k∧Live u T l V∧∀ a∈V,a∈(roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u)=w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S,k ≤ p∧Live u T k S∧∀ a∈S,a∈roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table=roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T≠bit s T) : ∃ a∈S,bit r a≠bit s a := by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a=bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v∈S,v∈roots) (r s : Row) (diff : bit r T≠bit s T)
    (isolated : ∀ v∈roots,v≠a → bit r v=bit s v) : a∈S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def rename (f : Row → Row) (a : Sig) := table fun r=>bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a)=bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a)=restrictRows f (observe a) := by funext r;exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b)=bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a=bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero=zero∧rename f one=one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b)∉(insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T=true) (negRow : bit s T=false) :
    ∃ a∈S,bit r a=true∧bit s a=false := by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h=>Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start=>exact Reach.start
  | two op h ha hb ih=>exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha=>h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h=>Bool.noConfusion h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k,k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T≠bit s T∧∀ v∈roots,v≠a → bit r v=bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a∈roots,Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset=S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm=>?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b)=mass a+mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x∈xs,Constant x) :
    mass xs=xs.length := by
  induction xs with
  | nil=>simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx=>hc x (by simp [hx]))]
    omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset=l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T∉ws)
    (twoStep : ∀ a∈ws,∀ b∈ws,∀ d,allowed u d → ∀ ka kb,a≠b → bin d a b∉ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset=S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T∈ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a∈ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b∈ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b∉ws := fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a∈U)
    let kb := decide (b∈U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset=(ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset=U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a∈U <;> by_cases bb : b∈U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a∉rest := fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b∉rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a∉kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset=insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset=_
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width×BitVec width) : Prop :=
  (∀ i,bit (pos i) T=true∧bit (negRow i) T=false) ∧
  ∀ w i,(asig w).1.getLsbD i.val=bit (pos i) w ∧
    (asig w).2.getLsbD i.val=bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n×BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n×BitVec n) : List Sig → BitVec n
  | []=>0
  | a::ws=>column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n×BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val=true ↔
    ∃ a∈ws,(column oriented (sig a)).getLsbD i.val=true := by
  induction ws with
  | nil=>simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws=BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes];simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T≠bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) d=true) ∧
    (∀ a∈raw,Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero||m == d||(pool.map (masked d)).any (fun v=>v==m) ||
    (u&&(let c := masked d (neg a);(pool.map (masked d)).any (fun v=>v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r,bit (f r) d=true)
    (eq : masked d a=masked d b) :
    restrictRows f (observe a)=restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a=bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val=true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r,bit (f r) d=true)
    (eq : masked d a=zero) : restrictRows f (observe a)=fun _=>false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a=false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val=true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r,bit (f r) d=true)
    (eq : masked d a=d) : restrictRows f (observe a)=fun _=>true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a=true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val=true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a∈pool,Available u bank (restrictRows f (observe a))
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0=>0xaaaaaaaaaaaaaaaa
  | 1=>0xcccccccccccccccc
  | 2=>0xf0f0f0f0f0f0f0f0
  | 3=>0xff00ff00ff00ff00
  | 4=>0xffff0000ffff0000
  | _=>0xffffffff00000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a)=a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i=(a.testBit i&&b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i=(a.testBit i||b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i=(a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a≠b) : Nat.beq a b=false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b)=bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o=0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o=1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o=2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val=_
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val=_
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u||Nat.blt o 2)=true) : ∃ e,allowed u e∧∀ a b,bin o a b=bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b=>?_⟩
      have h0 : o≠0 := by omega
      have h1 : o≠1 := by omega
      have h2 : o≠2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full=one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a=W b) : a=b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i=>W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat×Nat×List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1∧∀ v∈s.2.2,v∈R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat×Nat×Nat)) : Bool :=
  decide (T < 2^64)&&!(T.testBit 0)&&(E.map Prod.fst == R)&&!R.isEmpty&&decide (rootsW R).Nodup &&
  R.all (fun i=>!((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1||(xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64∧plainWord (W T)=true∧(rootsW R).Nodup∧(rootsW R).all plainWord=true ∧
  (∀ a∈rootsW R,Essential (W T) (rootsW R) a)∧proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T)=true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord=true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a∈rootsW R,Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E=true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a∈rootsW R,Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T)=false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i))=false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil=>simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E=true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E=true) (h : K+2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_=>w
  | v::vs,w,r=>rowOf vs (w+((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v=>R.contains v) &&
  (List.range 64).all (fun r=>let q := rowOf vs w r
    Nat.blt q 64&&d.testBit q&&(T.testBit q == G.testBit r)) &&
  R.all (fun i=>(List.range 64).all (fun r=>!((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r=>(xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j=>(List.range 64).all (fun r=>(xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E=true) (hB' : baseOK G R' E'=true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w=true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r=>⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a)=a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T))=observe (W G) := by
    funext r
    change bit (f r) (W T)=bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r=>?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r=>?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i)))=observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u||Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0||Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x=>Nat.beq x m||Nat.beq x dm)
    else P.any (Nat.beq m)
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0||Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | []=>0
  | v::l=>Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat×Nat×Nat) → List Nat
  | []=>P
  | c::cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v=>Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v∈P,Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r=v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) :
    RF f (Nat.land v d)=RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val=(v.testBit (f r).val&&d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0=fun _=>false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) : RF f d=fun _=>true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (m : Nat) :
    RF f (Nat.xor d m)=inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r=!(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val=((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v=true) : Available u bank (RF f v) := by
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x,hx,he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x,hx,he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he,rf_xor dom] at e
        have e' := avail_inv rfl e
        rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o=true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next,Reach u roots (p+1) next∧PS u f next P∧Available u next (RF f (nb o a b)) ∧
      ∀ v,Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b)=comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>available_cons _ (hP v hv),?_,fun v hv=>available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat×Nat×Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p+cs.length) next∧PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p+1) next∧PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
abbrev CutV := Nat×Nat×Nat×List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2)&&keepB u c.1 c.2.2.2 ka a&&keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a&&av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat×Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1)||Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat×Nat) : Bool :=
  same u p z&&(!ka||same u p a)&&(!kb||same u p b)&&rest.all (same u p)
def sepOK (T : Nat) (p : Nat×Nat) : Bool := Nat.blt p.1 64&&Nat.blt p.2 64&&T.testBit p.1&&!(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil=>simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a+mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1)=true) ∧
    ¬Constant (restrictRows f (observe (W T)))∧Reach u (roots.map observe) c.2.2.1 bank∧PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o=true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank',Reach u (roots.map observe) q bank'∧PS u f bank' c.2.2.2∧Available u bank' (RF f (nb o a b)) ∧
      k+q < c.2.1+((sumc c.1 rest+cn c.1 (nb o a b))+(keepC c.1 ka a+keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v∈kept kb (RF f b) (rest.map (RF f)),Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v∈kidW rest a b z ka kb) :
    ∃ x,v=W x∧(x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x∈rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v∈kept kb (W b) (rest.map W),∃ x,v=W x∧((kb=true∧x=b)∨x∈rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p=true)
    (h : sepEval u rest a b (nb o a b) ka kb p=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v∈kidW rest a b (nb o a b) ka kb,∃ x,v=W x∧same u p x=true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q;exact h2.resolve_left (by simp)
    · subst q;exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W];exact t1) (by rw [bit_W];exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp;exact Bool.noConfusion hp
    · rw [hx] at hn;exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2];simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx
def posOK (T : Nat) (pm : Nat×Nat) : Bool :=
  Nat.blt pm.1 64&&T.testBit pm.1&&Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0=!(w.testBit p) := by
  have hsh : ∀ k,(Nat.shiftLeft 1 p).testBit k=decide (k=p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k=(decide (p ≤ k)&&(1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h,decide_true,Bool.true_and]
      cases hk : k - p with
      | zero=>simp [show k=p by omega]
      | succ m =>
        have hne : k≠p := by omega
        simp only [hne,decide_false]
        have : (1 : Nat) < 2 ^ (m+1) := by
          have : 2 ≤ 2 ^ (m+1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k≠p := by omega
      simp [h,hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p)=0 by rw [h0];rfl
    apply Nat.eq_of_testBit_eq;intro k
    rw [tb_land,hsh,Nat.zero_testBit]
    by_cases hk : k=p
    · subst hk;simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p)≠0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x=>x.testBit p) h0
    simp [tb_land,hsh,hw] at this
def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | []=>acc
  | w :: ws=>bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
theorem full_testBit (n : Nat) : full.testBit n=decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64,full.testBit r.val=true := by decide +kernel
    simp [h,this ⟨n,h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h,this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n=true) : acc.testBit n=true∧same ub (p,n) w=true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw,Bool.not_false,Bool.cond_true] at h
      exact ⟨h,by simp [same,hw]⟩
    · rw [hw,Bool.not_true,Bool.cond_false,tb_land,Bool.and_eq_true] at h
      exact ⟨h.1,by simp [same,h.2]⟩
  · simp only [Bool.cond_true,tb_land,Bool.and_eq_true] at h
    refine ⟨h.1,?_⟩
    cases hw : w.testBit p
    · rw [hw,Bool.not_false,Bool.cond_true,tb_xor,full_testBit,decide_eq_true hn,Bool.true_xor,Bool.not_eq_true'] at h
      simp [same,hw,h.2]
    · rw [hw,Bool.not_true,Bool.cond_false] at h
      simp [same,hw,h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil=>exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n=true) :
    acc.testBit n=true∧l.all (same ub (p,n))=true := by
  induction l generalizing acc with
  | nil=>exact ⟨h,rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz,Bool.cond_false] at h
      obtain ⟨h1,h2⟩ := ih _ h
      obtain ⟨ha,hw⟩ := sepStep_bit hn h1
      exact ⟨ha,by simp [hw,h2]⟩
    · rw [hz,Bool.cond_true,Nat.zero_testBit] at h
      exact Bool.noConfusion h
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat×Nat)) (rest : List Nat) : List (Nat×Nat×Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1,pm.2,m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T)=true)
    (h : (sepPair u T posRows rest).any (fun r=>sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb)=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p,pm,m⟩,hmem,hf⟩ := List.any_eq_true.mp h
  simp only [sepPair,List.mem_filterMap] at hmem
  obtain ⟨⟨p',pm'⟩,hp',hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0,Bool.cond_false] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p'=p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm'=pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest=m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq;subst hpm_eq1;subst hm_eq
    have hp_ok := List.all_eq_true.mp hpos (p',pm') hp'
    simp only [posOK,Bool.and_eq_true,Nat.blt_eq] at hp_ok
    obtain ⟨⟨hp1,hp2⟩,hpm_eq⟩ := hp_ok
    have hpm_sh := Nat.eq_of_beq_eq_true hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z,Bool.cond_false] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z,Bool.cond_false] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2≠0 := by intro hz;change !(Nat.beq m2 0)=true at hf;rw [hz,Nat.beq_refl] at hf;exact Bool.noConfusion hf
        have hex : ∃ n,m2.testBit n=true := by
          by_contra hnone;apply hnz;apply Nat.eq_of_testBit_eq;intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n,hb⟩)
        obtain ⟨n,hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 64 := by
          have hb0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 64 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 64 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 64 := by cases ka <;> [exact hb2;exact sepStep_le hb2]
          cases kb <;> [exact hb3;exact sepStep_le hb3]
        have hn128 : n < 64 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit;exact Bool.noConfusion hn_bit
        have ⟨hm1,hb_ok⟩ : m1.testBit n=true∧(!kb||same u (p',n) b)=true := by
          cases kb
          · exact ⟨hn_bit,by simp⟩
          · obtain ⟨h1,h2⟩ := sepStep_bit hn128 hn_bit;exact ⟨h1,by simp [h2]⟩
        have ⟨hm0,ha_ok⟩ : m0.testBit n=true∧(!ka||same u (p',n) a)=true := by
          cases ka
          · exact ⟨hm1,by simp⟩
          · obtain ⟨h1,h2⟩ := sepStep_bit hn128 hm1;exact ⟨h1,by simp [h2]⟩
        obtain ⟨hmB,hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt,hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor,full_testBit,decide_eq_true hn128,Bool.true_xor,Bool.not_eq_true'] at hxt
        have hsepOK : sepOK T (p',n)=true := by simp [sepOK,Nat.blt_eq,hp1,hn128,hp2,hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p',n)=true := by
          simp [sepEval,hz_ok,ha_ok,hb_ok,hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z,Bool.cond_true] at hf;cases hf
    · rw [h0z,Bool.cond_true] at hf;cases hf
  · rw [hm0,Bool.cond_true] at hfm;cases hfm
def anyR {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec false (fun x _ ih=>bif p x then true else ih) l
def allR {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun x _ ih=>bif p x then ih else false) l
def mapR {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec [] (fun x _ ih=>f x :: ih) l
def filterMapR {α β : Type} (f : α → Option β) (l : List α) : List β :=
  List.rec [] (fun x _ ih=>match f x with | none=>ih | some y=>y :: ih) l
def filterR {α : Type} (p : α → Bool) (l : List α) : List α :=
  List.rec [] (fun x _ ih=>bif p x then x :: ih else ih) l
def lenR {α : Type} (l : List α) : Nat :=
  List.rec 0 (fun _ _ ih=>Nat.add ih 1) l
theorem anyR_eq {α : Type} (p : α → Bool) (l : List α) : anyR p l=l.any p := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [anyR,List.any_cons,←ih];cases p x <;> rfl
theorem allR_eq {α : Type} (p : α → Bool) (l : List α) : allR p l=l.all p := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [allR,List.all_cons,←ih];cases p x <;> rfl
theorem mapR_eq {α β : Type} (f : α → β) (l : List α) : mapR f l=l.map f := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [mapR,List.map_cons,←ih]
theorem filterMapR_eq {α β : Type} (f : α → Option β) (l : List α) : filterMapR f l=l.filterMap f := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [filterMapR,List.filterMap_cons,←ih];cases f x <;> rfl
theorem filterR_eq {α : Type} (p : α → Bool) (l : List α) : filterR p l=l.filter p := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [filterR,List.filter_cons,←ih];cases p x <;> rfl
theorem lenR_eq {α : Type} (l : List α) : lenR l=l.length := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [lenR,List.length_cons,←ih]
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n,bit p T=true → bit n T=false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v∈S∧bit p v=true∧bit n v=false) ∧
  (∀ v w p n,owns v p n → owns w p n → v=w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n,bit p T=true → bit n T=false → ∃ v,H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v∈S∧bit p v=true∧bit n v=false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v=w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n=>v=T∧bit p T=true∧bit n T=false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0∨d=1) (hab : a≠b) (ha : a∉U) (hb : b∉U)
    (hz : bin d a b∉U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n=>(v∈U∧H.owns v p n) ∨
    (H.owns z p n∧v=(if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b)))
  have pickU : ∀ (p n : Row),(if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b))∉U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v=z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b)=true at hp
      change bit n (bin d a b)=false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z∈U by rw [←H.unique hv hw];exact vU) hz
    · exact absurd (show z∈U by rw [←H.unique hw hv];exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b∉U := fun h=>hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a∉U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a∈insert b U)] at tight
      omega
    have hb : b∉U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0∨d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64&&Nat.blt n 64&&allR (fun x=>!(Nat.testBit x p)||Nat.testBit x n||Nat.beq x a) l
abbrev KwD := Nat×Nat×Nat×Nat×Nat×Nat
def findW (l : List Nat) (p n : Nat) : Nat := List.rec 0 (fun x _ ih=>bif Nat.testBit x p&&!(Nat.testBit x n) then x else ih) l
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1&&T.testBit q.2.2.2.1&&T.testBit q.2.2.2.2.2&&!(T.testBit q.2.1)&&!(T.testBit q.2.2.1)&&!(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a&&only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1&&!(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b&&only l q.2.2.2.2.2 q.2.1 b&&!(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,allR_eq,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W];exact tp) (by rw [bit_W];exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1;exact Bool.noConfusion h1
  · rw [h] at h2;exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length=k+1) (lt : ∀ x∈l,x < 2^64) (q : KwD)
    (hT : kwOK T q=true) (h : kwList l q=true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map];omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat},W a∈(l.map W).toFinset → ∃ x∈l,W x=W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n,findW l p n < 2^64 := by
      intro p n
      suffices h : ∀ (m : List Nat),(∀ y∈m,y < 2^64) → findW m p n < 2^64 from h l lt
      intro m hm;induction m with
      | nil=>exact Nat.two_pow_pos 64
      | cons x xs ih =>
        change (bif x.testBit p&&!x.testBit n then x else findW xs p n) < 2^64
        cases (x.testBit p&&!x.testBit n)
        · exact ih (fun y hy=>hm y (by simp [hy]))
        · exact hm x (by simp)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n,own v p n → v∈P∧bit p v=true∧bit n v=false) ∧
    (∀ v w p n,own v p n → own w p n → v=w) ∧
    (∀ v p n p' n',own v p n → own v p' n' → own v p n') ∧
    (∀ v∈P,∀ p n,bit p T=true → bit n T=false →
      bit p v=true → bit n v=false →
      (∀ u∈S,u≠v → ¬(bit p u=true∧bit n u=false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m,∀ c : Fin m,KWIndep S T (S.filter fun v=>col v=c)
theorem kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n=>v=a∧bit p a=true∧bit n a=false,?_,?_,?_,?_⟩
  · rintro v p n ⟨rfl,hp,hn⟩;exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩;rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn'⟩;exact ⟨rfl,hp,hn'⟩
  · intro v hv p n _ _ hp hn _;rw [Finset.mem_singleton.mp hv] at *;exact ⟨rfl,hp,hn⟩
private lemma mono_bin_no_sep {d : Nat} (d01 : d=0∨d=1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a=true∧bit n a=false)) (hb : ¬(bit p b=true∧bit n b=false)) :
    ¬(bit p (bin d a b)=true∧bit n (bin d a b)=false) := by
  rw [bit_bin,bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
private lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d=0∨d=1)
    (haP : a∉P) (hbP : b∉P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own,hval,huniq,hrect,hcov⟩ := h
  refine ⟨own,hval,huniq,hrect,?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases Finset.mem_insert.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h=>haP (h ▸ hv))
    · exact honly b (by simp) (fun h=>hbP (h ▸ hv))
  · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q⊆P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own,hval,huniq,hrect,hcov⟩ := h
  refine ⟨fun v p n=>v∈Q∧own v p n,?_,?_,?_,?_⟩
  · rintro v p n ⟨hvQ,ho⟩;exact ⟨hvQ,(hval v p n ho).2⟩
  · rintro v w p n ⟨_,ho1⟩ ⟨_,ho2⟩;exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ,ho1⟩ ⟨_,ho2⟩;exact ⟨hvQ,hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly;exact ⟨hvQ,hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
private lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d=0∨d=1)
    (hab : a≠b) (haU : a∉U) (hbU : b∉U)
    (hP' : P'⊆insert (bin d a b) U) (hzP' : bin d a b∈P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own',hval',huniq',hrect',hcov'⟩ := h
  have hPU : P'.erase (bin d a b)⊆U := by
    intro v hv;obtain ⟨hnz,hvP⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n=>if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b)
  have pick_not : ∀ p n,pick p n∉P'.erase (bin d a b) := by
    intro p n hm;have := hPU hm;simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v∈P'.erase (bin d a b)∧own' v p n)∨(own' (bin d a b) p n∧v=pick p n)
  refine ⟨own,?_,?_,?_,?_⟩
  · intro v p n ho
    rcases ho with ⟨hv,ho⟩ | ⟨ho,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv),(hval' v p n ho).2⟩
    · obtain ⟨_,hpz,hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick];split <;> split <;> simp,?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa,na,pb,nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,rfl⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,e1⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,e2⟩
    · exact Or.inl ⟨hv,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2,?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d=0
      · rw [if_pos hd0] at e2 ⊢;exact e2
      · rw [if_neg hd0] at e1 ⊢;exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hva | hv1
    · subst v;have hnoU : ∀ u∈U,¬(bit p u=true∧bit n u=false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h=>haU (h ▸ hu))
      obtain ⟨w,hw,hpw,hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w=bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu=>hnoU w hu ⟨hpw,hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz=>hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz,?_⟩
      simp only [pick];rcases d01 with rfl | rfl <;> simp [hpv,hnv]
    · rcases Finset.mem_insert.mp hv1 with hvb | hv2
      · subst v;have hnoU : ∀ u∈U,¬(bit p u=true∧bit n u=false) := fun u hu =>
          honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h=>hbU (h ▸ hu))
        have hnoa : ¬(bit p a=true∧bit n a=false) := honly a (by simp) hab
        obtain ⟨w,hw,hpw,hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w=bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu=>hnoU w hu ⟨hpw,hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz=>hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz,?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa,na,pb,nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2,?_⟩
        have hvU : v∈U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases Finset.mem_insert.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h=>haU (h ▸ hvU))) (honly b (by simp) (fun h=>hbU (h ▸ hvU)))
        · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d=0∨d=1)
    (hab : a≠b) (hbU : b∉U)
    (hP' : P'⊆insert (bin d a b) U) (hzP' : bin d a b∈P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own',hval',huniq',hrect',hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q⊆U := by
    intro v hv
    obtain ⟨hnz,hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  have hbQ : b∉Q := fun hb=>hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n=>if d=0 then bit n a=true else bit p a=false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v∈Q∧own' v p n)∨(own' (bin d a b) p n∧v=b∧pickB p n)
  refine ⟨own,?_,?_,?_,?_⟩
  · intro v p n ho
    rcases ho with ⟨hv,ho⟩ | ⟨ho,hveq,hpb⟩
    · exact ⟨Finset.mem_insert_of_mem hv,(hval' v p n ho).2⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _,?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa,na,pb,nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa,na,pb,nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,hv,_⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,hw,_⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v∈P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv';exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w∈P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw';exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv,hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,e1,hpb1⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,e2,hpb2⟩
    · exact Or.inl ⟨hv,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2,e1,?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d=0
      · rw [if_pos hd0] at hpb2 ⊢;exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢;exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hvb | hvQ
    · subst v;have hnoU : ∀ u∈U,¬(bit p u=true∧bit n u=false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h=>hbU (h ▸ hu))
      have hnoa : ¬(bit p a=true∧bit n a=false) := honly a (by simp) hab
      obtain ⟨w,hw,hpw,hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w=bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu=>hnoU w hu ⟨hpw,hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz=>hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz,rfl,?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa,na,pb,nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ,?_⟩
      have hvU : v∈U := hQU hvQ
      have hva : v≠a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h=>hbU (h ▸ hvU)))
      · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
theorem kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k+2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _=>⟨0,by simp⟩,fun c=>?_⟩
    have hc0 : c.val=0 := by have := c.isLt;simp at this;omega
    have hfilt : ({T} : Finset Sig).filter (fun _=>(⟨0,by simp⟩ : Fin (0+2 - ({T} : Finset Sig).card))=c)={T} := by
      ext v;simp [Fin.ext_iff,hc0]
    rw [hfilt];exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b∉U := fun h=>hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have d01 : d=0∨d=1 := by rcases hd with h | ⟨h,_⟩;omega;exact Bool.noConfusion h
    have hcard' : (insert (bin d a b) U).card=U.card+1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k+1 := live_size tail
    obtain ⟨col',hcol'⟩ := ih
    have hm'_eq : k+2 - (insert (bin d a b) U).card=k+1 - U.card := by omega
    by_cases haU : a∈U <;> by_cases hbU : b∈U
    · have hS : insert a (insert b U)=U := by rw [Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card=U.card := by rw [hS]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=a then ⟨k+2 - (insert (bin d a b) U).card,by omega⟩
        else if v=b then ⟨k+2 - (insert (bin d a b) U).card+1,by omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      by_cases hca : c.val=k+2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={a} := by
          ext v;simp only [Finset.mem_filter,Finset.mem_singleton,col,Fin.ext_iff,hca]
          constructor
          · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv;omega
            · dsimp at hv;have := (col' v).isLt;omega
          · rintro rfl;simp
        rw [hfilt];exact kwIndep_singleton _ T a
      · by_cases hcb : c.val=k+2 - (insert (bin d a b) U).card+1
        · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={b} := by
            ext v;simp only [Finset.mem_filter,Finset.mem_singleton,col,Fin.ext_iff,hcb]
            constructor
            · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
              · dsimp at hv;omega
              · exact h2
              · dsimp at hv;have := (col' v).isLt;omega
            · rintro rfl;simp [hab.symm]
          rw [hfilt];exact kwIndep_singleton _ T b
        · have hclt : c.val < k+2 - (insert (bin d a b) U).card := by have := c.isLt;omega
          let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,hclt⟩
          let P := (insert a (insert b U)).filter (fun v=>col v=c)
          have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
            intro v hv;simp only [P,Finset.mem_filter,col,Fin.ext_iff,c'] at hv ⊢
            obtain ⟨hvS,hvcol⟩ := hv
            have hva : v≠a := by rintro rfl;simp at hvcol;exact hca hvcol.symm
            have hvb : v≠b := by rintro rfl;simp [hab.symm] at hvcol;exact hcb hvcol.symm
            simp only [hva,hvb,↓reduceIte] at hvcol
            exact ⟨Finset.mem_insert_of_mem (hS ▸ hvS),hvcol⟩
          have haP : a∉P := by intro hm;simp only [P,Finset.mem_filter,col,↓reduceIte,Fin.ext_iff] at hm;exact hca hm.2.symm
          have hbP : b∉P := by intro hm;simp only [P,Finset.mem_filter,col,hab.symm,↓reduceIte,Fin.ext_iff] at hm;exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card=U.card+1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU),Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=a then ⟨k+2 - (insert (bin d a b) U).card,by omega⟩
        else if v=b then ⟨(col' (bin d a b)).val,by have := (col' (bin d a b)).isLt;omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      by_cases hca : c.val=k+2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={a} := by
          ext v;simp only [Finset.mem_filter,Finset.mem_singleton,col,Fin.ext_iff,hca]
          constructor
          · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv;have := (col' (bin d a b)).isLt;omega
            · dsimp at hv;have := (col' v).isLt;omega
          · rintro rfl;simp
        rw [hfilt];exact kwIndep_singleton _ T a
      · have hclt : c.val < k+2 - (insert (bin d a b) U).card := by have := c.isLt;omega
        let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,hclt⟩
        by_cases hcz : col' (bin d a b)=c'
        · have hczv : (col' (bin d a b)).val=c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v=>col v=c) =
              insert b ((((insert (bin d a b) U).filter (fun v=>col' v=c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_erase,col,Fin.ext_iff,c']
            constructor
            · rintro ⟨hvS,hvcol⟩
              by_cases hva : v=a
              · subst hva;simp at hvcol;exact absurd hvcol.symm hca
              · by_cases hvb : v=b
                · exact Or.inl hvb
                · simp only [hva,hvb,↓reduceIte] at hvcol
                  have hvU : v∈U := by rcases hvS with rfl | rfl | h;exact absurd rfl hva;exact absurd rfl hvb;exact h
                  exact Or.inr ⟨hva,fun h=>hzU (h ▸ hvU),Or.inr hvU,hvcol⟩
            · rintro (rfl | ⟨hva,hvz,hv',hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl),by simp [hab.symm,hczv]⟩
              · have hvU : v∈U := hv'.resolve_left hvz
                have hvb : v≠b := fun h=>hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU),by simp [hva,hvb,hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp,hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v=>col v=c)
          have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
            intro v hv;simp only [P,Finset.mem_filter,col,Fin.ext_iff,c'] at hv ⊢
            obtain ⟨hvS,hvcol⟩ := hv
            have hva : v≠a := by rintro rfl;simp at hvcol;exact hca hvcol.symm
            have hvb : v≠b := by rintro rfl;simp [hab.symm] at hvcol;exact hcz (Fin.ext hvcol)
            simp only [hva,hvb,↓reduceIte] at hvcol
            have hvU : v∈U := by rcases Finset.mem_insert.mp hvS with rfl | h;exact absurd rfl hva;exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU,hvcol⟩
          have haP : a∉P := by intro hm;simp only [P,Finset.mem_filter,col,↓reduceIte,Fin.ext_iff] at hm;exact hca hm.2.symm
          have hbP : b∉P := by intro hm;simp only [P,Finset.mem_filter,col,hab.symm,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b=bin d b a := by rcases d01 with rfl | rfl <;> simp [bin,BitVec.and_comm,BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card=U.card+1 := by
        rw [Finset.insert_eq_of_mem hbU,Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=b then ⟨k+2 - (insert (bin d a b) U).card,by omega⟩
        else if v=a then ⟨(col' (bin d a b)).val,by have := (col' (bin d a b)).isLt;omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      by_cases hcb : c.val=k+2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={b} := by
          ext v;simp only [Finset.mem_filter,Finset.mem_singleton,col,Fin.ext_iff,hcb]
          constructor
          · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv;have := (col' (bin d a b)).isLt;omega
            · dsimp at hv;have := (col' v).isLt;omega
          · rintro rfl;simp
        rw [hfilt];exact kwIndep_singleton _ T b
      · have hclt : c.val < k+2 - (insert (bin d a b) U).card := by have := c.isLt;omega
        let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,hclt⟩
        by_cases hcz : col' (bin d a b)=c'
        · have hczv : (col' (bin d a b)).val=c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v=>col v=c) =
              insert a ((((insert (bin d a b) U).filter (fun v=>col' v=c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_erase,col,Fin.ext_iff,c']
            constructor
            · rintro ⟨hvS,hvcol⟩
              by_cases hvb : v=b
              · subst hvb;simp at hvcol;exact absurd hvcol.symm hcb
              · by_cases hva : v=a
                · exact Or.inl hva
                · simp only [hvb,hva,↓reduceIte] at hvcol
                  have hvU : v∈U := by rcases hvS with rfl | rfl | h;exact absurd rfl hva;exact absurd rfl hvb;exact h
                  exact Or.inr ⟨hvb,fun h=>hzU (h ▸ hvU),Or.inr hvU,hvcol⟩
            · rintro (rfl | ⟨hvb,hvz,hv',hvcol⟩)
              · exact ⟨Or.inl rfl,by simp [hab,hczv]⟩
              · have hvU : v∈U := hv'.resolve_left hvz
                have hva : v≠a := fun h=>haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU),by simp [hvb,hva,hvcol]⟩
          rw [hfilt,Finset.insert_comm a b U]
          have hmem' : bin d b a∈(insert (bin d b a) U).filter (fun v=>col' v=c') := by
            rw [←hcomm];exact Finset.mem_filter.mpr ⟨by simp,hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm];exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v=>col' v=c')) := by
            rw [←hcomm];exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1;exact h1
        · let P := (insert a (insert b U)).filter (fun v=>col v=c)
          have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
            intro v hv;simp only [P,Finset.mem_filter,col,Fin.ext_iff,c'] at hv ⊢
            obtain ⟨hvS,hvcol⟩ := hv
            have hvb : v≠b := by rintro rfl;simp at hvcol;exact hcb hvcol.symm
            have hva : v≠a := by rintro rfl;simp [hab] at hvcol;exact hcz (Fin.ext hvcol)
            simp only [hvb,hva,↓reduceIte] at hvcol
            have hvU : v∈U := by rcases Finset.mem_insert.mp hvS with rfl | h;exact absurd rfl hva;exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU,hvcol⟩
          have hbP : b∉P := by intro hm;simp only [P,Finset.mem_filter,col,↓reduceIte,Fin.ext_iff] at hm;exact hcb hm.2.symm
          have haP : a∉P := by intro hm;simp only [P,Finset.mem_filter,col,hab,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card=U.card+2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab,haU]),Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=a∨v=b then ⟨(col' (bin d a b)).val,by have := (col' (bin d a b)).isLt;omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,by have := c.isLt;omega⟩
      by_cases hcz : col' (bin d a b)=c'
      · have hczv : (col' (bin d a b)).val=c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v=>col v=c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v=>col' v=c')).erase (bin d a b))) := by
          ext v
          simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_erase,col,Fin.ext_iff,c']
          constructor
          · rintro ⟨hvS,hvcol⟩
            by_cases hva : v=a
            · exact Or.inl hva
            · by_cases hvb : v=b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva,hvb,or_self,↓reduceIte] at hvcol
                have hvU : v∈U := by rcases hvS with rfl | rfl | h;exact absurd rfl hva;exact absurd rfl hvb;exact h
                exact Or.inr (Or.inr ⟨fun h=>hzU (h ▸ hvU),Or.inr hvU,hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz,hv',hvcol⟩)
            · exact ⟨Or.inl rfl,by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl),by simp [hczv]⟩
            · have hvU : v∈U := hv'.resolve_left hvz
              have hva : v≠a := fun h=>haU (h ▸ hvU)
              have hvb : v≠b := fun h=>hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU),by simp [hva,hvb,hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp,hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v=>col v=c)
        have haP : a∉P := by intro hm;simp only [P,Finset.mem_filter,col,true_or,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
        have hbP : b∉P := by intro hm;simp only [P,Finset.mem_filter,col,or_true,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
        have hPU : P⊆U := by
          intro v hv;have hvS := (Finset.mem_filter.mp hv).1
          exact ((Finset.mem_insert.mp hvS).resolve_left (fun h=>haP (h ▸ hv)) |> Finset.mem_insert.mp).resolve_left (fun h=>hbP (h ▸ hv))
        have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v≠a := fun h=>haU (h ▸ hvU)
          have hvb : v≠b := fun h=>hbU (h ▸ hvU)
          have hvcol := (Finset.mem_filter.mp hv).2
          simp only [col,hva,hvb,or_self,↓reduceIte,Fin.ext_iff] at hvcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvU,Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
def kwEdgeF (l : List Nat) (q : KwD) : Option (Nat×Nat) :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  bif only l q.1 q.2.2.1 a&&only l q.2.2.2.1 q.2.1 a &&
      only l q.1 q.2.2.2.2.1 b&&only l q.2.2.2.2.2 q.2.1 b&&!(Nat.beq a b) then
    some (a,b)
  else none
private lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),W a∈(l.map W).toFinset ∧
      bit ⟨p,hp⟩ (W a)=true∧bit ⟨n,hn⟩ (W a)=false ∧
      ∀ u∈(l.map W).toFinset,u≠W a → ¬(bit ⟨p,hp⟩ u=true∧bit ⟨n,hn⟩ u=false) := by
  simp only [only,allR_eq,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  obtain ⟨v,hv,hpv,hnv⟩ := mono_row_difference run rfl (r := ⟨p,hp⟩) (s := ⟨n,hn⟩)
    (by rw [bit_W];exact tp) (by rw [bit_W];exact tn)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hpv hnv
  have hxa : x=a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv;exact Bool.noConfusion hpv
    · rw [h] at hnv;exact Bool.noConfusion hnv
    · exact Nat.eq_of_beq_eq_true h
  subst hxa
  refine ⟨hp,hn,hv,by rw [bit_W];exact hpv,by rw [bit_W];exact hnv,?_⟩
  intro u hu hne ⟨hpu,hnu⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu;exact Bool.noConfusion hpu
  · rw [h] at hnu;exact Bool.noConfusion hnu
  · exact hne (by rw [Nat.eq_of_beq_eq_true h])
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x∈l,x < 2^64)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m,KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v=>col v=c))
    {q : KwD} (hT : kwOK T q=true) {a b : Nat} (he : kwEdgeF l q=some (a,b)) :
    col (W a)≠col (W b) := by
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  dsimp only [kwEdgeF] at he
  cases hchk : (only l q.1 q.2.2.1 (findW l q.1 q.2.2.1)&&only l q.2.2.2.1 q.2.1 (findW l q.1 q.2.2.1) &&
      only l q.1 q.2.2.2.2.1 (findW l q.1 q.2.2.2.2.1)&&only l q.2.2.2.2.2 q.2.1 (findW l q.1 q.2.2.2.2.1) &&
      !(Nat.beq (findW l q.1 q.2.2.1) (findW l q.1 q.2.2.2.2.1)))
  · rw [hchk,Bool.cond_false] at he;cases he
  · rw [hchk,Bool.cond_true] at he
    have ha_eq : a=findW l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b=findW l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq;subst hb_eq
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,hne⟩ := hchk
    obtain ⟨hp,hna,haM,hpa1,hna1,ho1⟩ := only_in_live run h1 t1 t5
    obtain ⟨hpa,hn,_,hpa2,hna2,ho2⟩ := only_in_live run h2 t2 t4
    obtain ⟨_,hnb,hbM,hpb1,hnb1,ho3⟩ := only_in_live run h3 t1 t6
    obtain ⟨hpb,_,_,hpb2,hnb2,ho4⟩ := only_in_live run h4 t3 t4
    intro hceq
    let c := col (W (findW l q.1 q.2.2.1))
    obtain ⟨own,_,huniq,hrect,hcov⟩ := hcol c
    have haP : W (findW l q.1 q.2.2.1)∈(l.map W).toFinset.filter (fun v=>col v=c) := Finset.mem_filter.mpr ⟨haM,rfl⟩
    have hbP : W (findW l q.1 q.2.2.2.2.1)∈(l.map W).toFinset.filter (fun v=>col v=c) := Finset.mem_filter.mpr ⟨hbM,hceq.symm⟩
    have oa1 := hcov _ haP ⟨q.1,hp⟩ ⟨q.2.2.1,hna⟩ (by rw [bit_W];exact t1) (by rw [bit_W];exact t5) hpa1 hna1 ho1
    have oa2 := hcov _ haP ⟨q.2.2.2.1,hpa⟩ ⟨q.2.1,hn⟩ (by rw [bit_W];exact t2) (by rw [bit_W];exact t4) hpa2 hna2 ho2
    have oa := hrect _ _ _ _ _ oa1 oa2
    have ob1 := hcov _ hbP ⟨q.1,hp⟩ ⟨q.2.2.2.2.1,hnb⟩ (by rw [bit_W];exact t1) (by rw [bit_W];exact t6) hpb1 hnb1 ho3
    have ob2 := hcov _ hbP ⟨q.2.2.2.2.2,hpb⟩ ⟨q.2.1,hn⟩ (by rw [bit_W];exact t3) (by rw [bit_W];exact t4) hpb2 hnb2 ho4
    have ob := hrect _ _ _ _ _ ob1 ob2
    have hW := huniq _ _ _ _ oa ob
    have fw : ∀ p n,findW l p n < 2^64 := by
      intro p n
      suffices h : ∀ (m : List Nat),(∀ y∈m,y < 2^64) → findW m p n < 2^64 from h l lt
      intro m hm;induction m with
      | nil=>exact Nat.two_pow_pos 64
      | cons x xs ih =>
        change (bif x.testBit p&&!x.testBit n then x else findW xs p n) < 2^64
        cases (x.testBit p&&!x.testBit n)
        · exact ih (fun y hy=>hm y (by simp [hy]))
        · exact hm x (by simp)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq,Nat.beq_refl] at hne;exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0),kwEdgeF l (kwAt e1),kwEdgeF l (kwAt e2) with
  | some (a,b),some (b',c),some (c',a') =>
    Nat.beq b b'&&Nat.beq c c'&&Nat.beq a a'
  | _,_,_=>false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length=k) (lt : ∀ x∈l,x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0)=true) (h1 : kwOK T (kwAt e1)=true) (h2 : kwOK T (kwAt e2)=true)
    (h : kwK3 kwAt l e0 e1 e2=true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card=k := by rw [List.toFinset_card_of_nodup nd,List.length_map,size]
  have hle : k'+2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col,hcol⟩ := kwCover_live run
  unfold kwK3 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none=>rw [r0] at h;cases h
  | some p0 =>
    cases r1 : kwEdgeF l (kwAt e1) with
    | none=>rw [r0,r1] at h;cases h
    | some p1 =>
      cases r2 : kwEdgeF l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h
        simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeF_diff lt run hcol h0 r0
        have d1 := kwEdgeF_diff lt run hcol h1 r1
        have d2 := kwEdgeF_diff lt run hcol h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2,←Nat.eq_of_beq_eq_true h.2] at d2
        have c0 := (col (W p0.1)).isLt;have c1 := (col (W p0.2)).isLt;have c2 := (col (W p1.2)).isLt
        have n0 : (col (W p0.1)).val≠(col (W p0.2)).val := fun e=>d0 (Fin.ext e)
        have n1 : (col (W p0.2)).val≠(col (W p1.2)).val := fun e=>d1 (Fin.ext e)
        have n2 : (col (W p1.2)).val≠(col (W p0.1)).val := fun e=>d2 (Fin.ext e)
        omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0),kwEdgeF l (kwAt e1),kwEdgeF l (kwAt e2),
        kwEdgeF l (kwAt e3),kwEdgeF l (kwAt e4),kwEdgeF l (kwAt e5) with
  | some (a,b),some (a1,c),some (a2,d),some (b1,c1),some (b2,d1),some (c2,d2) =>
    Nat.beq a a1&&Nat.beq a a2&&Nat.beq b b1&&Nat.beq b b2&&Nat.beq c c1&&Nat.beq c c2&&Nat.beq d d1&&Nat.beq d d2
  | _,_,_,_,_,_=>false
theorem kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length+1=k) (lt : ∀ x∈l,x < 2^64)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0)=true) (h1 : kwOK T (kwAt e1)=true) (h2 : kwOK T (kwAt e2)=true)
    (h3 : kwOK T (kwAt e3)=true) (h4 : kwOK T (kwAt e4)=true) (h5 : kwOK T (kwAt e5)=true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5=true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card+1=k := by rw [List.toFinset_card_of_nodup nd,List.length_map,size]
  have hle : k'+2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col,hcol⟩ := kwCover_live run
  unfold kwK4 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none=>rw [r0] at h;cases h
  | some p0 =>
  cases r1 : kwEdgeF l (kwAt e1) with
  | none=>rw [r0,r1] at h;cases h
  | some p1 =>
  cases r2 : kwEdgeF l (kwAt e2) with
  | none=>rw [r0,r1,r2] at h;cases h
  | some p2 =>
  cases r3 : kwEdgeF l (kwAt e3) with
  | none=>rw [r0,r1,r2,r3] at h;cases h
  | some p3 =>
  cases r4 : kwEdgeF l (kwAt e4) with
  | none=>rw [r0,r1,r2,r3,r4] at h;cases h
  | some p4 =>
  cases r5 : kwEdgeF l (kwAt e5) with
  | none=>rw [r0,r1,r2,r3,r4,r5] at h;cases h
  | some p5 =>
    rw [r0,r1,r2,r3,r4,r5] at h
    simp only [Bool.and_eq_true] at h
    have d0 := kwEdgeF_diff lt run hcol h0 r0
    have d1 := kwEdgeF_diff lt run hcol h1 r1
    have d2 := kwEdgeF_diff lt run hcol h2 r2
    have d3 := kwEdgeF_diff lt run hcol h3 r3
    have d4 := kwEdgeF_diff lt run hcol h4 r4
    have d5 := kwEdgeF_diff lt run hcol h5 r5
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1] at d1
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2] at d2
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.2,←Nat.eq_of_beq_eq_true h.1.1.1.2] at d3
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.2,←Nat.eq_of_beq_eq_true h.1.2] at d4
    rw [←Nat.eq_of_beq_eq_true h.1.1.2,←Nat.eq_of_beq_eq_true h.2] at d5
    have ca := (col (W p0.1)).isLt;have cb := (col (W p0.2)).isLt
    have cc := (col (W p1.2)).isLt;have cd := (col (W p2.2)).isLt
    have nab : (col (W p0.1)).val≠(col (W p0.2)).val := fun e=>d0 (Fin.ext e)
    have nac : (col (W p0.1)).val≠(col (W p1.2)).val := fun e=>d1 (Fin.ext e)
    have nad : (col (W p0.1)).val≠(col (W p2.2)).val := fun e=>d2 (Fin.ext e)
    have nbc : (col (W p0.2)).val≠(col (W p1.2)).val := fun e=>d3 (Fin.ext e)
    have nbd : (col (W p0.2)).val≠(col (W p2.2)).val := fun e=>d4 (Fin.ext e)
    have ncd : (col (W p1.2)).val≠(col (W p2.2)).val := fun e=>d5 (Fin.ext e)
    omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n,bit p T=true → bit n T=false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v∈S∧bit p v=pol v∧bit n v=!(pol v)) ∧
  (∀ v w p n,owns v p n → owns w p n → v=w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns,KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d=3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d=2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d=0 then (if pz then bit n a=false else bit p a=false)
  else if d=1 then (if pz then bit p a=true else bit n a=true)
  else if d=2 then (if pz then bit n a=false else bit p a=false)
  else (if pz then bit n a=true else bit p a=true)
private lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b)=pz) (hnz : bit n (bin d a b)=!pz) :
    (uPickA d pz a p n → bit p a=uPolA d pz∧bit n a=!(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b=uPolB d pz∧bit n b=!(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d=0∨d=1∨d=2∨d=3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA,uPolA,uPolB,pa,na,pb,nb'] at hpz hnz ⊢
private lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2=>by assumption,fun h1 h2=>by assumption⟩
theorem kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _=>true,fun v p n=>v=T∧bit p T=true∧bit n T=false,?_,?_,?_,?_⟩
  · intro p n hp hn;exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩;exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩;rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn'⟩;exact ⟨rfl,hp,hn'⟩
theorem kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a≠b) (ha : a∉U) (hb : b∉U) (hz : bin d a b∉U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol',own',htot',hval',huniq',hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v=>if v=a then uPolA d pz else if v=b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v∈U∧own' v p n) ∨
    (own' z p n∧((v=a∧uPickA d pz a p n)∨(v=b∧¬uPickA d pz a p n)))
  refine ⟨pol,own,?_,?_,?_,?_⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := htot' p n hp hn
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a,Or.inr ⟨hv,Or.inl ⟨rfl,hpa⟩⟩⟩
      · exact ⟨b,Or.inr ⟨hv,Or.inr ⟨rfl,hpa⟩⟩⟩
    · exact ⟨v,Or.inl ⟨hvU,hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU,ho⟩ | ⟨ho,⟨hveq,hpa⟩ | ⟨hveq,hpa⟩⟩
    · have hva : v≠a := fun h=>ha (h ▸ hvU)
      have hvb : v≠b := fun h=>hb (h ▸ hvU)
      obtain ⟨_,hpv,hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU),by simp [pol,hva,hvb,hpv,hnv]⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp,by simp [pol,hv.1,hv.2]⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp,by simp [pol,hab.symm,hv.1,hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU,ho1⟩ | ⟨ho1,⟨hv,hpa1⟩ | ⟨hv,hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU,ho2⟩ | ⟨ho2,⟨hw,hpa2⟩ | ⟨hw,hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2;rw [e] at hvU;exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2;rw [e] at hvU;exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2;rw [←e] at hwU;exact absurd hwU hz
    · rw [hv,hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2;rw [←e] at hwU;exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv,hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU,ho1⟩ | ⟨ho1,⟨e1,hpa1⟩ | ⟨e1,hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU,ho2⟩ | ⟨ho2,⟨e2,hpa2⟩ | ⟨e2,hpa2⟩⟩
    · exact Or.inl ⟨hvU,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2,Or.inl ⟨e1,(uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2,Or.inr ⟨e1,(uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
theorem kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card=k+1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeafU T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b∉U := fun h=>hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a∉U := by intro h;rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a∈insert b U)] at tight;omega
    have hb : b∉U := by intro h;rw [Finset.insert_eq_of_mem h] at tight le1;omega
    have eq : (insert (bin d a b) U).card=k+1 := by rw [Finset.card_insert_of_notMem fresh];omega
    have hd4 : d < 4 := by rcases hd with h | ⟨_,h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig),A⊆S∧KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n,own0 v p n → v∈S \ A∧bit p v=pol0 v∧bit n v=!(pol0 v)) ∧
      (∀ v w p n,own0 v p n → own0 w p n → v=w) ∧
      (∀ v p n p' n',own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n,bit p T=true → bit n T=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
private lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a≠b) (haU : a∈U) (hbU : b∉U) (hzU : bin d a b∉U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol',own',htot',hval',huniq',hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U)=insert b U := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU)
  refine ⟨{a},a,by simp,kwLeafU a,fun v=>if v=b then uPolB d pz else pol' v,
    fun v p n=>(v∈U.erase a∧own' v p n)∨(own' z p n∧v=b∧¬uPickA d pz a p n),?_,?_,?_,?_⟩
  · intro v p n ho
    rcases ho with ⟨hv,ho⟩ | ⟨ho,hveq,hnb⟩
    · obtain ⟨hva,hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v≠b := fun h=>hbU (h ▸ hvU)
      obtain ⟨_,hpv,hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU),by simp [hva]⟩,by simp [hvb,hpv,hnv]⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp,by simp [hab.symm]⟩,by simp [hv.1,hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,hv,_⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,hw,_⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v∈U := Finset.mem_of_mem_erase hv;rw [huniq' v z p n ho1 ho2] at hvU;exact absurd hvU hzU
    · have hwU : w∈U := Finset.mem_of_mem_erase hw;rw [←huniq' z w p n ho1 ho2] at hwU;exact absurd hwU hzU
    · rw [hv,hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,rfl,hnb1⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,e2,hnb2⟩
    · exact Or.inl ⟨hv,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2,rfl,(uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v,hv⟩ := htot' p n hpT hnT
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right;obtain ⟨_,hpz,hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1,ha1.2];cases uPolA d pz <;> simp
      · left;exact ⟨b,Or.inr ⟨hv,rfl,hpa⟩⟩
    · by_cases hva : v=a
      · subst hva;right;obtain ⟨_,hpv,hnv⟩ := hval' v p n hv
        rw [hpv,hnv];cases pol' v <;> simp
      · left;exact ⟨v,Or.inl ⟨Finset.mem_erase.mpr ⟨hva,hvU⟩,hv⟩⟩
theorem kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card=k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have hzU : bin d a b∉U := fun h=>hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_,h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card=U.card+1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a∈U
    · by_cases hbU : b∈U
      · rw [Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU] at hcard;omega
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU),Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b∈U
      · rw [Finset.insert_eq_of_mem hbU,Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_,h⟩ <;> omega
        have hbf : bin d a b=bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a∉U := by rw [←hbf];exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf];exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card=k+1 := by rw [←hbf];omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab,haU]),Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A,g,hAS',hAg,pol0,own0,hval0,huniq0,hrect0,hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z∈A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z⊆U := by
            intro v hv;obtain ⟨hvz,hvA⟩ := Finset.mem_erase.mp hv
            exact (Finset.mem_insert.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z)=A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g;rw [hAeq];exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h=>haU (hAEU h)) (fun h=>hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A'=insert z U \ A := by
            ext v;simp only [A',Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU,hva,hvb,hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU,fun h=>hvA ⟨fun e=>hzU (e ▸ hvU),h⟩⟩
            · rintro ⟨rfl | hvU,hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU),fun e=>haU (e ▸ hvU),fun e=>hbU (e ▸ hvU),fun h=>hvA h.2⟩
          refine ⟨A',g,?_,hAg',pol0,own0,?_,huniq0,hrect0,hcov0⟩
          · intro v hv;rcases Finset.mem_insert.mp hv with rfl | hv1;simp
            rcases Finset.mem_insert.mp hv1 with rfl | hv2;simp
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAEU hv2))
          · intro v p n ho;rw [hsdiff];exact hval0 v p n ho
        · have hAU : A⊆U := fun v hv=>(Finset.mem_insert.mp (hAS' hv)).resolve_left (fun e=>hzA (e ▸ hv))
          have haA : a∉A := fun h=>haU (hAU h)
          have hbA : b∉A := fun h=>hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v=>if v=a then uPolA d pz else if v=b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v∈U \ A∧own0 v p n) ∨
            (own0 z p n∧((v=a∧uPickA d pz a p n)∨(v=b∧¬uPickA d pz a p n)))
          refine ⟨A,g,fun v hv=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAU hv)),hAg,
            pol,own,?_,?_,?_,?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA,ho⟩ | ⟨ho,⟨hveq,hpa⟩ | ⟨hveq,hpa⟩⟩
            · obtain ⟨hvU,hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v≠a := fun h=>haU (h ▸ hvU)
              have hvb : v≠b := fun h=>hbU (h ▸ hvU)
              obtain ⟨_,hpv,hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU),hvA⟩,by simp [pol,hva,hvb,hpv,hnv]⟩
            · subst v
              obtain ⟨_,hpz,hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp,haA⟩,by simp [pol,hv.1,hv.2]⟩
            · subst v
              obtain ⟨_,hpz,hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp,hbA⟩,by simp [pol,hab.symm,hv.1,hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,⟨hv,hpa1⟩ | ⟨hv,hpa1⟩⟩ <;>
              rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,⟨hw,hpa2⟩ | ⟨hw,hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v∈U := (Finset.mem_sdiff.mp hv).1;rw [huniq0 v z p n ho1 ho2] at hvU;exact absurd hvU hzU
            · have hvU : v∈U := (Finset.mem_sdiff.mp hv).1;rw [huniq0 v z p n ho1 ho2] at hvU;exact absurd hvU hzU
            · have hwU : w∈U := (Finset.mem_sdiff.mp hw).1;rw [←huniq0 z w p n ho1 ho2] at hwU;exact absurd hwU hzU
            · rw [hv,hw]
            · exact absurd hpa1 hpa2
            · have hwU : w∈U := (Finset.mem_sdiff.mp hw).1;rw [←huniq0 z w p n ho1 ho2] at hwU;exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv,hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,⟨e1,hpa1⟩ | ⟨e1,hpa1⟩⟩ <;>
              rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,⟨e2,hpa2⟩ | ⟨e2,hpa2⟩⟩
            · exact Or.inl ⟨hv,hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2,Or.inl ⟨e1,(uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2,Or.inr ⟨e1,(uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v,hv⟩ | hg
            · obtain ⟨hvSA,_,_⟩ := hval0 v p n hv
              obtain ⟨hvS',hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases Finset.mem_insert.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a,Or.inr ⟨hv,Or.inl ⟨rfl,hpa⟩⟩⟩
                · exact Or.inl ⟨b,Or.inr ⟨hv,Or.inr ⟨rfl,hpa⟩⟩⟩
              · exact Or.inl ⟨v,Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU,hvA⟩,hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64&&Nat.blt n 64&&allR (fun x=>(Nat.testBit x p == Nat.testBit x n)||Nat.beq x a) l
def findWU (l : List Nat) (p n : Nat) : Nat := List.rec 0 (fun x _ ih=>bif Nat.testBit x p != Nat.testBit x n then x else ih) l
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a&&onlyU l q.2.2.2.1 q.2.1 a&&(Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat×Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a&&onlyU l q.2.2.2.1 q.2.1 a&&(Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b&&onlyU l q.2.2.2.2.2 q.2.1 b&&(Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a,b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
private lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),own (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [onlyU,allR_eq,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.1 ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W];exact tp) (by rw [bit_W];exact tn)
  obtain ⟨hm,h1,h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1,h2] at heq;cases pol (W x) <;> simp at heq
  · rw [Nat.eq_of_beq_eq_true hxa] at hv;exact hv
private lemma findWU_lt {l : List Nat} (lt : ∀ x∈l,x < 2^64) (p n : Nat) : findWU l p n < 2^64 := by
  revert lt;induction l with
  | nil=>intro _;exact Nat.two_pow_pos 64
  | cons x xs ih =>
    intro lt
    change (bif x.testBit p != x.testBit n then x else findWU xs p n) < 2^64
    cases (x.testBit p != x.testBit n)
    · exact ih (fun y hy=>lt y (by simp [hy]))
    · exact lt x (by simp)

theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length=k+1)
    (lt : ∀ x∈l,x < 2^64) (q : KwD) (hT : kwOK T q=true) (h : kwListU l q=true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨pol,own,H⟩ := kwTightU run (by rw [List.toFinset_card_of_nodup nd,List.length_map];omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent,Bool.cond_false] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1)&&onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk,Bool.cond_false] at h;cases h
    · simp only [Bool.and_eq_true,Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,h3⟩,h4⟩,_⟩,hne⟩ := hchk
      obtain ⟨_,_,oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_,_,oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_,_,ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_,_,ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq,Nat.beq_refl] at hne;exact Bool.noConfusion hne
  · rw [hsent,Bool.cond_true] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk,Bool.cond_false] at h;cases h
    · simp only [Bool.and_eq_true,bne_iff_ne] at hchk
      obtain ⟨⟨h1,h2⟩,hdiff⟩ := hchk
      obtain ⟨hp1,_,oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2,_,oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
private lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A⊆(l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n,own0 v p n → v∈(l.map W).toFinset \ A∧bit p v=pol0 v∧bit n v=!(pol0 v))
    (hcov0 : ∀ p n,bit p (W T)=true → bit n (W T)=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
    (h : onlyU l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),
      (W a∈(l.map W).toFinset \ A∧own0 (W a) ⟨p,hp⟩ ⟨n,hn⟩) ∨
      (W a∈A∧((bit ⟨p,hp⟩ g=true∧bit ⟨n,hn⟩ g=false∧ownA (W a) ⟨p,hp⟩ ⟨n,hn⟩) ∨
                  (bit ⟨p,hp⟩ g=false∧bit ⟨n,hn⟩ g=true∧ownA (W a) ⟨n,hn⟩ ⟨p,hp⟩))) := by
  simp only [onlyU,allR_eq,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  have huniq : ∀ v∈(l.map W).toFinset,bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v → v=W a := by
    intro v hv hne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W,bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [Nat.eq_of_beq_eq_true hxa]
  rcases hcov0 ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W];exact tp) (by rw [bit_W];exact tn) with ⟨v,hv⟩ | hg
  · obtain ⟨hvSA,h1,h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v := by rw [h1,h2];cases pol0 v <;> simp
    have hva : v=W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva;exact Or.inl ⟨hvSA,hv⟩
  · cases hpg : bit ⟨p,hp⟩ g <;> cases hng : bit ⟨n,hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v,hv⟩ := hAg.1 ⟨n,hn⟩ ⟨p,hp⟩ hng hpg
      obtain ⟨hvA,h1,h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v := by rw [h1,h2];cases polA v <;> simp
      have hva : v=W a := huniq v (hAS hvA) hne
      subst hva;exact Or.inr ⟨hvA,Or.inr ⟨rfl,rfl,hv⟩⟩
    · obtain ⟨v,hv⟩ := hAg.1 ⟨p,hp⟩ ⟨n,hn⟩ hpg hng
      obtain ⟨hvA,h1,h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v := by rw [h1,h2];cases polA v <;> simp
      have hva : v=W a := huniq v (hAS hvA) hne
      subst hva;exact Or.inr ⟨hvA,Or.inl ⟨rfl,rfl,hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
private lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A⊆(l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n,own0 v p n → v∈(l.map W).toFinset \ A∧bit p v=pol0 v∧bit n v=!(pol0 v))
    (hcov0 : ∀ p n,bit p (W T)=true → bit n (W T)=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
    {q : KwD} (hT : kwOK T q=true) (hp : kwPolU l q=some a) : W a∈A := by
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,_⟩,t4⟩,t5⟩,_⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk,Bool.cond_false] at hp;cases hp
  · rw [hchk,Bool.cond_true] at hp
    have ha_eq : a=findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [Bool.and_eq_true,bne_iff_ne] at hchk
    obtain ⟨⟨h1,h2⟩,hdiff⟩ := hchk
    obtain ⟨hp1,_,r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2,_,r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1,ho1⟩ | ⟨hA1,_⟩
    · rcases r2 with ⟨_,ho2⟩ | ⟨hA2,_⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
private lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x∈l,x < 2^64)
    (hAS : A⊆(l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n,own0 v p n → v∈(l.map W).toFinset \ A∧bit p v=pol0 v∧bit n v=!(pol0 v))
    (huniq0 : ∀ v w p n,own0 v p n → own0 w p n → v=w)
    (hrect0 : ∀ v p n p' n',own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n,bit p (W T)=true → bit n (W T)=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
    {q : KwD} (hT : kwOK T q=true) (he : kwEdgeU l q=some (a,b)) :
    (W a∈A)↔(W b∉A) := by
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1)&&onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk,Bool.cond_false] at he;cases he
  · rw [hchk,Bool.cond_true] at he
    have ha_eq : a=findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b=findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq;subst hb_eq
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,hpa_eq⟩,h3⟩,h4⟩,hpb_eq⟩,hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1)≠W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee;have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this,Nat.beq_refl] at hne;exact Bool.noConfusion hne
    obtain ⟨hp,hna,ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa,hn,ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_,hnb,rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb,_,rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x∈A) (hxe : Nat.testBit x q.1=Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1,hp⟩ g=true∧bit ⟨q.2.2.1,hna⟩ g=false∧ownA (W x) ⟨q.1,hp⟩ ⟨q.2.2.1,hna⟩) ∨
              (bit ⟨q.1,hp⟩ g=false∧bit ⟨q.2.2.1,hna⟩ g=true∧ownA (W x) ⟨q.2.2.1,hna⟩ ⟨q.1,hp⟩))
        (r2 : (bit ⟨q.2.2.2.1,hpa⟩ g=true∧bit ⟨q.2.1,hn⟩ g=false∧ownA (W x) ⟨q.2.2.2.1,hpa⟩ ⟨q.2.1,hn⟩) ∨
              (bit ⟨q.2.2.2.1,hpa⟩ g=false∧bit ⟨q.2.1,hn⟩ g=true∧ownA (W x) ⟨q.2.1,hn⟩ ⟨q.2.2.2.1,hpa⟩)),
        (bit ⟨q.1,hp⟩ g=true∧ownA (W x) ⟨q.1,hp⟩ ⟨q.2.1,hn⟩) ∨
        (bit ⟨q.1,hp⟩ g=false∧ownA (W x) ⟨q.2.1,hn⟩ ⟨q.1,hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg,_,o1⟩ | ⟨hpg,_,o1⟩ <;> rcases r2 with ⟨_,_,o2⟩ | ⟨_,_,o2⟩
      · exact Or.inl ⟨hpg,hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1;have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2;rw [hxe,v2] at v1;cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2;have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2;rw [hxe,v2] at v1;cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg,hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA,_⟩ | ⟨_,ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA,_⟩ | ⟨_,ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA,_⟩ | ⟨_,rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA,_⟩ | ⟨_,rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1,hp⟩ g=true∧ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1,hp⟩ ⟨q.2.1,hn⟩) ∨
                  (bit ⟨q.1,hp⟩ g=false∧ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1,hn⟩ ⟨q.1,hp⟩) := by
        rcases rb1' with ⟨hpg,_,o1⟩ | ⟨hpg,_,o1⟩ <;> rcases rb2' with ⟨_,_,o2⟩ | ⟨_,_,o2⟩
        · exact Or.inl ⟨hpg,hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1;have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2;rw [hpb_eq,v2] at v1;cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2;have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2;rw [hpb_eq,v2] at v1;cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg,hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1,oa⟩ | ⟨hg1,oa⟩ <;> rcases hb_o with ⟨hg2,ob⟩ | ⟨hg2,ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2;cases hg2
      · rw [hg1] at hg2;cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_,oa1⟩ | ⟨hA,_⟩
      · rcases ra2 with ⟨_,oa2⟩ | ⟨hA,_⟩
        · rcases rb1 with ⟨_,ob1⟩ | ⟨hA,_⟩
          · rcases rb2 with ⟨_,ob2⟩ | ⟨hA,_⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2&&Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0,kwPolU l (kwAt e1),kwEdgeU l (kwAt e2) with
    | some a,some b,some (a',b')=>Nat.beq a a'&&Nat.beq b b'
    | _,_,_=>false
  else
    match kwEdgeU l q0,kwEdgeU l (kwAt e1),kwEdgeU l (kwAt e2) with
    | some (a,b),some (b',c),some (c',a')=>Nat.beq b b'&&Nat.beq c c'&&Nat.beq a a'
    | _,_,_=>false
theorem kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length=k) (lt : ∀ x∈l,x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0)=true) (h1 : kwOK T (kwAt e1)=true) (h2 : kwOK T (kwAt e2)=true)
    (h : kwU1 kwAt l e0 e1 e2=true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card=k := by rw [List.toFinset_card_of_nodup nd,List.length_map,size]
  have hk_cases : k'+1=k∨k'=k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol,own,H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅,zero,Finset.empty_subset _,⟨fun _=>true,fun _ _ _=>False,?_,?_,?_,?_⟩,
        pol,own,?_,H.2.2.1,H.2.2.2,?_⟩
      · intro p n hp _;rw [bit_zero] at hp;cases hp
      · intro _ _ _ h;exact False.elim h
      · intro _ _ _ _ h;exact False.elim h
      · intro _ _ _ _ _ h;exact False.elim h
      · intro v p n ho;obtain ⟨hv,h1,h2⟩ := H.2.1 v p n ho;exact ⟨by simp [hv],h1,h2⟩
      · intro p n hp hn;exact Or.inl (H.1 p n hp hn)
    obtain ⟨A,g,hAS,⟨polA,ownA,hAg⟩,pol0,own0,hval0,huniq0,hrect0,hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2&&Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent,Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2,←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent,Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1,←Nat.eq_of_beq_eq_true h.2] at de
        tauto
  · obtain ⟨A,g,hAS,⟨polA,ownA,hAg⟩,pol0,own0,hval0,huniq0,hrect0,hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2&&Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent,Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2,←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent,Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1,←Nat.eq_of_beq_eq_true h.2] at de
        tauto
def hiM : Nat → Nat
  | 0=>0x2222222222222222
  | 1=>0x0c0c0c0c0c0c0c0c
  | 2=>0x00f000f000f000f0
  | 3=>0x0000ff000000ff00
  | _=>0x00000000ffff0000
def loM : Nat → Nat
  | 0=>0x4444444444444444
  | 1=>0x3030303030303030
  | 2=>0x0f000f000f000f00
  | 3=>0x00ff000000ff0000
  | _=>0x0000ffff00000000
def keM : Nat → Nat
  | 0=>0x9999999999999999
  | 1=>0xc3c3c3c3c3c3c3c3
  | 2=>0xf00ff00ff00ff00f
  | 3=>0xff0000ffff0000ff
  | _=>0xffff00000000ffff
def shM : Nat → Nat
  | 0=>1
  | 1=>2
  | 2=>4
  | 3=>8
  | _=>16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val+shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val=true∧(sig i r).val=r.val∧(decide (shM i ≤ r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i+r.val)=false) ∨
  ((keM i).testBit r.val=false∧shM i ≤ r.val∧(sig i r).val=r.val - shM i∧(hiM i).testBit (r.val - shM i)=true∧(loM i).testBit (shM i+r.val)=false) ∨
  ((keM i).testBit r.val=false∧(sig i r).val=shM i+r.val∧(decide (shM i ≤ r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i+r.val)=true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row),swapFacts i.val r∧sig i.val (sig i.val r)=r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v)=rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val=(((v.testBit r.val&&(keM i).testBit r.val) ||
      (decide (shM i ≤ r.val)&&(v.testBit (r.val - shM i)&&(hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i+r.val)&&(loM i).testBit (shM i+r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val=(decide (shM i ≤ r.val)&&(Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val=(Nat.land v (loM i)).testBit (shM i+r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val=r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3];simp
  · change (sig i r).val=r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val=shM i+r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3];simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i=>swapN i v) v
def sigN : List Nat → Row → Row
  | [],r=>r
  | i::l,r=>sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a)=rename (fun r=>g (f r)) a := by
  apply bit_ext;intro r;rw [bit_rename,bit_rename,bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i=>Nat.blt i 5)=true) :
    (∀ v,W (permN l v)=rename (sigN l) (W v))∧Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v=>?_,fun r=>⟨r,rfl⟩⟩
    apply bit_ext;intro r;rw [bit_rename];rfl
  | cons i l ih =>
    simp only [List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hl
    obtain ⟨ihW,ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r=>⟨sig i r,(swap_facts ⟨i,hl.1⟩ r).2⟩
    refine ⟨fun v=>?_,fun r=>by obtain ⟨r1,hr1⟩ := hsi r;obtain ⟨r2,hr2⟩ := ihS r1;exact ⟨r2,by simp [sigN,hr2,hr1]⟩⟩
    change W (permN l (swapN i v))=rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v),swap_ok i hl.1 v,rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i=>Nat.blt i 5)&&Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l=true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK,Bool.and_eq_true] at hT
  obtain ⟨hW,onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T,Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset=(s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,hW]
  rw [this]
  exact r2
def picks : List Nat → List (Nat×List Nat)
  | []=>[]
  | x::xs=>(x,xs) :: (picks xs).map fun p=>(p.1,x::p.2)
def pairs : List Nat → List (Nat×Nat×List Nat)
  | []=>[]
  | x::xs=>((picks xs).map fun p=>(x,p.1,p.2)) ++ (pairs xs).map fun p=>(p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a∈l) : ∃ p∈picks l,p.1=a∧(a::p.2).Perm l := by
  induction l with
  | nil=>cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a∈l) (hb : b∈l) (hab : a≠b) :
    ∃ p∈pairs l,(p.1::p.2.1::p.2.2).Perm l∧((p.1=a∧p.2.1=b)∨(p.1=b∧p.2.1=a)) := by
  induction l with
  | nil=>cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c∈xs) : ∃ p∈pairs (x::xs),(p.1::p.2.1::p.2.2).Perm (x::xs)∧p.1=x∧p.2.1=c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x=>Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[]=>true
  | x::xs,y::ys=>Nat.beq x y&&beqL xs ys
  | _,_=>false
theorem beqL_ok {a b : List Nat} (h : beqL a b=true) : a=b := by
  induction a generalizing b with
  | nil=>cases b with
    | nil=>rfl
    | cons=>simp [beqL] at h
  | cons x xs ih=>cases b with
    | nil=>simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | []=>[z]
  | x::xs=>bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v∈ins z l↔v=z∨v∈l := by
  induction l with
  | nil=>simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset=(kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def bl (b : Bool) : Nat := bif b then 1 else 0
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0,_=>true
  | m+1,i=>f i&&span f m (i+1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat},span f m lo=true → ∀ i,lo ≤ i → i < lo+m → f i=true
  | 0,_,_,_,h1,h2=>by omega
  | m+1,lo,h,i,h1,h2=>by
    simp only [span,Bool.and_eq_true] at h
    by_cases he : i=lo
    · subst he;exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j,lo ≤ j → j < lo+m → f j=true
abbrev D {f m lo} (h : span f m lo=true) : sp f m lo := span_ok h
abbrev ms := @mkSlice
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i,a ≤ i → i < b → P i) (h2 : ∀ i,b ≤ i → i < c → P i) :
    ∀ i,a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc
abbrev rs := @range_split
def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat×List (Nat×Nat×Nat)) : CutV :=
  let s := zAt c.1
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat×Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nKcs : Nat
  kcAt : Nat → List Nat
  nPerms : Nat
  permAt : Nat → List Nat
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v∈sortN l↔v∈l := by
  induction l with
  | nil=>simp [sortN]
  | cons x xs ih =>
    change v∈ins x (sortN xs)↔_
    rw [mem_ins,ih]
    simp
inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
abbrev L {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev N {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs,_=>vs
  | .n a b,k=>bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d
def mem1R (z : Nat) (l : List Nat) : Bool := anyR (fun x=>Nat.beq x z) l
theorem mem1R_eq (z : Nat) (l : List Nat) : mem1R z l=mem1 z l := anyR_eq _ l
def avR (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0||Nat.beq m d ||
    bif u then let dm := Nat.xor d m;anyR (fun x=>Nat.beq x m||Nat.beq x dm) P
    else anyR (Nat.beq m) P
theorem avR_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avR u d P v=av u d P v := by
  unfold avR av;cases u <;> simp only [Bool.cond_false,Bool.cond_true,anyR_eq]
def sumcR (d : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun v _ ih=>Nat.add (cn d v) ih) l
theorem sumcR_eq (d : Nat) (l : List Nat) : sumcR d l=sumc d l := by
  induction l with | nil=>rfl | cons v vs ih=>simp only [sumcR,sumc,←ih]
def cutEvalR (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  allR (avR u c.1 c.2.2.2) rest&&(bif ka then avR u c.1 c.2.2.2 a else true)&&(bif kb then avR u c.1 c.2.2.2 b else true) &&
  (bif avR u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumcR c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else avR u c.1 c.2.2.2 a&&avR u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumcR c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
theorem cutEvalR_eq (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) :
    cutEvalR u k rest a b z ka kb c=cutEval u k rest a b z ka kb c := by
  unfold cutEvalR cutEval keepB;rw [allR_eq,sumcR_eq,show avR u c.1 c.2.2.2=av u c.1 c.2.2.2 from funext (avR_eq u c.1 c.2.2.2)]
def sepFoldR (u : Bool) (pm : Nat) (l : List Nat) : Nat → Nat :=
  List.rec (fun acc=>acc) (fun w _ ih acc=>bif Nat.beq acc 0 then 0 else ih (sepStep u pm acc w)) l
theorem sepFoldR_eq (u : Bool) (pm : Nat) (l : List Nat) (acc : Nat) : sepFoldR u pm l acc=sepFold u pm acc l := by
  induction l generalizing acc with
  | nil=>rfl
  | cons w ws ih=>change (bif Nat.beq acc 0 then 0 else sepFoldR u pm ws (sepStep u pm acc w))=(bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws);rw [ih]
def sepPairR (u : Bool) (T : Nat) (posRows : List (Nat×Nat)) (rest : List Nat) : List (Nat×Nat×Nat) :=
  filterMapR (fun pm=>let m := sepFoldR u pm.2 rest (Nat.xor full T);bif Nat.beq m 0 then none else some (pm.1,pm.2,m)) posRows
theorem sepPairR_eq (u : Bool) (T : Nat) (posRows : List (Nat×Nat)) (rest : List Nat) :
    sepPairR u T posRows rest=sepPair u T posRows rest := by
  unfold sepPairR sepPair;rw [filterMapR_eq];congr 1;funext pm;rw [sepFoldR_eq]
def splitIdxR (idx : Nat) (xs : List (Nat×Nat×Nat)) : List (Nat×Nat)×List (Nat×Nat×Nat) :=
  List.rec ([],[]) (fun x rest ih=>bif Nat.beq x.1 idx then ((x.2.1,x.2.2) :: ih.1,ih.2) else ([],x :: rest)) xs
def allPairsIdxR (f : Nat×Nat×List Nat → List (Nat×Nat) → Bool)
    (ps : List (Nat×Nat×List Nat)) : Nat → List (Nat×Nat×Nat) → Bool :=
  List.rec (fun _ _=>true) (fun p _ ih idx sp=>let r := splitIdxR idx sp;f p r.1&&ih (Nat.add idx 1) r.2) ps
theorem allPairsIdxR_ok {f idx ps sp} (h : allPairsIdxR f ps idx sp=true) : ∀ p∈ps,∃ hs,f p hs=true := by
  induction ps generalizing idx sp with
  | nil=>intro p hp;cases hp
  | cons q ps ih=>simp only [allPairsIdxR,Bool.and_eq_true] at h;intro p hp;rcases List.mem_cons.mp hp with rfl | hp;exact ⟨_,h.1⟩;exact ih h.2 p hp
def insR (z : Nat) (l : List Nat) : List Nat :=
  List.rec [z] (fun x xs ih=>bif Nat.ble z x then z :: x :: xs else x :: ih) l
theorem insR_eq (z : Nat) (l : List Nat) : insR z l=ins z l := by
  induction l with | nil=>rfl | cons x xs ih=>change (bif Nat.ble z x then z :: x :: xs else x :: insR z xs)=(bif Nat.ble z x then z :: x :: xs else x :: ins z xs);rw [ih]
def kidNR (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  insR z (bif ka then insR a (bif kb then insR b rest else rest) else bif kb then insR b rest else rest)
theorem kidNR_eq (rest : List Nat) (a b z : Nat) (ka kb : Bool) : kidNR rest a b z ka kb=kidN rest a b z ka kb := by
  unfold kidNR kidN;simp only [insR_eq]
def sortNR (l : List Nat) : List Nat := List.rec [] (fun x _ ih=>insR x ih) l
theorem sortNR_eq (l : List Nat) : sortNR l=sortN l := by
  induction l with | nil=>rfl | cons x xs ih=>change insR x (sortNR xs)=ins x (sortN xs);rw [insR_eq,ih]
def permNR (l : List Nat) (v : Nat) : Nat := List.rec (fun x=>x) (fun i _ ih x=>ih (swapN i x)) l v
theorem permNR_eq (l : List Nat) (v : Nat) : permNR l v=permN l v := by
  induction l generalizing v with | nil=>rfl | cons i ls ih=>exact ih (swapN i v)
def beqLR (a : List Nat) : List Nat → Bool :=
  List.rec (fun b=>match b with | []=>true | _=>false)
    (fun x _ ih b=>match b with | []=>false | y :: ys=>Nat.beq x y&&ih ys) a
theorem beqLR_eq (a b : List Nat) : beqLR a b=beqL a b := by
  induction a generalizing b with | nil=>cases b <;> rfl | cons x xs ih=>cases b with | nil=>rfl | cons y ys=>change (Nat.beq x y&&beqLR xs ys)=(Nat.beq x y&&beqL xs ys);rw [ih]
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0,e1,e2]=>Nat.beq (lenR kd) k&&(bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0,e1,e2,e3,e4,e5]=>!u&&Nat.beq (Nat.add (lenR kd) 1) k&&kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _=>false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then Nat.blt i t.nCuts&&cutEvalR u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000;let kd := kidNR rest a b z ka kb
    Nat.blt j t.nKws&&Nat.beq (lenR kd) (Nat.add k 1)&&(bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := i - 10000;let kd := kidNR rest a b z ka kb
    Nat.blt j t.nKcs&&kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := i - 30000;let pi := code % t.nPerms;let nj := code / t.nPerms
    Nat.blt pi t.nPerms&&Nat.blt nj nextN &&
      let pl := t.permAt pi;let kd := kidNR rest a b z ka kb
      beqLR (bif pl.isEmpty then kd else sortNR (mapR (permNR pl) kd)) (nextAt nj)
def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0,_,acc=>acc
  | n+1,x,acc=>let v := x % 4096;bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat×Nat) : List Nat := unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0,_=>[]
  | n+1,x=>let v := x % 4096;bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat×List Nat
  | []=>([],[])
  | w :: ws=>let h := unpackSh1 5 w;bif w.testBit 60 then let r := takeSh ws;(h ++ r.1,r.2) else (h,ws)
def unpackSp : List Nat → List (Nat×Nat×Nat)
  | []=>[]
  | w :: ws =>
    let v0 := w % 1073741824;let v1 := (w / 1073741824) % 1073741824;let h0 := v0 / 2048;let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64,(v1 / 64) % 32,h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64,(v0 / 64) % 32,h0 - 1) :: r1
structure SCut where
  d : Nat
  L : Nat
  kp : Nat
  P : List Nat
  totC : Nat
  bad : List Nat
structure FPCutB where
  d : Nat
  P : List Nat
  cTT : Bool
  cTF : Bool
  cFT : Bool
  cFF : Bool
  pTT : Bool
  pTF : Bool
  pFT : Bool
  pFF : Bool
  xTT : Bool
  xTF : Bool
  xFT : Bool
  xFF : Bool
  hasX : Bool
def scanWiresR (u : Bool) (d : Nat) (P : List Nat) (s : List Nat) : Nat → List Nat → Option (Nat×List Nat) :=
  List.rec (fun sc bad=>some (sc,bad)) (fun w _ ih sc bad =>
    let m := Nat.land w d;let isC := Nat.beq m 0||Nat.beq m d
    let sc' := bif isC then Nat.add sc 1 else sc
    let ok := isC||(bif u then let dm := Nat.xor d m;anyR (fun x=>Nat.beq x m||Nat.beq x dm) P else anyR (Nat.beq m) P)
    bif ok then ih sc' bad else match bad with | []=>ih sc' [w] | [b0]=>ih sc' [b0,w] | _=>none) s
def prepStateCutsR (u : Bool) (k : Nat) (shCuts : List CutV) (s : List Nat) : List SCut :=
  filterMapR (fun c=>match scanWiresR u c.1 c.2.2.2 s 0 [] with
    | some (totC,bad)=>let kp := Nat.add k c.2.2.1;bif Nat.blt (Nat.add c.2.1 totC) kp then none else some ⟨c.1,c.2.1,kp,c.2.2.2,totC,bad⟩
    | none=>none) shCuts
def mkFPCutB (canTT : Bool) (d : Nat) (P : List Nat) (kp base0 : Nat) (ava avb : Bool) (ca cb : Nat) : Option FPCutB :=
  let bA := Nat.add base0 ca;let bB := Nat.add base0 cb;let bAB := bif canTT then Nat.add bA cb else 0
  let cTT := canTT&&ava&&avb&&Nat.ble kp bAB;let cTF := ava&&Nat.ble kp bA;let cFT := avb&&Nat.ble kp bB;let cFF := Nat.ble kp base0
  bif !(cTT||cTF||cFT||cFF) then none else
    let pTT := cTT&&Nat.blt kp bAB;let pTF := cTF&&Nat.blt kp bA;let pFT := cFT&&Nat.blt kp bB;let pFF := cFF&&Nat.blt kp base0
    let ab := ava&&avb;let kp1 := Nat.add kp 1
    let xTT := ab&&pTT&&Nat.blt kp1 bAB;let xTF := ab&&pTF&&Nat.blt kp1 bA;let xFT := ab&&pFT&&Nat.blt kp1 bB;let xFF := ab&&pFF&&Nat.blt kp1 base0
    some ⟨d,P,cTT,cTF,cFT,cFF,pTT,pTF,pFT,pFF,xTT,xTF,xFT,xFF,xTT||xTF||xFT||xFF⟩
def prepPairCutsR (canTT : Bool) (sCuts : List SCut) (a b : Nat) : List FPCutB :=
  filterMapR (fun sc=>match sc.bad with
    | []=>let ca := cn sc.d a;let cb := cn sc.d b;mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L (sc.totC - ca - cb)) true true ca cb
    | [x]=>bif Nat.beq a x then let cb := cn sc.d b;mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L (sc.totC - cb)) false true 0 cb
      else bif Nat.beq b x then let ca := cn sc.d a;mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L (sc.totC - ca)) true false ca 0 else none
    | [x,y]=>bif (Nat.beq a x&&Nat.beq b y)||(Nat.beq a y&&Nat.beq b x) then mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L sc.totC) false false 0 0 else none
    | _=>none) sCuts
def sepLoopR (u : Bool) (a b z : Nat) (rs : List (Nat×Nat×Nat)) : Bool → Bool → Bool → Bool → Bool :=
  List.rec (fun _ _ _ _=>false) (fun r _ ih nTT nTF nFT nFF =>
    let pm := r.2.1;let m0 := sepStep u pm r.2.2 z
    bif Nat.beq m0 0 then ih nTT nTF nFT nFF
    else bif !(nTT||nTF||nFT) then true
    else let nFT' := bif nFT then Nat.beq (sepStep u pm m0 b) 0 else false
      bif !(nTT||nTF) then (bif nFT' then ih false false true false else true)
      else let mA := sepStep u pm m0 a
        bif Nat.beq mA 0 then ih nTT nTF nFT' false
        else let nTT' := bif nTT then Nat.beq (sepStep u pm mA b) 0 else false
          (!nTT'&&!nFT')||ih nTT' false nFT' false) rs
def cutThenSepR (u : Bool) (a b z : Nat) (pRest : List (Nat×Nat×Nat))
    (pcs : List FPCutB) : Bool → Bool → Bool → Bool → Bool :=
  List.rec (fun nTT nTF nFT nFF=>sepLoopR u a b z pRest nTT nTF nFT nFF) (fun pc _ ih nTT nTF nFT nFF =>
    bif !((nTT&&pc.cTT)||(nTF&&pc.cTF)||(nFT&&pc.cFT)||(nFF&&pc.cFF)) then ih nTT nTF nFT nFF
    else let m := Nat.land z pc.d
      bif Nat.beq m 0||Nat.beq m pc.d then
        let nTT' := nTT&&!pc.cTT;let nTF' := nTF&&!pc.cTF;let nFT' := nFT&&!pc.cFT;let nFF' := nFF&&!pc.cFF
        (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
      else bif !((nTT&&pc.pTT)||(nTF&&pc.pTF)||(nFT&&pc.pFT)||(nFF&&pc.pFF)) then ih nTT nTF nFT nFF
      else let inP := bif u then let dm := Nat.xor pc.d m;anyR (fun x=>Nat.beq x m||Nat.beq x dm) pc.P else anyR (Nat.beq m) pc.P
        bif inP then
          let nTT' := nTT&&!pc.pTT;let nTF' := nTF&&!pc.pTF;let nFT' := nFT&&!pc.pFT;let nFF' := nFF&&!pc.pFF
          (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
        else bif pc.hasX then
          let nTT' := nTT&&!pc.xTT;let nTF' := nTF&&!pc.xTF;let nFT' := nFT&&!pc.xFT;let nFF' := nFF&&!pc.xFF
          (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
        else ih nTT nTF nFT nFF) pcs
def checkHintR (u : Bool) (k nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (hints : List (Nat×Nat)) (a b z oBase ki : Nat) (ka kb : Bool) : Bool :=
  let target := Nat.add oBase ki
  anyR (fun ch=>(Nat.beq ch.1 0||Nat.beq ch.1 target)&&hintOK u k nextN nextAt t rest a b z ka kb ch.2) hints
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (sCuts : List SCut) (s : List Nat) (p : Nat×Nat×List Nat) (hints : List (Nat×Nat)) : Bool :=
  let rlen := lenR p.2.2;let canTT := !(Nat.blt k (Nat.add rlen 2));let can1 := !(Nat.blt k (Nat.add rlen 1));let can0 := !(Nat.blt k rlen)
  let pRest := sepPairR u T t.posRows p.2.2;let pCuts := prepPairCutsR canTT sCuts p.1 p.2.1;let noH := hints.isEmpty
  allR (fun o =>
    let z := nb o p.1 p.2.1
    mem1R z s||Nat.beq z 0||Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      let nTT := canTT&&(noH||!(checkHintR u k nextN nextAt t p.2.2 hints p.1 p.2.1 z oBase 0 true true))
      let nTF := can1&&(noH||!(checkHintR u k nextN nextAt t p.2.2 hints p.1 p.2.1 z oBase 1 true false))
      let nFT := can1&&(noH||!(checkHintR u k nextN nextAt t p.2.2 hints p.1 p.2.1 z oBase 2 false true))
      let nFF := can0&&(noH||!(checkHintR u k nextN nextAt t p.2.2 hints p.1 p.2.1 z oBase 3 false false))
      (!nTT&&!nTF&&!nFT&&!nFF)||cutThenSepR u p.1 p.2.1 z pRest pCuts nTT nTF nFT nFF) (opsOf u)
def asc : List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2^64)
  | x::y::l=>Nat.blt x y&&asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l=true) : l.Pairwise (· < ·)∧∀ x∈l,x < 2^64 := by
  induction l with
  | nil=>simp
  | cons x l ih=>cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h;simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2;have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv=>by rcases List.mem_cons.mp hv with rfl | hv;exact h.1;exact h.1.trans (hy.1 v hv),i1⟩,
        fun v hv=>by rcases List.mem_cons.mp hv with rfl | hv;exact h.1.trans (i2 y (by simp));exact i2 v hv⟩
theorem asc_nodup {l : List Nat} (h : asc l=true) : l.Nodup∧(l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h;have nd : l.Nodup := h1.imp (fun h=>Nat.ne_of_lt h)
  exact ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs;let shCuts := mapR t.cutAt (filterR (fun i=>Nat.blt i t.nCuts) sh.1)
  let sCuts := prepStateCutsR u k shCuts s
  asc s&&!(mem1R T s)&&allPairsIdxR (pairOK u T k nextN nextAt t sCuts s) (pairs s) 0 (unpackSp sh.2)
abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts,CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T)=true ∧
  (∀ i < t.nKws,kwOK T (t.kwAt i)=true) ∧
  (∀ i < t.nKcs,(t.kcAt i).all (fun e=>Nat.blt e t.nKws)=true) ∧
  (∀ i < t.nPerms,symOK T (t.permAt i)=true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts,CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T)=true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws,kwOK T (t.kwAt i)=true := h.2.2.1
theorem FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs,(t.kcAt i).all (fun e=>Nat.blt e t.nKws)=true := h.2.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms,symOK T (t.permAt i)=true := h.2.2.2.2
def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n,Impossible u (W T) k ((stAt j).map W).toFinset
theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat×List (Nat×Nat×Nat)}
    (hZ : ∀ i < nZ,SliceN u R T (zAt i))
    (hC : span (fun i=>Nat.blt (cAt i).1 nZ) nC 0=true) :
    ∀ i < nC,CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (h : l1.Perm l2) : sumc d l1=sumc d l2 := by
  induction h with
  | nil=>rfl
  | cons x _ ih=>simp only [sumc,ih]
  | swap x y l=>simp only [sumc,Nat.add_eq];omega
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem scanWiresR_ok {u d P s sc bad totC bad'}
    (h : scanWiresR u d P s sc bad=some (totC,bad')) :
    totC=sc+sumc d s ∧
    (∀ w∈s,av u d P w=true∨w∈bad') ∧
    (∀ x∈bad,x∈bad') ∧
    (∀ x∈bad',x∈bad∨(x∈s∧av u d P x=false)) := by
  induction s generalizing sc bad with
  | nil =>
    simp only [scanWiresR,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨by simp [sumc],(fun _ hw=>by cases hw),(fun _ hx=>hx),(fun _ hx=>Or.inl hx)⟩
  | cons w ws ih =>
    simp only [scanWiresR] at h
    have hsc : (bif (Nat.beq (Nat.land w d) 0||Nat.beq (Nat.land w d) d) then Nat.add sc 1 else sc)=sc+cn d w := by
      unfold cn;dsimp only;cases (Nat.beq (Nat.land w d) 0||Nat.beq (Nat.land w d) d) <;> simp
    have hok : ((Nat.beq (Nat.land w d) 0||Nat.beq (Nat.land w d) d) ||
        (bif u then anyR (fun x=>Nat.beq x (Nat.land w d)||Nat.beq x (Nat.xor d (Nat.land w d))) P
         else anyR (Nat.beq (Nat.land w d)) P))=av u d P w := by
      rw [←avR_eq];rfl
    rw [hsc,hok] at h
    cases hav : av u d P w
    · rw [hav,Bool.cond_false] at h
      cases bad with
      | nil =>
        obtain ⟨h1,h2,h3,h4⟩ := ih h
        refine ⟨by simp [sumc];omega,?_,(fun _ hx=>by cases hx),?_⟩
        · intro v hv;rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr (h3 v (by simp))
          · exact h2 v hv
        · intro x hx;rcases h4 x hx with hx | ⟨hx,ha⟩
          · simp only [List.mem_singleton] at hx;subst hx;exact Or.inr ⟨by simp,hav⟩
          · exact Or.inr ⟨List.mem_cons_of_mem _ hx,ha⟩
      | cons b0 bs =>
        cases bs with
        | nil =>
          obtain ⟨h1,h2,h3,h4⟩ := ih h
          refine ⟨by simp [sumc];omega,?_,fun x hx=>h3 x (by simp at hx;simp [hx]),?_⟩
          · intro v hv;rcases List.mem_cons.mp hv with rfl | hv
            · exact Or.inr (h3 v (by simp))
            · exact h2 v hv
          · intro x hx;rcases h4 x hx with hx | ⟨hx,ha⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inl (by simp)
              · simp only [List.mem_singleton] at hx;subst hx;exact Or.inr ⟨by simp,hav⟩
            · exact Or.inr ⟨List.mem_cons_of_mem _ hx,ha⟩
        | cons _ _=>cases h
    · rw [hav,Bool.cond_true] at h
      obtain ⟨h1,h2,h3,h4⟩ := ih h
      refine ⟨by simp [sumc];omega,?_,h3,?_⟩
      · intro v hv;rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl hav
        · exact h2 v hv
      · intro x hx;rcases h4 x hx with hx | ⟨hx,ha⟩
        · exact Or.inl hx
        · exact Or.inr ⟨List.mem_cons_of_mem _ hx,ha⟩
def sel4 (bTT bTF bFT bFF ka kb : Bool) : Bool :=
  bif ka then (bif kb then bTT else bTF) else (bif kb then bFT else bFF)
def FPCutOK (u : Bool) (k : Nat) (rest : List Nat) (a b : Nat) (c : CutV) (pc : FPCutB) : Prop :=
  pc.d=c.1∧pc.P=c.2.2.2 ∧
  ∀ (z : Nat) (ka kb : Bool),
    ((sel4 pc.cTT pc.cTF pc.cFT pc.cFF ka kb=true∧(Nat.beq (Nat.land z pc.d) 0||Nat.beq (Nat.land z pc.d) pc.d)=true) ∨
     (sel4 pc.pTT pc.pTF pc.pFT pc.pFF ka kb=true∧av u pc.d pc.P z=true) ∨
     sel4 pc.xTT pc.xTF pc.xFT pc.xFF ka kb=true) →
    cutEval u k rest a b z ka kb c=true
theorem cn_eq_zero_of_av_false {u d P v} (h : av u d P v=false) : cn d v=0 := by
  unfold av at h;unfold cn;dsimp only at h ⊢
  cases hc : (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d)
  · rfl
  · rw [hc,Bool.true_or] at h;cases h
theorem mkFPCutB_ok {u k rest a b c canTT ava avb ca cb pc}
    (hrest : rest.all (av u c.1 c.2.2.2)=true)
    (ha : ava=true → av u c.1 c.2.2.2 a=true∧ca=cn c.1 a)
    (hb : avb=true → av u c.1 c.2.2.2 b=true∧cb=cn c.1 b)
    (hm : mkFPCutB canTT c.1 c.2.2.2 (Nat.add k c.2.2.1) (Nat.add c.2.1 (sumc c.1 rest)) ava avb ca cb=some pc) :
    FPCutOK u k rest a b c pc := by
  unfold mkFPCutB at hm;dsimp only at hm
  cases hnone : (!(canTT&&ava&&avb&&Nat.ble (Nat.add k c.2.2.1) (bif canTT then Nat.add (Nat.add (Nat.add c.2.1 (sumc c.1 rest)) ca) cb else 0) ||
      ava&&Nat.ble (Nat.add k c.2.2.1) (Nat.add (Nat.add c.2.1 (sumc c.1 rest)) ca) ||
      avb&&Nat.ble (Nat.add k c.2.2.1) (Nat.add (Nat.add c.2.1 (sumc c.1 rest)) cb) ||
      Nat.ble (Nat.add k c.2.2.1) (Nat.add c.2.1 (sumc c.1 rest))))
  · rw [hnone,Bool.cond_false] at hm
    have hpc := Option.some.inj hm
    subst hpc
    refine ⟨rfl,rfl,fun z ka kb h=>?_⟩
    unfold sel4 at h;dsimp only at h
    unfold cutEval keepB keepC
    rw [hrest,Bool.true_and]
    have hcn_const : (Nat.beq (Nat.land z c.1) 0||Nat.beq (Nat.land z c.1) c.1)=true →
        av u c.1 c.2.2.2 z=true∧cn c.1 z=1 := by
      intro hcz
      refine ⟨by unfold av;dsimp only;rw [hcz,Bool.true_or],by unfold cn;dsimp only;rw [hcz];rfl⟩
    cases ka <;> cases kb
    · simp only [Bool.cond_false,Bool.and_true,Bool.true_and] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · obtain ⟨havz,hcnz⟩ := hcn_const hcz
        simp only [havz,Bool.cond_true,hcnz,Nat.blt_eq,Nat.add_eq]
        simp only [Nat.ble_eq,Nat.add_eq] at hc;omega
      · simp only [havz,Bool.cond_true,Nat.blt_eq,Nat.add_eq]
        simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hp;omega
      · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hx
        obtain ⟨⟨⟨hva,hvb⟩,_⟩,hlt⟩ := hx
        cases havz : av u c.1 c.2.2.2 z
        · simp only [Bool.cond_false,(ha hva).1,(hb hvb).1,Bool.and_true,Bool.true_and,Nat.blt_eq,Nat.add_eq];omega
        · simp only [Bool.cond_true,Nat.blt_eq,Nat.add_eq];omega
    · simp only [Bool.cond_false,Bool.cond_true,Bool.and_true,Bool.true_and] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at hc
        obtain ⟨havz,hcnz⟩ := hcn_const hcz
        have hcb := (hb hc.1).2
        simp only [(hb hc.1).1,Bool.and_true,Bool.true_and,havz,Bool.cond_true,hcnz,Nat.blt_eq,Nat.add_eq];omega
      · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hp
        have hcb := (hb hp.1.1).2
        simp only [(hb hp.1.1).1,Bool.and_true,Bool.true_and,havz,Bool.cond_true,Nat.blt_eq,Nat.add_eq];omega
      · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hx
        obtain ⟨⟨⟨hva,hvb⟩,_⟩,hlt⟩ := hx
        have hcb := (hb hvb).2
        simp only [(hb hvb).1,Bool.and_true,Bool.true_and]
        cases havz : av u c.1 c.2.2.2 z
        · simp only [Bool.cond_false,(ha hva).1,(hb hvb).1,Bool.and_true,Bool.true_and,Nat.blt_eq,Nat.add_eq];omega
        · simp only [Bool.cond_true,Nat.blt_eq,Nat.add_eq];omega
    · simp only [Bool.cond_false,Bool.cond_true,Bool.and_true,Bool.true_and] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at hc
        obtain ⟨havz,hcnz⟩ := hcn_const hcz
        have hca := (ha hc.1).2
        simp only [(ha hc.1).1,Bool.and_true,Bool.true_and,havz,Bool.cond_true,hcnz,Nat.blt_eq,Nat.add_eq];omega
      · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hp
        have hca := (ha hp.1.1).2
        simp only [(ha hp.1.1).1,Bool.and_true,Bool.true_and,havz,Bool.cond_true,Nat.blt_eq,Nat.add_eq];omega
      · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hx
        obtain ⟨⟨⟨hva,hvb⟩,_⟩,hlt⟩ := hx
        have hca := (ha hva).2
        simp only [(ha hva).1,Bool.and_true,Bool.true_and]
        cases havz : av u c.1 c.2.2.2 z
        · simp only [Bool.cond_false,(ha hva).1,(hb hvb).1,Bool.and_true,Bool.true_and,Nat.blt_eq,Nat.add_eq];omega
        · simp only [Bool.cond_true,Nat.blt_eq,Nat.add_eq];omega
    · simp only [Bool.cond_true,Bool.and_true,Bool.true_and] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at hc
        obtain ⟨⟨⟨hct,hva⟩,hvb⟩,hle⟩ := hc
        simp only [hct,Bool.cond_true,Nat.add_eq] at hle
        obtain ⟨havz,hcnz⟩ := hcn_const hcz
        have hca := (ha hva).2;have hcb := (hb hvb).2
        simp only [(ha hva).1,(hb hvb).1,Bool.and_true,Bool.true_and,havz,Bool.cond_true,hcnz,Nat.blt_eq,Nat.add_eq];omega
      · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hp
        obtain ⟨⟨⟨⟨hct,hva⟩,hvb⟩,_⟩,hlt⟩ := hp
        simp only [hct,Bool.cond_true,Nat.add_eq] at hlt
        have hca := (ha hva).2;have hcb := (hb hvb).2
        simp only [(ha hva).1,(hb hvb).1,Bool.and_true,Bool.true_and,havz,Bool.cond_true,Nat.blt_eq,Nat.add_eq];omega
      · simp only [Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hx
        obtain ⟨⟨⟨hva,hvb⟩,⟨⟨⟨⟨hct,_⟩,_⟩,_⟩,_⟩⟩,hlt⟩ := hx
        simp only [hct,Bool.cond_true,Nat.add_eq] at hlt
        have hca := (ha hva).2;have hcb := (hb hvb).2
        simp only [(ha hva).1,(hb hvb).1,Bool.and_true,Bool.true_and]
        cases havz : av u c.1 c.2.2.2 z
        · simp only [Bool.cond_false,(ha hva).1,(hb hvb).1,Bool.and_true,Bool.true_and,Nat.blt_eq,Nat.add_eq];omega
        · simp only [Bool.cond_true,Nat.blt_eq,Nat.add_eq];omega
  · rw [hnone,Bool.cond_true] at hm;cases hm
theorem prepPairCutsR_ok {u k shCuts s canTT a b rest} (hnd : s.Nodup) (hperm : (a :: b :: rest).Perm s) :
    ∀ pc∈prepPairCutsR canTT (prepStateCutsR u k shCuts s) a b,
      ∃ c∈shCuts,FPCutOK u k rest a b c pc := by
  intro pc hpc
  rw [prepPairCutsR,filterMapR_eq,List.mem_filterMap] at hpc
  obtain ⟨sc,hsc,hmk⟩ := hpc
  rw [prepStateCutsR,filterMapR_eq,List.mem_filterMap] at hsc
  obtain ⟨c,hc,hscan⟩ := hsc
  cases hsw : scanWiresR u c.1 c.2.2.2 s 0 [] with
  | none=>rw [hsw] at hscan;cases hscan
  | some p0 =>
    rw [hsw] at hscan;dsimp only at hscan
    cases hblt : Nat.blt (Nat.add c.2.1 p0.1) (Nat.add k c.2.2.1)
    · rw [hblt,Bool.cond_false] at hscan
      have hsc_eq := Option.some.inj hscan
      subst hsc_eq
      obtain ⟨htot,hall,_,hbad⟩ := scanWiresR_ok hsw
      have hndp : (a :: b :: rest).Nodup := hperm.nodup_iff.mpr hnd
      simp only [List.nodup_cons,List.mem_cons,not_or] at hndp
      have hsum : p0.1=cn c.1 a+cn c.1 b+sumc c.1 rest := by
        rw [htot,Nat.zero_add,←sumc_perm hperm];simp [sumc];omega
      refine ⟨c,hc,?_⟩
      dsimp only at hmk
      cases hb_eq : p0.2 with
      | nil =>
        rw [hb_eq] at hmk hall;dsimp only at hmk
        have hrest : rest.all (av u c.1 c.2.2.2)=true := List.all_eq_true.mpr fun w hw =>
          (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (by simp)
        have hva : av u c.1 c.2.2.2 a=true := (hall a (hperm.mem_iff.mp (by simp))).resolve_right (by simp)
        have hvb : av u c.1 c.2.2.2 b=true := (hall b (hperm.mem_iff.mp (by simp))).resolve_right (by simp)
        have heq : p0.1 - cn c.1 a - cn c.1 b=sumc c.1 rest := by omega
        rw [heq] at hmk
        exact mkFPCutB_ok hrest (fun _=>⟨hva,rfl⟩) (fun _=>⟨hvb,rfl⟩) hmk
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hb_eq] at hmk hall hbad;dsimp only at hmk
          have hfx : av u c.1 c.2.2.2 x=false := ((hbad x (by simp)).resolve_left (by simp)).2
          cases hax : Nat.beq a x
          · rw [hax,Bool.cond_false] at hmk
            cases hbx : Nat.beq b x
            · rw [hbx,Bool.cond_false] at hmk;cases hmk
            · rw [hbx,Bool.cond_true] at hmk
              have hbe : b=x := Nat.eq_of_beq_eq_true hbx
              subst hbe
              have hcnb : cn c.1 b=0 := cn_eq_zero_of_av_false hfx
              have hrest : rest.all (av u c.1 c.2.2.2)=true := List.all_eq_true.mpr fun w hw =>
                (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (fun hm=>by
                  simp only [List.mem_singleton] at hm;subst hm;exact hndp.2.1 hw)
              have hva : av u c.1 c.2.2.2 a=true :=
                (hall a (hperm.mem_iff.mp (by simp))).resolve_right (fun hm=>by
                  simp only [List.mem_singleton] at hm;exact hndp.1.1 hm)
              have heq : p0.1 - cn c.1 a=sumc c.1 rest := by omega
              rw [heq] at hmk
              exact mkFPCutB_ok hrest (fun _=>⟨hva,rfl⟩) (fun h=>by cases h) hmk
          · rw [hax,Bool.cond_true] at hmk
            have hae : a=x := Nat.eq_of_beq_eq_true hax
            subst hae
            have hcna : cn c.1 a=0 := cn_eq_zero_of_av_false hfx
            have hrest : rest.all (av u c.1 c.2.2.2)=true := List.all_eq_true.mpr fun w hw =>
              (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (fun hm=>by
                simp only [List.mem_singleton] at hm;subst hm;exact hndp.1.2 hw)
            have hvb : av u c.1 c.2.2.2 b=true :=
              (hall b (hperm.mem_iff.mp (by simp))).resolve_right (fun hm=>by
                simp only [List.mem_singleton] at hm;exact hndp.1.1 hm.symm)
            have heq : p0.1 - cn c.1 b=sumc c.1 rest := by omega
            rw [heq] at hmk
            exact mkFPCutB_ok hrest (fun h=>by cases h) (fun _=>⟨hvb,rfl⟩) hmk
        | cons y ys =>
          cases ys with
          | nil =>
            rw [hb_eq] at hmk hall hbad;dsimp only at hmk
            cases hxy : ((Nat.beq a x&&Nat.beq b y)||(Nat.beq a y&&Nat.beq b x))
            · rw [hxy,Bool.cond_false] at hmk;cases hmk
            · rw [hxy,Bool.cond_true] at hmk
              have hfx : av u c.1 c.2.2.2 x=false := ((hbad x (by simp)).resolve_left (by simp)).2
              have hfy : av u c.1 c.2.2.2 y=false := ((hbad y (by simp)).resolve_left (by simp)).2
              simp only [Bool.or_eq_true,Bool.and_eq_true] at hxy
              have hpair : (a=x∧b=y)∨(a=y∧b=x) := by
                rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
                · exact Or.inl ⟨Nat.eq_of_beq_eq_true h1,Nat.eq_of_beq_eq_true h2⟩
                · exact Or.inr ⟨Nat.eq_of_beq_eq_true h1,Nat.eq_of_beq_eq_true h2⟩
              have hcna : cn c.1 a=0 := by rcases hpair with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact cn_eq_zero_of_av_false ‹_›
              have hcnb : cn c.1 b=0 := by rcases hpair with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact cn_eq_zero_of_av_false ‹_›
              have hrest : rest.all (av u c.1 c.2.2.2)=true := List.all_eq_true.mpr fun w hw =>
                (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (fun hm=>by
                  rcases List.mem_cons.mp hm with rfl | hm
                  · rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact hndp.1.2 hw
                    · exact hndp.2.1 hw
                  · simp only [List.mem_singleton] at hm;subst hm
                    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact hndp.2.1 hw
                    · exact hndp.1.2 hw)
              have heq : p0.1=sumc c.1 rest := by omega
              rw [heq] at hmk
              exact mkFPCutB_ok hrest (fun h=>by cases h) (fun h=>by cases h) hmk
          | cons _ _=>rw [hb_eq] at hmk;cases hmk
    · rw [hblt,Bool.cond_true] at hscan;cases hscan
theorem sepLoopR_sound {u a b z rs nTT nTF nFT nFF}
    (h : sepLoopR u a b z rs nTT nTF nFT nFF=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
      rs.any (fun r=>sepFast u r.2.1 r.2.2 a b z ka kb)=true := by
  induction rs generalizing nTT nTF nFT nFF with
  | nil=>simp [sepLoopR] at h
  | cons r rs ih =>
    simp only [sepLoopR] at h
    cases hm0 : Nat.beq (sepStep u r.2.1 r.2.2 z) 0
    · rw [hm0,Bool.cond_false] at h
      have hFF : sepFast u r.2.1 r.2.2 a b z false false=true := by simp [sepFast,hm0]
      cases hrem : (nTT||nTF||nFT)
      · intro ka kb hsel
        cases ka <;> cases kb
        · simp [hFF]
        · simp only [sel4,Bool.cond_false,Bool.cond_true] at hsel;simp [hsel] at hrem
        · simp only [sel4,Bool.cond_true,Bool.cond_false] at hsel;simp [hsel] at hrem
        · simp only [sel4,Bool.cond_true] at hsel;simp [hsel] at hrem
      · rw [hrem,Bool.not_true,Bool.cond_false] at h
        cases hmB : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) b) 0
        · have hFT : sepFast u r.2.1 r.2.2 a b z false true=true := by simp [sepFast,hm0,hmB]
          have hft0 : (bif nFT then Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) b) 0 else false)=false := by
            rw [hmB];cases nFT <;> rfl
          rw [hft0] at h
          cases h12 : (nTT||nTF)
          · intro ka kb hsel
            cases ka <;> cases kb
            · simp [hFF]
            · simp [hFT]
            · simp only [sel4,Bool.cond_true,Bool.cond_false] at hsel;simp [hsel] at h12
            · simp only [sel4,Bool.cond_true] at hsel;simp [hsel] at h12
          · rw [h12,Bool.not_true,Bool.cond_false] at h
            cases hmA : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) 0
            · rw [hmA,Bool.cond_false] at h
              have hTF : sepFast u r.2.1 r.2.2 a b z true false=true := by simp [sepFast,hm0,hmA]
              cases hmAB : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) b) 0
              · have hTT : sepFast u r.2.1 r.2.2 a b z true true=true := by simp [sepFast,hm0,hmA,hmAB]
                intro ka kb _
                cases ka <;> cases kb <;> simp [hFF,hFT,hTF,hTT]
              · rw [hmAB] at h
                intro ka kb hsel
                cases ka <;> cases kb
                · simp [hFF]
                · simp [hFT]
                · simp [hTF]
                · simp only [sel4,Bool.cond_true] at hsel
                  rw [hsel,Bool.cond_true] at h
                  simp only [Bool.not_true,Bool.false_and,Bool.false_or] at h
                  simp [ih h true true rfl]
            · rw [hmA,Bool.cond_true] at h
              intro ka kb hsel
              cases ka <;> cases kb
              · simp [hFF]
              · simp [hFT]
              · simp [ih h true false hsel]
              · simp [ih h true true hsel]
        · rw [hmB] at h
          have hft1 : (bif nFT then true else false)=nFT := by cases nFT <;> rfl
          rw [hft1] at h
          cases h12 : (nTT||nTF)
          · rw [h12,Bool.not_false,Bool.cond_true] at h
            intro ka kb hsel
            cases ka <;> cases kb
            · simp [hFF]
            · simp only [sel4,Bool.cond_false,Bool.cond_true] at hsel
              rw [hsel,Bool.cond_true] at h
              simp [ih h false true rfl]
            · simp only [sel4,Bool.cond_true,Bool.cond_false] at hsel;simp [hsel] at h12
            · simp only [sel4,Bool.cond_true] at hsel;simp [hsel] at h12
          · rw [h12,Bool.not_true,Bool.cond_false] at h
            cases hmA : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) 0
            · rw [hmA,Bool.cond_false] at h
              have hTF : sepFast u r.2.1 r.2.2 a b z true false=true := by simp [sepFast,hm0,hmA]
              cases hmAB : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) b) 0
              · rw [hmAB] at h
                have hTT : sepFast u r.2.1 r.2.2 a b z true true=true := by simp [sepFast,hm0,hmA,hmAB]
                have htt0 : (bif nTT then false else false)=false := by cases nTT <;> rfl
                rw [htt0] at h
                intro ka kb hsel
                cases ka <;> cases kb
                · simp [hFF]
                · simp only [sel4,Bool.cond_false,Bool.cond_true] at hsel
                  rw [hsel] at h
                  simp only [Bool.not_false,Bool.not_true,Bool.and_false,Bool.false_or] at h
                  simp [ih h false true rfl]
                · simp [hTF]
                · simp [hTT]
              · rw [hmAB] at h
                have htt1 : (bif nTT then true else false)=nTT := by cases nTT <;> rfl
                rw [htt1] at h
                intro ka kb hsel
                cases ka <;> cases kb
                · simp [hFF]
                · simp only [sel4,Bool.cond_false,Bool.cond_true] at hsel
                  rw [hsel] at h
                  simp only [Bool.not_true,Bool.and_false,Bool.false_or] at h
                  simp [ih h false true rfl]
                · simp [hTF]
                · simp only [sel4,Bool.cond_true] at hsel
                  rw [hsel] at h
                  simp only [Bool.not_true,Bool.false_and,Bool.false_or] at h
                  simp [ih h true true rfl]
            · rw [hmA,Bool.cond_true] at h
              intro ka kb hsel
              cases ka <;> cases kb
              · simp [hFF]
              · simp [ih h false true hsel]
              · simp [ih h true false hsel]
              · simp [ih h true true hsel]
    · rw [hm0,Bool.cond_true] at h
      intro ka kb hsel
      simp [ih h ka kb hsel]
theorem cutThenSepR_sound {u k rest a b z pRest pcs nTT nTF nFT nFF} {shCuts : List CutV}
    (hpcs : ∀ pc∈pcs,∃ c∈shCuts,FPCutOK u k rest a b c pc)
    (h : cutThenSepR u a b z pRest pcs nTT nTF nFT nFF=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
      (∃ c∈shCuts,cutEval u k rest a b z ka kb c=true) ∨
      pRest.any (fun r=>sepFast u r.2.1 r.2.2 a b z ka kb)=true := by
  induction pcs generalizing nTT nTF nFT nFF with
  | nil =>
    intro ka kb hsel
    exact Or.inr (sepLoopR_sound h ka kb hsel)
  | cons pc pcs ih =>
    have hpc := hpcs pc (by simp)
    have htail : ∀ q∈pcs,∃ c∈shCuts,FPCutOK u k rest a b c q := fun q hq=>hpcs q (by simp [hq])
    obtain ⟨c,hc,hok⟩ := hpc
    have hstep : ∀ (fTT fTF fFT fFF : Bool),
        (∀ ka kb,sel4 fTT fTF fFT fFF ka kb=true → cutEval u k rest a b z ka kb c=true) →
        ((!(nTT&&!fTT)&&!(nTF&&!fTF)&&!(nFT&&!fFT)&&!(nFF&&!fFF)) ||
          cutThenSepR u a b z pRest pcs (nTT&&!fTT) (nTF&&!fTF) (nFT&&!fFT) (nFF&&!fFF))=true →
        ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
          (∃ c∈shCuts,cutEval u k rest a b z ka kb c=true) ∨
          pRest.any (fun r=>sepFast u r.2.1 r.2.2 a b z ka kb)=true := by
      intro fTT fTF fFT fFF hkill hor ka kb hsel
      cases hf : sel4 fTT fTF fFT fFF ka kb
      · have hsel' : sel4 (nTT&&!fTT) (nTF&&!fTF) (nFT&&!fFT) (nFF&&!fFF) ka kb=true := by
          cases ka <;> cases kb <;> simp only [sel4,Bool.cond_true,Bool.cond_false] at hsel hf ⊢ <;> simp [hsel,hf]
        have hfalse : (!(nTT&&!fTT)&&!(nTF&&!fTF)&&!(nFT&&!fFT)&&!(nFF&&!fFF))=false := by
          cases ka <;> cases kb <;> simp only [sel4,Bool.cond_true,Bool.cond_false] at hsel' <;> simp [hsel']
        rw [hfalse,Bool.false_or] at hor
        exact ih htail hor ka kb hsel'
      · exact Or.inl ⟨c,hc,hkill ka kb hf⟩
    simp only [cutThenSepR] at h
    cases hskip1 : ((nTT&&pc.cTT)||(nTF&&pc.cTF)||(nFT&&pc.cFT)||(nFF&&pc.cFF))
    · rw [hskip1,Bool.not_false,Bool.cond_true] at h
      exact ih htail h
    · rw [hskip1,Bool.not_true,Bool.cond_false] at h
      cases hcz : (Nat.beq (Nat.land z pc.d) 0||Nat.beq (Nat.land z pc.d) pc.d)
      · rw [hcz,Bool.cond_false] at h
        cases hskip2 : ((nTT&&pc.pTT)||(nTF&&pc.pTF)||(nFT&&pc.pFT)||(nFF&&pc.pFF))
        · rw [hskip2,Bool.not_false,Bool.cond_true] at h
          exact ih htail h
        · rw [hskip2,Bool.not_true,Bool.cond_false] at h
          cases hinP : (bif u then anyR (fun x=>Nat.beq x (Nat.land z pc.d)||Nat.beq x (Nat.xor pc.d (Nat.land z pc.d))) pc.P
              else anyR (Nat.beq (Nat.land z pc.d)) pc.P)
          · rw [hinP,Bool.cond_false] at h
            cases hhx : pc.hasX
            · rw [hhx,Bool.cond_false] at h
              exact ih htail h
            · rw [hhx,Bool.cond_true] at h
              exact hstep pc.xTT pc.xTF pc.xFT pc.xFF (fun ka kb hx=>hok.2.2 z ka kb (Or.inr (Or.inr hx))) h
          · rw [hinP,Bool.cond_true] at h
            have havz : av u pc.d pc.P z=true := by
              rw [←avR_eq];unfold avR;dsimp only;rw [hinP,Bool.or_true]
            exact hstep pc.pTT pc.pTF pc.pFT pc.pFF (fun ka kb hp=>hok.2.2 z ka kb (Or.inr (Or.inl ⟨hp,havz⟩))) h
      · rw [hcz,Bool.cond_true] at h
        exact hstep pc.cTT pc.cTF pc.cFT pc.cFF (fun ka kb hc'=>hok.2.2 z ka kb (Or.inl ⟨hc',hcz⟩)) h
set_option maxHeartbeats 0 in
theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E=true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs=true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true',mem1R_eq] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T∉s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s=true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a≠c := fun h=>hab (by rw [h])
  have inOps : ∀ {o : Nat},allowed u o → o∈opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o=0∨o=1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o=0∨o=1∨o=2∨o=3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat},allowed u o → opOK u o=true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allPairsIdxR_ok hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool),allowed u o → W (nb o p.1 p.2.1)=bin d (W a) (W c) →
      (p.2.2.length+(bl ja+bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    dsimp only [pairOK] at hx
    rw [allR_eq] at hx
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true,mem1R_eq] at hf
    have pm (v : Nat) : v∈s↔v=p.1∨v=p.2.1∨v∈p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have ndp : ((p.1 :: p.2.1 :: p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1∉kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1)∈(p.1 :: p.2.1 :: p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h];simp
        · rcases mem_kept h with h | h
          · rw [h];simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    let shCuts := mapR t.cutAt (filterR (fun i=>Nat.blt i t.nCuts) (takeSh hs).1)
    let oBase := Nat.add (Nat.mul o 4) 1
    let rlen := lenR p.2.2
    let canTT := !(Nat.blt k (Nat.add rlen 2))
    let can1 := !(Nat.blt k (Nat.add rlen 1))
    let can0 := !(Nat.blt k rlen)
    let noH := x.isEmpty
    let nTT := canTT&&(noH||!(checkHintR u k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 0 true true))
    let nTF := can1&&(noH||!(checkHintR u k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 1 true false))
    let nFT := can1&&(noH||!(checkHintR u k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 2 false true))
    let nFF := can0&&(noH||!(checkHintR u k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 3 false false))
    have hcan : sel4 canTT can1 can1 can0 ja jb=true := by
      have hr : rlen=p.2.2.length := lenR_eq p.2.2
      have hnb : ∀ m,m ≤ k → !(Nat.blt k m)=true := fun m hm=>by
        cases hlt : Nat.blt k m
        · rfl
        · rw [Nat.blt_eq] at hlt;omega
      cases ja <;> cases jb <;> simp only [sel4,canTT,can1,can0,Bool.cond_true,Bool.cond_false,hr] <;>
        simp only [bl,Bool.cond_true,Bool.cond_false] at hl <;>
        exact hnb _ (by omega)
    cases hsel : sel4 nTT nTF nFT nFF ja jb
    · have hhint : ∃ i,hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i=true := by
        have hch : checkHintR u k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase
            (bif ja then (bif jb then 0 else 1) else (bif jb then 2 else 3)) ja jb=true := by
          cases ja <;> cases jb <;>
            simp only [sel4,nTT,nTF,nFT,nFF,Bool.cond_true,Bool.cond_false] at hsel hcan ⊢ <;>
            rw [hcan,Bool.true_and] at hsel <;>
            cases hch' : checkHintR u k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase _ _ _ <;>
            simp_all
        unfold checkHintR at hch
        rw [anyR_eq] at hch
        obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hch
        exact ⟨ch.2,(Bool.and_eq_true _ _ |>.mp hch).2⟩
      obtain ⟨i,hi⟩ := hhint
      unfold hintOK at hi
      have sub : ∀ y∈kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb,y < 2^64 := by
        intro y hy
        have hy' : y=nb o p.1 p.2.1∨y∈s := by
          unfold kidN at hy
          rw [mem_ins] at hy
          rcases hy with hy | hy
          · exact Or.inl hy
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hy <;> tauto
        rcases hy' with rfl | hy'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt y hy'
      have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
        apply List.dedup_eq_self.mp
        apply (List.dedup_sublist _).eq_of_length
        have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card=(kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
          rw [kid_fin,List.toFinset_card_of_nodup nk]
        rw [List.card_toFinset] at c1
        rw [c1,List.length_map]
        have il : ∀ (z : Nat) (l : List Nat),(ins z l).length=l.length+1 := by
          intro z l
          induction l with
          | nil=>rfl
          | cons y ys ih =>
            unfold ins
            cases Nat.ble z y
            · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
            · rfl
        unfold kidN kidW
        cases ja <;> cases jb <;> simp [kept,il]
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,Bool.cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,Bool.cond_false] at hi
            simp only [Bool.and_eq_true,Nat.blt_eq,kidNR_eq,beqLR_eq,sortNR_eq,mapR_eq] at hi
            obtain ⟨⟨hpi,hnj⟩,he⟩ := hi
            have hp_eq : permNR (t.permAt ((i - 30000) % t.nPerms))=permN (t.permAt ((i - 30000) % t.nPerms)) :=
              funext (permNR_eq _)
            rw [hp_eq] at he
            rw [←kid_fin]
            cases hpl : (t.permAt ((i - 30000) % t.nPerms)).isEmpty
            · rw [hpl,Bool.cond_false] at he
              apply perm_sound (t.permAt ((i - 30000) % t.nPerms)) (ht.p _ hpi)
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 30000) % t.nPerms)))).map W).toFinset=((nextAt ((i - 30000) / t.nPerms)).map W).toFinset := by
                rw [←beqL_ok he]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn _ hnj
            · rw [hpl,Bool.cond_true] at he
              rw [beqL_ok he]
              exact hn _ hnj
          · rw [h3,Bool.cond_true] at hi
            simp only [Bool.and_eq_true,Nat.blt_eq,kidNR_eq] at hi
            obtain ⟨hlt_kc,hkc⟩ := hi
            have hall := List.all_eq_true.mp (ht.kc _ hlt_kc)
            rw [←kid_fin]
            cases hkl : t.kcAt (i - 10000) with
            | nil=>rw [hkl] at hkc;cases hkc
            | cons e0 l1 =>
              cases l1 with
              | nil=>rw [hkl] at hkc;cases hkc
              | cons e1 l2 =>
                cases l2 with
                | nil=>rw [hkl] at hkc;cases hkc
                | cons e2 l3 =>
                  cases l3 with
                  | nil =>
                    rw [hkl] at hkc hall
                    simp only [kcCheck,Bool.and_eq_true,lenR_eq] at hkc
                    have sz := Nat.eq_of_beq_eq_true hkc.1
                    have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                    have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                    have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                    cases u
                    · exact kwK3_sound nd' sz sub he0 he1 he2 hkc.2
                    · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                  | cons e3 l4 =>
                    cases l4 with
                    | nil=>rw [hkl] at hkc;cases hkc
                    | cons e4 l5 =>
                      cases l5 with
                      | nil=>rw [hkl] at hkc;cases hkc
                      | cons e5 l6 =>
                        cases l6 with
                        | nil =>
                          rw [hkl] at hkc hall
                          simp only [kcCheck,Bool.and_eq_true,Bool.not_eq_true',lenR_eq] at hkc
                          obtain ⟨⟨hu,hlen⟩,hk4⟩ := hkc
                          have sz := Nat.eq_of_beq_eq_true hlen
                          have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                          have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                          have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                          have he3 := ht.k e3 (Nat.blt_eq.mp (hall e3 (by simp)))
                          have he4 := ht.k e4 (Nat.blt_eq.mp (hall e4 (by simp)))
                          have he5 := ht.k e5 (Nat.blt_eq.mp (hall e5 (by simp)))
                          subst hu
                          exact kwK4_sound nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                        | cons _ _=>rw [hkl] at hkc;cases hkc
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true,Nat.blt_eq,kidNR_eq,lenR_eq] at hi
          obtain ⟨⟨hlt_kw,hlen⟩,hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          cases u
          · exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
          · exact kwU0_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true,Nat.blt_eq,cutEvalR_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · have hnone : (!nTT&&!nTF&&!nFT&&!nFF)=false := by
        cases ja <;> cases jb <;> simp only [sel4,Bool.cond_true,Bool.cond_false] at hsel <;> simp [hsel]
      have hf' : cutThenSepR u p.1 p.2.1 (nb o p.1 p.2.1) (sepPairR u T t.posRows p.2.2)
          (prepPairCutsR canTT (prepStateCutsR u k shCuts s) p.1 p.2.1) nTT nTF nFT nFF=true := by
        rcases hf with hf | hf
        · rw [hnone] at hf;cases hf
        · exact hf
      have hres := cutThenSepR_sound (prepPairCutsR_ok nd perm) hf' ja jb hsel
      rcases hres with ⟨cut,hcut,hce⟩ | hsep
      · simp only [shCuts,mapR_eq,filterR_eq,List.mem_map,List.mem_filter] at hcut
        obtain ⟨i,⟨_,hlt⟩,rfl⟩ := hcut
        exact cut_sound (ht.c i (Nat.blt_eq.mp hlt)) (opk ho4) nk hce
      · rw [sepPairR_eq] at hsep
        exact sepFast_sound b.lt ht.s hsep
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length=p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length+(bl ka+bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset=(kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb];exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset=(kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E=true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j,0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j)=true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj=>stStepF hB ht hI (h j (Nat.zero_le j) hj)
theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E=true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN)=true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

def swT : BTree Nat := N (N (N (N (N (N (
L [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa,0xeeeeeeeeeeeeeeee]) (
L [0xeecceeeeeecceeee,0xfaf0fafafaf0fafa,0xc0f0c0c0c0f0c0c,0x3033303030333030,0x202020202020202,0x2200220022002200,0xfa00fa00fa00fa00,0xa000a000a000a00])) (
L [0x3333220033332200,0xf0f0a000f0f0a00,0x55ff000055ff0000,0x54fc54fc54fc54fc,0xfffffcfcfffffcfc,0x303000003030000,0x55ff44cc55ff44cc,0xbb33aa00bb33aa00])) (N (
L [0xf0f0f000f0f0f0,0xeeeeeeeeee000000,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xffffffff00000000,0xffffaa00ffffaa00,0xf000f000f000f00,0xbbaa3300bbaa3300]) (
L [0x5555000055550000,0xaaa0aaa0aaa0aaa0,0x5f550f005f550f00,0x5700570057005700,0xa8a8a8a8a8a8a8a8,0xfffcfffcfffcfffc,0xfc00fc00fc00fc,0x300030003000300]))) (N (N (
L [0xfafa0000fafa,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x88aa88aa88aa88aa,0xa2a2a2a2a2a2a2a2,0xc0c0c0c0c0c0c0c,0xffff3030ffff3030,0xfffff000fffff000]) (
L [0xfafaf0f0fafaf0f0,0x3232303032323030,0xddccffccddccffcc,0xf5f0fff0f5f0fff0,0x5500ff005500ff00,0x5454fcfc5454fcfc,0xaaaa0000aaaa0000,0x5544ffcc5544ffcc])) (N (
L [0xf0fff0f0f0fff0f0,0xf2f0f2f0f2f0f2f0,0x3330333033303330,0xfff0f0f0fff0f0f0,0xfafafa00fafafa,0xfafafa00fafafa00,0xfafa00fafafa00fa,0xfa00fafafa00fafa]) (
L [0xfafaf8f8fafaf8f8,0xfff0ccc0fff0ccc0,0xf0ffc0ccf0ffc0cc,0xfff0fcf0fff0fcf0,0xf8f8fafaf8f8fafa,0x8888aaaa8888aaaa,0xfcf0fff0fcf0fff0,0xccc0fff0ccc0fff0])))) (N (N (N (N (
L [0x3300330033003300,0xffffa0a0ffffa0a0,0xaaaa8800aaaa8800,0x3333202033332020,0xeca0eca0eca0eca0,0xfac8fac8fac8fac8,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee]) (
L [0xf0f0a0a0f0f0a0a,0xf5f5f0f0f5f5f0f0,0xaa00ff00aa00ff00,0xaaaa8888aaaa8888,0xcc00ff00cc00ff00,0xafaaafaaafaaafaa,0xffff0f00ffff0f00,0xf0ff0000f0ff0000])) (
L [0xfcfefcfefcfefcfe,0xc0e0c0e0c0e0c0e,0xcceecceecceeccee,0x3032303230323032,0xfc54fc54fc54fc54,0xfc00fc00fc00fc00,0xff55cc44ff55cc44,0x33bb00aa33bb00aa])) (N (
L [0xe0e0e0e0e0e0e0e,0xf0f00000f0f0000,0xfef0fef0fef0fef0,4008636142,0xeee0eee0eee0eee0,0xe0eee0eee0eee0ee,0xeeeee0e0eeeee0e0,0xe0e0eeeee0e0eeee]) (
L [0xfcfcfc00fcfcfc,0xfcfcfc00fcfcfc00,0x303030003030300,0xaaaa00aaaaaa00aa,0xfcfcfffcfcfcfffc,0xfcfc00fcfcfc00fc,0xaa00aaaaaa00aaaa,0xfcfffcfcfcfffcfc]))) (N (N (
L [0xfffff0f0fffff0f0,0xee00ee00ee00ee00,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xf0f00000f0f00000,0xff000000ff000000,0x1010f0f01010f0f0,0xeeeeee00eeeeee]) (
L [0xcccceeeecccceeee,0x3030323230303232,0xf0f0fafaf0f0fafa,0xff005500ff005500,0xffccddccffccddcc,0xfff0f5f0fff0f5f0,0xfcfc5454fcfc5454,0xaaaa0000aaaa])) (N (
L [0x3b0a3b0a3b0a3b0a,0xffff3300ffff3300,0xccff0000ccff0000,0xf5f5c4c4f5f5c4c4,0xf0f0c0c0f0f0c0c,0xff00cc00ff00cc00,0x3b3b0a0a3b3b0a0a,0xff0a0a0aff0a0a0a]) (
L [0xfcccffccfcccffcc,0xcceeeeeecceeeeee,0xf0fafafaf0fafafa,0xf0c0c0c0f0c0c0c,0x3330303033303030,0xaaaaaaaaaa000000,0x5555555555000000,0xf0f0f0f0f000000]))))) (N (N (N (N (N (
L [0xff00ff00ff00ff00,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0xffff0000ffff0000,0xcc00cc00cc00cc,0xaa00aa00aa00aa,0xffffcc00ffffcc00]) (
L [0xff0aff0aff0aff0a,0xffff0a0affff0a0a,0xf5f50000f5f50000,0xf0a0f0a0f0a0f0a,0xffaa0000ffaa0000,0xffaa0000ffaa,0xf0faf0faf0faf0fa,0xf5f0f5f0f5f0f5f0])) (
L [0xf3f3f0f0f3f3f0f0,0x55ff50f055ff50f0,0x3333303033333030,0xaf0faa00af0faa00,0xcfcfcccccfcfcccc,0xffaaf0a0ffaaf0a0,4289396650,0xf0a0ffaaf0a0ffaa])) (N (
L [0xafaa0f00afaa0f00,0x3fc03fc03fc03fc,0x303fcfc0303fcfc,0xeeeeeeeeeecccccc,0xffffffffff000000,0xffffff00ffffff00,0xff000000ff00,0xff000000ff0000]) (
L [0x300ff000300ff00,0xfffffffffcfc0000,0xfcfc0000fcfc0000,0xaaaaa8a8aaaaa8a8,0xff000300ff000300,0xfcfc0000fcfc,0xa8a8aaaaa8a8aaaa,0xfffcfcfcfffcfcfc]))) (N (N (
L [0xa0aaa0aaa0aaa0aa,0x2222222222222222,0xaa00aa00aa00aa00,0x3030303030303030,0xf000f000f000f000,0xf000f000f000f0,0x4444444444444444,0xffffaaaaffffaaaa]) (
L [0xf3f0f3f0f3f0f3f0,0x5550fff05550fff0,0xff00aa00ff00aa00,0xfff0aaa0fff0aaa0,0xf0ffa0aaf0ffa0aa,0xfff0faf0fff0faf0,0xfcfcfefefcfcfefe,0xc0c0e0e0c0c0e0e])) (N (
L [0xcececececececece,0xcecccecccecccecc,0xfdccfdccfdccfdcc,0x3333000033330000,0xf500f500f500f500,0xfffffffff5f50000,0xf5c4f5c4f5c4f5c4,0xf0c0f0c0f0c0f0c]) (
L [0x3f330f003f330f00,0xeeeceeeceeeceeec,2947198890,0xeceeeceeeceeecee,0xeeeeececeeeeecec,0xffccfcccffccfccc,0xffffffffff00f000,0xececeeeeececeeee])))) (N (N (N (N (
L [0xeeee0000eeee,0x22aa22aa22aa22aa,0xcc00cc00cc00cc00,0xaa88aa88aa88aa88,0x3232323232323232,0xfafafafafafafafa,0xf0c0f0c0f0c0f0c0,0xfa00fa00fa00fa]) (
L [0xff00f000ff00f000,0xf000ff00f000ff00,0x3333330033333300,0xccccffccccccffcc])) (
L [0xff55f050ff55f050,0xfaf00aa0faf00aa,0xaaffa0f0aaffa0f0,0xaaaaa0a0aaaaa0a0,0x5f0f55005f0f5500,0xeeeecccceeeecccc,0xfefefcfcfefefcfc,0xe0e0c0c0e0e0c0c])) (N (
L [0xaaaaaa00aaaaaa,0xffccccccffcccccc,0xaaaaaa00aaaaaa00,0xeeeeee00eeeeee00,0xf0f0f000f0f0f00,0xeeee00eeeeee00ee,0xf0f0fff0f0f0fff0,0xee00eeeeee00eeee]) (
L [0xfc00fcfcfc00fcfc,0xfaf8faf8faf8faf8,0xffccf0c0ffccf0c0,0xf0c0ffccf0c0ffcc,0xf8faf8faf8faf8fa,0xccffc0f0ccffc0f0,0x3f0f33003f0f3300,0xa0a0aaaaa0a0aaaa]))) (N (N (
L [0xbabababababababa,0x3222322232223222,0xfcccccccfccccccc,0x1010101010101010,0x3000300030003000,0xa0a0f0f0a0a0f0f0,0x5500550055005500,0xf0000000f0000000]) (
L [0xffcc5544ffcc5544,0x3300bbaa3300bbaa,0xfff05550fff05550,0xf00afaa0f00afaa,0xcfcccfcccfcccfcc,0xfaf0fff0faf0fff0,0xffffffff55550000,0xaaa0fff0aaa0fff0])) (N (
L [0xf5f5f500f5f5f500,0xa0aff0a0a0aff0a,0xaff0a0a0aff0a0a,0xccffccccccffcccc,0xfefcfefcfefcfefc,0xffffccccffffcccc,0xe0c0e0c0e0c0e0c,0x3230323032303230]) (
L [0xeeeeeecceeeeeecc,0xfafafaf0fafafaf0,0xf3f3f3f0f3f3f3f0,0xcfcfcfcccfcfcfcc,0xeeeecceeeeeeccee,0xfafaf0fafafaf0fa,0xc0c0f0c0c0c0f0c,0x3030333030303330])))))
def swAt (i : Nat) : Nat := swT.get 0 i

def s11_T : Nat := 0xe8e8e8e8e8e8e8e8
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s11_Y : ∀ i < 0, SliceN true s11_R s11_T (s11_zAt i) := by omega
def s11_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s11_cutAt (i : Nat) : CutV := mkCutF true s11_zAt (s11_cAt i)
def s11_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s11_kcAt (_ : Nat) : List Nat := []
def s11_permAt (_ : Nat) : List Nat := []
def s11_t : FTabs := ⟨0, s11_cutAt, [(3,8),(5,32),(6,64)], 0, s11_kwAt, 0, s11_kcAt, 0, s11_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_W : FTabsP true s11_R s11_T s11_t :=
  ⟨cutsGoodF s11_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s11_T (s11_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s11_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s11_T (s11_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s11_st2 (_ : Nat) : List Nat := []
theorem s11_I2 : LevelNF true s11_T 2 0 s11_st2 := by intro j hj; omega
def s11_stT3 : BTree (Nat × Nat) := 
L [(50339841,0)]
def s11_st3 (i : Nat) : List Nat := getW swAt (s11_stT3.get (0,0) i)
def s11_hT3 : BTree (List Nat) := 
L [[]]
def s11_h3 (i : Nat) : List Nat := s11_hT3.get [] i
def s11_k3 (j : Nat) : Bool := stOKF true s11_T s11_t 2 0 s11_st2 (s11_st3 j) (s11_h3 j)
set_option maxHeartbeats 0 in
theorem s11_C3 : sp s11_k3 1 0 := D (by decide +kernel)
theorem s11_I3 : LevelNF true s11_T 3 1 s11_st3 := levelStepF s11_B s11_W s11_I2 s11_C3
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchF s11_B s11_I3 (by omega) (by decide +kernel)

def s18_T : Nat := 0xfee8fee8fee8fee8
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0x5555555555555555,4,[1,2,3]) := ms (w:=0) s18_B s11_B s11_L (by decide +kernel)
theorem s18_S1 : SliceN true s18_R s18_T (0x3333333333333333,4,[0,2,3]) := ms (w:=0) s18_B s11_B s11_L (by decide +kernel)
theorem s18_S2 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f,4,[0,1,3]) := ms (w:=0) s18_B s11_B s11_L (by decide +kernel)
theorem s18_S3 : SliceN true s18_R s18_T (0xff00ff00ff00ff,4,[0,1,2]) := ms (w:=0) s18_B s11_B s11_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 4, SliceN true s18_R s18_T (s18_zAt i) := by
  intro i hi; interval_cases i
  · exact s18_S0
  · exact s18_S1
  · exact s18_S2
  · exact s18_S3
def s18_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s18_cT.get (0,[]) i
def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
def s18_kwT : BTree KwD := 
L [(3,4,2,5,1,6),(3,8,2,9,1,10)]
def s18_kwAt (i : Nat) : KwD := s18_kwT.get (0,0,0,0,0,0) i
def s18_kcAt (_ : Nat) : List Nat := []
def s18_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | 2 => [2,1]
  | 3 => [1,2]
  | 4 => [1,2,1]
  | 5 => [1,0]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | 9 => [0,1,2]
  | 10 => [0,1,2,1]
  | _ => []
def s18_t : FTabs := ⟨4, s18_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 2, s18_kwAt, 0, s18_kcAt, 11, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s18_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s18_st2 (_ : Nat) : List Nat := []
theorem s18_I2 : LevelNF true s18_T 2 0 s18_st2 := by intro j hj; omega
def s18_stT3 : BTree (Nat × Nat) := 
L [(0x6005004001,0)]
def s18_st3 (i : Nat) : List Nat := getW swAt (s18_stT3.get (0,0) i)
def s18_hT3 : BTree (List Nat) := 
L [[12290]]
def s18_h3 (i : Nat) : List Nat := s18_hT3.get [] i
def s18_k3 (j : Nat) : Bool := stOKF true s18_T s18_t 2 0 s18_st2 (s18_st3 j) (s18_h3 j)
set_option maxHeartbeats 0 in
theorem s18_C3 : sp s18_k3 1 0 := D (by decide +kernel)
theorem s18_I3 : LevelNF true s18_T 3 1 s18_st3 := levelStepF s18_B s18_W s18_I2 s18_C3
def s18_stT4 : BTree (Nat × Nat) := 
L [(0x5007003002001,0)]
def s18_st4 (i : Nat) : List Nat := getW swAt (s18_stT4.get (0,0) i)
def s18_hT4 : BTree (List Nat) := 
L [[8193,61452800]]
def s18_h4 (i : Nat) : List Nat := s18_hT4.get [] i
def s18_k4 (j : Nat) : Bool := stOKF true s18_T s18_t 3 1 s18_st3 (s18_st4 j) (s18_h4 j)
set_option maxHeartbeats 0 in
theorem s18_C4 : sp s18_k4 1 0 := D (by decide +kernel)
theorem s18_I4 : LevelNF true s18_T 4 1 s18_st4 := levelStepF s18_B s18_W s18_I3 s18_C4
def s18_stT5 : BTree (Nat × Nat) := 
L [(0x9003008002001,0)]
def s18_st5 (i : Nat) : List Nat := getW swAt (s18_stT5.get (0,0) i)
def s18_hT5 : BTree (List Nat) := 
L [[0x4003002001,0xea7670c3a9d1c2,0xea6a7183a9a1c5,0xfa402003e8807]]
def s18_h5 (i : Nat) : List Nat := s18_hT5.get [] i
def s18_k5 (j : Nat) : Bool := stOKF true s18_T s18_t 4 1 s18_st4 (s18_st5 j) (s18_h5 j)
set_option maxHeartbeats 0 in
theorem s18_C5 : sp s18_k5 1 0 := D (by decide +kernel)
theorem s18_I5 : LevelNF true s18_T 5 1 s18_st5 := levelStepF s18_B s18_W s18_I4 s18_C5
def s18_stT6 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s18_st6 (i : Nat) : List Nat := getW swAt (s18_stT6.get (0,0) i)
def s18_hT6 : BTree (List Nat) := 
L [[0x4003002001,0xea645043a98940,0xea6e50c3a99942,0xea725143a9c144]]
def s18_h6 (i : Nat) : List Nat := s18_hT6.get [] i
def s18_k6 (j : Nat) : Bool := stOKF true s18_T s18_t 5 1 s18_st5 (s18_st6 j) (s18_h6 j)
set_option maxHeartbeats 0 in
theorem s18_C6 : sp s18_k6 1 0 := D (by decide +kernel)
theorem s18_I6 : LevelNF true s18_T 6 1 s18_st6 := levelStepF s18_B s18_W s18_I5 s18_C6
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchF s18_B s18_I6 (by omega) (by decide +kernel)

def s20_T : Nat := 0xa880a880a880a880
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3]) := ms (w:=1) s20_B s11_B s11_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 1, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s20_kcAt (_ : Nat) : List Nat := []
def s20_permAt (_ : Nat) : List Nat := []
def s20_t : FTabs := ⟨1, s20_cutAt, [(7,128),(11,2048),(13,8192)], 0, s20_kwAt, 0, s20_kcAt, 0, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s20_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s20_st3 (_ : Nat) : List Nat := []
theorem s20_I3 : LevelNF true s20_T 3 0 s20_st3 := by intro j hj; omega
def s20_stT4 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s20_st4 (i : Nat) : List Nat := getW swAt (s20_stT4.get (0,0) i)
def s20_hT4 : BTree (List Nat) := 
L [[1]]
def s20_h4 (i : Nat) : List Nat := s20_hT4.get [] i
def s20_k4 (j : Nat) : Bool := stOKF true s20_T s20_t 3 0 s20_st3 (s20_st4 j) (s20_h4 j)
set_option maxHeartbeats 0 in
theorem s20_C4 : sp s20_k4 1 0 := D (by decide +kernel)
theorem s20_I4 : LevelNF true s20_T 4 1 s20_st4 := levelStepF s20_B s20_W s20_I3 s20_C4
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchF s20_B s20_I4 (by omega) (by decide +kernel)

def s10_T : Nat := 0xeae8eae8eae8eae8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xff00ff00ff00ff,4,[0,1,2]) := ms (w:=0) s10_B s11_B s11_L (by decide +kernel)
def s10_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 1, SliceN true s10_R s10_T (s10_zAt i) := by
  intro i hi; interval_cases i
  · exact s10_S0
def s10_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s10_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s10_cT.get (0,[]) i
def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s10_kcAt (_ : Nat) : List Nat := []
def s10_permAt (_ : Nat) : List Nat := []
def s10_t : FTabs := ⟨1, s10_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s10_kwAt, 0, s10_kcAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s10_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st3 (_ : Nat) : List Nat := []
theorem s10_I3 : LevelNF true s10_T 3 0 s10_st3 := by intro j hj; omega
def s10_stT4 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s10_st4 (i : Nat) : List Nat := getW swAt (s10_stT4.get (0,0) i)
def s10_hT4 : BTree (List Nat) := 
L [[1]]
def s10_h4 (i : Nat) : List Nat := s10_hT4.get [] i
def s10_k4 (j : Nat) : Bool := stOKF true s10_T s10_t 3 0 s10_st3 (s10_st4 j) (s10_h4 j)
set_option maxHeartbeats 0 in
theorem s10_C4 : sp s10_k4 1 0 := D (by decide +kernel)
theorem s10_I4 : LevelNF true s10_T 4 1 s10_st4 := levelStepF s10_B s10_W s10_I3 s10_C4
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchF s10_B s10_I4 (by omega) (by decide +kernel)

def s22_T : Nat := 0xeaa8eaa8eaa8eaa8
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 0, SliceN true s22_R s22_T (s22_zAt i) := by omega
def s22_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
def s22_kwT : BTree KwD := 
L [(14,1,10,5,6,9),(14,1,12,3,6,9),(14,1,12,3,10,5),(9,6,8,7,1,14),(5,10,4,11,1,14),(3,12,2,13,1,14)]
def s22_kwAt (i : Nat) : KwD := s22_kwT.get (0,0,0,0,0,0) i
def s22_kcAt (_ : Nat) : List Nat := []
def s22_permAt (_ : Nat) : List Nat := []
def s22_t : FTabs := ⟨0, s22_cutAt, [(3,8),(14,16384),(5,32),(9,512)], 6, s22_kwAt, 0, s22_kcAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s22_kcAt j).all (fun e => Nat.blt e 6)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st4 (_ : Nat) : List Nat := []
theorem s22_I4 : LevelNF true s22_T 4 0 s22_st4 := by intro j hj; omega
def s22_stT5 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s22_st5 (i : Nat) : List Nat := getW swAt (s22_stT5.get (0,0) i)
def s22_hT5 : BTree (List Nat) := 
L [[0,0xfa400403e8800,0xfa800c03e9802,0xfac01403ea804]]
def s22_h5 (i : Nat) : List Nat := s22_hT5.get [] i
def s22_k5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 0 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxHeartbeats 0 in
theorem s22_C5 : sp s22_k5 1 0 := D (by decide +kernel)
theorem s22_I5 : LevelNF true s22_T 5 1 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchF s22_B s22_I5 (by omega) (by decide +kernel)

def s21_T : Nat := 0xe880e880e880e880
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0xcccccccccccccccc,4,[0,2,3]) := ms (w:=2) s21_B s11_B s11_L (by decide +kernel)
theorem s21_S1 : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3]) := ms (w:=1) s21_B s11_B s11_L (by decide +kernel)
theorem s21_S2 : SliceN true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3]) := ms (w:=4) s21_B s11_B s11_L (by decide +kernel)
theorem s21_S3 : SliceN true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2]) := ms (w:=8) s21_B s11_B s11_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 4, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
  · exact s21_S1
  · exact s21_S2
  · exact s21_S3
def s21_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s21_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s21_cT.get (0,[]) i
def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
def s21_kwT : BTree KwD := 
L [(11,12,10,13,9,14),(7,12,6,13,5,14)]
def s21_kwAt (i : Nat) : KwD := s21_kwT.get (0,0,0,0,0,0) i
def s21_kcAt (_ : Nat) : List Nat := []
def s21_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [0]
  | 5 => [0,2]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | _ => []
def s21_t : FTabs := ⟨4, s21_cutAt, [(7,128),(11,2048),(13,8192),(14,16384)], 2, s21_kwAt, 0, s21_kcAt, 9, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s21_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 9 0 = true) i (Nat.zero_le i) hi⟩
def s21_st2 (_ : Nat) : List Nat := []
theorem s21_I2 : LevelNF true s21_T 2 0 s21_st2 := by intro j hj; omega
def s21_stT3 : BTree (Nat × Nat) := 
L [(0x900c00b00a,0)]
def s21_st3 (i : Nat) : List Nat := getW swAt (s21_stT3.get (0,0) i)
def s21_hT3 : BTree (List Nat) := 
L [[8193]]
def s21_h3 (i : Nat) : List Nat := s21_hT3.get [] i
def s21_k3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxHeartbeats 0 in
theorem s21_C3 : sp s21_k3 1 0 := D (by decide +kernel)
theorem s21_I3 : LevelNF true s21_T 3 1 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
def s21_stT4 : BTree (Nat × Nat) := 
L [(0x900300200b00a,0)]
def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stT4.get (0,0) i)
def s21_hT4 : BTree (List Nat) := 
L [[12289,61442311]]
def s21_h4 (i : Nat) : List Nat := s21_hT4.get [] i
def s21_k4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 1 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxHeartbeats 0 in
theorem s21_C4 : sp s21_k4 1 0 := D (by decide +kernel)
theorem s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
def s21_stT5 : BTree (Nat × Nat) := 
L [(0x900300200100a,0)]
def s21_st5 (i : Nat) : List Nat := getW swAt (s21_stT5.get (0,0) i)
def s21_hT5 : BTree (List Nat) := 
L [[0x4003002001,0xfa400c03e8802,0xea643183a988c5,0xea6c3203a9a8c7]]
def s21_h5 (i : Nat) : List Nat := s21_hT5.get [] i
def s21_k5 (j : Nat) : Bool := stOKF true s21_T s21_t 4 1 s21_st4 (s21_st5 j) (s21_h5 j)
set_option maxHeartbeats 0 in
theorem s21_C5 : sp s21_k5 1 0 := D (by decide +kernel)
theorem s21_I5 : LevelNF true s21_T 5 1 s21_st5 := levelStepF s21_B s21_W s21_I4 s21_C5
def s21_stT6 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s21_st6 (i : Nat) : List Nat := getW swAt (s21_stT6.get (0,0) i)
def s21_hT6 : BTree (List Nat) := 
L [[0x4003002001,0xea661043a98840,0xea6e10c3a9a042,0xea721143a9c044]]
def s21_h6 (i : Nat) : List Nat := s21_hT6.get [] i
def s21_k6 (j : Nat) : Bool := stOKF true s21_T s21_t 5 1 s21_st5 (s21_st6 j) (s21_h6 j)
set_option maxHeartbeats 0 in
theorem s21_C6 : sp s21_k6 1 0 := D (by decide +kernel)
theorem s21_I6 : LevelNF true s21_T 6 1 s21_st6 := levelStepF s21_B s21_W s21_I5 s21_C6
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchF s21_B s21_I6 (by omega) (by decide +kernel)

def s19_T : Nat := 0xeaa8e880eaa8e880
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4]) := ms (w:=1) s19_B s18_B s18_L (by decide +kernel)
theorem s19_S1 : SliceN true s19_R s19_T (0x3333333333333333,5,[0,2,3,4]) := ms (w:=0) s19_B s20_B s20_L (by decide +kernel)
theorem s19_S2 : SliceN true s19_R s19_T (0x2222222222222222,4,[2,3,4]) := ms (w:=1) s19_B s11_B s11_L (by decide +kernel)
theorem s19_S3 : SliceN true s19_R s19_T (0xcccccccccccccccc,5,[0,2,3,4]) := ms (w:=2) s19_B s10_B s10_L (by decide +kernel)
theorem s19_S4 : SliceN true s19_R s19_T (0xff00ff00ff00ff00,5,[0,1,2,4]) := ms (w:=8) s19_B s10_B s10_L (by decide +kernel)
theorem s19_S5 : SliceN true s19_R s19_T (0xff00ff00ff00ff,5,[0,1,2,4]) := ms (w:=0) s19_B s20_B s20_L (by decide +kernel)
theorem s19_S6 : SliceN true s19_R s19_T (0xffff0000ffff0000,6,[0,1,2,3]) := ms (w:=16) s19_B s22_B s22_L (by decide +kernel)
theorem s19_S7 : SliceN true s19_R s19_T (0xffff0000ffff,7,[0,1,2,3]) := ms (w:=0) s19_B s21_B s21_L (by decide +kernel)
theorem s19_S8 : SliceN true s19_R s19_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4]) := ms (w:=0) s19_B s20_B s20_L (by decide +kernel)
theorem s19_S9 : SliceN true s19_R s19_T (0xcccc0000cccc,4,[0,2,3]) := ms (w:=2) s19_B s11_B s11_L (by decide +kernel)
theorem s19_S10 : SliceN true s19_R s19_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4]) := ms (w:=4) s19_B s10_B s10_L (by decide +kernel)
theorem s19_S11 : SliceN true s19_R s19_T (0xff000000ff00,4,[0,1,2]) := ms (w:=8) s19_B s11_B s11_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0x3333333333333333,5,[0,2,3,4])
  | 2 => (0x2222222222222222,4,[2,3,4])
  | 3 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 4 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 5 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 6 => (0xffff0000ffff0000,6,[0,1,2,3])
  | 7 => (0xffff0000ffff,7,[0,1,2,3])
  | 8 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 9 => (0xcccc0000cccc,4,[0,2,3])
  | 10 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 12, SliceN true s19_R s19_T (s19_zAt i) := by
  intro i hi; interval_cases i
  · exact s19_S0
  · exact s19_S1
  · exact s19_S2
  · exact s19_S3
  · exact s19_S4
  · exact s19_S5
  · exact s19_S6
  · exact s19_S7
  · exact s19_S8
  · exact s19_S9
  · exact s19_S10
  · exact s19_S11
def s19_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (
L [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
L [(8,[]),(9,[]),(7,[(0,1,2)]),(10,[]),(0,[(1,0,1)]),(11,[])])
def s19_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s19_cT.get (0,[]) i
def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_kcAt (_ : Nat) : List Nat := []
def s19_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
def s19_t : FTabs := ⟨14, s19_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(25,33554432),(21,2097152),(30,1073741824)], 0, s19_kwAt, 0, s19_kcAt, 6, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s19_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s19_st5 (_ : Nat) : List Nat := []
theorem s19_I5 : LevelNF true s19_T 5 0 s19_st5 := by intro j hj; omega
def s19_stT6 : BTree (Nat × Nat) := 
L [(0xd00900400c001,0)]
def s19_st6 (i : Nat) : List Nat := getW swAt (s19_stT6.get (0,0) i)
def s19_hT6 : BTree (List Nat) := 
L [[0xa004003002]]
def s19_h6 (i : Nat) : List Nat := s19_hT6.get [] i
def s19_k6 (j : Nat) : Bool := stOKF true s19_T s19_t 5 0 s19_st5 (s19_st6 j) (s19_h6 j)
set_option maxHeartbeats 0 in
theorem s19_C6 : sp s19_k6 1 0 := D (by decide +kernel)
theorem s19_I6 : LevelNF true s19_T 6 1 s19_st6 := levelStepF s19_B s19_W s19_I5 s19_C6
def s19_stT7 : BTree (Nat × Nat) := 
L [(0x900300200c001,13),(0x9004003002001,13),(0x900300200100e,13)]
def s19_st7 (i : Nat) : List Nat := getW swAt (s19_stT7.get (0,0) i)
def s19_hT7 : BTree (List Nat) := 
L [[0x1004001009003002,0x100a008007006005,11,61442569],[0x100a00d009002004,0x100800500600c003,7,61442309],[0x100c001005003002,0x100a008007004009,14]]
def s19_h7 (i : Nat) : List Nat := s19_hT7.get [] i
def s19_k7 (j : Nat) : Bool := stOKF true s19_T s19_t 6 1 s19_st6 (s19_st7 j) (s19_h7 j)
set_option maxHeartbeats 0 in
theorem s19_C7 : sp s19_k7 3 0 := D (by decide +kernel)
theorem s19_I7 : LevelNF true s19_T 7 3 s19_st7 := levelStepF s19_B s19_W s19_I6 s19_C7
def s19_stT8 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s19_st8 (i : Nat) : List Nat := getW swAt (s19_stT8.get (0,0) i)
def s19_hT8 : BTree (List Nat) := 
L [[32769,0xea6e5103a98844,0xea82d103a9f244,0xea705143a99045,0xea84d143a9ea45,0xea7651c3a9a847,0xea80d1c3a9fa47]]
def s19_h8 (i : Nat) : List Nat := s19_hT8.get [] i
def s19_k8 (j : Nat) : Bool := stOKF true s19_T s19_t 7 3 s19_st7 (s19_st8 j) (s19_h8 j)
set_option maxHeartbeats 0 in
theorem s19_C8 : sp s19_k8 1 0 := D (by decide +kernel)
theorem s19_I8 : LevelNF true s19_T 8 1 s19_st8 := levelStepF s19_B s19_W s19_I7 s19_C8
theorem s19_L : LowN true s19_R s19_T 9 := lowSearchF s19_B s19_I8 (by omega) (by decide +kernel)

def s15_T : Nat := 0xfefefee8fefefee8
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_S0 : SliceN true s15_R s15_T (0xff00ff00ff00ff,7,[0,1,2,4]) := ms (w:=0) s15_B s18_B s18_L (by decide +kernel)
def s15_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | _ => (0,0,[])
theorem s15_Y : ∀ i < 1, SliceN true s15_R s15_T (s15_zAt i) := by
  intro i hi; interval_cases i
  · exact s15_S0
def s15_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s15_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s15_cT.get (0,[]) i
def s15_cutAt (i : Nat) : CutV := mkCutF true s15_zAt (s15_cAt i)
def s15_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s15_kcAt (_ : Nat) : List Nat := []
def s15_permAt (_ : Nat) : List Nat := []
def s15_t : FTabs := ⟨1, s15_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(18,262144),(20,1048576)], 0, s15_kwAt, 0, s15_kcAt, 0, s15_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_W : FTabsP true s15_R s15_T s15_t :=
  ⟨cutsGoodF s15_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s15_T (s15_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s15_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s15_T (s15_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s15_st6 (_ : Nat) : List Nat := []
theorem s15_I6 : LevelNF true s15_T 6 0 s15_st6 := by intro j hj; omega
def s15_stT7 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s15_st7 (i : Nat) : List Nat := getW swAt (s15_stT7.get (0,0) i)
def s15_hT7 : BTree (List Nat) := 
L [[1]]
def s15_h7 (i : Nat) : List Nat := s15_hT7.get [] i
def s15_k7 (j : Nat) : Bool := stOKF true s15_T s15_t 6 0 s15_st6 (s15_st7 j) (s15_h7 j)
set_option maxHeartbeats 0 in
theorem s15_C7 : sp s15_k7 1 0 := D (by decide +kernel)
theorem s15_I7 : LevelNF true s15_T 7 1 s15_st7 := levelStepF s15_B s15_W s15_I6 s15_C7
theorem s15_L : LowN true s15_R s15_T 8 := lowSearchF s15_B s15_I7 (by omega) (by decide +kernel)

def s16_T : Nat := 0xeee8eee8eee8eee8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_S0 : SliceN true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0,1,3]) := ms (w:=0) s16_B s11_B s11_L (by decide +kernel)
def s16_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s16_Y : ∀ i < 1, SliceN true s16_R s16_T (s16_zAt i) := by
  intro i hi; interval_cases i
  · exact s16_S0
def s16_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s16_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s16_cT.get (0,[]) i
def s16_cutAt (i : Nat) : CutV := mkCutF true s16_zAt (s16_cAt i)
def s16_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s16_kcAt (_ : Nat) : List Nat := []
def s16_permAt (_ : Nat) : List Nat := []
def s16_t : FTabs := ⟨1, s16_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s16_kwAt, 0, s16_kcAt, 0, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s16_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s16_st3 (_ : Nat) : List Nat := []
theorem s16_I3 : LevelNF true s16_T 3 0 s16_st3 := by intro j hj; omega
def s16_stT4 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s16_st4 (i : Nat) : List Nat := getW swAt (s16_stT4.get (0,0) i)
def s16_hT4 : BTree (List Nat) := 
L [[1]]
def s16_h4 (i : Nat) : List Nat := s16_hT4.get [] i
def s16_k4 (j : Nat) : Bool := stOKF true s16_T s16_t 3 0 s16_st3 (s16_st4 j) (s16_h4 j)
set_option maxHeartbeats 0 in
theorem s16_C4 : sp s16_k4 1 0 := D (by decide +kernel)
theorem s16_I4 : LevelNF true s16_T 4 1 s16_st4 := levelStepF s16_B s16_W s16_I3 s16_C4
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchF s16_B s16_I4 (by omega) (by decide +kernel)

def s27_T : Nat := 0xeac8eac8eac8eac8
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 0, SliceN true s27_R s27_T (s27_zAt i) := by omega
def s27_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s27_kcAt (_ : Nat) : List Nat := []
def s27_permAt (_ : Nat) : List Nat := []
def s27_t : FTabs := ⟨0, s27_cutAt, [(3,8),(6,64),(9,512)], 0, s27_kwAt, 0, s27_kcAt, 0, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s27_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s27_st2 (_ : Nat) : List Nat := []
theorem s27_I2 : LevelNF true s27_T 2 0 s27_st2 := by intro j hj; omega
def s27_stT3 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s27_st3 (i : Nat) : List Nat := getW swAt (s27_stT3.get (0,0) i)
def s27_hT3 : BTree (List Nat) := 
L [[]]
def s27_h3 (i : Nat) : List Nat := s27_hT3.get [] i
def s27_k3 (j : Nat) : Bool := stOKF true s27_T s27_t 2 0 s27_st2 (s27_st3 j) (s27_h3 j)
set_option maxHeartbeats 0 in
theorem s27_C3 : sp s27_k3 1 0 := D (by decide +kernel)
theorem s27_I3 : LevelNF true s27_T 3 1 s27_st3 := levelStepF s27_B s27_W s27_I2 s27_C3
theorem s27_L : LowN true s27_R s27_T 4 := lowSearchF s27_B s27_I3 (by omega) (by decide +kernel)

def s26_T : Nat := 0xeac8e880eac8e880
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (0xcccccccccccccccc,5,[0,2,3,4]) := ms (w:=2) s26_B s16_B s16_L (by decide +kernel)
theorem s26_S1 : SliceN true s26_R s26_T (0xaaaaaaaaaaaaaaaa,5,[1,3,2,4]) := ms (w:=1) s26_B s16_B s16_L (by decide +kernel)
theorem s26_S2 : SliceN true s26_R s26_T (0xa0a0a0a0a0a0a0a,4,[1,3,4]) := ms (w:=1) s26_B s11_B s11_L (by decide +kernel)
theorem s26_S3 : SliceN true s26_R s26_T (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4]) := ms (w:=4) s26_B s10_B s10_L (by decide +kernel)
theorem s26_S4 : SliceN true s26_R s26_T (0xcc00cc00cc00cc,4,[0,2,4]) := ms (w:=2) s26_B s11_B s11_L (by decide +kernel)
theorem s26_S5 : SliceN true s26_R s26_T (0xff00ff00ff00ff00,5,[0,1,2,4]) := ms (w:=8) s26_B s10_B s10_L (by decide +kernel)
theorem s26_S6 : SliceN true s26_R s26_T (0xaaaa0000aaaa,4,[1,2,3]) := ms (w:=1) s26_B s11_B s11_L (by decide +kernel)
theorem s26_S7 : SliceN true s26_R s26_T (0xffff0000ffff,7,[0,1,2,3]) := ms (w:=0) s26_B s21_B s21_L (by decide +kernel)
theorem s26_S8 : SliceN true s26_R s26_T (0xcccc0000cccc,4,[0,2,3]) := ms (w:=2) s26_B s11_B s11_L (by decide +kernel)
theorem s26_S9 : SliceN true s26_R s26_T (0xffff0000ffff0000,4,[0,1,2,3]) := ms (w:=16) s26_B s27_B s27_L (by decide +kernel)
theorem s26_S10 : SliceN true s26_R s26_T (0xf0f00000f0f0,4,[0,1,3]) := ms (w:=4) s26_B s11_B s11_L (by decide +kernel)
theorem s26_S11 : SliceN true s26_R s26_T (0xff000000ff00,4,[0,1,2]) := ms (w:=8) s26_B s11_B s11_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 1 => (0xaaaaaaaaaaaaaaaa,5,[1,3,2,4])
  | 2 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 4 => (0xcc00cc00cc00cc,4,[0,2,4])
  | 5 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 6 => (0xaaaa0000aaaa,4,[1,2,3])
  | 7 => (0xffff0000ffff,7,[0,1,2,3])
  | 8 => (0xcccc0000cccc,4,[0,2,3])
  | 9 => (0xffff0000ffff0000,4,[0,1,2,3])
  | 10 => (0xf0f00000f0f0,4,[0,1,3])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 12, SliceN true s26_R s26_T (s26_zAt i) := by
  intro i hi; interval_cases i
  · exact s26_S0
  · exact s26_S1
  · exact s26_S2
  · exact s26_S3
  · exact s26_S4
  · exact s26_S5
  · exact s26_S6
  · exact s26_S7
  · exact s26_S8
  · exact s26_S9
  · exact s26_S10
  · exact s26_S11
def s26_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (
L [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(0,0,1)])]) (
L [(8,[]),(9,[]),(7,[(0,0,2)]),(10,[]),(11,[]),(7,[(0,0,3)]),(7,[]),(7,[(0,2,3)])])
def s26_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s26_cT.get (0,[]) i
def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
def s26_kwT : BTree KwD := N (N (
L [(25,3,17,11,9,19),(22,3,18,7,6,19),(13,18,12,19,9,22),(13,3,9,7,5,11),(22,9,18,13,6,25),(25,6,17,14,9,22),(11,28,10,13,9,30),(7,28,6,25,5,14)]) (
L [(19,9,3,25,17,11),(19,6,3,22,18,7)])) (
L [(11,5,9,7,3,13),(22,9,20,11,6,25),(13,6,12,7,5,14),(25,6,9,22,24,7),(19,12,18,13,17,14),(14,3,10,7,6,11),(22,3,6,19,18,7),(14,9,12,11,10,13)])
def s26_kwAt (i : Nat) : KwD := s26_kwT.get (0,0,0,0,0,0) i
def s26_kcT : BTree (List Nat) := 
L [[10,0,11],[13,0,14],[15,4,16],[10,5,17]]
def s26_kcAt (i : Nat) : List Nat := s26_kcT.get [] i
def s26_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
def s26_t : FTabs := ⟨16, s26_cutAt, [(7,128),(11,2048),(13,8192),(19,524288),(14,16384),(22,4194304),(25,33554432),(30,1073741824),(29,536870912),(27,134217728)], 18, s26_kwAt, 4, s26_kcAt, 2, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 18 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s26_kcAt j).all (fun e => Nat.blt e 18)) 4 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s26_st4 (_ : Nat) : List Nat := []
theorem s26_I4 : LevelNF true s26_T 4 0 s26_st4 := by intro j hj; omega
def s26_stT5 : BTree (Nat × Nat) := 
L [(0x1000300200100f,0),(0x900300200100b,16),(0x9003002001011,18),(0x9003002001013,16),(0x9003002001014,18),(0x9003015002001,13),(0x9016003002001,13)]
def s26_st5 (i : Nat) : List Nat := getW swAt (s26_stT5.get (0,0) i)
def s26_hT5 : BTree (List Nat) := 
L [[5],[10,4101124],[12300],[0,0xfa500803ec202],[12295],[28682],[0xa007002001]]
def s26_h5 (i : Nat) : List Nat := s26_hT5.get [] i
def s26_k5 (j : Nat) : Bool := stOKF true s26_T s26_t 4 0 s26_st4 (s26_st5 j) (s26_h5 j)
set_option maxHeartbeats 0 in
theorem s26_C5 : sp s26_k5 7 0 := D (by decide +kernel)
theorem s26_I5 : LevelNF true s26_T 5 7 s26_st5 := levelStepF s26_B s26_W s26_I4 s26_C5
def s26_stT6 : BTree (Nat × Nat) := N (N (
L [(0x900300200100a,53254),(0xd009017002001,0),(0xd003002001018,0),(0x9003002001019,0),(0x900300200101a,13),(0x12009003002001,0),(0x300201b00100f,13),(0x300201b00100b,53257)]) (
L [(0xd00901f002001,0),(0xd003002001020,0),(0x9003002001021,0),(0x300200102200e,53257),(0x300200102300e,53257),(0x9003002001024,13),(0x3002001023011,53257),(0x9003002001025,13)])) (N (
L [(0x900300200100b,53253),(0x300200100b00e,53257),(0x300200100b011,53257),(0xd00900300201c,0),(0xd00900300101d,0),(0x901e003002001,53253),(0x1e00300200100e,53257),(0x1e003002001011,53257)]) (
L [(0x300200102600f,53257),(0x27009003002001,0),(0x28009003002001,0),(0x9003002001029,13)]))
def s26_st6 (i : Nat) : List Nat := getW swAt (s26_stT6.get (0,0) i)
def s26_hT6 : BTree (List Nat) := N (N (
L [[0x1002005006003004,1,0xfa901003e9904,0xfac43403ea909],[0x5003002001],[0x5003002001],[0x5003002001],[0x1002001004003005,40967,4108294],[40963,0xea681143a99284,0xea6ad1403eb805,0xea72d183a9c046,4110345],[0x1003002001006005,13,61442571],[0x7009005003,0xea688143a9da01,61446670]]) (
L [[83890179],[0x7006003002],[0x7003002,4100104],[12292],[33579013],[0x1004003009005001,7],[8193,4123136],[0x1005001002004003,0xa007006,4098053]])) (N (
L [[0x1009005006003001,0x7004002,0xfb301003e9c01,0xfb442403eba05,4098836],[0x9001006005003,0xfae82803e9c07],[0x1005006003004001,9,0xea6a82803e9800],[0x6009005001,4116481],[0x5003002001],[0x1005004003001002,0x7009006,0xfb841c03ed104,0xfa4c443a9e910,4098836],[0x9001002005006,0xfa4c4c03ee10c],[0x9006005002001,0xfb843003ee403,4100883]]) (
L [[0x5003006004,4123136],[83890179],[20483],[0x1007002005004003,10]]))
def s26_h6 (i : Nat) : List Nat := s26_hT6.get [] i
def s26_k6 (j : Nat) : Bool := stOKF true s26_T s26_t 5 7 s26_st5 (s26_st6 j) (s26_h6 j)
set_option maxHeartbeats 0 in
theorem s26_c6_0 : sp s26_k6 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_c6_1 : sp s26_k6 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_c6_2 : sp s26_k6 8 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_c6_3 : sp s26_k6 4 24 := D (by decide +kernel)
theorem s26_C6 : sp s26_k6 28 0 := (rs s26_c6_0 (rs s26_c6_1 (rs s26_c6_2 s26_c6_3)))
theorem s26_I6 : LevelNF true s26_T 6 28 s26_st6 := levelStepF s26_B s26_W s26_I5 s26_C6
def s26_stT7 : BTree (Nat × Nat) := N (
L [(0x900300200100a,13),(0x9003008002001,13),(0x900300200102a,13),(0x900300200100b,13),(0x901e003002001,13),(0x900300200100e,13),(0x9003002001011,13),(0x900300200102b,13)]) (
L [(0x9004003002001,13),(0x900300200100f,13),(0x900300200102c,13),(0x900302d002001,13),(0x6009003002001,13),(0x900300200102e,13)])
def s26_st7 (i : Nat) : List Nat := getW swAt (s26_stT7.get (0,0) i)
def s26_hT7 : BTree (List Nat) := N (
L [[0x1002008001005003,0x6004007,0xfa400c03e8802,0xfa292403e9247,61442380],[0x1007005003002001,8,0xea6cc243a99909,0xea6ac283a9a10a,61455115],[0x1008009005003001,0x7002004],[0x100100700200b003,20486,0xea768103a9d3c1,0xea7e1283a9f289,0xea869283aa094a,61483850],[0x1004001007003002,0x8006005,0xea904181388886,0xea8411c3aa4c06,0xea9a91c3aa5947,0xeaa44303aa7b47,0xeaaac343aa9b0c],[0x100300d009006005,4100,0xea9a5183aa1846,0xeab2d183aaba46],[0x1004002009005001,3,0xea8a1183aadbc0,0xeab49183aa7946,61532998],[0x100600200e003005,28676]]) (
L [[0x1009004005003001,28674,20484226],[0x100200d003006005,67112967,0xfa40143ab03c1,0xea7a2283ab0a49],[0x1009002005003001,8,61544964],[0x10004001005003,61549067],[0x100600c005004003,0x7001002,0x4e2620c3a98840,20488327],[0x100400100d005003,24588,61555649]])
def s26_h7 (i : Nat) : List Nat := s26_hT7.get [] i
def s26_k7 (j : Nat) : Bool := stOKF true s26_T s26_t 6 28 s26_st6 (s26_st7 j) (s26_h7 j)
set_option maxHeartbeats 0 in
theorem s26_c7_0 : sp s26_k7 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_c7_1 : sp s26_k7 6 8 := D (by decide +kernel)
theorem s26_C7 : sp s26_k7 14 0 := (rs s26_c7_0 s26_c7_1)
theorem s26_I7 : LevelNF true s26_T 7 14 s26_st7 := levelStepF s26_B s26_W s26_I6 s26_C7
def s26_stT8 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s26_st8 (i : Nat) : List Nat := getW swAt (s26_stT8.get (0,0) i)
def s26_hT8 : BTree (List Nat) := 
L [[61448,0xea665003a98840,0xea6cd003a9aa40,0xea725043a9b841,0xea7cd043a9e241,0xea845083a9f842,0xea8cd083aa1a42,0xea825103aa0044,0xea8ad103aa2244,0xea745143a9c045,0xea7ad143a9da45,0xea9251c3aa3847,0xea98d1c3aa5a47]]
def s26_h8 (i : Nat) : List Nat := s26_hT8.get [] i
def s26_k8 (j : Nat) : Bool := stOKF true s26_T s26_t 7 14 s26_st7 (s26_st8 j) (s26_h8 j)
set_option maxHeartbeats 0 in
theorem s26_C8 : sp s26_k8 1 0 := D (by decide +kernel)
theorem s26_I8 : LevelNF true s26_T 8 1 s26_st8 := levelStepF s26_B s26_W s26_I7 s26_C8
theorem s26_L : LowN true s26_R s26_T 9 := lowSearchF s26_B s26_I8 (by omega) (by decide +kernel)

def s14_T : Nat := 0xe8a8e8a8e8a8e8a8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xff00ff00ff00ff00,4,[0,1,2]) := ms (w:=8) s14_B s11_B s11_L (by decide +kernel)
def s14_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s14_Y : ∀ i < 1, SliceN true s14_R s14_T (s14_zAt i) := by
  intro i hi; interval_cases i
  · exact s14_S0
def s14_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s14_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s14_cT.get (0,[]) i
def s14_cutAt (i : Nat) : CutV := mkCutF true s14_zAt (s14_cAt i)
def s14_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s14_kcAt (_ : Nat) : List Nat := []
def s14_permAt (_ : Nat) : List Nat := []
def s14_t : FTabs := ⟨1, s14_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s14_kwAt, 0, s14_kcAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s14_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st3 (_ : Nat) : List Nat := []
theorem s14_I3 : LevelNF true s14_T 3 0 s14_st3 := by intro j hj; omega
def s14_stT4 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s14_st4 (i : Nat) : List Nat := getW swAt (s14_stT4.get (0,0) i)
def s14_hT4 : BTree (List Nat) := 
L [[1]]
def s14_h4 (i : Nat) : List Nat := s14_hT4.get [] i
def s14_k4 (j : Nat) : Bool := stOKF true s14_T s14_t 3 0 s14_st3 (s14_st4 j) (s14_h4 j)
set_option maxHeartbeats 0 in
theorem s14_C4 : sp s14_k4 1 0 := D (by decide +kernel)
theorem s14_I4 : LevelNF true s14_T 4 1 s14_st4 := levelStepF s14_B s14_W s14_I3 s14_C4
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchF s14_B s14_I4 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe8a8e888e8a8e888
def s1_R : List Nat := [0,1,2,3,4]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4]) := ms (w:=4) s1_B s10_B s10_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xff000000ff00,4,[0,1,2]) := ms (w:=8) s1_B s11_B s11_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xffff0000ffff0000,5,[0,1,2,3]) := ms (w:=16) s1_B s14_B s14_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 1 => (0xff000000ff00,4,[0,1,2])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 3, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[])]
def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
def s1_kwT : BTree KwD := 
L [(3,12,2,13,1,14),(21,10,20,11,17,14)]
def s1_kwAt (i : Nat) : KwD := s1_kwT.get (0,0,0,0,0,0) i
def s1_kcAt (_ : Nat) : List Nat := []
def s1_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s1_t : FTabs := ⟨3, s1_cutAt, [(13,8192),(3,8),(14,16384),(21,2097152),(7,128),(11,2048),(19,524288),(30,1073741824)], 2, s1_kwAt, 0, s1_kcAt, 1, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s1_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s1_st3 (_ : Nat) : List Nat := []
theorem s1_I3 : LevelNF true s1_T 3 0 s1_st3 := by intro j hj; omega
def s1_stT4 : BTree (Nat × Nat) := 
L [(0xd009017002001,0)]
def s1_st4 (i : Nat) : List Nat := getW swAt (s1_stT4.get (0,0) i)
def s1_hT4 : BTree (List Nat) := 
L [[]]
def s1_h4 (i : Nat) : List Nat := s1_hT4.get [] i
def s1_k4 (j : Nat) : Bool := stOKF true s1_T s1_t 3 0 s1_st3 (s1_st4 j) (s1_h4 j)
set_option maxHeartbeats 0 in
theorem s1_C4 : sp s1_k4 1 0 := D (by decide +kernel)
theorem s1_I4 : LevelNF true s1_T 4 1 s1_st4 := levelStepF s1_B s1_W s1_I3 s1_C4
def s1_stT5 : BTree (Nat × Nat) := 
L [(0x900300200100a,13),(0x9003008002001,13),(0x900300200102a,13),(0x900300200102f,13)]
def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stT5.get (0,0) i)
def s1_hT5 : BTree (List Nat) := 
L [[50335746,0xfa300c03e8c02],[50335746,0xfa44283a98909],[12290],[8195]]
def s1_h5 (i : Nat) : List Nat := s1_hT5.get [] i
def s1_k5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 1 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxHeartbeats 0 in
theorem s1_C5 : sp s1_k5 4 0 := D (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 4 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
def s1_stT6 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stT6.get (0,0) i)
def s1_hT6 : BTree (List Nat) := 
L [[50335746,0xea645003a98840,0xea68d003a99a40]]
def s1_h6 (i : Nat) : List Nat := s1_hT6.get [] i
def s1_k6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 4 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxHeartbeats 0 in
theorem s1_C6 : sp s1_k6 1 0 := D (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s13_T : Nat := 0xe888e888e888e888
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3]) := ms (w:=4) s13_B s11_B s11_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 1, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_kcAt (_ : Nat) : List Nat := []
def s13_permAt (_ : Nat) : List Nat := []
def s13_t : FTabs := ⟨1, s13_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s13_kwAt, 0, s13_kcAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s13_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st3 (_ : Nat) : List Nat := []
theorem s13_I3 : LevelNF true s13_T 3 0 s13_st3 := by intro j hj; omega
def s13_stT4 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s13_st4 (i : Nat) : List Nat := getW swAt (s13_stT4.get (0,0) i)
def s13_hT4 : BTree (List Nat) := 
L [[1]]
def s13_h4 (i : Nat) : List Nat := s13_hT4.get [] i
def s13_k4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 0 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxHeartbeats 0 in
theorem s13_C4 : sp s13_k4 1 0 := D (by decide +kernel)
theorem s13_I4 : LevelNF true s13_T 4 1 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchF s13_B s13_I4 (by omega) (by decide +kernel)

def s28_T : Nat := 0xeac8e8c0eac8e8c0
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (0xaaaaaaaaaaaaaaaa,5,[1,3,2,4]) := ms (w:=1) s28_B s16_B s16_L (by decide +kernel)
theorem s28_S1 : SliceN true s28_R s28_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4]) := ms (w:=0) s28_B s20_B s20_L (by decide +kernel)
theorem s28_S2 : SliceN true s28_R s28_T (0xff00ff00ff00ff00,5,[0,1,2,4]) := ms (w:=8) s28_B s10_B s10_L (by decide +kernel)
theorem s28_S3 : SliceN true s28_R s28_T (0xffff0000ffff,5,[1,2,0,3]) := ms (w:=0) s28_B s13_B s13_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,5,[1,3,2,4])
  | 1 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 2 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 3 => (0xffff0000ffff,5,[1,2,0,3])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 4, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
  · exact s28_S1
  · exact s28_S2
  · exact s28_S3
def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_kcAt (_ : Nat) : List Nat := []
def s28_permAt (_ : Nat) : List Nat := []
def s28_t : FTabs := ⟨4, s28_cutAt, [(6,64),(11,2048),(19,524288),(13,8192),(7,128),(25,33554432),(22,4194304)], 0, s28_kwAt, 0, s28_kcAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s28_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st5 (_ : Nat) : List Nat := []
theorem s28_I5 : LevelNF true s28_T 5 0 s28_st5 := by intro j hj; omega
def s28_stT6 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s28_st6 (i : Nat) : List Nat := getW swAt (s28_stT6.get (0,0) i)
def s28_hT6 : BTree (List Nat) := 
L [[0x4003002001]]
def s28_h6 (i : Nat) : List Nat := s28_hT6.get [] i
def s28_k6 (j : Nat) : Bool := stOKF true s28_T s28_t 5 0 s28_st5 (s28_st6 j) (s28_h6 j)
set_option maxHeartbeats 0 in
theorem s28_C6 : sp s28_k6 1 0 := D (by decide +kernel)
theorem s28_I6 : LevelNF true s28_T 6 1 s28_st6 := levelStepF s28_B s28_W s28_I5 s28_C6
theorem s28_L : LowN true s28_R s28_T 7 := lowSearchF s28_B s28_I6 (by omega) (by decide +kernel)

def s29_T : Nat := 0xfeeefee8feeefee8
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (0xffff0000ffff,7,[0,1,2,3]) := ms (w:=0) s29_B s18_B s18_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 1, SliceN true s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
def s29_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s29_cT.get (0,[]) i
def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s29_kcAt (_ : Nat) : List Nat := []
def s29_permAt (_ : Nat) : List Nat := []
def s29_t : FTabs := ⟨1, s29_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(18,262144),(28,268435456)], 0, s29_kwAt, 0, s29_kcAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s29_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st6 (_ : Nat) : List Nat := []
theorem s29_I6 : LevelNF true s29_T 6 0 s29_st6 := by intro j hj; omega
def s29_stT7 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s29_st7 (i : Nat) : List Nat := getW swAt (s29_stT7.get (0,0) i)
def s29_hT7 : BTree (List Nat) := 
L [[1]]
def s29_h7 (i : Nat) : List Nat := s29_hT7.get [] i
def s29_k7 (j : Nat) : Bool := stOKF true s29_T s29_t 6 0 s29_st6 (s29_st7 j) (s29_h7 j)
set_option maxHeartbeats 0 in
theorem s29_C7 : sp s29_k7 1 0 := D (by decide +kernel)
theorem s29_I7 : LevelNF true s29_T 7 1 s29_st7 := levelStepF s29_B s29_W s29_I6 s29_C7
theorem s29_L : LowN true s29_R s29_T 8 := lowSearchF s29_B s29_I7 (by omega) (by decide +kernel)

def s30_T : Nat := 0xeee0e8a0eee0e8a0
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_S0 : SliceN true s30_R s30_T (0x5555555555555555,5,[1,2,3,4]) := ms (w:=0) s30_B s20_B s20_L (by decide +kernel)
theorem s30_S1 : SliceN true s30_R s30_T (0xcccccccccccccccc,5,[2,3,0,4]) := ms (w:=2) s30_B s16_B s16_L (by decide +kernel)
theorem s30_S2 : SliceN true s30_R s30_T (0x4444444444444444,4,[2,3,4]) := ms (w:=2) s30_B s11_B s11_L (by decide +kernel)
theorem s30_S3 : SliceN true s30_R s30_T (0xf0f0f0f0f0f0f0f,5,[3,0,1,4]) := ms (w:=0) s30_B s20_B s20_L (by decide +kernel)
theorem s30_S4 : SliceN true s30_R s30_T (0xf000f000f000f00,4,[0,1,4]) := ms (w:=8) s30_B s11_B s11_L (by decide +kernel)
theorem s30_S5 : SliceN true s30_R s30_T (0xffff0000ffff,5,[0,2,1,3]) := ms (w:=0) s30_B s13_B s13_L (by decide +kernel)
theorem s30_S6 : SliceN true s30_R s30_T (0xff000000ff00,4,[0,1,2]) := ms (w:=8) s30_B s11_B s11_L (by decide +kernel)
theorem s30_S7 : SliceN true s30_R s30_T (0xcccc0000cccc,4,[0,2,3]) := ms (w:=2) s30_B s11_B s11_L (by decide +kernel)
def s30_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,5,[1,2,3,4])
  | 1 => (0xcccccccccccccccc,5,[2,3,0,4])
  | 2 => (0x4444444444444444,4,[2,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f,5,[3,0,1,4])
  | 4 => (0xf000f000f000f00,4,[0,1,4])
  | 5 => (0xffff0000ffff,5,[0,2,1,3])
  | 6 => (0xff000000ff00,4,[0,1,2])
  | 7 => (0xcccc0000cccc,4,[0,2,3])
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 8, SliceN true s30_R s30_T (s30_zAt i) := by
  intro i hi; interval_cases i
  · exact s30_S0
  · exact s30_S1
  · exact s30_S2
  · exact s30_S3
  · exact s30_S4
  · exact s30_S5
  · exact s30_S6
  · exact s30_S7
def s30_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s30_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s30_cT.get (0,[]) i
def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
def s30_kwT : BTree KwD := 
L [(22,9,20,11,18,13),(14,9,12,11,10,13),(22,9,18,13,6,25),(22,9,6,25,20,11),(11,6,10,7,3,14),(25,6,17,14,9,22),(25,6,9,22,24,7),(5,10,4,11,1,14)]
def s30_kwAt (i : Nat) : KwD := s30_kwT.get (0,0,0,0,0,0) i
def s30_kcT : BTree (List Nat) := 
L [[1,2,3],[4,5,6],[7,2,6]]
def s30_kcAt (i : Nat) : List Nat := s30_kcT.get [] i
def s30_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1,2,0,1]
  | _ => []
def s30_t : FTabs := ⟨8, s30_cutAt, [(11,2048),(5,32),(14,16384),(22,4194304),(25,33554432),(21,2097152),(7,128),(26,67108864),(13,8192)], 8, s30_kwAt, 3, s30_kcAt, 2, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 8 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s30_kcAt j).all (fun e => Nat.blt e 8)) 3 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s30_st4 (_ : Nat) : List Nat := []
theorem s30_I4 : LevelNF true s30_T 4 0 s30_st4 := by intro j hj; omega
def s30_stT5 : BTree (Nat × Nat) := 
L [(0x30009003002001,49)]
def s30_st5 (i : Nat) : List Nat := getW swAt (s30_stT5.get (0,0) i)
def s30_hT5 : BTree (List Nat) := 
L [[16385]]
def s30_h5 (i : Nat) : List Nat := s30_hT5.get [] i
def s30_k5 (j : Nat) : Bool := stOKF true s30_T s30_t 4 0 s30_st4 (s30_st5 j) (s30_h5 j)
set_option maxHeartbeats 0 in
theorem s30_C5 : sp s30_k5 1 0 := D (by decide +kernel)
theorem s30_I5 : LevelNF true s30_T 5 1 s30_st5 := levelStepF s30_B s30_W s30_I4 s30_C5
def s30_stT6 : BTree (Nat × Nat) := 
L [(0x901e003002001,13),(0xd009003002001,48)]
def s30_st6 (i : Nat) : List Nat := getW swAt (s30_stT6.get (0,0) i)
def s30_hT6 : BTree (List Nat) := 
L [[0x6005003004001,4098061],[0x4007001003006,0xfa262c3a9898a,4105099]]
def s30_h6 (i : Nat) : List Nat := s30_hT6.get [] i
def s30_k6 (j : Nat) : Bool := stOKF true s30_T s30_t 5 1 s30_st5 (s30_st6 j) (s30_h6 j)
set_option maxHeartbeats 0 in
theorem s30_C6 : sp s30_k6 2 0 := D (by decide +kernel)
theorem s30_I6 : LevelNF true s30_T 6 2 s30_st6 := levelStepF s30_B s30_W s30_I5 s30_C6
def s30_stT7 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s30_st7 (i : Nat) : List Nat := getW swAt (s30_stT7.get (0,0) i)
def s30_hT7 : BTree (List Nat) := 
L [[0x1006005004002001,0x7008003,0x4e22d083a98941,0x4e249103a99943,0xea685201389845]]
def s30_h7 (i : Nat) : List Nat := s30_hT7.get [] i
def s30_k7 (j : Nat) : Bool := stOKF true s30_T s30_t 6 2 s30_st6 (s30_st7 j) (s30_h7 j)
set_option maxHeartbeats 0 in
theorem s30_C7 : sp s30_k7 1 0 := D (by decide +kernel)
theorem s30_I7 : LevelNF true s30_T 7 1 s30_st7 := levelStepF s30_B s30_W s30_I6 s30_C7
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchF s30_B s30_I7 (by omega) (by decide +kernel)

def s32_T : Nat := 0xfeeafee8feeafee8
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_S0 : SliceN true s32_R s32_T (0xffff0000ffff,7,[0,1,2,3]) := ms (w:=0) s32_B s18_B s18_L (by decide +kernel)
def s32_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 1, SliceN true s32_R s32_T (s32_zAt i) := by
  intro i hi; interval_cases i
  · exact s32_S0
def s32_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s32_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s32_cT.get (0,[]) i
def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s32_kcAt (_ : Nat) : List Nat := []
def s32_permAt (_ : Nat) : List Nat := []
def s32_t : FTabs := ⟨1, s32_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(22,4194304),(26,67108864)], 0, s32_kwAt, 0, s32_kcAt, 0, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s32_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s32_st6 (_ : Nat) : List Nat := []
theorem s32_I6 : LevelNF true s32_T 6 0 s32_st6 := by intro j hj; omega
def s32_stT7 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s32_st7 (i : Nat) : List Nat := getW swAt (s32_stT7.get (0,0) i)
def s32_hT7 : BTree (List Nat) := 
L [[1]]
def s32_h7 (i : Nat) : List Nat := s32_hT7.get [] i
def s32_k7 (j : Nat) : Bool := stOKF true s32_T s32_t 6 0 s32_st6 (s32_st7 j) (s32_h7 j)
set_option maxHeartbeats 0 in
theorem s32_C7 : sp s32_k7 1 0 := D (by decide +kernel)
theorem s32_I7 : LevelNF true s32_T 7 1 s32_st7 := levelStepF s32_B s32_W s32_I6 s32_C7
theorem s32_L : LowN true s32_R s32_T 8 := lowSearchF s32_B s32_I7 (by omega) (by decide +kernel)

def s24_T : Nat := 0xfeeafeeafeeafeea
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0x5555555555555555,4,[1,2,3]) := ms (w:=0) s24_B s11_B s11_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 1, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_kcAt (_ : Nat) : List Nat := []
def s24_permAt (_ : Nat) : List Nat := []
def s24_t : FTabs := ⟨1, s24_cutAt, [(6,64),(1,2),(10,1024),(12,4096),(3,8),(5,32),(9,512)], 0, s24_kwAt, 0, s24_kcAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s24_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st3 (_ : Nat) : List Nat := []
theorem s24_I3 : LevelNF true s24_T 3 0 s24_st3 := by intro j hj; omega
def s24_stT4 : BTree (Nat × Nat) := 
L [(0x9003002001,0)]
def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
def s24_hT4 : BTree (List Nat) := 
L [[1]]
def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
def s24_k4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 0 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxHeartbeats 0 in
theorem s24_C4 : sp s24_k4 1 0 := D (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchF s24_B s24_I4 (by omega) (by decide +kernel)

def s33_T : Nat := 0xfee8e888fee8e888
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (0x5555555555555555,7,[1,2,3,4]) := ms (w:=0) s33_B s21_B s21_L (by decide +kernel)
theorem s33_S1 : SliceN true s33_R s33_T (0x3333333333333333,7,[0,2,3,4]) := ms (w:=0) s33_B s21_B s21_L (by decide +kernel)
theorem s33_S2 : SliceN true s33_R s33_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4]) := ms (w:=1) s33_B s24_B s24_L (by decide +kernel)
theorem s33_S3 : SliceN true s33_R s33_T (0xcccccccccccccccc,5,[0,2,3,4]) := ms (w:=2) s33_B s24_B s24_L (by decide +kernel)
theorem s33_S4 : SliceN true s33_R s33_T (0x5050505050505050,4,[1,3,4]) := ms (w:=4) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S5 : SliceN true s33_R s33_T (0x5500550055005500,4,[1,2,4]) := ms (w:=8) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S6 : SliceN true s33_R s33_T (0xffff0000ffff0000,7,[0,1,2,3]) := ms (w:=16) s33_B s18_B s18_L (by decide +kernel)
theorem s33_S7 : SliceN true s33_R s33_T (0x5555000055550000,4,[1,2,3]) := ms (w:=16) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S8 : SliceN true s33_R s33_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4]) := ms (w:=0) s33_B s13_B s13_L (by decide +kernel)
theorem s33_S9 : SliceN true s33_R s33_T (0xf0f00000f0f0,4,[0,1,3]) := ms (w:=4) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S10 : SliceN true s33_R s33_T (0xff00ff00ff00ff,5,[0,1,2,4]) := ms (w:=0) s33_B s13_B s13_L (by decide +kernel)
theorem s33_S11 : SliceN true s33_R s33_T (0xf000f000f000f00,4,[0,1,4]) := ms (w:=8) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S12 : SliceN true s33_R s33_T (0xf0f00000f0f0000,4,[0,1,3]) := ms (w:=16) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S13 : SliceN true s33_R s33_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4]) := ms (w:=4) s33_B s18_B s18_L (by decide +kernel)
theorem s33_S14 : SliceN true s33_R s33_T (0xff00ff00ff00ff00,7,[0,1,2,4]) := ms (w:=8) s33_B s18_B s18_L (by decide +kernel)
theorem s33_S15 : SliceN true s33_R s33_T (0x3030303030303030,4,[0,3,4]) := ms (w:=4) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S16 : SliceN true s33_R s33_T (0x4444444444444444,4,[2,3,4]) := ms (w:=2) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S17 : SliceN true s33_R s33_T (0xf000f000f000f0,4,[0,1,4]) := ms (w:=4) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S18 : SliceN true s33_R s33_T (0xff000000ff00,4,[0,1,2]) := ms (w:=8) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S19 : SliceN true s33_R s33_T (0x2222222222222222,4,[2,3,4]) := ms (w:=1) s33_B s11_B s11_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,3,4])
  | 1 => (0x3333333333333333,7,[0,2,3,4])
  | 2 => (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | 3 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 4 => (0x5050505050505050,4,[1,3,4])
  | 5 => (0x5500550055005500,4,[1,2,4])
  | 6 => (0xffff0000ffff0000,7,[0,1,2,3])
  | 7 => (0x5555000055550000,4,[1,2,3])
  | 8 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 9 => (0xf0f00000f0f0,4,[0,1,3])
  | 10 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 11 => (0xf000f000f000f00,4,[0,1,4])
  | 12 => (0xf0f00000f0f0000,4,[0,1,3])
  | 13 => (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4])
  | 14 => (0xff00ff00ff00ff00,7,[0,1,2,4])
  | 15 => (0x3030303030303030,4,[0,3,4])
  | 16 => (0x4444444444444444,4,[2,3,4])
  | 17 => (0xf000f000f000f0,4,[0,1,4])
  | 18 => (0xff000000ff00,4,[0,1,2])
  | 19 => (0x2222222222222222,4,[2,3,4])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 20, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
  · exact s33_S1
  · exact s33_S2
  · exact s33_S3
  · exact s33_S4
  · exact s33_S5
  · exact s33_S6
  · exact s33_S7
  · exact s33_S8
  · exact s33_S9
  · exact s33_S10
  · exact s33_S11
  · exact s33_S12
  · exact s33_S13
  · exact s33_S14
  · exact s33_S15
  · exact s33_S16
  · exact s33_S17
  · exact s33_S18
  · exact s33_S19
def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (N (
L [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(4,[]),(5,[]),(6,[])]) (
L [(18,[]),(19,[]),(13,[(1,0,2),(1,1,2)]),(13,[(1,0,2),(2,4,1)]),(13,[(1,0,2)]),(0,[(0,1,2),(0,4,3)]),(0,[(0,2,3),(3,4,1)]),(1,[(0,1,2),(0,1,3)])])) (
L [(12,[]),(0,[(0,0,1),(0,1,2)]),(13,[(1,0,1)]),(14,[]),(14,[(1,0,1)]),(6,[(1,0,1)]),(15,[]),(0,[(0,1,2)])])) (N (N (
L [(7,[]),(0,[(0,0,3),(3,4,1)]),(8,[]),(9,[]),(0,[(0,0,1),(0,0,2)]),(10,[]),(0,[(0,0,1),(0,0,2),(0,1,2)]),(11,[])]) (
L [(1,[(0,1,2),(0,1,3),(0,2,3)])])) (
L [(13,[(1,0,1),(1,0,2),(1,1,2)]),(16,[]),(13,[(1,0,1),(1,1,2)]),(1,[(0,1,2)]),(0,[(0,1,2),(0,1,3)]),(17,[]),(0,[(0,1,2),(0,1,3),(0,2,3)]),(13,[])]))
def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
def s33_kwT : BTree KwD := 
L [(28,17,24,21,20,25),(28,9,24,13,12,25),(3,12,2,13,1,14),(3,16,2,25,1,26),(3,8,2,25,1,26),(13,17,9,21,5,25),(25,5,17,13,9,21)]
def s33_kwAt (i : Nat) : KwD := s33_kwT.get (0,0,0,0,0,0) i
def s33_kcAt (_ : Nat) : List Nat := []
def s33_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [2]
  | 3 => [3,2]
  | 4 => [2,3]
  | 5 => [2,3,2]
  | 6 => [0]
  | 7 => [0,2]
  | 8 => [0,3,2]
  | 9 => [0,2,3]
  | 10 => [0,2,3,2]
  | _ => []
def s33_t : FTabs := ⟨41, s33_cutAt, [(3,8),(13,8192),(21,2097152),(25,33554432),(14,16384),(22,4194304),(7,128),(11,2048),(19,524288),(28,268435456),(26,67108864)], 7, s33_kwAt, 0, s33_kcAt, 11, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 7 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s33_kcAt j).all (fun e => Nat.blt e 7)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s33_st4 (_ : Nat) : List Nat := []
theorem s33_I4 : LevelNF true s33_T 4 0 s33_st4 := by intro j hj; omega
def s33_stT5 : BTree (Nat × Nat) := 
L [(0x2d032017002001,13),(0x9034033003008,13),(0x3502d008002001,54)]
def s33_st5 (i : Nat) : List Nat := getW swAt (s33_stT5.get (0,0) i)
def s33_hT5 : BTree (List Nat) := 
L [[0x600f003],[0x1900b006],[0x701001f00600c,0xfa4c2803e8b09,4104971]]
def s33_h5 (i : Nat) : List Nat := s33_hT5.get [] i
def s33_k5 (j : Nat) : Bool := stOKF true s33_T s33_t 4 0 s33_st4 (s33_st5 j) (s33_h5 j)
set_option maxHeartbeats 0 in
theorem s33_C5 : sp s33_k5 3 0 := D (by decide +kernel)
theorem s33_I5 : LevelNF true s33_T 5 3 s33_st5 := levelStepF s33_B s33_W s33_I4 s33_C5
def s33_stT6 : BTree (Nat × Nat) := N (
L [(0x3008002001037,53257),(0x3032017002001,53257),(0x2d008017002001,53257),(0x3400302d008001,53257),(0x9003002001038,13),(0x3502d008002001,53257),(0x36003002039001,53257),(0x34033003002001,53257)]) (
L [(0x302d00200103a,53257),(0xd00903b003001,0),(0x3603502d002001,0)])
def s33_st6 (i : Nat) : List Nat := getW swAt (s33_stT6.get (0,0) i)
def s33_hT6 : BTree (List Nat) := N (
L [[0x100b00a009003008,12],[0xe00700d00600b,61442322],[0x1007006004012003,16,61442320],[0x100200e01a00b006,27,61465089],[0x100600b003002001,28680,0xfaa03403ea00c],[0x101001e01d00700b,0x901100c,0xfa4c3003e8b0b,61487380],[0x100b01a00c006003,16],[0x23004017003006,61465088]]) (
L [[0x24022002006004],[0xe00c00b004],[0x102901f00801000c,19,61487424]])
def s33_h6 (i : Nat) : List Nat := s33_hT6.get [] i
def s33_k6 (j : Nat) : Bool := stOKF true s33_T s33_t 5 3 s33_st5 (s33_st6 j) (s33_h6 j)
set_option maxHeartbeats 0 in
theorem s33_c6_0 : sp s33_k6 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_c6_1 : sp s33_k6 3 8 := D (by decide +kernel)
theorem s33_C6 : sp s33_k6 11 0 := (rs s33_c6_0 s33_c6_1)
theorem s33_I6 : LevelNF true s33_T 6 11 s33_st6 := levelStepF s33_B s33_W s33_I5 s33_C6
def s33_stT7 : BTree (Nat × Nat) := N (
L [(0x3008017002001,53257),(0x9003017002001,13),(0x900300200103c,13),(0x302d008002001,53257),(0x9003002039001,13),(0x900300200103d,13),(0x900300200103e,13),(0x900200102302c,13)]) (
L [(0x300200103f02c,53257),(0x3600300200102c,53257),(0x3300302d002001,53257),(0x9033003002001,13),(0x9003040002001,13),(0x9003002001041,13),(0x903502d002001,13)])
def s33_st7 (i : Nat) : List Nat := getW swAt (s33_stT7.get (0,0) i)
def s33_hT7 : BTree (List Nat) := N (
L [[0x1006002001004003,0x1010009007005013,17,0xea6af3403e88cd,0xea6cf3803e90ce,0xea7a3443a9e0d0,0xea9034c3aa38d2],[0x101100601000b005,0x100800e007003004,12],[0x100700500b004003,0x1000c00800e],[0x1018017007013006,0x100200101500b003,0x1100c00e01c004,0xeaa471c3aac1c2,0xfa602c03e880b,0xea8e2303ab030b,0xfac0443aa488d,0xead034c0004811,61558996],[0x100100600400b003,0x100c00700e002017,0x11010008,61577294],[0x100100300e00b004,0x1100c008],[0x100400b009003006,0x1000c007002],[0x100101101000600b,0x1a002013]]) (
L [[0x100300401a006010,0x102100900e001007,0x1100c00b002],[0x100600400701000c,0x100b00202200e017,19,61577664],[0x100700e01100600b,0x100c025017022018,16,0xeafc6183aac1c0,0xeb12e2003e9988],[0x100700600e00b003,0x1004002011018001,0x800c022],[0x100302600e00c00b,33570817,0xeb3480403eb000,61645317],[0x101000e00600c00b,0x1008002004001003,39,4110341],[0x100801101000c00b,0x1400702801d,0xeb3e4383ab4140]])
def s33_h7 (i : Nat) : List Nat := s33_hT7.get [] i
def s33_k7 (j : Nat) : Bool := stOKF true s33_T s33_t 6 11 s33_st6 (s33_st7 j) (s33_h7 j)
set_option maxHeartbeats 0 in
theorem s33_c7_0 : sp s33_k7 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_c7_1 : sp s33_k7 7 8 := D (by decide +kernel)
theorem s33_C7 : sp s33_k7 15 0 := (rs s33_c7_0 s33_c7_1)
theorem s33_I7 : LevelNF true s33_T 7 15 s33_st7 := levelStepF s33_B s33_W s33_I6 s33_C7
def s33_stT8 : BTree (Nat × Nat) := 
L [(0x9003008002001,13),(0x900300200102c,13),(0x900302d002001,13)]
def s33_st8 (i : Nat) : List Nat := getW swAt (s33_stT8.get (0,0) i)
def s33_hT8 : BTree (List Nat) := 
L [[0x1015013003002001,0x8014016,0xea783243a98849,0xea661283aa3bc9,0xea92f283a9f0ca,0xea7e32c3a9a04b,0xeaa41303aa53cb,0xeaac1383aa984d],[0x1013004011010002,0x101401700101a00b,131080,0xea8eb003aae9c0,0xeaf8f0c3ab40c3,0xeafaf103ab48c4,0xeb12d1c3abf386,0xeb281383ac5348],[0x101101000e01300b,0x100200101401c018,131080,0xeb3e5043aa9140,0xeadce043ad5181,0xeb4a5143ace344,0xead0e143ad8185,0xeb6a32c3acbb48,0xeb963343ae1bcb,61761742]]
def s33_h8 (i : Nat) : List Nat := s33_hT8.get [] i
def s33_k8 (j : Nat) : Bool := stOKF true s33_T s33_t 7 15 s33_st7 (s33_st8 j) (s33_h8 j)
set_option maxHeartbeats 0 in
theorem s33_C8 : sp s33_k8 3 0 := D (by decide +kernel)
theorem s33_I8 : LevelNF true s33_T 8 3 s33_st8 := levelStepF s33_B s33_W s33_I7 s33_C8
def s33_stT9 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s33_st9 (i : Nat) : List Nat := getW swAt (s33_stT9.get (0,0) i)
def s33_hT9 : BTree (List Nat) := 
L [[0x8014020002001,0xea84d043a98940,0xea88d0c3aa1b42,0xea7cd143a9e344,0xea8e11c3a9fb46,0xea961243aa4048]]
def s33_h9 (i : Nat) : List Nat := s33_hT9.get [] i
def s33_k9 (j : Nat) : Bool := stOKF true s33_T s33_t 8 3 s33_st8 (s33_st9 j) (s33_h9 j)
set_option maxHeartbeats 0 in
theorem s33_C9 : sp s33_k9 1 0 := D (by decide +kernel)
theorem s33_I9 : LevelNF true s33_T 9 1 s33_st9 := levelStepF s33_B s33_W s33_I8 s33_C9
theorem s33_L : LowN true s33_R s33_T 10 := lowSearchF s33_B s33_I9 (by omega) (by decide +kernel)

def s34_T : Nat := 0xfeeaeee0feeaeee0
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN true s34_R s34_T (0x3333333333333333,6,[0,2,3,4]) := ms (w:=0) s34_B s22_B s22_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,6,[0,2,3,4])
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 1, SliceN true s34_R s34_T (s34_zAt i) := by
  intro i hi; interval_cases i
  · exact s34_S0
def s34_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s34_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s34_cT.get (0,[]) i
def s34_cutAt (i : Nat) : CutV := mkCutF true s34_zAt (s34_cAt i)
def s34_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s34_kcAt (_ : Nat) : List Nat := []
def s34_permAt (_ : Nat) : List Nat := []
def s34_t : FTabs := ⟨1, s34_cutAt, [(5,32),(6,64),(9,512),(17,131072),(28,268435456),(10,1024),(19,524288),(22,4194304),(26,67108864)], 0, s34_kwAt, 0, s34_kcAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s34_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st5 (_ : Nat) : List Nat := []
theorem s34_I5 : LevelNF true s34_T 5 0 s34_st5 := by intro j hj; omega
def s34_stT6 : BTree (Nat × Nat) := 
L [(0xd009003002001,0)]
def s34_st6 (i : Nat) : List Nat := getW swAt (s34_stT6.get (0,0) i)
def s34_hT6 : BTree (List Nat) := 
L [[1]]
def s34_h6 (i : Nat) : List Nat := s34_hT6.get [] i
def s34_k6 (j : Nat) : Bool := stOKF true s34_T s34_t 5 0 s34_st5 (s34_st6 j) (s34_h6 j)
set_option maxHeartbeats 0 in
theorem s34_C6 : sp s34_k6 1 0 := D (by decide +kernel)
theorem s34_I6 : LevelNF true s34_T 6 1 s34_st6 := levelStepF s34_B s34_W s34_I5 s34_C6
theorem s34_L : LowN true s34_R s34_T 7 := lowSearchF s34_B s34_I6 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfeeaeee0fee8e8c0
def s0_R : List Nat := [0,1,2,3,4,5]
def s0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19),(5,5,37)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,9,[0,2,3,4,5]) := ms (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,8,[2,3,4,1,5]) := ms (w:=1) s0_B s15_B s15_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0x2222222222222222,7,[2,3,4,5]) := ms (w:=1) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,9,[0,3,1,4,5]) := ms (w:=0) s0_B s26_B s26_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0x5555555555555555,7,[1,2,3,4,5]) := ms (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a,5,[3,4,1,5]) := ms (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (2863311530,7,[1,2,3,4]) := ms (w:=1) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0x3030303030303030,5,[0,3,4,5]) := ms (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0x33003300330033,5,[0,2,4,5]) := ms (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xaa00aa00aa00aa,5,[2,4,1,5]) := ms (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0x5500550055005500,5,[1,2,4,5]) := ms (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0xc0c0c0c0c0c0c0c,5,[3,0,4,5]) := ms (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (11141290,4,[1,2,4]) := ms (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xaaaa0000aaaa,5,[2,3,1,5]) := ms (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (1426085120,4,[1,2,4]) := ms (w:=8) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xf000f000f000f00,5,[0,1,4,5]) := ms (w:=8) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (1431633920,4,[1,2,3]) := ms (w:=16) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xff00ff00ff00ff,7,[0,2,1,4,5]) := ms (w:=0) s0_B s28_B s28_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,8,[0,1,2,4,5]) := ms (w:=8) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xffff0000ffff,8,[1,0,2,3,5]) := ms (w:=0) s0_B s30_B s30_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[0,1,2,3,5]) := ms (w:=16) s0_B s32_B s32_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (4042322160,5,[1,0,3,4]) := ms (w:=4) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (9570295239278626,4,[2,4,5]) := ms (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0xffff000000000000,5,[0,1,2,3]) := ms (w:=48) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (43690,4,[1,2,3]) := ms (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (37529424241186,4,[2,3,5]) := ms (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0xff000000ff0000,5,[0,1,2,5]) := ms (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (4294967295,10,[1,2,0,3,4]) := ms (w:=0) s0_B s33_B s33_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (4278255360,7,[0,1,2,4]) := ms (w:=8) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0x5555555500000000,5,[1,2,3,4]) := ms (w:=32) s0_B s14_B s14_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0xffffffff00000000,7,[0,1,2,3,4]) := ms (w:=32) s0_B s34_B s34_L (by decide +kernel)
theorem s0_S31 : SliceN true s0_R s0_T (0xff000000ff00,5,[0,1,2,5]) := ms (w:=8) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S32 : SliceN true s0_R s0_T (0xf0000000f00,4,[0,1,5]) := ms (w:=8) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S33 : SliceN true s0_R s0_T (252645135,7,[0,1,3,4]) := ms (w:=0) s0_B s21_B s21_L (by decide +kernel)
theorem s0_S34 : SliceN true s0_R s0_T (0x5555000000000000,4,[1,2,3]) := ms (w:=48) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S35 : SliceN true s0_R s0_T (0x3333333300000000,6,[0,2,3,4]) := ms (w:=32) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S36 : SliceN true s0_R s0_T (0xf0f00000f0f0000,5,[0,1,3,5]) := ms (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S37 : SliceN true s0_R s0_T (0x202020202020202,4,[3,4,5]) := ms (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S38 : SliceN true s0_R s0_T (4294901760,7,[0,1,2,3]) := ms (w:=16) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S39 : SliceN true s0_R s0_T (0x3300330033003300,5,[0,2,4,5]) := ms (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S40 : SliceN true s0_R s0_T (168430090,4,[1,3,4]) := ms (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S41 : SliceN true s0_R s0_T (0x3333000033330000,5,[0,2,3,5]) := ms (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S42 : SliceN true s0_R s0_T (251662080,4,[0,1,4]) := ms (w:=8) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S43 : SliceN true s0_R s0_T (65280,4,[0,1,2]) := ms (w:=8) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S44 : SliceN true s0_R s0_T (16711680,4,[0,1,2]) := ms (w:=16) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S45 : SliceN true s0_R s0_T (3435973836,5,[2,0,3,4]) := ms (w:=2) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S46 : SliceN true s0_R s0_T (808464432,4,[0,3,4]) := ms (w:=4) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S47 : SliceN true s0_R s0_T (855651072,4,[0,2,4]) := ms (w:=8) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S48 : SliceN true s0_R s0_T (0xff00ff00000000,4,[0,2,1,4]) := ms (w:=32) s0_B s27_B s27_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,9,[0,2,3,4,5])
  | 1 => (0xaaaaaaaaaaaaaaaa,8,[2,3,4,1,5])
  | 2 => (0x2222222222222222,7,[2,3,4,5])
  | 3 => (0xf0f0f0f0f0f0f0f,9,[0,3,1,4,5])
  | 4 => (0x5555555555555555,7,[1,2,3,4,5])
  | 5 => (0xa0a0a0a0a0a0a0a,5,[3,4,1,5])
  | 6 => (2863311530,7,[1,2,3,4])
  | 7 => (0x3030303030303030,5,[0,3,4,5])
  | 8 => (0x33003300330033,5,[0,2,4,5])
  | 9 => (0xaa00aa00aa00aa,5,[2,4,1,5])
  | 10 => (0x5500550055005500,5,[1,2,4,5])
  | 11 => (0xc0c0c0c0c0c0c0c,5,[3,0,4,5])
  | 12 => (11141290,4,[1,2,4])
  | 13 => (0xaaaa0000aaaa,5,[2,3,1,5])
  | 14 => (1426085120,4,[1,2,4])
  | 15 => (0xf000f000f000f00,5,[0,1,4,5])
  | 16 => (1431633920,4,[1,2,3])
  | 17 => (0xff00ff00ff00ff,7,[0,2,1,4,5])
  | 18 => (0xff00ff00ff00ff00,8,[0,1,2,4,5])
  | 19 => (0xffff0000ffff,8,[1,0,2,3,5])
  | 20 => (0xffff0000ffff0000,8,[0,1,2,3,5])
  | 21 => (4042322160,5,[1,0,3,4])
  | 22 => (9570295239278626,4,[2,4,5])
  | 23 => (0xffff000000000000,5,[0,1,2,3])
  | 24 => (43690,4,[1,2,3])
  | 25 => (37529424241186,4,[2,3,5])
  | 26 => (0xff000000ff0000,5,[0,1,2,5])
  | 27 => (4294967295,10,[1,2,0,3,4])
  | 28 => (4278255360,7,[0,1,2,4])
  | 29 => (0x5555555500000000,5,[1,2,3,4])
  | 30 => (0xffffffff00000000,7,[0,1,2,3,4])
  | 31 => (0xff000000ff00,5,[0,1,2,5])
  | 32 => (0xf0000000f00,4,[0,1,5])
  | 33 => (252645135,7,[0,1,3,4])
  | 34 => (0x5555000000000000,4,[1,2,3])
  | 35 => (0x3333333300000000,6,[0,2,3,4])
  | 36 => (0xf0f00000f0f0000,5,[0,1,3,5])
  | 37 => (0x202020202020202,4,[3,4,5])
  | 38 => (4294901760,7,[0,1,2,3])
  | 39 => (0x3300330033003300,5,[0,2,4,5])
  | 40 => (168430090,4,[1,3,4])
  | 41 => (0x3333000033330000,5,[0,2,3,5])
  | 42 => (251662080,4,[0,1,4])
  | 43 => (65280,4,[0,1,2])
  | 44 => (16711680,4,[0,1,2])
  | 45 => (3435973836,5,[2,0,3,4])
  | 46 => (808464432,4,[0,3,4])
  | 47 => (855651072,4,[0,2,4])
  | 48 => (0xff00ff00000000,4,[0,2,1,4])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 49, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
  · exact s0_S20
  · exact s0_S21
  · exact s0_S22
  · exact s0_S23
  · exact s0_S24
  · exact s0_S25
  · exact s0_S26
  · exact s0_S27
  · exact s0_S28
  · exact s0_S29
  · exact s0_S30
  · exact s0_S31
  · exact s0_S32
  · exact s0_S33
  · exact s0_S34
  · exact s0_S35
  · exact s0_S36
  · exact s0_S37
  · exact s0_S38
  · exact s0_S39
  · exact s0_S40
  · exact s0_S41
  · exact s0_S42
  · exact s0_S43
  · exact s0_S44
  · exact s0_S45
  · exact s0_S46
  · exact s0_S47
  · exact s0_S48
def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (N (N (N (
L [(0,[]),(1,[]),(2,[]),(3,[(3,0,2)]),(4,[]),(5,[]),(6,[]),(7,[])]) (
L [(6,[(1,0,1),(2,4,3)]),(27,[(0,2,4),(1,0,1),(3,5,6)]),(27,[(0,2,4),(1,0,1)]),(47,[]),(35,[(1,1,2)]),(27,[(3,0,3),(0,2,4)]),(27,[(3,1,3),(0,2,4)]),(3,[(1,0,3)])])) (N (
L [(27,[(3,1,2),(1,5,0)]),(3,[(1,0,2),(0,1,3)]),(3,[(1,0,2),(1,1,3)]),(3,[(2,1,3),(1,0,2)]),(3,[(3,1,3),(1,0,2)]),(19,[(2,1,2)]),(27,[(3,1,2),(3,5,3)]),(3,[(3,0,1)])]) (
L [(3,[(3,1,3),(3,5,0)]),(0,[(3,2,3)])]))) (N (N (
L [(1,[(1,0,1)]),(26,[]),(3,[(1,0,2),(0,5,1)]),(27,[]),(3,[(1,0,2),(2,5,4)]),(6,[(1,1,2)]),(28,[(1,0,1)]),(29,[])]) (
L [(27,[(1,0,1),(0,3,4)]),(3,[(1,1,2),(0,5,0)]),(3,[(3,1,2)]),(28,[(1,2,3)]),(3,[(2,1,2),(3,5,0)]),(27,[(3,0,3),(1,5,1)]),(27,[(3,0,3)]),(0,[(2,1,2)])])) (
L [(3,[(0,0,1),(3,2,5)]),(18,[(1,0,2),(1,1,2)]),(18,[(1,0,2),(2,5,1)]),(27,[(0,2,3)]),(18,[(1,1,2)]),(27,[(0,2,3),(1,0,1),(2,6,5)]),(18,[(1,1,2),(2,5,0)]),(19,[(1,0,2)])]))) (N (N (N (
L [(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(3,[(1,0,2)])]) (
L [(27,[(1,0,1),(0,2,5)]),(3,[(0,0,2)]),(27,[(1,0,1)]),(27,[(1,0,1),(0,3,5)]),(0,[(0,1,2)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(0,[(3,1,2)])])) (
L [(3,[(0,1,3),(1,5,4)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(3,[(3,1,3)]),(3,[(0,0,1),(1,2,5)]),(27,[(0,2,3),(1,0,5)]),(27,[(1,0,1),(0,2,3),(1,0,6)]),(27,[(0,2,3),(1,0,1),(1,6,5)])])) (N (N (
L [(35,[]),(28,[]),(3,[(1,0,2),(1,1,3),(0,5,6)]),(1,[(1,1,2),(2,5,0)]),(36,[]),(27,[(3,0,2)]),(37,[]),(3,[(2,0,2)])]) (
L [(27,[(3,0,4),(3,5,3)]),(27,[(3,0,4)]),(27,[(3,1,3),(3,0,4)]),(27,[(3,1,3),(1,5,0)]),(27,[(3,1,3)]),(27,[(3,1,4),(1,5,0)]),(27,[(3,1,4),(3,5,3)]),(27,[(3,1,4)])])) (
L [(27,[(3,1,4),(0,2,3)]),(3,[(1,0,1)]),(20,[(1,0,3)]),(3,[(1,0,1),(2,5,4)]),(42,[]),(28,[(1,1,2)]),(3,[(2,0,1)]),(43,[])])))) (N (N (N (N (
L [(8,[]),(3,[(0,1,3),(3,0,2)]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(1,[(1,1,2)])]) (
L [(18,[(1,0,3)]),(3,[(2,0,3),(3,5,1)]),(3,[(2,0,3)]),(38,[(1,1,2)]),(3,[(2,0,3),(2,1,2)]),(3,[(2,0,3),(0,1,3)]),(3,[(3,0,3),(1,5,4)]),(3,[(3,0,3)])])) (
L [(27,[(3,1,2)]),(20,[(1,1,3)]),(39,[]),(40,[]),(19,[(3,0,3)]),(27,[(3,1,2),(3,0,3)]),(18,[(1,1,3)]),(27,[(0,3,4),(3,1,2)])])) (N (N (
L [(30,[]),(31,[]),(20,[(1,2,3)]),(20,[(1,0,1)]),(32,[]),(33,[]),(34,[]),(1,[(1,0,2)])]) (
L [(27,[(3,1,4),(3,0,3)]),(3,[(1,2,3),(0,5,0)]),(28,[(1,1,3)]),(3,[(1,2,3),(0,5,1)]),(0,[(0,2,3)]),(3,[(3,2,3),(3,5,0)]),(27,[(3,0,4),(1,5,1)]),(0,[(2,2,3)])])) (
L [(20,[(1,1,2)]),(27,[(1,0,1),(0,2,3)]),(4,[(1,0,1)]),(3,[(0,0,1),(1,2,3)]),(2,[(1,0,2)]),(41,[]),(35,[(1,1,3)]),(35,[(3,1,3)])]))) (N (N (N (
L [(21,[]),(22,[]),(18,[(1,0,1),(2,5,2)]),(23,[]),(2,[(1,1,2)]),(6,[(1,2,3)]),(24,[]),(25,[])]) (
L [(3,[(1,1,2)]),(0,[(1,1,2)]),(48,[]),(27,[(1,0,1),(0,4,5)]),(3,[(3,2,3)]),(0,[(3,1,3)]),(3,[(1,2,3)]),(0,[(1,1,3)])])) (
L [(19,[(0,1,3)]),(18,[(1,0,1),(1,1,2)]),(2,[(1,0,1)]),(18,[(1,0,1),(1,5,2)]),(3,[(0,0,1),(1,3,5)]),(27,[(0,2,3),(1,1,5)]),(27,[(1,0,1),(0,2,3),(1,1,6)]),(27,[(0,2,3),(1,1,5),(2,6,0)])])) (N (N (
L [(27,[(3,1,3),(3,0,2)]),(27,[(3,1,4),(3,0,2)]),(27,[(0,3,4),(3,0,2)]),(3,[]),(3,[(0,0,1)]),(3,[(0,1,3)]),(38,[]),(18,[(1,0,2)])]) (
L [(3,[(0,1,3),(3,5,0)]),(27,[(0,3,4)]),(27,[(0,3,4),(1,5,0)]),(27,[(0,3,4),(1,5,1)]),(3,[(0,1,3),(1,5,4),(0,0,6),(1,7,2)]),(0,[(1,2,3)]),(3,[(1,1,3),(0,5,0)]),(3,[(1,1,3),(2,5,2)])])) (
L [(44,[]),(45,[]),(27,[(0,2,4),(1,5,0)]),(3,[(0,0,3)]),(46,[]),(27,[(0,2,4),(1,5,1)]),(27,[(0,2,4),(3,5,3)]),(27,[(0,2,4)])]))))
def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwT : BTree KwD := N (N (N (N (
L [(13,20,12,21,5,28),(28,3,20,11,12,19),(21,12,5,28,20,13),(11,5,9,6,3,13),(28,3,52,11,44,19),(19,5,3,21,17,6),(11,12,10,13,9,14),(11,5,9,7,3,13)]) (
L [(6,24,4,26,2,28),(28,3,24,7,12,19),(26,5,10,21,24,7),(42,9,10,41,40,11),(6,17,4,19,2,21),(42,17,10,49,40,19),(13,18,9,22,5,26),(42,5,34,13,40,7)])) (
L [(21,18,20,19,17,22),(28,18,24,22,20,26),(13,18,5,26,12,19),(42,5,34,13,10,37),(19,5,17,7,3,21),(26,3,18,11,10,19),(25,3,17,11,9,19),(28,10,12,26,24,14)])) (N (
L [(49,10,48,11,17,42),(19,5,3,21,17,7),(11,36,10,37,9,38),(42,5,40,7,34,13),(41,5,33,13,9,37),(42,5,10,37,40,7),(19,20,18,21,17,22),(26,20,24,22,18,28)]) (
L [(19,12,18,13,17,14),(26,5,24,7,18,13),(41,18,40,19,33,26),(13,10,12,11,9,14),(41,10,9,42,40,11),(28,10,24,14,12,26),(19,10,3,26,18,11),(37,18,36,19,33,22)]))) (N (N (N (
L [(11,18,3,26,10,19),(11,50,3,26,10,51),(11,20,10,21,9,22),(6,9,4,11,2,13),(37,10,33,14,36,11),(37,10,5,42,4,11),(11,4,10,37,9,38),(42,5,8,7,10,37)]) (
L [(11,52,3,28,10,53)])) (
L [(42,17,10,49,34,25),(37,9,33,13,5,41),(37,10,33,14,5,42),(21,10,20,11,17,14),(28,3,24,7,20,11),(37,10,36,11,33,14),(37,10,5,42,36,11),(42,17,40,19,10,49)])) (N (
L [(49,5,33,21,17,37),(41,5,9,37,33,13),(25,5,17,13,9,21),(26,12,10,28,24,14),(42,20,40,22,34,28),(28,5,20,13,12,21),(11,50,10,51,3,26),(19,44,3,28,18,45)]) (
L [(37,17,33,21,5,49),(19,10,18,11,3,26),(13,3,9,7,5,11),(26,3,10,19,18,11),(49,10,17,42,48,11),(25,18,17,26,24,19),(42,5,10,37,34,13),(11,18,10,19,3,26)])))
def s0_kwAt (i : Nat) : KwD := s0_kwT.get (0,0,0,0,0,0) i
def s0_kcT : BTree (List Nat) := N (N (N (
L [[0,1,2],[3,4,5],[6,7,8],[6,7,9],[10,11,12],[13,14,15],[7,1,17],[19,20,21]]) (
L [[8,57,59],[32,56,60],[7,35,21],[37,24,62],[63,35,46],[64,65,66],[11,41,67],[68,56,69]])) (
L [[37,24,25],[33,38,39],[37,24,40],[43,44,8],[32,33,8],[45,41,46],[48,49,34],[22,23,34]])) (N (N (
L [[22,23,8],[1,24,25],[23,26,27],[28,29,27],[30,4,31],[32,33,34],[19,35,21],[36,24,21]]) (
L [[11,70,71],[68,56,21],[32,56,46],[6,7,72]])) (
L [[11,41,21],[51,41,52],[0,35,46],[51,53,54],[55,56,46],[57,24,46],[8,51,58],[45,42,46]]))
def s0_kcAt (i : Nat) : List Nat := s0_kcT.get [] i
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s0_t : FTabs := ⟨194, s0_cutAt, [(6,64),(11,2048),(19,524288),(37,137438953472),(13,8192),(21,2097152),(26,67108864),(25,33554432),(7,128),(41,2199023255552),(42,4398046511104),(28,268435456),(49,562949953421312),(14,16384),(38,274877906944),(22,4194304),(60,0x1000000000000000),(51,0x8000000000000),(58,0x400000000000000),(54,0x40000000000000),(57,0x200000000000000),(39,549755813888),(15,32768),(43,8796093022208),(46,70368744177664)], 73, s0_kwAt, 44, s0_kcAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 73 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 73)) 44 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st6 (_ : Nat) : List Nat := []
theorem s0_I6 : LevelNF true s0_T 6 0 s0_st6 := by intro j hj; omega
def s0_stT7 : BTree (Nat × Nat) := N (
L [(0x9003042002001,13),(0x9004044043001,282637),(0x9004003043001,0x4504600d),(0x9004044002001,0x4504600d),(0x3002048001047,282637),(0x3002049001011,282637),(0xd00300200104a,69),(0x900300200104b,69)]) (
L [(0xd00900304c001,77)])
def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
def s0_hT7 : BTree (List Nat) := N (
L [[0x1a00f00e00b],[0x101a006003009005,0x28013037],[0xd037013009005],[0x8037013009005],[0x400d00c00b],[0x800100c00b],[0x1a02d037019008,4130819],[0x37019008,4130819]]) (
L [[0x102801a0bd01f00e,19,4106245]])
def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
def s0_k7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 0 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxHeartbeats 0 in
theorem s0_c7_0 : sp s0_k7 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c7_1 : sp s0_k7 1 8 := D (by decide +kernel)
theorem s0_C7 : sp s0_k7 9 0 := (rs s0_c7_0 s0_c7_1)
theorem s0_I7 : LevelNF true s0_T 7 9 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
def s0_stT8 : BTree (Nat × Nat) := N (N (N (N (N (
L [(0x36003008002022,0x4500d009),(0x9003008002022,0x4504e00d),(0x300800202204f,0x4500d009),(0x3008002022050,0x4500d009),(0x9002001047051,282637),(0x9002001052051,282637),(0x36003002001051,0x4500d009),(0x9003002001051,0x4504e00d)]) (
L [(0x60090a1002001,282637),(0x90030a3002001,282637),(0x90a4003002001,282637),(0x50030020010a5,282637),(0x60030020010a5,282637),(0x90030020010a6,282637),(0x30020010a704f,0x45009004),(0x90030020010a8,282637)])) (N (
L [(0x78009003002001,282637),(0x9003002001022,315405),(0x9079003002001,282637),(0x900300200107a,282637),(0x900300200107b,282637),(0x307c002001022,0x4500d009),(0x44003043002001,0x4500d009),(0x9003043002001,0x4504600d)]) (
L [(0x40030020010d4,0x4500d009),(0x90d5003002001,282637),(0x90d6003002001,282637),(0x40030020010d7,0x4500d009),(0x90d8003002001,282637),(0x90d9003002001,282637),(0x90da003002001,282637),(0xdb009003002001,282637)]))) (N (N (
L [(0x5f003008002001,0x4500d009),(0x9003060002001,282637),(0x61003008002001,0x4500d009),(0x9062003002001,282637),(0x3600300202a022,0x4500d009),(0x900300106302a,282637),(0x900300200102a,315405),(0x5f00300200102a,0x4500d009)]) (
L [(0x90030020010ba,282637),(0xa90030020010b8,0x4500d009),(0x30020010110b8,0x4500d006),(0xbb009003002001,282637),(0x30020010630b8,0x4500d009),(0x90030020010bc,282637),(0x30bd0020010b8,0x4500d009),(0x90be003002001,282637)])) (N (
L [(0x8900300200102b,0x4500d009),(0x300200102b06c,0x45031009),(0x900300200108a,282637),(0x300200102b08b,0x4500d009),(0x900300208c001,282637),(0x308d00200102b,0x4500d009),(0x8e009003002001,282637),(0x900300200108f,200717)]) (
L [(0x90030f0002001,282637),(0x90f1003002001,282637),(0x90030f2002001,282637),(0x90f3003002001,282637),(0x90030020010f4,282637),(0x90030020010f5,282637),(0x90030020010f6,315405),(0x90030020010f7,315405)])))) (N (N (N (
L [(0x36003002001054,53257),(0x9003002001054,319501),(0x300200104f054,53257),(0x3002001050054,53257),(0x9003055002001,282637),(0x9003056002001,282637),(0x9003057002001,282637),(0x9003058002001,282637)]) (
L [(0xac009003002001,282637),(0x90ad003002001,282637),(0xae009003002001,282637),(0x90af003002001,282637),(0x90030020010b0,282637),(0x90030b1002001,0x4500d006),(0x90030020010b2,282637),(0x90b3003002001,0x4500d005)])) (N (
L [(0x300200102b080,0x4500d009),(0x9004044002001,282637),(0x9003002001080,282637),(0xd009044002001,282673),(0x400300200102b,0x4504600d009),(0x300200102b081,0x4500d009),(0x300200102b082,0x4500d009),(0x300200102b083,0x4500d009004)]) (
L [(0x90e1003002001,282637),(0xe2009003002001,282637),(0x90e3003002001,282637),(0xe4009003002001,282637),(0x90e5003002001,282637),(0x30020010e6047,0x4500d009),(0x90e7003002001,282637),(0x90030020e8001,282637)]))) (N (N (
L [(0x9003069002001,0x4504e00d),(0x306900200104f,0x4500d009),(0x3069002001050,0x4500d009),(0x900306a002001,282637),(0x906b003002001,282637),(0x6d00300200106c,0x4500d009),(0x9003002001022,450573),(0x906f003002001,282637)]) (
L [(0x30020010c80c7,282637),(0x40030020010c9,0x4500d009),(0x9004003002001,827405),(0x90cb003002001,282757),(0x40030020010cc,0x4500d009),(0xcd004003002001,0x4500d009),(0x30020010860ce,282633),(0x40030020010cf,0x4500d009)])) (N (
L [(0x97009003002001,282637),(0x300200107500f,0x4500d009),(0x7600300200100f,282637),(0x9003002001098,282637),(0x99009003002001,282637),(0x900300200109a,282637),(0x900300209b001,282637),(0x900300209c03f,282637)]) (
L [(0x9003002001100,282637),(0x9003101002001,282637),(0x9102003002001,282637),(0x9003002001103,282637),(0x9003002001104,282637)]))))) (N (N (N (N (
L [(0x300200105104f,0x4500d009),(0x3002001051050,0x4500d009),(0x9053003002001,282637),(0x3032002001050,282637),(0x9003002001054,53254),(0x3002001047054,53257),(0x9003002001054,200717),(0x3002001052054,53257)]) (
L [(0x9003002048001,282637),(0xa90030020010a7,0x4500d009),(0x30020010a7011,0x4500d006),(0x20010a7011047,0x4500d003),(0x90030020010aa,282637),(0x30020010a7063,0x4500d009),(0x9003002049001,282637),(0x60ab003002001,282637)])) (N (
L [(0x400304300102b,0x4500d009),(0x7d00300200102b,0x4500d009),(0x9004003043001,282637),(0xd009003043001,282750),(0x907d003002001,282637),(0x900300200107f,282637),(0x9044003002001,0x4504600d),(0x404400200102b,0x4500d009)]) (
L [(0x90030dc002001,282637),(0x90dd003002001,282637),(0x3002001024052,0x4500d009),(0x90030de002001,282637),(0x300200109c011,0x4500d009),(0x900300108b011,282637),(0x90030020010df,282637),(0x30020010e0011,0x4500d009)]))) (N (N (
L [(0x901e003002059,282637),(0x6400901e002001,282637),(0x9003002001065,282637),(0x901e003002001,315405),(0x9066003002001,282637),(0x9067003002001,282637),(0x9068003002001,282637),(0x36003069002001,0x4500d009)]) (
L [(0x6009003002001,782349),(0x9003002001047,782349),(0x90030020010c0,282637),(0x90030020c20c1,282637),(0x90030020010c3,282637),(0x40030020010c4,0x4500d009),(0x40030020010c5,0x4504e00d009),(0xc6096003002001,282637)])) (N (
L [(0x9003090002001,282637),(0x300200105208f,53257),(0x9091003002001,282637),(0x9003002001092,282637),(0x9003093002001,0x4503100d),(0x9003002001094,282637),(0x9095003002001,282637),(0x9600300200100f,282637)]) (
L [(0x90030020010f8,315405),(0x90030f9002001,282637),(0x90fa003002001,282637),(0x90fb003002001,282637),(0x90030fc002001,282637),(0x90030fd002001,282637),(0x90fe003002001,282637),(0x90030020010ff,282637)])))) (N (N (N (
L [(0x9003008002059,282637),(0x5a009003008001,282637),(0x9003002001038,282637),(0x9003008002001,315405),(0x900300800205b,282637),(0x900305c002001,282637),(0x300800200105d,0x4500d009),(0x900305e002001,282637)]) (
L [(0xb3003002001011,0x4500d009),(0xb4004003002001,0x4500d009),(0xb5009003002001,282637),(0xb6009003002001,282637),(0x90b7003002001,282637),(0x40030020010b8,0x45009036),(0xb9009003002001,282637),(0x30020010470b8,0x4500d005)])) (N (
L [(0x300200102b084,0x4500d009),(0x9003002001084,282637),(0x400300200102b,0x4508500d009),(0x300200102b086,0x4500d009004),(0x9003002001087,282637),(0x300200102b052,0x4507e009),(0x300200102b075,0x4500d009),(0x9003002088001,282637)]) (
L [(0x900300106c063,282637),(0x90030020010e9,282637),(0x90030ea002001,282637),(0x30020010470eb,53257),(0x90030ec002001,282637),(0x90030ed002001,282637),(0xee009003002001,282637),(0xd009003002001,239)]))) (N (N (
L [(0x9002001070022,282637),(0x9003002001071,282637),(0x3002001011022,0x4507200d009),(0x73002001011022,0x4500d009003),(0x9074003002001,282637),(0x9002001075022,282637),(0x76003002001022,0x4500d009),(0x9003002001077,282637)]) (
L [(0x5a009004003001,282637),(0x64009004002001,282637),(0xd0009003002001,282637),(0x90030020010d1,282637),(0x9004003002001,315405),(0x400300200105b,0x4500d009),(0x90d2003002001,282637),(0x90030020010d3,282637)])) (
L [(0x900300200109d,282637),(0x900400309e001,282637),(0x500900309e001,282637),(0x909f003002001,282637),(0x90030020010a0,282637),(0x90040a1002001,282637),(0x90030020010a2,282637),(0xa1003002001011,0x4500d009)]))))
def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
def s0_hT8 : BTree (List Nat) := N (N (N (N (N (
L [[0x100e00c00600a00b,0x100200d003005009,0xf007008,0x4e248601388b0e],[0x101100600b01000c,0x101200d003005009,0x700f008],[0x100500e00c00600b,0x100900700800d003,0xf012013],[0x101100600b00f00c,0x100800200d003005,0x12009007],[0x100f00600200b008,14],[0x100b00600200f008,25],[0x100801a00f00900b,0x100300200a00e006,28685,0x4e288601389b09],[0x100901b00c00f00b,0x101c00e013006008,0x700d00301d010,62171]]) (
L [[0x100901100500c008,90127],[0x100500200d00c009,0x1100e004008],[0x101100500c009008,0x101300600400b002,57351],[0x100801100e00c009,0x22020005],[0x102a00b01100900c,0x102202d00400d00e,15,20544396],[0x100900c02d020037,0x108208100701c008,104],[0x101d00c00b02d01a,0x1c00e012003],[0x100500201100c009,0x2a020004008]])) (N (
L [[0x101300f00c00b006,0x100d00103700500e,0x1c00700902f],[0x100f00e02800b011,0x102d01c027009013,331802,0x4e24718138e9c1],[0x1301100c006],[0x100500c00b013006,0x700900d00100e],[0x100101100f00c006,0x13007005],[0x101100500900d00c,0x100202000600300f,0x7008004],[0x1003028013005009,0x100d05500e006008,131117,0xfd2f243a99208],[0x100d003005013009,57389,0xfb87343a999c8,0xff6e5003fd393]]) (
L [[0x100500802d01a009,0x101200400d001003,0x1300f00c00b019,0x380600007018],[0x100502a019009008,0x101300f00c01a002,7],[0x101a03702d00902a,0x101c001005002004,7],[0x100500801a020012,0x100d00100b00300f,0x31019009037004,0x2605c0006016,0x500600007018],[0x1005020022019008,0x101300f00c009002,73735],[0x1002037012020022,0x701c001004005],[0x100900c013005008,0x1101900700f002],[0x100401a00d008009,0x102901c00c005002,0x2202a007]]))) (N (N (
L [[0x101300900e00b008,0x102d001002005006,0x701902a035,20493073],[0x101f00e00f00c00b,0x100402001a005001,114696],[0x101201f00f00c008,0x1022001002005006,0x700b019011,20493073],[0x100c00900d005008,0x1300e007004003],[0x100b00900a01a00c,0x1037013003006005,0x2801100700800d],[0x100201100d00800c,42],[0x100e00f01101a009,0x1c02801300b],[0x100500b009013008,0x100200e012003006,0x700c001]]) (
L [[0x101f00e00f00c00b,0x101a01c00800400d,32],[0x100502200d00800b,0x100902d00c00300f,0x5b00207900e012,0xe0600009817,57368],[0x100b00d00802200c,0x3006011009],[0x100102001100f00c,0x100200a00800400d,7],[0x100501100d00800c,0x100201a00902a003,0x8d00701300f022],[0x101200e00f00c00b,0x1f01c00800d001],[0x100502200d00800b,0x101200901a00300f,0xc02d00207900e,0xe0540009814,57365],[0x100e009013006008,0x100400b005019002,0x1400700f]])) (N (
L [[0x100502a00d00800f,0x101901606e013003,0xc00906d00206f,0xfcc00c03f3002,0xe06003f3005,81944],[0x100f00802d00d013,0x302200606e],[0x100d00102202d013,0xc002008004],[0x100502d00800d013,0x100c009002022003,0x17020007],[0x102a02203500f013,0x5900d02f020],[0x100502a00d00800f,0x1070019016035003,0x901306c020002,0xff400803fd001,0x1804c03fd005,0x500540003815],[0x101202d00f006013,0x102f06d00d020022,114690],[0x102d00f01c013006,0x100302000200c012,11]]) (
L [[0x100c00f00800500d,0x1101c00700901f],[0x100200e00d008009,0x102200c00401a005,32],[0x100e00d00500900b,0x2900700f008004],[0x100900b00e005008,0x700f002],[0x101900100d009008,0x1a005002],[0x101a00d02d009008,0x1007004002005019,499744],[0x103101300f00b00e,0x2801c02d01a,0x4e787083a9ca01],[0x2800f01a00e00b]])))) (N (N (N (
L [[0x102900700f00e00b,0x600300d01a,20492687],[0x101c01100e00f00b,0x100d01d01001301a,6,20493201],[0x100701300f00e00b,0x1a01000600300d,20492744],[0x101c01100e00b00f,0x100600300d00701a,131088,20492744],[0x100d00b00c006008,0x1300f00e026,4130829],[0x100d00900600b008,0x701200f00500e],[0x100f00d013006008,114733],[0x100900d00600f008,0x1f01c00700c]]) (
L [[0x102202a00b00c006,0x105b03701a00e026,33],[0x100101200e00600b,0x100500f00801a00d,7],[0x100200e009006008,0x100402100500b019,0x701300a014],[0x100501900200f008,0x700c009],[0x100d00101900f008,0x106d00600900c005,53],[0x100800301100d00c,0x106e009004022005,0x1300f00e021006],[0x101f01902000f008,0x100400c009002005,0x7a00d007003],[0x101100900600c008,0x100300d020001005,0x1300f00e]])) (N (
L [[0x100300500d008009,0x100701300f00201a,0x61060028,0x100002c03ee002],[0x101a005019009008,0x6201301400105b],[0x105b01a00d009008,0x1003002005060019,0x63007004],[0x900f005013008],[0x100503501d013009,0x3705900c020,0xea688083a99a01,0xfcd07003ee003],[0x100500d01d013009,0x7006002003,0xfcc02403f3003,4141975],[0x1022035005008013,0x100f00c009003002,184327,0xff602003fd802,4141972],[0x102001d00901300f,0xc00502d,0xfa282803eca09,0xfb902c03e8a0b]]) (
L [[0x101101300c005008,0x20019007002009],[0x100900400d020008,0x701c02a022],[0x102000901200d008,0x701c001005002],[0x101900b00e009008,0x1014004020002005,0x701300a],[0x100c00900f005008,0x11019007],[0x100300500800d00c,0x100401300f012011,0x1a00b006009],[0x100501900e009008,0x100402202a00b002,0x1400701300f],[0x100200502a00d008,0x1c007078]]))) (N (N (
L [[0x100900301301100c,0x100d043005006008,0xe00f01201000b],[0x100800300900c013,0x101101a00d005006,0xe00f00b044],[0x100800600301100c,0x100d00501300f009,0xe01200b04501a],[0x100100900d005008,0x1300e006],[0x100200c006008009,0x1100e005],[0x1003006013008009,0x100e00c02d00500d,0x1c00f001028],[0x102001100f013006,55],[0x100100c008009006,69637]]) (
L [[0x101a019012037008,49197,61454848],[0x100300801a02d009,0x102200f012004001,0x2009b00e],[0x103701903102d020,114730,20546511],[0x2d020019037008,61457424],[0x1005019020003008,0x1012009001037035,0x1100c02206b],[0x101a01300802d009,0x100d00100300b037,0x3101201c00e004,0x6a064000cbd8],[0x1020035019037008,77869,61456896],[0x102000500300f008,0x1037012009001019,69651]])) (N (
L [[0x101a01300100e00b,0x500400800d],[0x100500d008020013,0x100c00900200b003,28687],[0x100d00e01300900b,26],[0x101300f00100e00b,0x100700500800400d,26],[0x100401301200e00b,0x100500800100d01a,28713],[0x101300f00400e00b,0x100700500800d001,106514],[0x101300f01100600c,0x100200400800100d,45],[0x100f01300500600c,0x2d008011]]) (
L [[0x102a01a00d009008,0x1002005019035004,499719],[0x101f00200f00500d,0x1101c00700900c],[0x100c00200f005008,0x11019007],[0x100d001019020008,0xc005002],[0x101902001200d008,0x100700c004002005,139381]]))))) (N (N (N (N (
L [[0x100600800f00900b,0x101000d00301300e,106503],[0x100600800c00b00f,0x100701000d003009,0x2001c00e01f],[0x101900e009006008,0x102202100b005002,0x1400701300f004],[0x100e00b00c00f009,0x100601000d00201f,81952],[0x100e01100d00b006,0x102702102602501a,114703],[0x100700d00e00600b,0x101a00f01c021003,37],[0x100d00f01c013006,0x1025003020002028,159755],[0x101f00d01c00600f,0x102000b027003007,37]]) (
L [[0x104b00e01d00c00b,0x100802d02202001a,540700,61451151],[0x102202d00d00800b,0x104b00900c003005,0x5b00208500e014,0x2605c0007817,0x380600003818],[0x100900b00800d00c,0x102201103700604b,3,20548618],[0x100c02d00300800b,0xe00600900d022,0xea6a81c3a9b201],[0x100d00102a01100c,0x1007013002008004,45,20548492],[0x100301100d00800c,0x100f00200502a02d,0x1a015009007013,20544522],[0x102200e01200b00c,0x100800200d00102a,0x7501a01c,61453196],[0x102a02200c009006,0x100200b01400e026,0x1101305b00d037]])) (N (
L [[0x1006037005003009,0x2801305700d055,0xea667143a99202,4115397],[0x100d03700801a009,0x101300f002005058,163847,0xfb8f3803ee005],[0x105700400900300d,0x5a028013],[0x100f01300900300d,5],[0x1005002009019008,0x101300f00c05b01a,376839],[0x101900d001009008,0x1a006005],[0x105d008009005013,0x100601400e00c03d,89,0xfb86203a9a187,0xfcce280400388,0xfcc04c03f338b],[0x100801a005037009,0x2801303d05f003,0xea687143a99201,0xfd2f3403e8bc5]]) (
L [[0x100401a00d008009,0x100701c00c005002,172064],[0x100900e00b005008,0x701300f002],[0x102000500801300d,0x100c00900b00f003,0x600400e],[0x100200502200d008,0x1c007079],[0x102200500900c008,0x104b00300d011006,0x1500101300f],[0x101301500802200d,495628],[0x102a02002200d008,0x101c007002005035,540792],[0x102000500900800c,0x100f00300d011006,4115]]))) (N (N (
L [[0x101a00e00f00500b,4],[0x100900a00500b008,0xe01600f],[0x100100f01a00e00b,0x100200c00500400d,7],[0x102d00f01a00e00b,0x3f016028009],[0x101200e01d00c00b,0x101a01e01001300f,64],[0x101a01300f00e00b,0x100200500400d001,28684],[0x101f00e00f00c00b,0x100400d001020012,114693],[0x100301301a00900c,0x104200500a006008,0xe00f00b02f00d,0x22060000e011,0x4e3a86000141d8,134168]]) (
L [[0x102a00e00b011006,0x100201a05b013026,45],[0x102100e01a00600b,0x2d00f013],[0x100e00b01300600c,0x2d00800100d],[0x100c00b005006013,0x2d00800e],[0x100d01200e00600b,0x13008001],[0x1001003008037009,0x1005019031020035,0x2800e01301a00b,0x101c06403f33d7],[0x102d03500b037012,0x800306b00c01d,0xfa50180407404],[0x101a019009037008,45,61455375]])) (N (
L [[0x100101f02000600f,0x100200500900800d,0x1201c007],[0x101f02001c00600f,0xb00c007012],[0x100500e00200b008,0x701300f009],[0x100d00100e00b008,0x101205b02d006005,25],[0x100801200300d013,0x102d00f006004005,0xe00c009],[0x100500d00e00b008,0x101a007003004002,184338],[0x100401a01200e00b,0xf01302d001],[0x100d01a00e00900b,0x2d022012008]]) (
L [[0x102901c03101f00e,184335],[0x101100c00200500d,0x101a01c00700901d,19],[0x1013002019005008,0x2d00700c011],[0x100d00102d019008,0x101503504b002005,28684],[0x100d01902d012008,0x400c075005002],[0x100e00d00500b009,0x7013002008004],[0x100e00200b005008,0x7012009],[0x100201900d009008,0x1a001005]])))) (N (N (N (
L [[0x100e00f00b005009,0x1a008001,20486859],[0x100e00500d00900b,61460],[0x100500f00e00900b,0x100700200c008004,106537,20482759],[0x101a00f00e00900b,167981,0x4e28b2c13892c2,61442318],[0x101301000c00b005,0x100101e01d00f00e,0x2701101201a008],[0x101d00e00f00c00b,0x100803301e01a013,16,4134923],[0x100202703400c008,0x1001005013006012,0x2a02200700b,20493077],[0x101300f00e00900b,0x100200800401a005,28684]]) (
L [[0x100300900600c008,0x101300f035022005,0xd02000101c011,0x62b600007018],[0x100802d01a003009,0x103700400100b005,0x1201c00e01300f,0x32f6000189d8,65561],[0x100200b00d00c009,0x100e003004008005,17],[0x100500b00c009008,0x100600a004002011,57351],[0x100100402001f00f,0x101c00900c037035,7],[0x102d00b02000c01a,0x100e03700301200f,28],[0x100500f00200c009,0x11004008],[0x101a00b00d00800c,0x6003011009012]])) (N (
L [[0x101a003005037009,0x100701300f002008,417832,4120587],[0x100806601a009037,0x6700701c00f013],[0x101300900d037008,0x102d00306b068035,0x6500f022020,4201478],[0x106d06c00d037008,0x1020069009065013,15,4179968],[0x100400d020009013,0x2200c008],[0x100f00d008020013,0x6003035],[0x100500d008020013,0x100f00c009002003,94215],[0x106e01d00900f013,0x5900802d02a02f]]) (
L [[0x107800c00802a00d,77845],[0x102a00901200d008,0x1007001002005022,0x7501a01c],[0x101300c00800500d,0x100700f002027011,106524],[0x100700e01200600b,26],[0x100d00900800500b,0x701300f00200e],[0x101300c00800500d,0x1007002009028011,131100],[0x100b00e00d008009,0x102200401a005002,45],[0x102801c00b00e009,0x3101a01402d]]))) (N (N (
L [[0x1100200c008],[0x100b00c00800d006,0x100701300f005001,0x4c00e01c],[0x103702200804b009,61451],[0x102002200804b009,45075],[0x100100801300d006,83922956],[0xd002013008],[0x101300500900d00b,0x100400200600300e,0x700c00a008],[0x100101300800d006,0x100700500c00900f,0x2f02d01c]]) (
L [[0x102d00402000900d,0x6800f07a01a00b],[0x101a00b019009008,0x2d00f001020],[0x100501a019009008,0x100f02d00c020002,28691],[0x101a02002d009037,0x6800701c008],[0x101a03102002d009,0x6800b028051,4106242],[0x100801a01d06b012,0x100400d001003005,0x35031019009037,0x180580005816,0x2605c0007817,0x380600007018],[0x100c03502d012037,0x6500701c008],[0x100500202d019008,0x106500f01300900c,53]])) (
L [[0x100101100f00600c,0x100700200400800d,32],[0x100c00402000300d,0x6807a02d02800f],[0x100501100d00c003,15],[0x1005002020019008,0x100701300c00906b,45],[0x1005001019020008,0xd00600900c],[0x106b005020019008,0x2d01600f00c001],[0x100d01902002d008,0x100300c009002005,0x6d007004],[0x100900602d00c008,0x101300f00500d003,0xe020001028011]]))))
def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
def s0_k8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 9 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxHeartbeats 0 in
theorem s0_c8_0 : sp s0_k8 16 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_1 : sp s0_k8 16 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_2 : sp s0_k8 16 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_3 : sp s0_k8 16 48 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_4 : sp s0_k8 16 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_5 : sp s0_k8 16 80 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_6 : sp s0_k8 16 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_7 : sp s0_k8 16 112 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_8 : sp s0_k8 16 128 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_9 : sp s0_k8 16 144 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_10 : sp s0_k8 16 160 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_11 : sp s0_k8 16 176 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_12 : sp s0_k8 16 192 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_13 : sp s0_k8 16 208 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_14 : sp s0_k8 16 224 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c8_15 : sp s0_k8 5 240 := D (by decide +kernel)
theorem s0_C8 : sp s0_k8 245 0 := (rs s0_c8_0 (rs s0_c8_1 (rs s0_c8_2 (rs s0_c8_3 (rs s0_c8_4 (rs s0_c8_5 (rs s0_c8_6 (rs s0_c8_7 (rs s0_c8_8 (rs s0_c8_9 (rs s0_c8_10 (rs s0_c8_11 (rs s0_c8_12 (rs s0_c8_13 (rs s0_c8_14 s0_c8_15)))))))))))))))
theorem s0_I8 : LevelNF true s0_T 8 245 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
def s0_stT9 : BTree (Nat × Nat) := N (N (N (N (N (
L [(0x9003008002022,282637),(0x9003002001051,282637),(0x9003032002001,282637),(0x9003002001054,13),(0x9003008002001,0x4500d006),(0x3008002001047,0x4500d009),(0x9003008002001,0x4503100d),(0x3008002001052,0x4500d009)]) (
L [(0x9003002001011,0x4503100d),(0x3002001011052,0x4500d009),(0x9003002001114,282637),(0x6009003002001,0x4507e00d),(0x9003002001047,0x4507e00d),(0x9003002001052,282750),(0x9003002001075,282637),(0x9076003002001,282637)])) (
L [(0x900300200100f,0x4507e00d),(0x300200106c00f,0x4500d009),(0x900300200100f,0x4503100d),(0x300200105200f,0x4500d009),(0x9110003002001,282637),(0x900300200103f,0x4503100d),(0x300200103f052,0x4500d009),(0x900309e002001,282637)])) (N (N (
L [(0x6d003002001022,0x4500d009),(0x906d003002001,282637),(0x9003002001022,0x4510a00d),(0x10b003002001022,0x4500d009),(0x9003002001022,0x4500d005),(0x3002001011022,0x4500d009),(0x9003002001022,0x4507e00d),(0x300200106c022,0x4500d009)]) (
L [(0xd009003002001,77),(0x900300200105b,282637),(0x900300200111b,282637),(0x900300200105d,282637),(0x90030020010d4,282637),(0x900311c002001,282637),(0x905f003002001,282637),(0x90030020010d7,282637)])) (
L [(0x90030020010c1,0x4500d006),(0x30020010c1047,0x4500d009),(0x40030020010c5,0x4500d009),(0x90030020010c5,282637),(0x4003002001105,0x4500d009),(0x4096003002001,0x4500d009),(0x9096003002001,282637),(0x9004003002001,0x4500d0c6)]))) (N (N (N (
L [(0x300200102a047,0x4500d009),(0x900300200102a,0x4503100d),(0x300200102a052,0x4500d009),(0x3600300200102a,0x4500d009),(0x900300200102a,0x4504e00d),(0x300200102a04f,0x4500d009),(0x300200102a050,0x4500d009),(0x9107003002001,282637)]) (
L [(0x3002116001047,0x4500d009),(0x3002001029047,0x4500d009),(0x9003002001029,282637),(0x30bd002001047,0x4500d009),(0x90030bd002001,282637),(0x9003002001047,0x4511700d),(0x118003002001047,0x4500d009),(0x900300200109c,282637)])) (
L [(0x6009003002001,0x4503000d),(0x9003002001047,0x4503000d),(0x9003002001111,282637),(0x90ab003002001,282637),(0x90030b1002001,282637),(0x90b3003002001,282637),(0x90b4003002001,282637),(0x40030020010b8,0x4500d009)])) (N (
L [(0x900300200102b,0x4504600d),(0x300200102b083,0x4500d009),(0x400300200102b,0x4500d009),(0x900300200102b,0x4507e00d),(0x300200102b06c,0x4500d009),(0x900300200102b,0x4503100d),(0x300200102b052,0x4500d009),(0x900300200110c,282637)]) (
L [(0x9004003002001,0x4504e00d),(0x400300200104f,0x4500d009),(0x4003002001050,0x4500d009),(0x900300200101c,282637),(0x5003002001047,282637),(0x9003002001070,282637),(0x5009003002001,0x4503100d),(0x9003002001052,0x4500d005)])))) (N (N (N (N (
L [(0x36003008002001,0x4500d009),(0x9003008002001,0x4504e00d),(0x300800200104f,0x4500d009),(0x3008002001050,0x4500d009),(0x9003002001105,282637),(0x9003002001106,282637),(0x900300202a022,282637),(0x900300200102a,0x4500d006)]) (
L [(0x90030020010e6,282637),(0x9089003002001,282637),(0x9003002115001,282637),(0x900300200106c,0x4500d006),(0x300200106c047,0x4500d009),(0x900300200106c,282673),(0x90030020010c2,282637),(0x9003002001063,282637)])) (
L [(0x90a1003002001,282637),(0x90030020010a5,282637),(0x40030020010a7,0x4500d009),(0x90030020010a7,0x4500d005),(0x30020010a7011,0x4500d009),(0x90030020010a7,0x4500d006),(0x30020010a7047,0x4500d009),(0x30020010a704f,282633)])) (N (N (
L [(0x36003002001022,0x4500d009),(0x9003002001022,0x4504e00d),(0x300200102204f,0x4500d009),(0x3002001022050,0x4500d009),(0x304300200102b,0x4500d009),(0x9003043002001,282637),(0x4400300200102b,0x4500d009),(0x9044003002001,282637)]) (
L [(0x900307c002001,282637),(0x9061003002001,282637)])) (
L [(0x40030020010c7,0x4500d009),(0x40030020010c8,0x4500d009),(0x90030020010c8,282637),(0x40cb003002001,0x4500d009),(0x9004003002001,0x4508500d),(0x40030020010ce,0x4500d009),(0x4003002001086,0x4500d009),(0x36004003002001,0x4500d009)]))) (N (N (N (
L [(0x3601e003002001,0x4500d009),(0x901e003002001,0x4504e00d),(0x1e00300200104f,0x4500d009),(0x1e003002001050,0x4500d009),(0x3069002001022,0x4500d009),(0x9003069002001,282637),(0x9003002001108,282637),(0x9003002001022,0x4500d109)]) (
L [(0x900300200108b,282637),(0x9119003002001,282637),(0x90030020010e0,282637),(0x900308d002001,282637),(0x900311a002001,282637),(0x9003002001059,282637),(0x5a009003002001,282637),(0x64009003002001,282637)])) (
L [(0x90030020010b8,0x4500d005),(0x30020010110b8,0x4500d009),(0x90030020010b8,0x4500d006),(0x30020010470b8,0x4500d009),(0x360030020010b8,282633),(0x9112003002001,282637),(0x9003002001113,282637),(0xd009003002001,191)])) (N (
L [(0x7009003002001,0x4503100d),(0x9003002001052,0x4500d007),(0x10d009003002001,69),(0x900300200110e,69),(0x900300200108f,13),(0x9003093002001,282637),(0x910f003002001,282637),(0x400300200100f,0x4500d009)]) (
L [(0x3002001024011,0x4500d009),(0x9003002001024,282637),(0xa9003002001011,0x4500d009),(0x90a9003002001,282637),(0x9003002001011,0x4507200d),(0x3073002001011,0x4500d009),(0x6003002001011,282637),(0x3002001011047,282637)]))))
def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
def s0_hT9 : BTree (List Nat) := N (N (N (N (N (
L [[0x1005007006003002,32772,0xea645483a98852,0xea68d483a99a52],[0x1008007006003002,0x17016015014018,0xea6cf403a9abcf,0xea705483a9b852,0xea74d483a9ca52],[0x1007014009003002,0x22016017004023,0x4e2ad403a9d9cb,61465554],[0x25007003002,0xea7cd303a9e94c,0xea80d343a9f94d,0xea845383aa084e,0xea88d383aa1a4e],[0x100d00b00c006008,0x100400e027021026,0x2a014001002005,0x56b403aa290f,0xea7ac4400088d1,0x58b6400078d9],[0x100d00900600b008,0x101400100500400e,0x700f02c018002,0x34e343aa3402,0x5a3503a9ab12,0x5c45400112d4,61469461],[0x100d00f006013008,0x100502f00402c030,0x1602d022001002,0x5c4443aa3910,0xea7ec44000e2d1,0x4ee5c0005897,0x62b6c000381b],[0x101f00d00600f008,0x1002016001005004,0x2000702700b018,0xea6cc483aa4402,0x54b4c138a8d3,0x5c454000c8d5,61473557]]) (
L [[0x103001300802200d,0x101701401600402d,0x4d00107900301c,0xebfa22c3afe405,0x1c36c3aff410,101083],[0x102a02002200d008,0x104b0140a900904d,0x3100e015001003,0xec00f043affa00,0xff4d1c138c8c7,0x80243afdbc7,0x2e02c000780b,0xf2030000c80c,245777],[0x1004017011005003,0x10aa007029014015,0x1302800c,0x4e70d3c3b009c2],[0x104f02a02200d008,0x10030ab00c02b013,0x400105b078021,0x2c058000a014,0x38b603b01117,35035],[0x101300902200d008,0x100100307901201a,0x1701402001602b,0x387183b01c05,0x16e2c139c08b,0x80500016810,28891],[0x103f01701600d008,67239937,0x4e549203ac7048],[0x102000101700d008,0x101600200503f019,0x29007004015014,0xeadca1c004f807,0xeb449203ac7848,323595],[0x100b00e017014009,0x10ac01a03f0010ad,0x15004016002005,0xeb46a0c3ab7a41,0xe0443b0218b,83985]])) (
L [[0x101700500d003013,0x100c00b01202a01a,21,0xeb4301413959c2,0xeb44e501395393,61675799],[0x102d02a00f013003,0x100d01600501f01a,0x700b012031017,0x500303ad2200],[0x102200802d012013,0x102a003017005004,49163,0xeb4b0143ace9c1],[0x100502a01201300f,0x103d01602d020008,0x2078019017004,0x4e547083ad3200,0x4e547200001808,0xe030000580a,0x50030000f80c,0x5e0541395194],[0x1007008003006002,0xc017016004014],[0x102000f022006013,0x102d02f00200806d,0x1c01f017016004,0xa02c3ad3c05,0x6e0343ad410b,0xf2b6c000381b],[0x100801f02000600f,0x100c01600202a022,0x3d004009,61688320],[0x102007b01600d003,0x1007015014004005,499753,0xeb567203ad51c7,0xeb5ab2c3ad61cb,0x4e5ad3c139614f]])) (N (N (
L [[0x101100800c005006,0xe03701301500b],[0x102200c009005006,0x1037048014002047,0x7016017004001,0xeaccd243ab2987,0x1c0500014811],[0x100c008013005006,0x7003016011037,20510871],[0x100c008013005006,0x1100703701700f,61553176],[0x100901100800c003,0x102a04a01500500d,0x7013046004,0xead304c3ab4404],[0x100d00b00c008003,0x104b00503700900e,0x1102204d015014,0x620183ab5200,0x8c02c0002009,0x2602c3ab594b,0xe0303ab634b,0x9c06c001400c],[0x104f00d008013003,0xc004017005022,0xeadd0503ab6c05,61569175],[0x100f01300800d003,0x100501f02d046037,0x700c004031017,0x4e3c3103ab8200,0x4e40f283ab33c4,0x5e968001400c]]) (
L [[0x1051031032016014,41,0xeaae9003aa6140,0xeae49043aae141,0xec30d103b0b844,0xec32d2c3af6945],[0x10bf011017015005,0x1007029004001028,0x1301d027,0xec367083b0d1c1,0xebdc52c3aa69c6],[0x103201701d01500d,0x100700404b005001,0xc00be027,0xebe0b083b0e1c2,20517447],[0x1004017015012008,0x1007001002005032,102441,0xebe0b043b0e9c1,0x4e369183aa7946],[0x100e01700c00b005,0x1004001028014002,0x2d01a007029015,0xec3e7083b0f1c1,0x260503af894b],[0x101a01401700d009,0x100200502a00103f,0x29007015004,0xebe472c1391a42,61932235],[0x101902a017014008,0x100200503502d03f,0x29007004001,0xeab09003aa8940,0xec42e1c3af9187],[0x101101300f015005,0x1002004001028016,0xc1020007029,0xec467083b111c1,61841739]])) (
L [[0x102600b02a00c006,0x105b01a00800e021,0x27011015014004,0xebb28183aedc04,0xebb8428000280a,0x5a034000100a],[0x100800e01a00600b,0x1013021014002022,0x2e02d00900400f,0xebb48303aeea00,86871],[0x100d019008037003,0x1031068069065091,0x2801101300c005,0x4e68f583aef3c4,0xfca064138c3d7,0xfd29643aef959],[0x1037011013005003,0x101701401509200c,0x28007029016,20496466],[0x1018019037008003,69637,0xffe06403f2819],[0x101900d037009008,0x101501a094004065,0x22014031068069,0x4e60f5c3af0216,28696],[0x100b02200e014009,0x1094095004001037,0x1700200501a096,0x4e601103ad0283,0xe044000b3d0,0xf29500014811],[0x103702d065019008,0x109809700305b00c,0x6906801102a014,0xfe8914139a084,0x4e6ab503af0112]]))) (N (N (N (
L [[0x100900b00d00c008,0x100303900500e01a,0x7020013001002,0x80240014006,0x5a02c000900a,0x2253000112cb],[0x100401800801300d,0x100100300502202d,0xc01a020],[0x102000f01300d008,0x101a001002003005,0x402801f00700c,0x54b28138c8ca,0x32030000b80b,0x5e068001d2cc],[0x101300b01a00c009,0x100a00d00500f00e,0x3b011017015003,0xeaaab20138c2c2,0x20380001009,0x5e054138d192,0x507600003818,61520408],[0x100501d01101300c,0x101a00200301000d,28673,20503444],[0x101a00b00c013009,0x100200300d00500e,0x11015007001,61522371],[0x101302000f01100c,0x100100300501a00d,23,20505027],[0x1007014009003002,0x1601700403d]]) (
L [[0x101200900600800b,0x100300501401a00e,0x2e02d004007,61891345],[0x100e00901200800b,0x100400c014005002,26],[0x100e01300c00b005,0x102802d012077002,0x16017004015001,0x527143b069c1,0x28f200003bc5,53261],[0x100e014012009008,0x100401501a00b001,184354],[0x102d01200900d008,0x10050010140b401a,0x4015099075002,0x2c0343aeba44,0xe038000b80d,83982],[0x101400e009008012,0x101607501302200b,184346,0x4e76e40139d08b],[0x1014022009008012,0x101a01700f00b00e,184437],[0x107c002011017005,0x101501600102802d,0x6d007029004014,0xeb50f203b071c1,0xebfad30000614c,38932]])) (
L [[0x102a02100b00600c,0x102201a05b02600e,0x37002005011008,0x280500002010,0x2b0503ae0114,0x260580007816,0xeb8245c0044817,57368],[0x102200e01a00600b,0x100f013021008014,0x15004002,61740037],[0x1007008006003002,0x4015014017],[0x1007014009003002,16407,0xeb806303ae198b],[0x101f03f01700d003,0x101406e00400500f,0x29007015,0xeb8ab2c3ae21cb,0x4e64d3c3ae314f],[0x101901700500800f,0x101400103503f002,0x29007004015,0xeb8ee1c3ae2187,0xeb92d203ae4148],[0x101700c00b005009,0x108a00e03f002014,0x701500f004001,0xeb9661c3ae5146,0x520443ae618b],[0x1068037020035003,0x100408c08b069008,0x22031019065005,0xeb9b00c3ae2203,0xfe80583ae53c4,0x2c45c0006016,0xe060000bb17,61763737]])) (N (
L [[0x100e00c009013005,0x101401601003501d,249949,0xeafe7083abc1c1,0x4e52e3c3ac294d,0x4e52e4c3ac3390,61619092],[0x100c059009013005,0x103d01702d00e00f,81952,0x4e4e72413921c8,61620562],[0x106503703d009003,0x106800800500406a,0x59015014019069,0xeaf68043abc981,0xeb048083ac0182,0xeaf460c03f4943,0xeb12e0c3abea03,0xeb0a5143ac5403,0xeb1655c3ac4345,0xeb18d5c0009817,0xae06c0003818],[0x100d017009003013,0x101403d022005016,86028,0x4e507083abe201,0xeb1ce4c3ac6c05,61635476],[0x102a00f013009003,0x103d00501f00d059,0x1702800700c02d,0xeb2080013949c0,0xfcc0243ac89c3,0x4e3cb24138f9c9,0x62030139498b,0x5e0603ac9197],[0x101700803d022013,0x102d002016004005,0xc009003,0xeb0880813929c1,0xeb24e3c3ac9c05,61645712],[0x103d05902a01300f,0x100202f005022020,0x1f00700c009003,0xeb2a80013949c0,0x500183acb1c2,0xff40200004008,0x4e32b2013931c8,0x4e5262c0002009,0x32030000b80b,0xeb1c650003880c],[0x1007008006003002,0x17016004015]]) (
L [[0x103502d06501201d,0x100804b075052076,0x3700400d00300c,0xffe9083aef842,0xebde4503af7085,0xd03583af8414,0xa6e64002a397,0x62b6c000c8db],[0x108c03501a02d009,0x1053065068008069,0x400d001003076,0x6e00c3af8bc0,0xebe480c000a003,0x320183af9c03,0xfd20240018806,0x160240009809,61716619],[0x1068076065012020,0x1001003075054008,0x3e01503700400d,0xebea80c3afa3c0,0x320183afb403,0xfca02400189c6,0x1e0240006009,0x5a0500025b4f],[0x101300c009005003,0x1029016017004011,0x280a2007,0x4e6ed403afb9c2],[0x101501200900d008,0x10a300103202701a,67190829,61768265],[0x100101200900d008,0x103201901a015098,0x17016004002005,0x520140003805,0xead2a1c004c807,0x4e669240016809],[0x102a02d02200d008,0x100303000c012013,0x40010a406d075,0x2c0580004814,0x2a05c3afc117,0x38b60000bb17,0x22f6c00189db],[0x100902000d02a008,0x100100300c078012,0x3101101501602d,0x4e6e2283afcc04,0xea0300007b8a,0x804c0026b8f,0x32368000b819]])))) (N (N (N (N (
L [[0x100200e00f00900b,0x100d00100501401a,0x3201701601500a,0xea92c0c3a98ac2,0xea6eb343aa5209,0xea82c443aa5b0e,0x4e2e6480003012,0xea988600003818],[0x100e00f01000b00c,0x101a01e01302701d,0x1401200d002005,0xea9a4143a992c2,0x2c03c3a9c2cd,0x223443aa7110,0xc2503aa1311,61504404],[0x100f01300e00900b,0x100201400d001005,0x2d01a007010006,0xeaa270c3aa8402,0xea72b483a99ac9,0x2ec50000b014,0xea86c540019115],[0x101f00e00b00f00c,0x1001005020015002,0x1a00701000600d,0xeaa670c3aa9402,0x243483a9a2c9,0x2834c3a9d2d2,0x223543a9e113,0xea88c540013815],[0x101300800d005003,0x1016017014015011,0xc007029,20496466],[0x100d00c009005003,0x101601700400e013,0x28007029,0x4e32d403aaa1c2],[0x100700800d005003,0x1101300c002004,61515858],[0x101801100d00800c,0x102a02b003005004,0x701302001a001,61518863]]) (
L [[0x100c01300f005003,0x1029014015004011,0x280ae007,0xec0cd3c3b029c2],[0x106d02d01600d008,0x10020050010af019,0x40150140170a0,0xe0443ac8843,83985],[0x100b01400e016009,0x101a0020050010b0,0x701500401702d,0xec0e71c1390242,0x162044001480a],[0x100c07800802a00d,0x101601400402b021,0x2d001003011015,0x4e722283b04404,0x3e3683b04c0f,101082],[0x102202a00900d008,0x10160140b301a02d,0x1f01700f001003,0x4e3c3043b05200,0x1671c0018ac6,0x80243b033c7,0x1c030000900a,245777],[0x103f01701600800d,0x106d02d004,61640776],[0x101301101503d005,0x1017002004001028,0x5b007029016,0xebb8f243b059c1,20564813],[0x100103201500d008,0x100200502709a097,0x29007017016004,0xeb7c1243aab286,0xebaa924002d809,61885389]])) (
L [[0x103001602d008005,0x100100207e07c019,0x2900701501407d,0xeb5861c3ad7186,0xeb60d203ad7b87,61704652],[0x100c01400b005009,0x100100e00207f016,0x2d029007015004,0xeb667083ad91c1,0xeb68630139714b,61712783],[0x103702d020068003,0x1065005004083008,0x1701607c031019,0xeb5c8083ad5201,0xeb6d00c3ad6203,0x4e6005813973c4,0xe06003fa356,0x1040683adba99],[0x101502d01100c003,0x101600f02a020005,0x7017013,0xeb6900c3ad5a01,61719556],[0x100e02200c00b003,0x100502002d01404d,0x2800701300f04b,0xffe50c3adca00,0x4e60b0c3add1c3,0xeb607240006809,0x22530000a80a,0xeb76658001880c,0x10c0603ade396],[0x100802d02a01100c,0x1002021004005015,0x1701301600f003,0xeb6280813961c1,0xeb7b0103adac03,0xeb7ce3c3addb8e,14554],[0x100e02202d00c00b,0x108701400502a01a,0x701300f003002,0x4e60b083adfa00,0x100200014006,0x802413969c8,0x22530000aa0a,61727635],[0x100e01701600c00b,0x101101500201302f,184346,61716815]])) (N (N (
L [[0x100e01300a00c00b,0x100902f00500f046,0x50011017015006,0xeac070403f2801,0xeae280c138c2c1,0xeaaab1c3a989c7,0x7c0340001009,0x34038000180e,0x5a048139098e,0xe0600004012,0xeae486000141d8],[0x101d01201101300c,0x1003052015005010,0x7008004,0xeae70143ab09c1,0x4e44e403a991c7],[0x100500e00c00b013,0x1008004003002014,0x1101500900703e,0x4e467083aba200,0xea667343ab11c8,0x340480016bce,170002],[0x101201300f01100c,0x1004008003015005,0x5401702003e,0xeaec7083abaa00,0xea687343ab19c8],[0x1028013009005003,0x105903d05600d00e,348167,0xeaf07143abb9c3,0xeaf273813923c5,0xff4d5c3abd1d2],[0x105602700d009003,0x1017016004014005,167943,0xeaf87243abd9c7,0xeafcb2c3abe9cb,0x4e4cd401392950],[0x100e01303d009005,0x105e00801402800c,89,0xeafe7143abb9c1,0xeb006341393bc5,0xeaf463803f480e,0xfccd403ac0b8e,4141079],[0x103d014021005008,0x100100201905e040,0x29007017016004,0xeafa61c3ac1186,0x4e505243ac1b87,0xeb08734138fb49,20527120]]) (
L [[0x103201602001500d,0x1007004027002005,41,0xebea72c3abb242,61940427],[0x1032016015012008,0x1004001019002005,167943,0x4e389003aa9940,0xec4ae1c3afa987]])) (
L [[0x101901200d037008,0x106901407606502d,0x1101500c031068,0x4e6c75c3af0c16],[0x1003065009019008,0x106903701509a099,0x2201401a00b068,0x4e68224139a3c0,0xebc2c5803fa00b,0x1c36013980d7],[0x100b01400900d008,0x109800200502200e,0x29007016017097,0xf29501398049],[0x101902003700d008,0x106501709c06802d,0x1f02a02e031,0xebc68543af13d3,0xebc885c13983d6],[0x1037068013019008,0x109e09d00306d035,0x65016017022,0x100a90c3ac5843,0x4e6cb483af2885,0x4e5c25c3af2113],[0x101903500d037008,0x1031065016013068,0x8c01c017022,0x4e6a7583af33c4,61815831],[0x102d00f020019008,0x10650170a009f003,0x6801602a037,0x4e5cf103af43c0,0xeb18128138c089,0xebcec5c13980d6],[0x102000a02d068009,0x100807603e0a101a,0xd00100300b065,0x4e3000803f2802,0xeb9ca141390a83,0x80383af4a09,0x6e0483af520e,0xebd6848000a012,0xa6f583af6312,0x62760000c818,0x5d0603af6a18]]))) (N (N (N (
L [[0x101a00e00f00a00b,0x100400803e009002,0x7017016014,0xeab48383aacb03,0xeab88603aadb12],[0x100f01d01000b00c,0x100501e01201300e,0x1400800401a002,0x80050000b013,0x220543aae914,58069],[0x100f01301a00e00b,0x1010002014004008,0x1701600902d,61535235],[0x101f02000b00f00c,0x100300501200200e,0x7010015008004,0x280583aafc03,34840],[0x1013008005006003,0xc007028011,4139033],[0x1005041006008003,0x1017016015014018,167943,0xeac25483ab0052,0xeac6d483ab1252],[0x100c00e009008005,0x101701400101303d,0x19028007029016,0x4e3cd343ab21c1],[0x101100c008005006,0x102d037003014013,28742]]) (
L [[0x103f00101700d008,0x1015014016002005,0x6d02d029007004,0x13a02c3aca048,0xebfcf30005000c],[0x103e00b017014009,0x100501a00400a00e,0x1501603f001002,0xe0443b07987,0xec2084400149d1],[0x100c08b01300f005,0x1001028020002011,0x29004014015017,0xef143b089c1,0xec00d30000b3c9,108559],[0x107a02001600d008,0x109f0020050010b6,0x7004015014017,0x4e5490c3acb043,83982],[0x100b00e016014009,0x100200501a004053,0x150170b700102d,0xe0383b09186,83982],[0x100e01300c00b005,0x100102800f014002,0x16007029015004,0xec287083b099c1,0xeab271c3aa49c6,0x4e4252c000d00b,379723],[0x101401a01600d009,0x100500104f0bb0ad,0x701500407a002,0x4e429043aa5180,0xebd66303af49c6,0x5204c3b0ab8c],[0x102d00a016014008,0x10bc00200501903e,0x2900700407d001,0x4e34900138b940,0xebd46183aad181,0xec2ce203af5988]])) (
L [[0x100500d01100c003,0x100f022020035015,0x7017013016,0xeb9f0103ae41c2,0x4e66e4c3ae8392],[0x100e00c00b022003,0x101500d014005020,0x700f035031011,0xeb9270c3ae8a00,0x380303ae91c9,0xf20603ae9996],[0x100802202a01100c,0x102d021015005004,0x1600f03500308b,0xeba90103ae31c1,0xebaae3c3ae9b8e,0x2ec640009ad9,14554],[0x107900e00c02200b,0x102d01400800501a,0x3002011012004,0x4e647083aeb200,0x1e02c3aeb9c8,0x38030000380c,0xeba064c0045812,109206],[0x100e00f01600c00b,0x101a00201503f017,142,61763915],[0x1016007003006002,0x15014008],[0x1014007009003002,0x15013005004016,61784514],[0x8f016007003002,0xebb4d243aec949]])) (N (
L [[0x102202d00f006013,0x100800206d020012,0xb00402f005017,0x2c4580006014,0x5c4603acb917,0xeb30c60000e2d8,0xe676c000381b],[0x101601f02000600f,0x100b00c02d00802a,0x19017004012002,0x5c4683accc04,61657882],[0x16015007003002],[0x17015007003002],[0x74015007003002,0xeb34d343acc14d],[0x100d03201500b003,0x101604b00400500e,0x29007017,0xeb38b2c3acd9cb,0x4e54d403ace950],[0x100e01200500800b,0x101502d001032002,0x29007017016004,0xeb3ce1c3acd987,20535625],[0x103706501a012003,0x100500407600802d,0x75031019068069,0xeb3f00c3acda03,0x2ac583ad0116,0x2605c0402817,14360]]) (
L [[0x100e04b00900b003,0x2201300500d,4182871],[0x101300c00b005003,0x102901601700400e,0x280a5007,0xebf6d403afd1c2],[0x101404b00800900d,0x100300402200b00e,0x79031015001,4192267],[0x105b04b01400d008,0x10020050010a6019,0x1701600401509a,0xeba49103add044,0x520440003811],[0x100e02200d014009,0x104a04b01d01300b,0x3107900301c016,0x4e4c22c3ab5a48,20546452],[0x104b02200d014009,0x102a00f02000b00e,0x79031003017,61563465],[0x104b03201500800d,0x100105b0a8004027,20,0xeba69243add849],[0x100b00d014009008,0x102201500100400e,121,61726797]]))))
def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
def s0_k9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 245 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxHeartbeats 0 in
theorem s0_c9_0 : sp s0_k9 16 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_1 : sp s0_k9 16 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_2 : sp s0_k9 16 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_3 : sp s0_k9 16 48 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_4 : sp s0_k9 16 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_5 : sp s0_k9 16 80 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_6 : sp s0_k9 16 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_7 : sp s0_k9 16 112 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_8 : sp s0_k9 16 128 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_9 : sp s0_k9 16 144 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_10 : sp s0_k9 10 160 := D (by decide +kernel)
theorem s0_C9 : sp s0_k9 170 0 := (rs s0_c9_0 (rs s0_c9_1 (rs s0_c9_2 (rs s0_c9_3 (rs s0_c9_4 (rs s0_c9_5 (rs s0_c9_6 (rs s0_c9_7 (rs s0_c9_8 (rs s0_c9_9 s0_c9_10))))))))))
theorem s0_I9 : LevelNF true s0_T 9 170 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
def s0_stT10 : BTree (Nat × Nat) := N (N (
L [(0x9003008002001,282637),(0x900300200102a,282637),(0x901e003002001,282637),(0x9003002001022,282637),(0x900300200102b,282637),(0x7009003002001,282637),(0x900300200100f,282637),(0x900300200103f,282637)]) (
L [(0x900300200106c,282637),(0x6009003002001,282637),(0x9003002001047,282637),(0xd009003002001,282673),(0x9003002001052,282637),(0x9036003002001,282637),(0xd009003002001,282702),(0x900300200104f,282637)])) (N (
L [(0x90030020010a7,282637),(0xd009003002001,282672),(0x90030020010b8,282637),(0x90030020010c1,282637),(0x9004003002001,282637),(0x5009003002001,282637),(0x9003002001011,282637),(0xd009003002001,282750)]) (
L [(0x9003002001050,282637)]))
def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
def s0_hT10 : BTree (List Nat) := N (N (
L [[0x1004018007001002,0x24017016015,0xea64b2c3a98ac2,0xea68c383a998cc,0xea6cd3c3a9a94f,0xea70d403a9b950,0xea745483a9c852,0xea78d483a9da52],[0x1002036007001003,0x17016015004038,0xea7c30c3a9eac2,0xea8053c3a9fac7,0xea845403aa0b4f,0xea881483aa1b50,0xea8c9483aa2952,61487954],[0x103c007004003002,0x17016015001,0xea921483aa40cf,0xea969483aa5152,61498194],[0x1049002004003005,0x101701601503c007,46,0xea9c7043aa6941,0xea9e30c3a9eac1,0xeaa2d0c3aa8143,0xeaa65103aa93c3,0xea627183aaa344,0xeaaa5303a9fac6,0xeaae5343aab34c,0xeab21483aac34d,0xeab69483aad152,61530962],[0x1007002003015005,0x101600403d014064,23,0xeabc7043aae941,0xeabe5083a9f2c1,0xea9eb083ab01c2,0xeac4d103ab0944,0xeac85343ab194b,0xeacc5403ab2b4d,61553488],[0x1001007015003002,0x24017016072004,0xead25343ab438c,0xead64483ab534d,0xeadac4c3ab6312],[0x1007002003005015,0x1017004064077032,22,0xeade7083ab71c1,0xeae25343ab814b,0xeae65403ab934d,61580112],[0x1014015007003002,0x48016017064004,0xeaec5403aba9c2,61586256]]) (
L [[0x103f0030b2001016,0x1500400209d,0xeb747083adcbc0,0xeab091c3addbc3,0xeae49203ab2848,0xeb7ad3c3ade14f,61731216],[0x102703203c004015,0x101602e00100209a,28695,0xea809003a9a940,0xeafc1103adf883,0xeb169103ac0944,0xeb5ee1c3ac8b44,0xeb685243ae0388,61727561],[0x102e0b5004015014,0x101600100203c098,28695,0xeb825003aa78c0,0xeb86f003ae1340,0xeb8a7043ae2141,0xeb8c5103acdac1,0xea6c5183ae3b44,0xeafe1243aa0a46,0xeb189243ac1149,0xeb4a6303ac9349,0xeb6a5343ad838c,61729613],[0x103f02e016004017,0x10150010020a003c,7,0xea849003a9b940,0xead25083ab3042,0xeaecd083ab9a42,0xeb4e51c3ae4084,0xeb7ce203ad8b47,0xeb942403ae4b89],[0x103c02e0b8004016,0x1501700100209e,0xeb987043ae5bc0,0xea705183ae6bc3,0xeace1203aa1a46,0xeae89203ab5148,0xeb505303abbb48,0xeb6c6343ad934c],[0x10320ba015014016,0x100400100203e0ad,28695,0xea889003a9c940,0xeab29043aa4941,0xeb1aa103ae7282,0xeb9e61c3ad0146,0xeba28443ae818b],[0x1027032017016015,0x10040010020520be,7,0xea8a9003a9d140,0xeab49043aa5141,0xeb425183ae9084,0xeba8e343ae9b89],[0x103f015016017014,0x10010020530b0032,28676,0xebac7043aeabc0,0xea765183aeb9c2,0xea9651c3aa3246,0xeb002243aada47,61673803]])) (N (
L [[0x1007002003005016,0x1500401707c080,0xeaf27083abc1c1,0xeaf652c3abd3c3,0xeafad303abe14c,0xeafed3c3abf14f,61604498],[0x1017016007003002,0x15004088001,0xeb04d2c3ac094b,0xeb082403ac1b8d],[0x1016002003017005,0x1500408b03f007,0xeb0c7083ac29c1,0xeb1052c3ac3bc3,0xeb14d303ac494c,0xeb18d3c3ac594f,61630610],[0x1004007016003002,0x90024015,0xeb1ef0c3ac71c2,0xeb2253c3ac8205,61641551],[0x109302e003004001,0x1701601503c,0xeb282083ac9842,0xea7aa083acaa42,0xeae090c3ab1843,0xeb109103abd844,0xeb2e33c3acb04f,0xeb3293c3acc14f,0xeb36f3c3acd34f,0xeb3a5403ace050,0xeb3ed403acf250,0xeb425483ad0052,0xeb46d483ad1252],[0x1027003032001015,0x1017016004002099,7,0xeb4820c3aaaa41,0xeb129103abe044,0xeb4ce303ad2b8b,0xeb50d343ad394d],[0x10a7003015001014,0x1017016004032097,7,0xeb52d003a9f0c0,0xeb565083ad53c0,0xeb36b083ad61c2,0xeb5cd103ad6944,0xeafa1243aab247,0xeb5e63c3ac5249,0xeb625403ad838f,61707088],[0x100303f016001017,0x701500400209f,0xeac81083aaba41,0xeb662103ab8a42,0xeb6ad2c3ada14b,0xeb6ee343adb38c,61718672]]) (
L [[0x10c2027032016015,0x4001002054,0xebb27043aec3c0,0xea785183aed1c2,0xea9851c3aa3a46,0xeb4652c3aae247]]))
def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
def s0_k10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 170 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxHeartbeats 0 in
theorem s0_c10_0 : sp s0_k10 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c10_1 : sp s0_k10 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c10_2 : sp s0_k10 8 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c10_3 : sp s0_k10 1 24 := D (by decide +kernel)
theorem s0_C10 : sp s0_k10 25 0 := (rs s0_c10_0 (rs s0_c10_1 (rs s0_c10_2 s0_c10_3)))
theorem s0_I10 : LevelNF true s0_T 10 25 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
def s0_stT11 : BTree (Nat × Nat) := 
L [(0xd009003002001,69)]
def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stT11.get (0,0) i)
def s0_hT11 : BTree (List Nat) := 
L [[0x3c024001,0xea649003a98940,0xea689043a99941,0xea6c5083a9a842,0xea70d083a9ba42,0xea7450c3a9c843,0xea78d0c3a9da43,0xea7c5183a9e945,0xea8051c3a9fb46,0xea845243aa0b47,0xea885283aa1b49,0xea8c1303aa2b4a,0xea909303aa394c,61492044]]
def s0_h11 (i : Nat) : List Nat := s0_hT11.get [] i
def s0_k11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 25 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxHeartbeats 0 in
theorem s0_C11 : sp s0_k11 1 0 := D (by decide +kernel)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 12 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276809440 * 2 ^ 32 + 4276676800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem no_not_below (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (hs : C.gates.length ≤ 12) (hasNot : ¬(∀ g ∈ C.gates, isNot g = false))
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) : False := by
  push Not at hasNot
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical true C legal (by simp) correct
  exact excludes (u:=true) (L:=12) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 16]⟩], 18⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [PEqualNP.MetaComplexity.Monotone2, wit]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = target x := by
  unfold target; decide +kernel

theorem t2_main (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target s) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  by_cases enough : 13 ≤ s
  · exact ⟨wit, wit_mono, enough, wit_eval⟩
  · obtain ⟨C, legal, size, computes⟩ := h
    by_cases hmono : ∀ g ∈ C.gates, isNot g = false
    · refine ⟨C, ?_, size, computes⟩
      intro g hg
      have hleg := legal g hg
      have hnm := hmono g hg
      refine ⟨?_, hleg.2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hleg ⊢
      rcases hleg.1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · simp [isNot, h1] at hnm
    · exact False.elim (no_not_below C legal (by have : C.gates.length ≤ s := size; omega) hmono computes)

end
end PEqualNP.Outside.L_meta_90737_aux

theorem PEqualNP.Outside.L_meta_90737 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276809440 * 2 ^ 32 + 4276676800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276809440 * 2 ^ 32 + 4276676800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_90737_aux.t2_main
