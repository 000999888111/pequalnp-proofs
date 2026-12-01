import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97435__k14_aux
noncomputable section
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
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
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 128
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
def mk128 (hi lo : Nat) : Nat := hi * 2^64+lo
def dup64 (x : Nat) : Nat := mk128 x x
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := mk128 0xffffffffffffffff 0xffffffffffffffff
def xN : Nat → Nat
  | 0=>dup64 0xaaaaaaaaaaaaaaaa
  | 1=>dup64 0xcccccccccccccccc
  | 2=>dup64 0xf0f0f0f0f0f0f0f0
  | 3=>dup64 0xff00ff00ff00ff00
  | 4=>dup64 0xffff0000ffff0000
  | 5=>dup64 0xffffffff00000000
  | _=>mk128 0xffffffffffffffff 0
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
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a=W b) : a=b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i=>W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat×Nat×List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1∧∀ v∈s.2.2,v∈R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat×Nat×Nat)) : Bool :=
  decide (T < 2^128)&&!(T.testBit 0)&&(E.map Prod.fst == R)&&!R.isEmpty&&decide (rootsW R).Nodup &&
  R.all (fun i=>!((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 128)&&decide (e.2.2 < 128)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1||(xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128∧plainWord (W T)=true∧(rootsW R).Nodup∧(rootsW R).all plainWord=true ∧
  (∀ a∈rootsW R,Essential (W T) (rootsW R) a)∧proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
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
  (List.range 128).all (fun r=>let q := rowOf vs w r
    Nat.blt q 128&&d.testBit q&&(T.testBit q == G.testBit r)) &&
  R.all (fun i=>(List.range 128).all (fun r=>!((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r=>(xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j=>(List.range 128).all (fun r=>(xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat×Nat) : Bool := Nat.blt p.1 128&&Nat.blt p.2 128&&T.testBit p.1&&!(T.testBit p.2)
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
  Nat.blt pm.1 128&&T.testBit pm.1&&Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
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
theorem full_testBit (n : Nat) : full.testBit n=decide (n < 128) := by
  by_cases h : n < 128
  · have : ∀ r : Fin 128,full.testBit r.val=true := by decide +kernel
    simp [h,this ⟨n,h⟩]
  · have hlt : full < 2 ^ 128 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h,this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 128)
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
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 128) : sepStep ub pm acc w < 2 ^ 128 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 128) :
    sepFold ub pm acc l < 2 ^ 128 := by
  induction l generalizing acc with
  | nil=>exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 128
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 128) (l : List Nat) (acc : Nat)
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
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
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
        have hlt_m : m2 < 2 ^ 128 := by
          have hb0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 128 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 128 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 128 := by cases ka <;> [exact hb2;exact sepStep_le hb2]
          cases kb <;> [exact hb3;exact sepStep_le hb3]
        have hn128 : n < 128 := by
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
  Nat.blt p 128&&Nat.blt n 128&&allR (fun x=>!(Nat.testBit x p)||Nat.testBit x n||Nat.beq x a) l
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
    ∃ (hp : p < 128) (hn : n < 128),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length=k+1) (lt : ∀ x∈l,x < 2^128) (q : KwD)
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
    have fw : ∀ p n,findW l p n < 2^128 := by
      intro p n
      suffices h : ∀ (m : List Nat),(∀ y∈m,y < 2^128) → findW m p n < 2^128 from h l lt
      intro m hm;induction m with
      | nil=>exact Nat.two_pow_pos 128
      | cons x xs ih =>
        change (bif x.testBit p&&!x.testBit n then x else findW xs p n) < 2^128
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
    ∃ (hp : p < 128) (hn : n < 128),W a∈(l.map W).toFinset ∧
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
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x∈l,x < 2^128)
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
    have fw : ∀ p n,findW l p n < 2^128 := by
      intro p n
      suffices h : ∀ (m : List Nat),(∀ y∈m,y < 2^128) → findW m p n < 2^128 from h l lt
      intro m hm;induction m with
      | nil=>exact Nat.two_pow_pos 128
      | cons x xs ih =>
        change (bif x.testBit p&&!x.testBit n then x else findW xs p n) < 2^128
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
    (nd : (l.map W).Nodup) (size : l.length=k) (lt : ∀ x∈l,x < 2^128)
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
    (nd : (l.map W).Nodup) (size : l.length+1=k) (lt : ∀ x∈l,x < 2^128)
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
  Nat.blt p 128&&Nat.blt n 128&&allR (fun x=>(Nat.testBit x p == Nat.testBit x n)||Nat.beq x a) l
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
    ∃ (hp : p < 128) (hn : n < 128),own (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
private lemma findWU_lt {l : List Nat} (lt : ∀ x∈l,x < 2^128) (p n : Nat) : findWU l p n < 2^128 := by
  revert lt;induction l with
  | nil=>intro _;exact Nat.two_pow_pos 128
  | cons x xs ih =>
    intro lt
    change (bif x.testBit p != x.testBit n then x else findWU xs p n) < 2^128
    cases (x.testBit p != x.testBit n)
    · exact ih (fun y hy=>lt y (by simp [hy]))
    · exact lt x (by simp)

theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length=k+1)
    (lt : ∀ x∈l,x < 2^128) (q : KwD) (hT : kwOK T q=true) (h : kwListU l q=true) :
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
    ∃ (hp : p < 128) (hn : n < 128),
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
    (lt : ∀ x∈l,x < 2^128)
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
    (nd : (l.map W).Nodup) (size : l.length=k) (lt : ∀ x∈l,x < 2^128)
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
  | 0=>dup64 0x2222222222222222
  | 1=>dup64 0x0c0c0c0c0c0c0c0c
  | 2=>dup64 0x00f000f000f000f0
  | 3=>dup64 0x0000ff000000ff00
  | 4=>dup64 0x00000000ffff0000
  | _=>mk128 0 0xffffffff00000000
def loM : Nat → Nat
  | 0=>dup64 0x4444444444444444
  | 1=>dup64 0x3030303030303030
  | 2=>dup64 0x0f000f000f000f00
  | 3=>dup64 0x00ff000000ff0000
  | 4=>dup64 0x0000ffff00000000
  | _=>mk128 0x00000000ffffffff 0
def keM : Nat → Nat
  | 0=>dup64 0x9999999999999999
  | 1=>dup64 0xc3c3c3c3c3c3c3c3
  | 2=>dup64 0xf00ff00ff00ff00f
  | 3=>dup64 0xff0000ffff0000ff
  | 4=>dup64 0xffff00000000ffff
  | _=>mk128 0xffffffff00000000 0x00000000ffffffff
def shM : Nat → Nat
  | 0=>1
  | 1=>2
  | 2=>4
  | 3=>8
  | 4=>16
  | _=>32
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val+shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val=true∧(sig i r).val=r.val∧(decide (shM i ≤ r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i+r.val)=false) ∨
  ((keM i).testBit r.val=false∧shM i ≤ r.val∧(sig i r).val=r.val - shM i∧(hiM i).testBit (r.val - shM i)=true∧(loM i).testBit (shM i+r.val)=false) ∨
  ((keM i).testBit r.val=false∧(sig i r).val=shM i+r.val∧(decide (shM i ≤ r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i+r.val)=true)
theorem swap_facts : ∀ (i : Fin 6) (r : Row),swapFacts i.val r∧sig i.val (sig i.val r)=r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 6) (v : Nat) : W (swapN i v)=rename (sig i) (W v) := by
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
theorem permN_ok (l : List Nat) (hl : l.all (fun i=>Nat.blt i 6)=true) :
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
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i=>Nat.blt i 6)&&Nat.beq (permN l T) T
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
  | [x]=>Nat.blt x (2^128)
  | x::y::l=>Nat.blt x y&&asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l=true) : l.Pairwise (· < ·)∧∀ x∈l,x < 2^128 := by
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
      have sub : ∀ y∈kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb,y < 2^128 := by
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
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
L [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xffff0000ffff0000,dup64 0xaa00aa00aa00aa,dup64 0xfff0f0f0fff0f0f0,dup64 0xffffffff00000000]) (
L [dup64 0xff00ff00cc00cc00,dup64 0xffff0000cccc0000,mk128 0xeeeeeeeeeeeeeeee 0xaaaaaaaaaaaaaaaa,mk128 0xfcfcfcfcfcfcfcfc 0xf0f0f0f0f0f0f0f0,mk128 0xffffccccffffcccc 0xffff0000ffff0000,mk128 0xffffffffcccccccc 0xffffffff00000000,mk128 0xaaaaaaaaaaaaaaaa 0x8888888888888888,mk128 0xf0f0f0f0f0f0f0f0 0xc0c0c0c0c0c0c0c0])) (
L [dup64 0xfafaf0f0f8f8f0f0,mk128 0xffffffffffffffff 0xaaaa000088880000,mk128 0xfafafafaf8f8f8f8 0xf0f0f0f0f0f0f0f0,mk128 0xffff0000ffff0000 0xaaaa000088880000,dup64 0xfafaaaaaf8f88888,mk128 0xfafafafaf8f8f8f8 0xaaaaaaaa88888888,mk128 0xaaaaaaaaaaaaaaaa 0xa0a0a0a0a0a0a0a0,mk128 0xffffaaaaffffaaaa 0xaaaaaaaaaaaaaaaa])) (N (N (
L [dup64 0xfafa0000fafa,dup64 0xfafafafa,dup64 0x5050505050505050,dup64 0xfaf0faf0faf0faf0,dup64 0x50f050f050f050f0,dup64 0xf5f0f5f0f5f0f5f0,dup64 0xa0f0a0f0a0f0a0f0,dup64 0xfafaf0f0fafaf0f0]) (
L [mk128 0xffff0000ffff0000 0xffff000000000000,mk128 0xcccccccccccccccc 0,mk128 0xffffffffffffffff 0xcccccccccccccccc,dup64 0xfff0fff0fff0fff0,dup64 0xffffffffff00ff00,mk128 0xffffffffffffffff 0xff00ff00ff00ff00,dup64 0xffff000000000000,mk128 0xffffffff00000000 0])) (
L [dup64 0xfafaaaaafafaaaaa,dup64 0xfffffffff0f00000,mk128 0xfafafafafafafafa 0xaaaaaaaaaaaaaaaa,dup64 0xaaaa000088880000,mk128 0xaaaaaaaa88888888 0,mk128 0xffffffffffffffff 0xaaaaaaaa88888888,dup64 0xfffffffff000f000,dup64 0xfa00aa00fa00aa00]))) (N (N (N (
L [dup64 0x3333000033330000,dup64 0xffffff00ffffff00,dup64 0xff000000ff00,dup64 0xa0a0a0a0a0a0a0a0,dup64 0xa0a0a0a0a0a0a0a,dup64 0xfcfcfcfcfcfcfcfc,dup64 0x3030303030303030,dup64 0xffccffcc00000000]) (
L [dup64 0xcccccc00cccccc00,dup64 0xf0f0f000f0f0f000,dup64 0xffaaffaaaaaaaaaa,dup64 0xffffff00ffff0000,dup64 0xaaaaaaaaaa00aa00,dup64 0xcccccccccc00cc00,dup64 0xf0f0f0f0f000f000,dup64 0xffff0000ff000000])) (
L [dup64 0xccccc8c8ccccc8c8,dup64 0xff00fa00ff00fa00,dup64 0xccccccccc8c8c8c8,dup64 0xff00ff00fa00fa00,dup64 0xffff0000fafa0000,mk128 0xfafafafafafafafa 0xfafa0000fafa0000,dup64 0xf0c0f0c0f0c0f0c0,dup64 0xffcc0000ffcc0000])) (N (
L [dup64 0xf0f03030f0f03030,dup64 0xaaa0aaa0aaa0aaa,dup64 0xa0aaa0aaa0aaa0aa,dup64 0xa0aaaaa0a0aaaaa,dup64 0xaaaaa0a0aaaaa0a0,dup64 0xaaaa0a0aaaaa0a0a,dup64 0xa0a0aaaaa0a0aaaa,dup64 0xaaaaaaaaa0a0a0a0]) (
L [dup64 0xffffffffaaaa0000,dup64 0xcccc8888cccc8888,dup64 0xffffffffffffaaaa,dup64 0xffffaaaaffff0000,dup64 0xff00ff00aa00aa00,dup64 0xffff0000aaaa0000,mk128 0xffffffffaaaaaaaa 0xffffffff00000000,mk128 0xcccccccccccccccc 0x8888888888888888])))) (N (N (N (N (
L [dup64 0xff000000ff0000,dup64 0xaaaa0000aaaa0000,dup64 0x5555000055550000,dup64 0xeeeeaaaaeeeeaaaa,dup64 0xaaaa8888aaaa8888,dup64 0xffaaaaaaffaaaaaa,dup64 0xaaaaaa00aaaaaa00,dup64 0x8888888888888888]) (
L [dup64 0xfcfcccccfcfccccc,dup64 0xf0f0f0f000000000,dup64 0xccccc0c0ccccc0c0,dup64 0xff00f000ff00f000,dup64 0xfffff0f000000000,dup64 0xfffffffffffff0f0,dup64 0xfafafafaaaaaaaaa,dup64 0xfffff0f0ffff0000])) (
L [dup64 0xf8f8f0f0f8f8f0f0,dup64 0xffffffff88880000,dup64 0xffffffff88888888,dup64 0xf8f88888f8f88888,mk128 0xf8f8f8f8f8f8f8f8 0x8888888888888888,dup64 0xe0e0e0e0e0e0e0e0,dup64 0xeeeeeeee00000000,dup64 0xeeeee0e0eeeee0e0])) (N (
L [dup64 0xf0f05050f0f05050,dup64 0xf0f00000f0f00000,dup64 0xf5f5f0f0f5f5f0f0,dup64 0xa0a0f0f0a0a0f0f0,dup64 0xf0f0f0f0a0a0a0a0,dup64 0xf0f0f0f0a0a0a0a,dup64 0xf0f0f0f0fafafafa,dup64 0xf0f0f0f050505050]) (
L [mk128 0xfafafafafafafafa 0xfafaf0f0fafaf0f0,dup64 0x8080808080808080,dup64 0x8800880088008800,dup64 0x8888000088880000,dup64 0xaaaaaaaa00000000,dup64 0xa000a000a000a000,dup64 0xa0a00000a0a00000,dup64 0xffffa0a0ffffa0a0]))) (N (N (N (
L [mk128 0xffffffffffffffff 0,dup64 0xaaaaffffa0a0f0f0,dup64 0xf0ff0f00f0ff0f0,dup64 0xf8f8f8f8f8f8f8f8,dup64 0x7070707070707070,dup64 0xfffff0f0fffff0f0,dup64 0xf0f00000f0f0000,dup64 0xf4f4f4f4f4f4f4f4]) (
L [dup64 0xffffaaaaaaaaaaaa,dup64 0xfffff0f0f0f0f0f0,dup64 0xcccccccccccc0000,dup64 0xff00ff00ff000000,mk128 0xfffff0f0fffff0f0 0xf0f0f0f0f0f0f0f0,mk128 0xffffffffffff0000 0xffffffff00000000,mk128 0xcccccccccccccccc 0xcccc0000cccc0000,mk128 0xf0f0f0f0f0f0f0f0 0xf0f00000f0f00000])) (
L [dup64 0xff00ff00ff00aa00,dup64 0xfafafafaf0f0f0f0,dup64 0xfafaaaaaf0f00000,mk128 0xfafafafaf0f0f0f0 0xaaaaaaaa00000000,dup64 0xcccccccc88888888,mk128 0xffffffffffffffff 0xffff0000ffff0000,dup64 0xfffff0f0aaaaa0a0,mk128 0xfafafafafafafafa 0xf0f0f0f0f0f0f0f0])) (N (
L [dup64 0xaaaaaaaa,dup64 0xf000f000f000f000,dup64 0xf0f0f0f0,dup64 0xff00ff00,dup64 0xffffffffffff0000,dup64 0xffff0000,dup64 0xeecceeccaa00aa00,mk128 0xf0f0f0f0f0f0f0f0 0]) (
L [dup64 0xfcfc0000fcfc0000,dup64 0xeeaaeeaaeeaaeeaa,dup64 0xfcf0fcf0fcf0fcf0,dup64 0xcc000000cc000000,dup64 0xffffcc00ffffcc00,dup64 0xffffffffcc00cc00,dup64 0xaa88aa88aa88aa88,dup64 0xffccff00ffccff00]))))) (N (N (N (N (N (
L [dup64 0xffff8888ffff8888,dup64 0xeeee0000eeee0000,dup64 0x4444444444444444,dup64 0xffffccccffffcccc,dup64 0xcccc0000cccc,dup64 0xffffaa00ffffaa00,dup64 0xffaa0000ffaa0000,dup64 0xff000000ff000000]) (
L [mk128 0xff00ff00ff00ff00 0xcc00cc00cc00cc00,mk128 0xffff0000ffff0000 0xcccc0000cccc0000,dup64 0xfaaafaaafaaafaaa,dup64 0xf0000000f0000000,dup64 0xfffff000fffff000,dup64 0xaaa0aaa0aaa0aaa0,dup64 0xccc0ccc0ccc0ccc0,dup64 0xfff00000fff00000])) (
L [mk128 0xaaaaaaaa88888888 0xaaaa000088880000,dup64 0xffffffffcccccccc,mk128 0xffff0000ffff0000 0,mk128 0xffffffffcccccccc 0xffff0000cccc0000,mk128 0xffffaaaaf0f0a0a0 0xaaaaaaaaa0a0a0a0,mk128 0xf8f8f8f8f8f8f8f8 0xf8f8f0f0f8f8f0f0,mk128 0xffffffffffffffff 0xf0f0f0f0f0f0f0f0,dup64 0xffffffff88008800])) (N (N (
L [dup64 0x5050f0f05050f0f0,dup64 0xcccccccc,dup64 0xf0f00000f0f0,dup64 0xfffffffff0f0f0f0,dup64 0xf0f0a0a0f0f0a0a0,dup64 0xf0f0a0a0f0f0a0a,dup64 0xff00aa00ff00aa00,dup64 0xf0f0fafaf0f0fafa]) (
L [mk128 0xffffffffffffffff 0xffffffff00000000])) (
L [dup64 0xffff0000f0f00000,dup64 0xff00ff00f000f000,mk128 0xfa00fa00fa00fa00 0xaa00aa00aa00aa00,dup64 0xfff0fff0f0f0f0f0,dup64 0xff00ff0000000000,mk128 0xf0f0a0a0f0f0a0a0 0xa0a0a0a0a0a0a0a0,mk128 0xff00aa00ff00aa00 0xaa00aa00aa00aa00,mk128 0x8888888888888888 0x8888000088880000]))) (N (N (N (
L [dup64 0xcc00cc00cc00cc00,dup64 0xffccffccffccffcc,dup64 0xcc00cc00cc00cc,dup64 0xf000f000f000f00,dup64 0xee00ee00ee00ee00,dup64 0xc0c0c0c0c0c0c0c0,dup64 0xc0c0c0c0c0c0c0c,dup64 0x5a5a5a5a5a5a5a5a]) (
L [mk128 0xffaaffaaffaaffaa 0xaaaaaaaaaaaaaaaa,mk128 0xfff0fff0fff0fff0 0xf0f0f0f0f0f0f0f0,mk128 0xffffff00ffffff00 0xffff0000ffff0000,mk128 0xffffffffff00ff00 0xffffffff00000000,mk128 0xaaaaaaaaaaaaaaaa 0xaa00aa00aa00aa00,mk128 0xcccccccccccccccc 0xcc00cc00cc00cc00,mk128 0xf0f0f0f0f0f0f0f0 0xf000f000f000f000,mk128 0xffff0000ffff0000 0xff000000ff000000])) (
L [mk128 0xffccffccffccffcc 0,mk128 0xffffaa00ffffaa00 0xaa00aa00aa00aa00,dup64 0xeaeac0c0eaeac0c0,mk128 0xffffaaaaffffaaaa 0,dup64 0xfcfca8a8fcfca8a8,dup64 0xffffaaaaf0f0a0a0,dup64 0xcccccccccccc8888,dup64 0xf0f0f0f0f0f0a0a0])) (N (
L [dup64 0xaaaaaaaa0a0a0a0a,dup64 0xaaaaaaaaaaaa0000,dup64 0xf0f0f0f0f0f00000,dup64 0xf0f0f0f0f0f0000,dup64 0xaaaaaaaa0000aaaa,dup64 0xf0f0f0f0fffff0f0,dup64 0xf0f0f0f00000f0f0,dup64 0xffffffffaaaaaaaa]) (
L [mk128 0xff00ff00ff00ff00 0xaa00aa00aa00aa00,dup64 0xeaeaeaeaeaeaeaea,dup64 0xc000c000c000c000,dup64 0xc0c00000c0c00000,dup64 0xffffc0c0ffffc0c0,dup64 0xffffffffc0c0c0c0,mk128 0xffffffffffffffff 0xc0c0c0c0c0c0c0c0,dup64 0xfc00fc00fc00fc00])))) (N (N (N (N (
L [dup64 0xeeeeeeeeeeeeeeee,dup64 0x2222222222222222,dup64 0xaa00aa00aa00aa00,dup64 0xffaaffaaffaaffaa,dup64 0x5500550055005500,dup64 0xffffaaaaffffaaaa,dup64 0xaaaa0000aaaa,dup64 0xcccc0000cccc0000]) (
L [dup64 0xccccccccc0c0c0c0,mk128 0xfffffffff0f0f0f0 0,mk128 0xfffff0f0fffff0f0 0xffff0000ffff0000,mk128 0xfffffffff0f0f0f0 0xffffffff00000000,mk128 0xcccccccccccccccc 0xc0c0c0c0c0c0c0c0,mk128 0xff00ff00ff00ff00 0xf000f000f000f000,mk128 0xffff0000ffff0000 0xf0f00000f0f00000,dup64 0xffffffffff000000])) (
L [mk128 0xeeeeeeeeeeeeeeee 0xe0e0e0e0e0e0e0e0,dup64 0xffffa000ffffa000,dup64 0xffffffffa000a000,dup64 0xffffffffa0a00000,dup64 0xececececa0a0a0a0,mk128 0xffffa0a0ffffa0a0 0xa0a0a0a0a0a0a0a0,dup64 0xfafafafa00000000,mk128 0xfafafafafafafafa 0])) (N (
L [dup64 0x2a2a2a2a2a2a2a2a,dup64 0xa2a2a2a2a2a2a2a2,dup64 0x2222aaaa2222aaaa,dup64 0xfcfcf0f0fcfcf0f0,dup64 0x3030f0f03030f0f0,dup64 0x3300ff003300ff00,dup64 0xaaaa2222aaaa2222,dup64 0xf0f0fcfcf0f0fcfc]) (
L [dup64 0xffffffffa0a0a0a0,dup64 0xfffffafafffffafa,dup64 0xfffffffffafafafa,dup64 0xaa000000aa000000,dup64 0xffffffffaa00aa00,mk128 0xff00ff00ff00ff00 0,dup64 0xcc88cc88cc88cc88,dup64 0xf0a0f0a0f0a0f0a0]))) (N (N (N (
L [dup64 0xb0b0b0b0b0b0b0b0,dup64 0xbb00bb00bb00bb00,mk128 0xffffffffffffffff 0xa0a0a0a0a0a0a0a0,mk128 0x5f5f5f5f5f5f5f5f 0,dup64 0xfafafafafafafafa,dup64 0xc8c8c8c8c8c8c8c8,dup64 0xfa00fa00fa00fa00,dup64 0xfafa0000fafa0000]) (
L [mk128 0xff00ff00ff00ff00 0xff000000ff000000,mk128 0xffffffffaaaaaaaa 0xaaaaaaaaaaaaaaaa,mk128 0xfffffffff0f0f0f0 0xf0f0f0f0f0f0f0f0,mk128 0xffffffffffff0000 0xffff0000ffff0000,mk128 0xaaaaaaaaaaaaaaaa 0xaaaaaaaa00000000,mk128 0xcccccccccccccccc 0xcccccccc00000000,mk128 0xf0f0f0f0f0f0f0f0 0xf0f0f0f000000000,mk128 0xff00ff00ff00ff00 0xff00ff0000000000])) (
L [mk128 0xffffaaaaffffaaaa 0xffff0000ffff0000,mk128 0xaaaaaaaaaaaaaaaa 0,mk128 0xeaeaeaeaeaeaeaea 0xc0c0c0c0c0c0c0c0,mk128 0xf0f0f0f0f0f0f0f0 0xa0a0a0a0a0a0a0a0,mk128 0xfcfcfcfcfcfcfcfc 0xa8a8a8a8a8a8a8a8,mk128 0xffffffffffffffff 0xaaaaaaaaaaaaaaaa,mk128 0xfffffffff0f0f0f0 0xaaaaaaaaa0a0a0a0,dup64 0xe0e0e0e0a0a0a0a0])) (N (
L [dup64 0xaaaaaaaa88888888,mk128 0xffffffffffffffff 0xaaaa0000aaaa0000,mk128 0xffffccccffff0000 0xcccccccc00000000,mk128 0xffff0000ffff0000 0xaaaa0000aaaa0000,dup64 0xa8a8a8a8a8a8a8a8,mk128 0xaaaaaaaaaaaaaaaa 0xaaaa0000aaaa0000,dup64 0xcccccccc00000000,mk128 0xfafa0000fafa0000 0xaaaa0000aaaa0000]) (
L [dup64 0xffffffffcccc0000,dup64 0xf0f0c0c0f0f0c0c0,dup64 0xff00cc00ff00cc00,dup64 0xeeeeeeeeaaaaaaaa,dup64 0xfcfcfcfcf0f0f0f0,dup64 0xffccffccff00ff00,dup64 0xffffccccffff0000,dup64 0xf0f0f0f0c0c0c0c0])))))
def swAt (i : Nat) : Nat := swT.get 0 i

def s39_T : Nat := dup64 0xfeeefaeafeeefaea
def s39_R : List Nat := [0, 1, 2, 3, 4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s39_Y : ∀ i < 0, SliceN true s39_R s39_T (s39_zAt i) := by omega
def s39_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s39_cutAt (i : Nat) : CutV := mkCutF true s39_zAt (s39_cAt i)
def s39_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s39_kcAt (_ : Nat) : List Nat := []
def s39_permAt (_ : Nat) : List Nat := []
def s39_t : FTabs := ⟨0, s39_cutAt, [(6,64),(1,2),(12,4096),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s39_kwAt, 0, s39_kcAt, 0, s39_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s39_W : FTabsP true s39_R s39_T s39_t :=
  ⟨cutsGoodF s39_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s39_T (s39_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s39_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s39_T (s39_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s39_st3 (_ : Nat) : List Nat := []
theorem s39_I3 : LevelNF true s39_T 3 0 s39_st3 := by intro j hj; omega
def s39_stT4 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s39_st4 (i : Nat) : List Nat := getW swAt (s39_stT4.get (0,0) i)
def s39_hT4 : BTree (List Nat) := 
L [[]]
def s39_h4 (i : Nat) : List Nat := s39_hT4.get [] i
def s39_k4 (j : Nat) : Bool := stOKF true s39_T s39_t 3 0 s39_st3 (s39_st4 j) (s39_h4 j)
set_option maxHeartbeats 0 in
theorem s39_C4 : sp s39_k4 1 0 := D (by decide +kernel)
theorem s39_I4 : LevelNF true s39_T 4 1 s39_st4 := levelStepF s39_B s39_W s39_I3 s39_C4
theorem s39_L : LowN true s39_R s39_T 5 := lowSearchF s39_B s39_I4 (by omega) (by decide +kernel)

def s36_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s36_R : List Nat := [0, 1, 2, 3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 0, SliceN true s36_R s36_T (s36_zAt i) := by omega
def s36_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
def s36_kwT : BTree KwD := 
L [(14,1,10,5,6,9),(14,1,12,3,6,9),(14,1,12,3,10,5),(9,6,8,7,1,14),(5,10,4,11,1,14),(3,12,2,13,1,14)]
def s36_kwAt (i : Nat) : KwD := s36_kwT.get (0,0,0,0,0,0) i
def s36_kcAt (_ : Nat) : List Nat := []
def s36_permAt (_ : Nat) : List Nat := []
def s36_t : FTabs := ⟨0, s36_cutAt, [(3,8),(14,16384),(5,32),(9,512)], 6, s36_kwAt, 0, s36_kcAt, 0, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s36_kcAt j).all (fun e => Nat.blt e 6)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s36_st4 (_ : Nat) : List Nat := []
theorem s36_I4 : LevelNF true s36_T 4 0 s36_st4 := by intro j hj; omega
def s36_stT5 : BTree (Nat × Nat) := 
L [(0x4003002001,0)]
def s36_st5 (i : Nat) : List Nat := getW swAt (s36_stT5.get (0,0) i)
def s36_hT5 : BTree (List Nat) := 
L [[0,0xfa400403e8800,0xfa800c03e9802,0xfac01403ea804]]
def s36_h5 (i : Nat) : List Nat := s36_hT5.get [] i
def s36_k5 (j : Nat) : Bool := stOKF true s36_T s36_t 4 0 s36_st4 (s36_st5 j) (s36_h5 j)
set_option maxHeartbeats 0 in
theorem s36_C5 : sp s36_k5 1 0 := D (by decide +kernel)
theorem s36_I5 : LevelNF true s36_T 5 1 s36_st5 := levelStepF s36_B s36_W s36_I4 s36_C5
theorem s36_L : LowN true s36_R s36_T 6 := lowSearchF s36_B s36_I5 (by omega) (by decide +kernel)

def s35_T : Nat := dup64 0xeaa8c888eaa8c888
def s35_R : List Nat := [0, 1, 2, 3, 4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xffff0000ffff0000,6,[0, 1, 2, 3]) := ms (w:=16) s35_B s36_B s36_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s35_Y : ∀ i < 1, SliceN true s35_R s35_T (s35_zAt i) := by
  intro i hi; interval_cases i
  · exact s35_S0
def s35_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s35_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s35_cT.get (0,[]) i
def s35_cutAt (i : Nat) : CutV := mkCutF true s35_zAt (s35_cAt i)
def s35_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s35_kcAt (_ : Nat) : List Nat := []
def s35_permAt (_ : Nat) : List Nat := []
def s35_t : FTabs := ⟨1, s35_cutAt, [(3,8),(14,16384),(21,2097152),(25,33554432),(7,128),(11,2048),(19,524288)], 0, s35_kwAt, 0, s35_kcAt, 0, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s35_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s35_st5 (_ : Nat) : List Nat := []
theorem s35_I5 : LevelNF true s35_T 5 0 s35_st5 := by intro j hj; omega
def s35_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s35_st6 (i : Nat) : List Nat := getW swAt (s35_stT6.get (0,0) i)
def s35_hT6 : BTree (List Nat) := 
L [[1]]
def s35_h6 (i : Nat) : List Nat := s35_hT6.get [] i
def s35_k6 (j : Nat) : Bool := stOKF true s35_T s35_t 5 0 s35_st5 (s35_st6 j) (s35_h6 j)
set_option maxHeartbeats 0 in
theorem s35_C6 : sp s35_k6 1 0 := D (by decide +kernel)
theorem s35_I6 : LevelNF true s35_T 6 1 s35_st6 := levelStepF s35_B s35_W s35_I5 s35_C6
theorem s35_L : LowN true s35_R s35_T 7 := lowSearchF s35_B s35_I6 (by omega) (by decide +kernel)

def s41_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s41_R : List Nat := [0, 1, 2, 3, 4]
def s41_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
def s41_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s41_Y : ∀ i < 0, SliceN true s41_R s41_T (s41_zAt i) := by omega
def s41_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s41_cutAt (i : Nat) : CutV := mkCutF true s41_zAt (s41_cAt i)
def s41_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s41_kcAt (_ : Nat) : List Nat := []
def s41_permAt (_ : Nat) : List Nat := []
def s41_t : FTabs := ⟨0, s41_cutAt, [(6,64),(13,8192),(19,524288),(7,128)], 0, s41_kwAt, 0, s41_kcAt, 0, s41_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s41_W : FTabsP true s41_R s41_T s41_t :=
  ⟨cutsGoodF s41_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s41_T (s41_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s41_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s41_T (s41_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s41_st3 (_ : Nat) : List Nat := []
theorem s41_I3 : LevelNF true s41_T 3 0 s41_st3 := by intro j hj; omega
def s41_stT4 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s41_st4 (i : Nat) : List Nat := getW swAt (s41_stT4.get (0,0) i)
def s41_hT4 : BTree (List Nat) := 
L [[]]
def s41_h4 (i : Nat) : List Nat := s41_hT4.get [] i
def s41_k4 (j : Nat) : Bool := stOKF true s41_T s41_t 3 0 s41_st3 (s41_st4 j) (s41_h4 j)
set_option maxHeartbeats 0 in
theorem s41_C4 : sp s41_k4 1 0 := D (by decide +kernel)
theorem s41_I4 : LevelNF true s41_T 4 1 s41_st4 := levelStepF s41_B s41_W s41_I3 s41_C4
theorem s41_L : LowN true s41_R s41_T 5 := lowSearchF s41_B s41_I4 (by omega) (by decide +kernel)

def s26_T : Nat := dup64 0xeac8eac0eac8eac0
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 0, SliceN true s26_R s26_T (s26_zAt i) := by omega
def s26_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
def s26_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s26_kcAt (_ : Nat) : List Nat := []
def s26_permAt (_ : Nat) : List Nat := []
def s26_t : FTabs := ⟨0, s26_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s26_kwAt, 0, s26_kcAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s26_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st3 (_ : Nat) : List Nat := []
theorem s26_I3 : LevelNF true s26_T 3 0 s26_st3 := by intro j hj; omega
def s26_stT4 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s26_st4 (i : Nat) : List Nat := getW swAt (s26_stT4.get (0,0) i)
def s26_hT4 : BTree (List Nat) := 
L [[]]
def s26_h4 (i : Nat) : List Nat := s26_hT4.get [] i
def s26_k4 (j : Nat) : Bool := stOKF true s26_T s26_t 3 0 s26_st3 (s26_st4 j) (s26_h4 j)
set_option maxHeartbeats 0 in
theorem s26_C4 : sp s26_k4 1 0 := D (by decide +kernel)
theorem s26_I4 : LevelNF true s26_T 4 1 s26_st4 := levelStepF s26_B s26_W s26_I3 s26_C4
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchF s26_B s26_I4 (by omega) (by decide +kernel)

def s3_T : Nat := dup64 0xeac8eac8eac8eac8
def s3_R : List Nat := [0, 1, 2, 3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s3_Y : ∀ i < 0, SliceN true s3_R s3_T (s3_zAt i) := by omega
def s3_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s3_cutAt (i : Nat) : CutV := mkCutF true s3_zAt (s3_cAt i)
def s3_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s3_kcAt (_ : Nat) : List Nat := []
def s3_permAt (_ : Nat) : List Nat := []
def s3_t : FTabs := ⟨0, s3_cutAt, [(3,8),(6,64),(9,512)], 0, s3_kwAt, 0, s3_kcAt, 0, s3_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_W : FTabsP true s3_R s3_T s3_t :=
  ⟨cutsGoodF s3_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s3_T (s3_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s3_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s3_T (s3_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s3_st2 (_ : Nat) : List Nat := []
theorem s3_I2 : LevelNF true s3_T 2 0 s3_st2 := by intro j hj; omega
def s3_stT3 : BTree (Nat × Nat) := 
L [(0x4003002001,0)]
def s3_st3 (i : Nat) : List Nat := getW swAt (s3_stT3.get (0,0) i)
def s3_hT3 : BTree (List Nat) := 
L [[]]
def s3_h3 (i : Nat) : List Nat := s3_hT3.get [] i
def s3_k3 (j : Nat) : Bool := stOKF true s3_T s3_t 2 0 s3_st2 (s3_st3 j) (s3_h3 j)
set_option maxHeartbeats 0 in
theorem s3_C3 : sp s3_k3 1 0 := D (by decide +kernel)
theorem s3_I3 : LevelNF true s3_T 3 1 s3_st3 := levelStepF s3_B s3_W s3_I2 s3_C3
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchF s3_B s3_I3 (by omega) (by decide +kernel)

def s42_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s42_R : List Nat := [0, 1, 2, 3, 4]
def s42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_S0 : SliceN true s42_R s42_T (dup64 0xf0f0f0f0f0f0f0f,4,[0, 3, 1, 4]) := ms (w:=0) s42_B s3_B s3_L (by decide +kernel)
def s42_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,4,[0,3,1,4])
  | _ => (0,0,[])
theorem s42_Y : ∀ i < 1, SliceN true s42_R s42_T (s42_zAt i) := by
  intro i hi; interval_cases i
  · exact s42_S0
def s42_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s42_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s42_cT.get (0,[]) i
def s42_cutAt (i : Nat) : CutV := mkCutF true s42_zAt (s42_cAt i)
def s42_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s42_kcAt (_ : Nat) : List Nat := []
def s42_permAt (_ : Nat) : List Nat := []
def s42_t : FTabs := ⟨1, s42_cutAt, [(5,32),(6,64),(9,512),(17,131072),(10,1024)], 0, s42_kwAt, 0, s42_kcAt, 0, s42_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s42_W : FTabsP true s42_R s42_T s42_t :=
  ⟨cutsGoodF s42_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s42_T (s42_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s42_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s42_T (s42_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s42_st3 (_ : Nat) : List Nat := []
theorem s42_I3 : LevelNF true s42_T 3 0 s42_st3 := by intro j hj; omega
def s42_stT4 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s42_st4 (i : Nat) : List Nat := getW swAt (s42_stT4.get (0,0) i)
def s42_hT4 : BTree (List Nat) := 
L [[1]]
def s42_h4 (i : Nat) : List Nat := s42_hT4.get [] i
def s42_k4 (j : Nat) : Bool := stOKF true s42_T s42_t 3 0 s42_st3 (s42_st4 j) (s42_h4 j)
set_option maxHeartbeats 0 in
theorem s42_C4 : sp s42_k4 1 0 := D (by decide +kernel)
theorem s42_I4 : LevelNF true s42_T 4 1 s42_st4 := levelStepF s42_B s42_W s42_I3 s42_C4
theorem s42_L : LowN true s42_R s42_T 5 := lowSearchF s42_B s42_I4 (by omega) (by decide +kernel)

def s32_T : Nat := dup64 0xeee0eac0eee0eac0
def s32_R : List Nat := [0, 1, 2, 3, 4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 0, SliceN true s32_R s32_T (s32_zAt i) := by omega
def s32_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
def s32_kwT : BTree KwD := 
L [(21,10,17,14,5,26),(26,5,24,7,18,13),(21,10,20,11,5,26),(21,10,20,11,17,14)]
def s32_kwAt (i : Nat) : KwD := s32_kwT.get (0,0,0,0,0,0) i
def s32_kcAt (_ : Nat) : List Nat := []
def s32_permAt (_ : Nat) : List Nat := []
def s32_t : FTabs := ⟨0, s32_cutAt, [(6,64),(9,512),(21,2097152),(26,67108864),(7,128),(11,2048),(13,8192),(14,16384),(22,4194304),(25,33554432)], 4, s32_kwAt, 0, s32_kcAt, 0, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 4 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s32_kcAt j).all (fun e => Nat.blt e 4)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s32_st5 (_ : Nat) : List Nat := []
theorem s32_I5 : LevelNF true s32_T 5 0 s32_st5 := by intro j hj; omega
def s32_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s32_st6 (i : Nat) : List Nat := getW swAt (s32_stT6.get (0,0) i)
def s32_hT6 : BTree (List Nat) := 
L [[0,0xfa400403e8800,0xfa400c03e8802,0xfa201403e9804,0xfa601c03ea006,0xfa802403e9008]]
def s32_h6 (i : Nat) : List Nat := s32_hT6.get [] i
def s32_k6 (j : Nat) : Bool := stOKF true s32_T s32_t 5 0 s32_st5 (s32_st6 j) (s32_h6 j)
set_option maxHeartbeats 0 in
theorem s32_C6 : sp s32_k6 1 0 := D (by decide +kernel)
theorem s32_I6 : LevelNF true s32_T 6 1 s32_st6 := levelStepF s32_B s32_W s32_I5 s32_C6
theorem s32_L : LowN true s32_R s32_T 7 := lowSearchF s32_B s32_I6 (by omega) (by decide +kernel)

def s43_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s43_R : List Nat := [0, 1, 2, 3, 4]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
theorem s43_S0 : SliceN true s43_R s43_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := ms (w:=0) s43_B s36_B s36_L (by decide +kernel)
def s43_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | _ => (0,0,[])
theorem s43_Y : ∀ i < 1, SliceN true s43_R s43_T (s43_zAt i) := by
  intro i hi; interval_cases i
  · exact s43_S0
def s43_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s43_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s43_cT.get (0,[]) i
def s43_cutAt (i : Nat) : CutV := mkCutF true s43_zAt (s43_cAt i)
def s43_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s43_kcAt (_ : Nat) : List Nat := []
def s43_permAt (_ : Nat) : List Nat := []
def s43_t : FTabs := ⟨1, s43_cutAt, [(3,8),(6,64),(9,512),(17,131072),(26,67108864),(13,8192),(14,16384),(22,4194304),(21,2097152)], 0, s43_kwAt, 0, s43_kcAt, 0, s43_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_W : FTabsP true s43_R s43_T s43_t :=
  ⟨cutsGoodF s43_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s43_T (s43_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s43_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s43_T (s43_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s43_st5 (_ : Nat) : List Nat := []
theorem s43_I5 : LevelNF true s43_T 5 0 s43_st5 := by intro j hj; omega
def s43_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s43_st6 (i : Nat) : List Nat := getW swAt (s43_stT6.get (0,0) i)
def s43_hT6 : BTree (List Nat) := 
L [[1]]
def s43_h6 (i : Nat) : List Nat := s43_hT6.get [] i
def s43_k6 (j : Nat) : Bool := stOKF true s43_T s43_t 5 0 s43_st5 (s43_st6 j) (s43_h6 j)
set_option maxHeartbeats 0 in
theorem s43_C6 : sp s43_k6 1 0 := D (by decide +kernel)
theorem s43_I6 : LevelNF true s43_T 6 1 s43_st6 := levelStepF s43_B s43_W s43_I5 s43_C6
theorem s43_L : LowN true s43_R s43_T 7 := lowSearchF s43_B s43_I6 (by omega) (by decide +kernel)

def s38_T : Nat := dup64 0xeeeaeac8eee0eac0
def s38_R : List Nat := [0, 1, 2, 3, 4, 5]
def s38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_S0 : SliceN true s38_R s38_T (dup64 0xcccccccccccccccc,5,[2, 0, 3, 4, 5]) := ms (w:=2) s38_B s39_B s39_L (by decide +kernel)
theorem s38_S1 : SliceN true s38_R s38_T (dup64 0xf0f0f0f0f0f0f0f,7,[0, 3, 1, 4, 5]) := ms (w:=0) s38_B s35_B s35_L (by decide +kernel)
theorem s38_S2 : SliceN true s38_R s38_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := ms (w:=0) s38_B s41_B s41_L (by decide +kernel)
theorem s38_S3 : SliceN true s38_R s38_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3, 5]) := ms (w:=0) s38_B s26_B s26_L (by decide +kernel)
theorem s38_S4 : SliceN true s38_R s38_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := ms (w:=16) s38_B s42_B s42_L (by decide +kernel)
theorem s38_S5 : SliceN true s38_R s38_T (dup64 0xffffffff,7,[0, 1, 2, 3, 4]) := ms (w:=0) s38_B s32_B s32_L (by decide +kernel)
theorem s38_S6 : SliceN true s38_R s38_T (dup64 0xffffffff00000000,7,[0, 1, 2, 3, 4]) := ms (w:=32) s38_B s43_B s43_L (by decide +kernel)
theorem s38_S7 : SliceN true s38_R s38_T (dup64 0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := ms (w:=2) s38_B s3_B s3_L (by decide +kernel)
theorem s38_S8 : SliceN true s38_R s38_T (dup64 0xffff00000000,4,[0, 1, 2, 3]) := ms (w:=32) s38_B s3_B s3_L (by decide +kernel)
theorem s38_S9 : SliceN true s38_R s38_T (dup64 0xff00ff00000000,4,[0, 1, 2, 4]) := ms (w:=32) s38_B s3_B s3_L (by decide +kernel)
theorem s38_S10 : SliceN true s38_R s38_T (dup64 0xf0f00000f0f0000,4,[0, 3, 1, 5]) := ms (w:=16) s38_B s3_B s3_L (by decide +kernel)
theorem s38_S11 : SliceN true s38_R s38_T (dup64 0xff000000ff0000,4,[0, 2, 1, 5]) := ms (w:=16) s38_B s3_B s3_L (by decide +kernel)
def s38_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,5,[2,0,3,4,5])
  | 1 => (dup64 0xf0f0f0f0f0f0f0f,7,[0,3,1,4,5])
  | 2 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4,5])
  | 3 => (dup64 0xffff0000ffff,5,[0,1,2,3,5])
  | 4 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 5 => (dup64 0xffffffff,7,[0,1,2,3,4])
  | 6 => (dup64 0xffffffff00000000,7,[0,1,2,3,4])
  | 7 => (dup64 0xc0c0c0c0c0c0c0c,4,[0,3,4,5])
  | 8 => (dup64 0xffff00000000,4,[0,1,2,3])
  | 9 => (dup64 0xff00ff00000000,4,[0,1,2,4])
  | 10 => (dup64 0xf0f00000f0f0000,4,[0,3,1,5])
  | 11 => (dup64 0xff000000ff0000,4,[0,2,1,5])
  | _ => (0,0,[])
theorem s38_Y : ∀ i < 12, SliceN true s38_R s38_T (s38_zAt i) := by
  intro i hi; interval_cases i
  · exact s38_S0
  · exact s38_S1
  · exact s38_S2
  · exact s38_S3
  · exact s38_S4
  · exact s38_S5
  · exact s38_S6
  · exact s38_S7
  · exact s38_S8
  · exact s38_S9
  · exact s38_S10
  · exact s38_S11
def s38_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (N (
L [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[]),(4,[]),(5,[(0,0,1),(1,5,4)]),(6,[(0,0,1),(1,5,4)])]) (
L [(6,[(2,0,3)]),(1,[(3,0,1)]),(5,[(3,0,3)]),(1,[(0,0,3)]),(5,[(0,0,4)]),(5,[(1,0,4)]),(6,[(1,0,4)]),(5,[(2,0,4)])])) (N (
L [(5,[(2,0,1)]),(6,[(2,0,1)]),(6,[(3,0,1)]),(5,[(3,0,1)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(5,[(0,0,3),(1,5,4)]),(9,[])]) (
L [(5,[(1,1,4)]),(6,[(1,1,4)]),(5,[(2,1,4)]),(6,[(2,1,4)]),(5,[(3,1,4)]),(5,[(0,3,4)]),(1,[(0,1,3)]),(5,[(0,3,4),(1,5,2)])]))) (N (N (
L [(5,[(0,0,1)]),(6,[(0,0,1)]),(1,[(3,0,2)]),(7,[]),(5,[(1,0,1)]),(6,[(1,0,1)]),(5,[(1,0,1),(0,5,4)]),(8,[])]) (
L [(6,[(2,0,4)]),(1,[(3,0,3)]),(5,[(3,0,4)]),(5,[]),(6,[]),(5,[(0,1,4),(1,5,0)]),(5,[(0,1,4)]),(1,[(0,2,3)])])) (N (
L [(10,[]),(5,[(0,0,3)]),(11,[]),(5,[(1,0,3)]),(6,[(1,0,3)]),(1,[(1,0,1)]),(5,[(1,0,3),(0,5,4)]),(5,[(2,0,3)])]) (
L [(5,[(1,3,4),(0,5,0)]),(5,[(1,3,4)]),(6,[(1,3,4)]),(5,[(2,3,4)]),(5,[(3,3,4)])])))
def s38_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s38_cT.get (0,[]) i
def s38_cutAt (i : Nat) : CutV := mkCutF true s38_zAt (s38_cAt i)
def s38_kwT : BTree KwD := N (N (N (
L [(21,10,17,14,5,26),(21,10,5,26,20,11),(35,12,34,13,33,14),(26,5,24,7,10,21),(11,50,10,49,3,58),(21,10,17,14,16,11),(21,10,16,11,5,26),(21,10,5,26,17,14)]) (
L [(21,2,20,11,5,26),(26,5,2,21,18,13),(21,10,20,11,17,14),(21,10,17,14,20,11),(21,10,20,11,1,26),(21,10,1,26,17,14)])) (
L [(35,20,34,21,33,22),(21,10,5,26,20,9),(35,12,33,14,34,13),(9,50,8,51,1,58),(26,5,18,13,24,7),(35,12,34,9,33,14),(26,5,24,7,18,9),(9,50,5,58,12,51)])) (N (
L [(11,50,10,51,3,58),(26,5,18,13,10,21),(9,50,1,58,0,51),(35,4,34,13,33,14),(26,5,16,7,18,13),(21,10,5,26,4,11),(35,4,34,21,33,22),(26,5,8,7,10,21)]) (
L [(21,10,4,11,17,14),(26,5,24,7,18,13),(9,50,1,58,8,49),(21,10,20,11,5,26),(26,5,10,21,24,7),(21,10,5,26,10,21),(21,50,20,35,17,54),(25,50,17,58,24,51)]))
def s38_kwAt (i : Nat) : KwD := s38_kwT.get (0,0,0,0,0,0) i
def s38_kcT : BTree (List Nat) := N (
L [[1,2,3],[5,6,7],[8,9,1],[10,11,12],[13,14,15],[16,3,17],[18,19,20],[21,22,23]]) (
L [[13,24,0],[2,25,26],[18,27,28],[16,25,31],[10,32,33],[34,0,1],[35,36,37]])
def s38_kcAt (i : Nat) : List Nat := s38_kcT.get [] i
def s38_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s38_t : FTabs := ⟨61, s38_cutAt, [(6,64),(9,512),(21,2097152),(35,0x800000000),(26,67108864),(7,128),(49,0x2000000000000),(11,2048),(14,16384),(25,33554432),(22,4194304),(13,8192),(38,0x4000000000),(41,0x20000000000),(58,0x400000000000000),(51,0x8000000000000),(54,0x40000000000000),(57,0x200000000000000)], 38, s38_kwAt, 15, s38_kcAt, 1, s38_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_W : FTabsP true s38_R s38_T s38_t :=
  ⟨cutsGoodF s38_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s38_T (s38_kwAt j)) 38 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s38_kcAt j).all (fun e => Nat.blt e 38)) 15 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s38_T (s38_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s38_st4 (_ : Nat) : List Nat := []
theorem s38_I4 : LevelNF true s38_T 4 0 s38_st4 := by intro j hj; omega
def s38_stT5 : BTree (Nat × Nat) := 
L [(0x5007002001006,8)]
def s38_st5 (i : Nat) : List Nat := getW swAt (s38_stT5.get (0,0) i)
def s38_hT5 : BTree (List Nat) := 
L [[]]
def s38_h5 (i : Nat) : List Nat := s38_hT5.get [] i
def s38_k5 (j : Nat) : Bool := stOKF true s38_T s38_t 4 0 s38_st4 (s38_st5 j) (s38_h5 j)
set_option maxHeartbeats 0 in
theorem s38_C5 : sp s38_k5 1 0 := D (by decide +kernel)
theorem s38_I5 : LevelNF true s38_T 5 1 s38_st5 := levelStepF s38_B s38_W s38_I4 s38_C5
def s38_stT6 : BTree (Nat × Nat) := N (
L [(0x9004003002001,8),(0x400300a002001,8),(0x500400300100b,32780),(0x400300100b00d,32773),(0xe004003002001,8),(0xf004003002001,8),(0x10003002001006,32773),(0x3002001011006,32773)]) (
L [(0x300200101200d,32772),(0x4003002001013,32780),(0x4003014002001,32773),(0x4003002001015,32773),(0x16004003002001,32773),(0x5007004002001,8),(0x4003002001017,32773)])
def s38_st6 (i : Nat) : List Nat := getW swAt (s38_stT6.get (0,0) i)
def s38_hT6 : BTree (List Nat) := N (
L [[0x6008007,4098048],[0xc00500101000f],[],[5],[0x6019004018017],[65567,4098050],[0,61442575],[6]]) (
L [[1,4157952],[0,4158468],[0x800700100402e,4098828],[0x8007006001],[0x8007005004],[0x1003801b005004,61442689],[0x39004001,4099073]])
def s38_h6 (i : Nat) : List Nat := s38_hT6.get [] i
def s38_k6 (j : Nat) : Bool := stOKF true s38_T s38_t 5 1 s38_st5 (s38_st6 j) (s38_h6 j)
set_option maxHeartbeats 0 in
theorem s38_c6_0 : sp s38_k6 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_c6_1 : sp s38_k6 7 8 := D (by decide +kernel)
theorem s38_C6 : sp s38_k6 15 0 := (rs s38_c6_0 s38_c6_1)
theorem s38_I6 : LevelNF true s38_T 6 15 s38_st6 := levelStepF s38_B s38_W s38_I5 s38_C6
def s38_stT7 : BTree (Nat × Nat) := N (N (
L [(0x4003002001018,32773),(0x4003019002001,32773),(0x400300200101a,32773),(0x400300200100b,32773),(0x400300200101b,32773),(0x1c004003002001,32773),(0x4003002001006,32773),(0x400300200101d,32773)]) (
L [(0x4010003002001,32773),(0x5004003002001,32802),(0x4003002001023,32773),(0x4003002001011,32773)])) (
L [(0x4003002001012,32773),(0x5004003002001,32798),(0x400300200101f,32773),(0x4003002001013,32773),(0x4003002020001,32773),(0x5004003002001,32780),(0x400300200100d,32773),(0x4003002001021,32773)])
def s38_st7 (i : Nat) : List Nat := getW swAt (s38_stT7.get (0,0) i)
def s38_hT7 : BTree (List Nat) := N (N (
L [[0x100200100a009003,0x8007006005004,0xfa200c03e8801,0xea6281003e8804,0xfa20181388c04],[0x100b00e00d00c001,0x1007006005004002,0xa008009,0xfa2b2003e8800,0x4e24c2c03eaac9,0xfa2b30138990c,0xea64434138a30c,20491021],[0x100301201100c001,0x7008005006,0xfa2e1803e8803],[0x100200100b014013,0x7006005004,0xfa200c03e8801,0xfa203003e8806,0xea68b343a999cd],[0x1002001015016004,0x100700a008005006,0x1b01801a009,0xfa2f04138b201,0x4e30808138bc01,0x4e230103a9aa04,0xfa2a3003e8808],[0x101e00200401d01c,0x6005015,0xfa202003e8802,0xfa204803e8bcf,0x4e32c483a9b112],[0x1002004021020015,24581,0xfa200c03e8801,0xfa203003e8808,0xea70f483a9b8d2],[0x100101c018022004,0x100a008005006002,0x23009007,0xfa2a2003e8bc1]]) (
L [[0x101003601b005004,0x100a008037002001,36871,0xfa2a083a9e982,0xfe6a1c3a9ba83,61469195],[0x103a005004019006,0x100701b00200103b,8,0xea7e21003e9b83,0xfa622003e8b84,4098057],[0x1001018006019004,0x100900700a008002,20540,0xfa2f0003f29c0,0xfa622403f23c1,4103053],[0x103d00401001b005,0x7008006002001,61457032]])) (
L [[0x1006025010024005,0x7008004002001,0xfa2f04138d201,0xfa600c138dc01,0xea72a3403f2809,4102802],[0x102600501901b006,0x1007004002001027,0xa008009,0xfdee2003f2803,0x4e3844003f2009,20507664],[0x100100501b019006,0x1028007008004002,41,0xfcae2403e8bc1,4161549],[0x100602b02a010005,0x100a008004002001,36871,0xfa200c03f9bc1,0xea7463403f2a89,4102162],[0x100600101002f005,0x7008004030002,0xfa2a003a9d980,0xfa202003f8284,4102162],[0x103101b00c006001,0x1007004002005032,0xa008009,0xea74e0c3a99b80,0xfa2e103a9e084,20511757],[0x100101900501b006,0x1033007008004002,52,0xfa2f0003f29c0,0xea68e1803ea986,61458569],[0x101003500c005001,28680,0xfcaf0003e89c0,0xfde62403e9803,4102802]])
def s38_h7 (i : Nat) : List Nat := s38_hT7.get [] i
def s38_k7 (j : Nat) : Bool := stOKF true s38_T s38_t 6 15 s38_st6 (s38_st7 j) (s38_h7 j)
set_option maxHeartbeats 0 in
theorem s38_c7_0 : sp s38_k7 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_c7_1 : sp s38_k7 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_c7_2 : sp s38_k7 4 16 := D (by decide +kernel)
theorem s38_C7 : sp s38_k7 20 0 := (rs s38_c7_0 (rs s38_c7_1 s38_c7_2))
theorem s38_I7 : LevelNF true s38_T 7 20 s38_st7 := levelStepF s38_B s38_W s38_I6 s38_C7
def s38_stT8 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s38_st8 (i : Nat) : List Nat := getW swAt (s38_stT8.get (0,0) i)
def s38_hT8 : BTree (List Nat) := 
L [[0x2d02c00a009002,0xea645003a98840,0xea68d003a99a40,0xea6c5083a9a842,0xea70d083a9ba42,0xea7450c3a9c843,0xea78d0c3a9da43,0xea7a11c138f006,0xea7e91c3a9f147,0xea821303aa0347,0xea869303aa114c,61481804]]
def s38_h8 (i : Nat) : List Nat := s38_hT8.get [] i
def s38_k8 (j : Nat) : Bool := stOKF true s38_T s38_t 7 20 s38_st7 (s38_st8 j) (s38_h8 j)
set_option maxHeartbeats 0 in
theorem s38_C8 : sp s38_k8 1 0 := D (by decide +kernel)
theorem s38_I8 : LevelNF true s38_T 8 1 s38_st8 := levelStepF s38_B s38_W s38_I7 s38_C8
theorem s38_L : LowN true s38_R s38_T 9 := lowSearchF s38_B s38_I8 (by omega) (by decide +kernel)

def s19_T : Nat := dup64 0xeeeaece8eeeaec00
def s19_R : List Nat := [0, 1, 2, 3, 4, 5]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,1,17),(5,3,35)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (dup64 0xffffffff,7,[0, 1, 3, 4, 2]) := ms (w:=0) s19_B s32_B s32_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,7,[0,1,3,4,2])
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 1, SliceN true s19_R s19_T (s19_zAt i) := by
  intro i hi; interval_cases i
  · exact s19_S0
def s19_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s19_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s19_cT.get (0,[]) i
def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_kcAt (_ : Nat) : List Nat := []
def s19_permAt (_ : Nat) : List Nat := []
def s19_t : FTabs := ⟨1, s19_cutAt, [(10,1024),(13,8192),(17,131072),(35,0x800000000),(22,4194304),(11,2048),(37,0x2000000000),(19,524288),(14,16384),(21,2097152),(25,33554432),(26,67108864),(38,0x4000000000),(42,0x40000000000),(49,0x2000000000000)], 0, s19_kwAt, 0, s19_kcAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s19_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st6 (_ : Nat) : List Nat := []
theorem s19_I6 : LevelNF true s19_T 6 0 s19_st6 := by intro j hj; omega
def s19_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s19_st7 (i : Nat) : List Nat := getW swAt (s19_stT7.get (0,0) i)
def s19_hT7 : BTree (List Nat) := 
L [[1]]
def s19_h7 (i : Nat) : List Nat := s19_hT7.get [] i
def s19_k7 (j : Nat) : Bool := stOKF true s19_T s19_t 6 0 s19_st6 (s19_st7 j) (s19_h7 j)
set_option maxHeartbeats 0 in
theorem s19_C7 : sp s19_k7 1 0 := D (by decide +kernel)
theorem s19_I7 : LevelNF true s19_T 7 1 s19_st7 := levelStepF s19_B s19_W s19_I6 s19_C7
theorem s19_L : LowN true s19_R s19_T 8 := lowSearchF s19_B s19_I7 (by omega) (by decide +kernel)

def s34_T : Nat := dup64 0xa8888880a0808080
def s34_R : List Nat := [0, 1, 2, 3, 4, 5]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,21,29),(4,13,29),(5,11,43)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN true s34_R s34_T (dup64 0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := ms (w:=1) s34_B s35_B s35_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5])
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
def s34_t : FTabs := ⟨1, s34_cutAt, [(7,128),(29,0x20000000),(43,0x80000000000),(51,0x8000000000000),(15,32768),(23,8388608),(39,0x8000000000)], 0, s34_kwAt, 0, s34_kcAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s34_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st6 (_ : Nat) : List Nat := []
theorem s34_I6 : LevelNF true s34_T 6 0 s34_st6 := by intro j hj; omega
def s34_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s34_st7 (i : Nat) : List Nat := getW swAt (s34_stT7.get (0,0) i)
def s34_hT7 : BTree (List Nat) := 
L [[1]]
def s34_h7 (i : Nat) : List Nat := s34_hT7.get [] i
def s34_k7 (j : Nat) : Bool := stOKF true s34_T s34_t 6 0 s34_st6 (s34_st7 j) (s34_h7 j)
set_option maxHeartbeats 0 in
theorem s34_C7 : sp s34_k7 1 0 := D (by decide +kernel)
theorem s34_I7 : LevelNF true s34_T 7 1 s34_st7 := levelStepF s34_B s34_W s34_I6 s34_C7
theorem s34_L : LowN true s34_R s34_T 8 := lowSearchF s34_B s34_I7 (by omega) (by decide +kernel)

def s2_T : Nat := dup64 0xeaaac080eaaac080
def s2_R : List Nat := [0, 1, 2, 3, 4]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (dup64 0xcccccccccccccccc,4,[0, 2, 3, 4]) := ms (w:=2) s2_B s3_B s3_L (by decide +kernel)
def s2_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,4,[0,2,3,4])
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 1, SliceN true s2_R s2_T (s2_zAt i) := by
  intro i hi; interval_cases i
  · exact s2_S0
def s2_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s2_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s2_cT.get (0,[]) i
def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s2_kcAt (_ : Nat) : List Nat := []
def s2_permAt (_ : Nat) : List Nat := []
def s2_t : FTabs := ⟨1, s2_cutAt, [(7,128),(14,16384),(17,131072)], 0, s2_kwAt, 0, s2_kcAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s2_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st3 (_ : Nat) : List Nat := []
theorem s2_I3 : LevelNF true s2_T 3 0 s2_st3 := by intro j hj; omega
def s2_stT4 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s2_st4 (i : Nat) : List Nat := getW swAt (s2_stT4.get (0,0) i)
def s2_hT4 : BTree (List Nat) := 
L [[1]]
def s2_h4 (i : Nat) : List Nat := s2_hT4.get [] i
def s2_k4 (j : Nat) : Bool := stOKF true s2_T s2_t 3 0 s2_st3 (s2_st4 j) (s2_h4 j)
set_option maxHeartbeats 0 in
theorem s2_C4 : sp s2_k4 1 0 := D (by decide +kernel)
theorem s2_I4 : LevelNF true s2_T 4 1 s2_st4 := levelStepF s2_B s2_W s2_I3 s2_C4
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchF s2_B s2_I4 (by omega) (by decide +kernel)

def s48_T : Nat := dup64 0xeeeaeaeaeec0e0c0
def s48_R : List Nat := [0, 1, 2, 3, 4, 5]
def s48_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,9,25),(5,1,33)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_S0 : SliceN true s48_R s48_T (dup64 0xaaaaaaaaaaaaaaaa,5,[5, 2, 3, 4, 1]) := ms (w:=1) s48_B s39_B s39_L (by decide +kernel)
theorem s48_S1 : SliceN true s48_R s48_T (dup64 0xf0f0f0f0f0f0f0f,5,[0, 3, 4, 1, 5]) := ms (w:=0) s48_B s2_B s2_L (by decide +kernel)
theorem s48_S2 : SliceN true s48_R s48_T (dup64 0xff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := ms (w:=8) s48_B s42_B s42_L (by decide +kernel)
def s48_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,5,[5,2,3,4,1])
  | 1 => (dup64 0xf0f0f0f0f0f0f0f,5,[0,3,4,1,5])
  | 2 => (dup64 0xff00ff00ff00ff00,5,[0,1,2,4,5])
  | _ => (0,0,[])
theorem s48_Y : ∀ i < 3, SliceN true s48_R s48_T (s48_zAt i) := by
  intro i hi; interval_cases i
  · exact s48_S0
  · exact s48_S1
  · exact s48_S2
def s48_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[])]
def s48_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s48_cT.get (0,[]) i
def s48_cutAt (i : Nat) : CutV := mkCutF true s48_zAt (s48_cAt i)
def s48_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s48_kcAt (_ : Nat) : List Nat := []
def s48_permAt (_ : Nat) : List Nat := []
def s48_t : FTabs := ⟨3, s48_cutAt, [(6,64),(13,8192),(25,33554432),(33,0x200000000),(26,67108864),(7,128),(22,4194304),(35,0x800000000),(38,0x4000000000),(58,0x400000000000000),(14,16384),(37,0x2000000000),(41,0x20000000000),(49,0x2000000000000)], 0, s48_kwAt, 0, s48_kcAt, 0, s48_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_W : FTabsP true s48_R s48_T s48_t :=
  ⟨cutsGoodF s48_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s48_T (s48_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s48_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s48_T (s48_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s48_st5 (_ : Nat) : List Nat := []
theorem s48_I5 : LevelNF true s48_T 5 0 s48_st5 := by intro j hj; omega
def s48_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s48_st6 (i : Nat) : List Nat := getW swAt (s48_stT6.get (0,0) i)
def s48_hT6 : BTree (List Nat) := 
L [[50339841]]
def s48_h6 (i : Nat) : List Nat := s48_hT6.get [] i
def s48_k6 (j : Nat) : Bool := stOKF true s48_T s48_t 5 0 s48_st5 (s48_st6 j) (s48_h6 j)
set_option maxHeartbeats 0 in
theorem s48_C6 : sp s48_k6 1 0 := D (by decide +kernel)
theorem s48_I6 : LevelNF true s48_T 6 1 s48_st6 := levelStepF s48_B s48_W s48_I5 s48_C6
theorem s48_L : LowN true s48_R s48_T 7 := lowSearchF s48_B s48_I6 (by omega) (by decide +kernel)

def s30_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s30_R : List Nat := [0, 1, 2]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 0, SliceN true s30_R s30_T (s30_zAt i) := by omega
def s30_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_kcAt (_ : Nat) : List Nat := []
def s30_permAt (_ : Nat) : List Nat := []
def s30_t : FTabs := ⟨0, s30_cutAt, [(3,8),(5,32),(6,64)], 0, s30_kwAt, 0, s30_kcAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s30_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st2 (_ : Nat) : List Nat := []
theorem s30_I2 : LevelNF true s30_T 2 0 s30_st2 := by intro j hj; omega
def s30_stT3 : BTree (Nat × Nat) := 
L [(50339841,0)]
def s30_st3 (i : Nat) : List Nat := getW swAt (s30_stT3.get (0,0) i)
def s30_hT3 : BTree (List Nat) := 
L [[]]
def s30_h3 (i : Nat) : List Nat := s30_hT3.get [] i
def s30_k3 (j : Nat) : Bool := stOKF true s30_T s30_t 2 0 s30_st2 (s30_st3 j) (s30_h3 j)
set_option maxHeartbeats 0 in
theorem s30_C3 : sp s30_k3 1 0 := D (by decide +kernel)
theorem s30_I3 : LevelNF true s30_T 3 1 s30_st3 := levelStepF s30_B s30_W s30_I2 s30_C3
theorem s30_L : LowN true s30_R s30_T 4 := lowSearchF s30_B s30_I3 (by omega) (by decide +kernel)

def s29_T : Nat := dup64 0xa880a880a880a880
def s29_R : List Nat := [0, 1, 2, 3]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (dup64 0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := ms (w:=1) s29_B s30_B s30_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,4,[1,2,3])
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
def s29_t : FTabs := ⟨1, s29_cutAt, [(7,128),(11,2048),(13,8192)], 0, s29_kwAt, 0, s29_kcAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s29_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st3 (_ : Nat) : List Nat := []
theorem s29_I3 : LevelNF true s29_T 3 0 s29_st3 := by intro j hj; omega
def s29_stT4 : BTree (Nat × Nat) := 
L [(0x4003002001,0)]
def s29_st4 (i : Nat) : List Nat := getW swAt (s29_stT4.get (0,0) i)
def s29_hT4 : BTree (List Nat) := 
L [[1]]
def s29_h4 (i : Nat) : List Nat := s29_hT4.get [] i
def s29_k4 (j : Nat) : Bool := stOKF true s29_T s29_t 3 0 s29_st3 (s29_st4 j) (s29_h4 j)
set_option maxHeartbeats 0 in
theorem s29_C4 : sp s29_k4 1 0 := D (by decide +kernel)
theorem s29_I4 : LevelNF true s29_T 4 1 s29_st4 := levelStepF s29_B s29_W s29_I3 s29_C4
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchF s29_B s29_I4 (by omega) (by decide +kernel)

def s37_T : Nat := dup64 0xa8888880a8888880
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_S0 : SliceN true s37_R s37_T (dup64 0xaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4]) := ms (w:=1) s37_B s36_B s36_L (by decide +kernel)
def s37_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,6,[1,2,3,4])
  | _ => (0,0,[])
theorem s37_Y : ∀ i < 1, SliceN true s37_R s37_T (s37_zAt i) := by
  intro i hi; interval_cases i
  · exact s37_S0
def s37_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s37_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s37_cT.get (0,[]) i
def s37_cutAt (i : Nat) : CutV := mkCutF true s37_zAt (s37_cAt i)
def s37_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s37_kcAt (_ : Nat) : List Nat := []
def s37_permAt (_ : Nat) : List Nat := []
def s37_t : FTabs := ⟨1, s37_cutAt, [(7,128),(29,0x20000000),(11,2048),(19,524288)], 0, s37_kwAt, 0, s37_kcAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s37_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st5 (_ : Nat) : List Nat := []
theorem s37_I5 : LevelNF true s37_T 5 0 s37_st5 := by intro j hj; omega
def s37_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s37_st6 (i : Nat) : List Nat := getW swAt (s37_stT6.get (0,0) i)
def s37_hT6 : BTree (List Nat) := 
L [[1]]
def s37_h6 (i : Nat) : List Nat := s37_hT6.get [] i
def s37_k6 (j : Nat) : Bool := stOKF true s37_T s37_t 5 0 s37_st5 (s37_st6 j) (s37_h6 j)
set_option maxHeartbeats 0 in
theorem s37_C6 : sp s37_k6 1 0 := D (by decide +kernel)
theorem s37_I6 : LevelNF true s37_T 6 1 s37_st6 := levelStepF s37_B s37_W s37_I5 s37_C6
theorem s37_L : LowN true s37_R s37_T 7 := lowSearchF s37_B s37_I6 (by omega) (by decide +kernel)

def s31_T : Nat := dup64 0xeae8eae8eae8eae8
def s31_R : List Nat := [0, 1, 2, 3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_S0 : SliceN true s31_R s31_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2]) := ms (w:=0) s31_B s30_B s30_L (by decide +kernel)
def s31_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 1, SliceN true s31_R s31_T (s31_zAt i) := by
  intro i hi; interval_cases i
  · exact s31_S0
def s31_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s31_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s31_cT.get (0,[]) i
def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s31_kcAt (_ : Nat) : List Nat := []
def s31_permAt (_ : Nat) : List Nat := []
def s31_t : FTabs := ⟨1, s31_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s31_kwAt, 0, s31_kcAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s31_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st3 (_ : Nat) : List Nat := []
theorem s31_I3 : LevelNF true s31_T 3 0 s31_st3 := by intro j hj; omega
def s31_stT4 : BTree (Nat × Nat) := 
L [(0x4003002001,0)]
def s31_st4 (i : Nat) : List Nat := getW swAt (s31_stT4.get (0,0) i)
def s31_hT4 : BTree (List Nat) := 
L [[1]]
def s31_h4 (i : Nat) : List Nat := s31_hT4.get [] i
def s31_k4 (j : Nat) : Bool := stOKF true s31_T s31_t 3 0 s31_st3 (s31_st4 j) (s31_h4 j)
set_option maxHeartbeats 0 in
theorem s31_C4 : sp s31_k4 1 0 := D (by decide +kernel)
theorem s31_I4 : LevelNF true s31_T 4 1 s31_st4 := levelStepF s31_B s31_W s31_I3 s31_C4
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchF s31_B s31_I4 (by omega) (by decide +kernel)

def s47_T : Nat := dup64 0xa888a880a888a880
def s47_R : List Nat := [0, 1, 2, 3, 4]
def s47_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_S0 : SliceN true s47_R s47_T (dup64 0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := ms (w:=1) s47_B s31_B s31_L (by decide +kernel)
def s47_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | _ => (0,0,[])
theorem s47_Y : ∀ i < 1, SliceN true s47_R s47_T (s47_zAt i) := by
  intro i hi; interval_cases i
  · exact s47_S0
def s47_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s47_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s47_cT.get (0,[]) i
def s47_cutAt (i : Nat) : CutV := mkCutF true s47_zAt (s47_cAt i)
def s47_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s47_kcAt (_ : Nat) : List Nat := []
def s47_permAt (_ : Nat) : List Nat := []
def s47_t : FTabs := ⟨1, s47_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(29,0x20000000)], 0, s47_kwAt, 0, s47_kcAt, 0, s47_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_W : FTabsP true s47_R s47_T s47_t :=
  ⟨cutsGoodF s47_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s47_T (s47_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s47_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s47_T (s47_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s47_st4 (_ : Nat) : List Nat := []
theorem s47_I4 : LevelNF true s47_T 4 0 s47_st4 := by intro j hj; omega
def s47_stT5 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s47_st5 (i : Nat) : List Nat := getW swAt (s47_stT5.get (0,0) i)
def s47_hT5 : BTree (List Nat) := 
L [[1]]
def s47_h5 (i : Nat) : List Nat := s47_hT5.get [] i
def s47_k5 (j : Nat) : Bool := stOKF true s47_T s47_t 4 0 s47_st4 (s47_st5 j) (s47_h5 j)
set_option maxHeartbeats 0 in
theorem s47_C5 : sp s47_k5 1 0 := D (by decide +kernel)
theorem s47_I5 : LevelNF true s47_T 5 1 s47_st5 := levelStepF s47_B s47_W s47_I4 s47_C5
theorem s47_L : LowN true s47_R s47_T 6 := lowSearchF s47_B s47_I5 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xeeeaece8eeeaece8
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := ms (w:=0) s33_B s31_B s31_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 1, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s33_kcAt (_ : Nat) : List Nat := []
def s33_permAt (_ : Nat) : List Nat := []
def s33_t : FTabs := ⟨1, s33_cutAt, [(3,8),(5,32),(10,1024),(17,131072),(6,64),(13,8192),(22,4194304),(25,33554432),(26,67108864)], 0, s33_kwAt, 0, s33_kcAt, 0, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s33_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s33_st4 (_ : Nat) : List Nat := []
theorem s33_I4 : LevelNF true s33_T 4 0 s33_st4 := by intro j hj; omega
def s33_stT5 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s33_st5 (i : Nat) : List Nat := getW swAt (s33_stT5.get (0,0) i)
def s33_hT5 : BTree (List Nat) := 
L [[1]]
def s33_h5 (i : Nat) : List Nat := s33_hT5.get [] i
def s33_k5 (j : Nat) : Bool := stOKF true s33_T s33_t 4 0 s33_st4 (s33_st5 j) (s33_h5 j)
set_option maxHeartbeats 0 in
theorem s33_C5 : sp s33_k5 1 0 := D (by decide +kernel)
theorem s33_I5 : LevelNF true s33_T 5 1 s33_st5 := levelStepF s33_B s33_W s33_I4 s33_C5
theorem s33_L : LowN true s33_R s33_T 6 := lowSearchF s33_B s33_I5 (by omega) (by decide +kernel)

def s13_T : Nat := dup64 0xa888a080a888a080
def s13_R : List Nat := [0, 1, 2, 3, 4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 0, SliceN true s13_R s13_T (s13_zAt i) := by omega
def s13_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_kcAt (_ : Nat) : List Nat := []
def s13_permAt (_ : Nat) : List Nat := []
def s13_t : FTabs := ⟨0, s13_cutAt, [(7,128),(13,8192),(19,524288)], 0, s13_kwAt, 0, s13_kcAt, 0, s13_permAt⟩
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
L [(0x5004003002001,0)]
def s13_st4 (i : Nat) : List Nat := getW swAt (s13_stT4.get (0,0) i)
def s13_hT4 : BTree (List Nat) := 
L [[]]
def s13_h4 (i : Nat) : List Nat := s13_hT4.get [] i
def s13_k4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 0 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxHeartbeats 0 in
theorem s13_C4 : sp s13_k4 1 0 := D (by decide +kernel)
theorem s13_I4 : LevelNF true s13_T 4 1 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchF s13_B s13_I4 (by omega) (by decide +kernel)

def s57_T : Nat := dup64 0xeee0eae0eee0eae0
def s57_R : List Nat := [0, 1, 2, 3, 4]
def s57_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s57_B : baseOK s57_T s57_R s57_E = true := by decide +kernel
def s57_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s57_Y : ∀ i < 0, SliceN true s57_R s57_T (s57_zAt i) := by omega
def s57_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s57_cutAt (i : Nat) : CutV := mkCutF true s57_zAt (s57_cAt i)
def s57_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s57_kcAt (_ : Nat) : List Nat := []
def s57_permAt (_ : Nat) : List Nat := []
def s57_t : FTabs := ⟨0, s57_cutAt, [(5,32),(6,64),(9,512),(21,2097152),(22,4194304),(25,33554432)], 0, s57_kwAt, 0, s57_kcAt, 0, s57_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s57_W : FTabsP true s57_R s57_T s57_t :=
  ⟨cutsGoodF s57_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s57_T (s57_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s57_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s57_T (s57_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s57_st3 (_ : Nat) : List Nat := []
theorem s57_I3 : LevelNF true s57_T 3 0 s57_st3 := by intro j hj; omega
def s57_stT4 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s57_st4 (i : Nat) : List Nat := getW swAt (s57_stT4.get (0,0) i)
def s57_hT4 : BTree (List Nat) := 
L [[]]
def s57_h4 (i : Nat) : List Nat := s57_hT4.get [] i
def s57_k4 (j : Nat) : Bool := stOKF true s57_T s57_t 3 0 s57_st3 (s57_st4 j) (s57_h4 j)
set_option maxHeartbeats 0 in
theorem s57_C4 : sp s57_k4 1 0 := D (by decide +kernel)
theorem s57_I4 : LevelNF true s57_T 4 1 s57_st4 := levelStepF s57_B s57_W s57_I3 s57_C4
theorem s57_L : LowN true s57_R s57_T 5 := lowSearchF s57_B s57_I4 (by omega) (by decide +kernel)

def s59_T : Nat := dup64 0xeac8e000eac8e000
def s59_R : List Nat := [0, 1, 2, 3, 4]
def s59_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem s59_B : baseOK s59_T s59_R s59_E = true := by decide +kernel
def s59_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s59_Y : ∀ i < 0, SliceN true s59_R s59_T (s59_zAt i) := by omega
def s59_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s59_cutAt (i : Nat) : CutV := mkCutF true s59_zAt (s59_cAt i)
def s59_kwT : BTree KwD := 
L [(22,9,18,13,6,25),(14,17,12,19,6,25),(25,6,17,14,9,22),(13,18,12,19,9,22),(19,12,18,13,17,14)]
def s59_kwAt (i : Nat) : KwD := s59_kwT.get (0,0,0,0,0,0) i
def s59_kcAt (_ : Nat) : List Nat := []
def s59_permAt (_ : Nat) : List Nat := []
def s59_t : FTabs := ⟨0, s59_cutAt, [(13,8192),(19,524288),(14,16384),(22,4194304),(25,33554432)], 5, s59_kwAt, 0, s59_kcAt, 0, s59_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s59_W : FTabsP true s59_R s59_T s59_t :=
  ⟨cutsGoodF s59_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s59_T (s59_kwAt j)) 5 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s59_kcAt j).all (fun e => Nat.blt e 5)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s59_T (s59_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s59_st5 (_ : Nat) : List Nat := []
theorem s59_I5 : LevelNF true s59_T 5 0 s59_st5 := by intro j hj; omega
def s59_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s59_st6 (i : Nat) : List Nat := getW swAt (s59_stT6.get (0,0) i)
def s59_hT6 : BTree (List Nat) := 
L [[0,0xfa400403e8800,0xfa400c03e8802,0xfa201403e9804,0xfaa01c03ea006,0xfa802403e9008]]
def s59_h6 (i : Nat) : List Nat := s59_hT6.get [] i
def s59_k6 (j : Nat) : Bool := stOKF true s59_T s59_t 5 0 s59_st5 (s59_st6 j) (s59_h6 j)
set_option maxHeartbeats 0 in
theorem s59_C6 : sp s59_k6 1 0 := D (by decide +kernel)
theorem s59_I6 : LevelNF true s59_T 6 1 s59_st6 := levelStepF s59_B s59_W s59_I5 s59_C6
theorem s59_L : LowN true s59_R s59_T 7 := lowSearchF s59_B s59_I6 (by omega) (by decide +kernel)

def s50_T : Nat := dup64 0xeeeaece0eeeaece0
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
def s50_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s50_Y : ∀ i < 0, SliceN true s50_R s50_T (s50_zAt i) := by omega
def s50_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s50_cutAt (i : Nat) : CutV := mkCutF true s50_zAt (s50_cAt i)
def s50_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s50_kcAt (_ : Nat) : List Nat := []
def s50_permAt (_ : Nat) : List Nat := []
def s50_t : FTabs := ⟨0, s50_cutAt, [(5,32),(6,64),(10,1024),(17,131072)], 0, s50_kwAt, 0, s50_kcAt, 0, s50_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s50_W : FTabsP true s50_R s50_T s50_t :=
  ⟨cutsGoodF s50_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s50_T (s50_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s50_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s50_T (s50_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s50_st3 (_ : Nat) : List Nat := []
theorem s50_I3 : LevelNF true s50_T 3 0 s50_st3 := by intro j hj; omega
def s50_stT4 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s50_st4 (i : Nat) : List Nat := getW swAt (s50_stT4.get (0,0) i)
def s50_hT4 : BTree (List Nat) := 
L [[]]
def s50_h4 (i : Nat) : List Nat := s50_hT4.get [] i
def s50_k4 (j : Nat) : Bool := stOKF true s50_T s50_t 3 0 s50_st3 (s50_st4 j) (s50_h4 j)
set_option maxHeartbeats 0 in
theorem s50_C4 : sp s50_k4 1 0 := D (by decide +kernel)
theorem s50_I4 : LevelNF true s50_T 4 1 s50_st4 := levelStepF s50_B s50_W s50_I3 s50_C4
theorem s50_L : LowN true s50_R s50_T 5 := lowSearchF s50_B s50_I4 (by omega) (by decide +kernel)

def s55_T : Nat := dup64 0xeaa8c080eaa8c080
def s55_R : List Nat := [0, 1, 2, 3, 4]
def s55_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
theorem s55_S0 : SliceN true s55_R s55_T (dup64 0xffff0000ffff0000,6,[0, 1, 2, 3]) := ms (w:=16) s55_B s36_B s36_L (by decide +kernel)
def s55_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s55_Y : ∀ i < 1, SliceN true s55_R s55_T (s55_zAt i) := by
  intro i hi; interval_cases i
  · exact s55_S0
def s55_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s55_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s55_cT.get (0,[]) i
def s55_cutAt (i : Nat) : CutV := mkCutF true s55_zAt (s55_cAt i)
def s55_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s55_kcAt (_ : Nat) : List Nat := []
def s55_permAt (_ : Nat) : List Nat := []
def s55_t : FTabs := ⟨1, s55_cutAt, [(7,128),(14,16384),(19,524288),(25,33554432),(21,2097152)], 0, s55_kwAt, 0, s55_kcAt, 0, s55_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s55_W : FTabsP true s55_R s55_T s55_t :=
  ⟨cutsGoodF s55_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s55_T (s55_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s55_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s55_T (s55_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s55_st5 (_ : Nat) : List Nat := []
theorem s55_I5 : LevelNF true s55_T 5 0 s55_st5 := by intro j hj; omega
def s55_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s55_st6 (i : Nat) : List Nat := getW swAt (s55_stT6.get (0,0) i)
def s55_hT6 : BTree (List Nat) := 
L [[1]]
def s55_h6 (i : Nat) : List Nat := s55_hT6.get [] i
def s55_k6 (j : Nat) : Bool := stOKF true s55_T s55_t 5 0 s55_st5 (s55_st6 j) (s55_h6 j)
set_option maxHeartbeats 0 in
theorem s55_C6 : sp s55_k6 1 0 := D (by decide +kernel)
theorem s55_I6 : LevelNF true s55_T 6 1 s55_st6 := levelStepF s55_B s55_W s55_I5 s55_C6
theorem s55_L : LowN true s55_R s55_T 7 := lowSearchF s55_B s55_I6 (by omega) (by decide +kernel)

def s62_T : Nat := dup64 0xeee0eae0ece0a800
def s62_R : List Nat := [0, 1, 2, 3, 4, 5]
def s62_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,5,21),(5,5,37)]
theorem s62_B : baseOK s62_T s62_R s62_E = true := by decide +kernel
theorem s62_S0 : SliceN true s62_R s62_T (dup64 0x3333333333333333,6,[0, 2, 3, 5, 4]) := ms (w:=0) s62_B s47_B s47_L (by decide +kernel)
theorem s62_S1 : SliceN true s62_R s62_T (dup64 0xaaaaaaaaaaaaaaaa,6,[2, 3, 5, 1, 4]) := ms (w:=1) s62_B s33_B s33_L (by decide +kernel)
theorem s62_S2 : SliceN true s62_R s62_T (dup64 0x2222222222222222,5,[2, 3, 5, 4]) := ms (w:=1) s62_B s31_B s31_L (by decide +kernel)
theorem s62_S3 : SliceN true s62_R s62_T (dup64 0x5555555555555555,5,[1, 2, 4, 3, 5]) := ms (w:=0) s62_B s13_B s13_L (by decide +kernel)
theorem s62_S4 : SliceN true s62_R s62_T (dup64 0xff00ff00ff00ff00,7,[0, 1, 4, 2, 5]) := ms (w:=8) s62_B s43_B s43_L (by decide +kernel)
theorem s62_S5 : SliceN true s62_R s62_T (dup64 0xf000f000f000f00,4,[0, 1, 4, 5]) := ms (w:=8) s62_B s3_B s3_L (by decide +kernel)
theorem s62_S6 : SliceN true s62_R s62_T (dup64 0xaaaa0000aaaa,5,[3, 2, 5, 1]) := ms (w:=1) s62_B s31_B s31_L (by decide +kernel)
theorem s62_S7 : SliceN true s62_R s62_T (dup64 0xffffffff00000000,5,[0, 1, 2, 3, 4]) := ms (w:=32) s62_B s57_B s57_L (by decide +kernel)
theorem s62_S8 : SliceN true s62_R s62_T (dup64 0xffffffff,7,[0, 1, 4, 2, 3]) := ms (w:=0) s62_B s59_B s59_L (by decide +kernel)
theorem s62_S9 : SliceN true s62_R s62_T (dup64 0x333300003333,5,[0, 2, 3, 5]) := ms (w:=0) s62_B s29_B s29_L (by decide +kernel)
theorem s62_S10 : SliceN true s62_R s62_T (dup64 0xcccccccccccccccc,5,[2, 3, 4, 0, 5]) := ms (w:=2) s62_B s50_B s50_L (by decide +kernel)
theorem s62_S11 : SliceN true s62_R s62_T (dup64 0xffff0000ffff,7,[0, 2, 5, 1, 3]) := ms (w:=0) s62_B s55_B s55_L (by decide +kernel)
def s62_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,6,[0,2,3,5,4])
  | 1 => (dup64 0xaaaaaaaaaaaaaaaa,6,[2,3,5,1,4])
  | 2 => (dup64 0x2222222222222222,5,[2,3,5,4])
  | 3 => (dup64 0x5555555555555555,5,[1,2,4,3,5])
  | 4 => (dup64 0xff00ff00ff00ff00,7,[0,1,4,2,5])
  | 5 => (dup64 0xf000f000f000f00,4,[0,1,4,5])
  | 6 => (dup64 0xaaaa0000aaaa,5,[3,2,5,1])
  | 7 => (dup64 0xffffffff00000000,5,[0,1,2,3,4])
  | 8 => (dup64 0xffffffff,7,[0,1,4,2,3])
  | 9 => (dup64 0x333300003333,5,[0,2,3,5])
  | 10 => (dup64 0xcccccccccccccccc,5,[2,3,4,0,5])
  | 11 => (dup64 0xffff0000ffff,7,[0,2,5,1,3])
  | _ => (0,0,[])
theorem s62_Y : ∀ i < 12, SliceN true s62_R s62_T (s62_zAt i) := by
  intro i hi; interval_cases i
  · exact s62_S0
  · exact s62_S1
  · exact s62_S2
  · exact s62_S3
  · exact s62_S4
  · exact s62_S5
  · exact s62_S6
  · exact s62_S7
  · exact s62_S8
  · exact s62_S9
  · exact s62_S10
  · exact s62_S11
def s62_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (
L [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
L [(8,[]),(4,[(2,0,3)]),(4,[(1,1,3)]),(9,[]),(10,[]),(11,[])])
def s62_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s62_cT.get (0,[]) i
def s62_cutAt (i : Nat) : CutV := mkCutF true s62_zAt (s62_cAt i)
def s62_kwT : BTree KwD := N (
L [(11,56,10,57,9,58),(38,9,36,11,6,41),(41,14,9,46,40,13),(22,9,20,11,18,29),(38,9,34,29,6,41),(38,9,6,41,36,11),(21,10,5,26,20,11),(21,42,20,43,1,46)]) (
L [(21,42,1,46,5,58)])
def s62_kwAt (i : Nat) : KwD := s62_kwT.get (0,0,0,0,0,0) i
def s62_kcT : BTree (List Nat) := 
L [[0,1,2],[3,4,5],[6,7,8]]
def s62_kcAt (i : Nat) : List Nat := s62_kcT.get [] i
def s62_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s62_t : FTabs := ⟨14, s62_cutAt, [(11,2048),(22,4194304),(21,2097152),(13,8192),(37,0x2000000000),(38,0x4000000000),(26,67108864),(41,0x20000000000),(57,0x200000000000000),(58,0x400000000000000),(46,0x400000000000),(15,32768),(23,8388608),(30,0x40000000)], 9, s62_kwAt, 3, s62_kcAt, 1, s62_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_W : FTabsP true s62_R s62_T s62_t :=
  ⟨cutsGoodF s62_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s62_T (s62_kwAt j)) 9 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s62_kcAt j).all (fun e => Nat.blt e 9)) 3 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s62_T (s62_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s62_st6 (_ : Nat) : List Nat := []
theorem s62_I6 : LevelNF true s62_T 6 0 s62_st6 := by intro j hj; omega
def s62_stT7 : BTree (Nat × Nat) := 
L [(0x4003002001024,32773),(0x4003002001025,32773),(0x4026003002001,32773),(0x4003002001027,32773)]
def s62_st7 (i : Nat) : List Nat := getW swAt (s62_stT7.get (0,0) i)
def s62_hT7 : BTree (List Nat) := 
L [[0x1005001003002004,0x9008007006,20482561],[0x1005001002003004,0x900800700a,20484612],[0x100c00b006003001,0x800900d,20486928],[0x100800c003001006,9]]
def s62_h7 (i : Nat) : List Nat := s62_hT7.get [] i
def s62_k7 (j : Nat) : Bool := stOKF true s62_T s62_t 6 0 s62_st6 (s62_st7 j) (s62_h7 j)
set_option maxHeartbeats 0 in
theorem s62_C7 : sp s62_k7 4 0 := D (by decide +kernel)
theorem s62_I7 : LevelNF true s62_T 7 4 s62_st7 := levelStepF s62_B s62_W s62_I6 s62_C7
def s62_stT8 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s62_st8 (i : Nat) : List Nat := getW swAt (s62_stT8.get (0,0) i)
def s62_hT8 : BTree (List Nat) := 
L [[0x1002007009005001,0xe00c003,0xea649043a98841,0xea68d143a99945]]
def s62_h8 (i : Nat) : List Nat := s62_hT8.get [] i
def s62_k8 (j : Nat) : Bool := stOKF true s62_T s62_t 7 4 s62_st7 (s62_st8 j) (s62_h8 j)
set_option maxHeartbeats 0 in
theorem s62_C8 : sp s62_k8 1 0 := D (by decide +kernel)
theorem s62_I8 : LevelNF true s62_T 8 1 s62_st8 := levelStepF s62_B s62_W s62_I7 s62_C8
theorem s62_L : LowN true s62_R s62_T 9 := lowSearchF s62_B s62_I8 (by omega) (by decide +kernel)

def s56_T : Nat := dup64 0xeee0eae0ece0a8a0
def s56_R : List Nat := [0, 1, 2, 3, 4, 5]
def s56_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22),(5,6,38)]
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
theorem s56_S0 : SliceN true s56_R s56_T (dup64 0xff00ff00ff00ff00,7,[0, 1, 4, 2, 5]) := ms (w:=8) s56_B s43_B s43_L (by decide +kernel)
def s56_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,7,[0,1,4,2,5])
  | _ => (0,0,[])
theorem s56_Y : ∀ i < 1, SliceN true s56_R s56_T (s56_zAt i) := by
  intro i hi; interval_cases i
  · exact s56_S0
def s56_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s56_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s56_cT.get (0,[]) i
def s56_cutAt (i : Nat) : CutV := mkCutF true s56_zAt (s56_cAt i)
def s56_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s56_kcAt (_ : Nat) : List Nat := []
def s56_permAt (_ : Nat) : List Nat := []
def s56_t : FTabs := ⟨1, s56_cutAt, [(5,32),(11,2048),(22,4194304),(38,0x4000000000),(41,0x20000000000),(26,67108864),(7,128),(21,2097152),(37,0x2000000000),(13,8192),(57,0x200000000000000),(58,0x400000000000000)], 0, s56_kwAt, 0, s56_kcAt, 0, s56_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s56_W : FTabsP true s56_R s56_T s56_t :=
  ⟨cutsGoodF s56_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s56_T (s56_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s56_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s56_T (s56_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s56_st6 (_ : Nat) : List Nat := []
theorem s56_I6 : LevelNF true s56_T 6 0 s56_st6 := by intro j hj; omega
def s56_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s56_st7 (i : Nat) : List Nat := getW swAt (s56_stT7.get (0,0) i)
def s56_hT7 : BTree (List Nat) := 
L [[1]]
def s56_h7 (i : Nat) : List Nat := s56_hT7.get [] i
def s56_k7 (j : Nat) : Bool := stOKF true s56_T s56_t 6 0 s56_st6 (s56_st7 j) (s56_h7 j)
set_option maxHeartbeats 0 in
theorem s56_C7 : sp s56_k7 1 0 := D (by decide +kernel)
theorem s56_I7 : LevelNF true s56_T 7 1 s56_st7 := levelStepF s56_B s56_W s56_I6 s56_C7
theorem s56_L : LowN true s56_R s56_T 8 := lowSearchF s56_B s56_I7 (by omega) (by decide +kernel)

def s61_T : Nat := dup64 0xeaa8c888e0a0c000
def s61_R : List Nat := [0, 1, 2, 3, 4, 5]
def s61_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,3,35)]
theorem s61_B : baseOK s61_T s61_R s61_E = true := by decide +kernel
theorem s61_S0 : SliceN true s61_R s61_T (dup64 0xaaaaaaaaaaaaaaaa,7,[1, 4, 2, 5, 3]) := ms (w:=1) s61_B s32_B s32_L (by decide +kernel)
theorem s61_S1 : SliceN true s61_R s61_T (dup64 0xff00ff00ff00ff00,5,[0, 1, 2, 4, 5]) := ms (w:=8) s61_B s41_B s41_L (by decide +kernel)
theorem s61_S2 : SliceN true s61_R s61_T (dup64 0xcccccccccccccccc,5,[0, 2, 3, 5, 4]) := ms (w:=2) s61_B s26_B s26_L (by decide +kernel)
theorem s61_S3 : SliceN true s61_R s61_T (dup64 0xffff0000ffff0000,7,[0, 2, 1, 3, 5]) := ms (w:=16) s61_B s35_B s35_L (by decide +kernel)
theorem s61_S4 : SliceN true s61_R s61_T (dup64 0xffffffff00000000,7,[0, 1, 2, 3, 4]) := ms (w:=32) s61_B s35_B s35_L (by decide +kernel)
theorem s61_S5 : SliceN true s61_R s61_T (dup64 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]) := ms (w:=4) s61_B s26_B s26_L (by decide +kernel)
theorem s61_S6 : SliceN true s61_R s61_T (dup64 0xcccc0000cccc0000,4,[0, 2, 3, 5]) := ms (w:=18) s61_B s3_B s3_L (by decide +kernel)
theorem s61_S7 : SliceN true s61_R s61_T (dup64 0xff00ff0000000000,4,[0, 1, 2, 4]) := ms (w:=40) s61_B s3_B s3_L (by decide +kernel)
theorem s61_S8 : SliceN true s61_R s61_T (dup64 0xff000000ff000000,4,[0, 2, 1, 5]) := ms (w:=24) s61_B s3_B s3_L (by decide +kernel)
theorem s61_S9 : SliceN true s61_R s61_T (dup64 0xf0f0f0f000000000,4,[0, 1, 3, 4]) := ms (w:=36) s61_B s3_B s3_L (by decide +kernel)
def s61_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,7,[1,4,2,5,3])
  | 1 => (dup64 0xff00ff00ff00ff00,5,[0,1,2,4,5])
  | 2 => (dup64 0xcccccccccccccccc,5,[0,2,3,5,4])
  | 3 => (dup64 0xffff0000ffff0000,7,[0,2,1,3,5])
  | 4 => (dup64 0xffffffff00000000,7,[0,1,2,3,4])
  | 5 => (dup64 0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5])
  | 6 => (dup64 0xcccc0000cccc0000,4,[0,2,3,5])
  | 7 => (dup64 0xff00ff0000000000,4,[0,1,2,4])
  | 8 => (dup64 0xff000000ff000000,4,[0,2,1,5])
  | 9 => (dup64 0xf0f0f0f000000000,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s61_Y : ∀ i < 10, SliceN true s61_R s61_T (s61_zAt i) := by
  intro i hi; interval_cases i
  · exact s61_S0
  · exact s61_S1
  · exact s61_S2
  · exact s61_S3
  · exact s61_S4
  · exact s61_S5
  · exact s61_S6
  · exact s61_S7
  · exact s61_S8
  · exact s61_S9
def s61_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (
L [(0,[]),(0,[(0,0,4)]),(1,[]),(2,[]),(3,[(0,2,3)]),(4,[(0,1,3)]),(0,[(1,0,4)]),(5,[])]) (
L [(9,[]),(3,[]),(4,[])])) (
L [(6,[]),(7,[]),(0,[(1,0,4),(0,5,3)]),(0,[(2,0,4)]),(8,[]),(0,[(3,2,4)]),(0,[(0,2,4)]),(3,[(3,1,3)])])
def s61_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s61_cT.get (0,[]) i
def s61_cutAt (i : Nat) : CutV := mkCutF true s61_zAt (s61_cAt i)
def s61_kwT : BTree KwD := 
L [(57,7,49,15,41,23),(57,7,41,23,25,39),(57,7,25,39,49,15),(57,7,41,23,49,15),(57,7,49,15,25,39),(57,7,25,39,41,23)]
def s61_kwAt (i : Nat) : KwD := s61_kwT.get (0,0,0,0,0,0) i
def s61_kcT : BTree (List Nat) := 
L [[0,1,2],[3,4,5]]
def s61_kcAt (i : Nat) : List Nat := s61_kcT.get [] i
def s61_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1,4]
  | _ => []
def s61_t : FTabs := ⟨19, s61_cutAt, [(14,16384),(21,2097152),(35,0x800000000),(57,0x200000000000000),(43,0x80000000000),(23,8388608),(15,32768),(29,0x20000000),(30,0x40000000),(46,0x400000000000),(39,0x8000000000),(51,0x8000000000000),(53,0x20000000000000)], 6, s61_kwAt, 2, s61_kcAt, 2, s61_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s61_W : FTabsP true s61_R s61_T s61_t :=
  ⟨cutsGoodF s61_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s61_T (s61_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s61_kcAt j).all (fun e => Nat.blt e 6)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s61_T (s61_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s61_st5 (_ : Nat) : List Nat := []
theorem s61_I5 : LevelNF true s61_T 5 0 s61_st5 := by intro j hj; omega
def s61_stT6 : BTree (Nat × Nat) := 
L [(0x28004003002001,5)]
def s61_st6 (i : Nat) : List Nat := getW swAt (s61_stT6.get (0,0) i)
def s61_hT6 : BTree (List Nat) := 
L [[50348043,4100105]]
def s61_h6 (i : Nat) : List Nat := s61_hT6.get [] i
def s61_k6 (j : Nat) : Bool := stOKF true s61_T s61_t 5 0 s61_st5 (s61_st6 j) (s61_h6 j)
set_option maxHeartbeats 0 in
theorem s61_C6 : sp s61_k6 1 0 := D (by decide +kernel)
theorem s61_I6 : LevelNF true s61_T 6 1 s61_st6 := levelStepF s61_B s61_W s61_I5 s61_C6
def s61_stT7 : BTree (Nat × Nat) := 
L [(0x4003002029001,32773),(0x2a004003002001,32773),(0x400300200102b,32773),(0x400300200102c,32773)]
def s61_st7 (i : Nat) : List Nat := getW swAt (s61_stT7.get (0,0) i)
def s61_hT7 : BTree (List Nat) := 
L [[0x5004003006002,0xfa4e2403e9007,0xfa403c1389409],[0x1009008004007003,24586,0xfa203003e900b,61442323],[0x100100a00d00c003,0x4006005008002,0xfa4e3c03e93c2],[0x100101000300e008,0x1100600500f004,0xfa403003e8bc1]]
def s61_h7 (i : Nat) : List Nat := s61_hT7.get [] i
def s61_k7 (j : Nat) : Bool := stOKF true s61_T s61_t 6 1 s61_st6 (s61_st7 j) (s61_h7 j)
set_option maxHeartbeats 0 in
theorem s61_C7 : sp s61_k7 4 0 := D (by decide +kernel)
theorem s61_I7 : LevelNF true s61_T 7 4 s61_st7 := levelStepF s61_B s61_W s61_I6 s61_C7
def s61_stT8 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s61_st8 (i : Nat) : List Nat := getW swAt (s61_stT8.get (0,0) i)
def s61_hT8 : BTree (List Nat) := 
L [[0x13012001,0xea621181388805,0xea6a9183a99946,0xea641243a9c346,0xea6c9243a9a149,61455177]]
def s61_h8 (i : Nat) : List Nat := s61_hT8.get [] i
def s61_k8 (j : Nat) : Bool := stOKF true s61_T s61_t 7 4 s61_st7 (s61_st8 j) (s61_h8 j)
set_option maxHeartbeats 0 in
theorem s61_C8 : sp s61_k8 1 0 := D (by decide +kernel)
theorem s61_I8 : LevelNF true s61_T 8 1 s61_st8 := levelStepF s61_B s61_W s61_I7 s61_C8
theorem s61_L : LowN true s61_R s61_T 9 := lowSearchF s61_B s61_I8 (by omega) (by decide +kernel)

def s54_T : Nat := dup64 0xeaa8c080ea00c000
def s54_R : List Nat := [0, 1, 2, 3, 4, 5]
def s54_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,9,25),(5,7,39)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_S0 : SliceN true s54_R s54_T (dup64 0xffff0000ffff0000,7,[0, 3, 1, 2, 5]) := ms (w:=16) s54_B s35_B s35_L (by decide +kernel)
def s54_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,7,[0,3,1,2,5])
  | _ => (0,0,[])
theorem s54_Y : ∀ i < 1, SliceN true s54_R s54_T (s54_zAt i) := by
  intro i hi; interval_cases i
  · exact s54_S0
def s54_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s54_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s54_cT.get (0,[]) i
def s54_cutAt (i : Nat) : CutV := mkCutF true s54_zAt (s54_cAt i)
def s54_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s54_kcAt (_ : Nat) : List Nat := []
def s54_permAt (_ : Nat) : List Nat := []
def s54_t : FTabs := ⟨1, s54_cutAt, [(14,16384),(25,33554432),(39,0x8000000000),(51,0x8000000000000),(15,32768),(27,0x8000000),(29,0x20000000),(30,0x40000000),(53,0x20000000000000),(46,0x400000000000)], 0, s54_kwAt, 0, s54_kcAt, 0, s54_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s54_W : FTabsP true s54_R s54_T s54_t :=
  ⟨cutsGoodF s54_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s54_T (s54_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s54_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s54_T (s54_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s54_st6 (_ : Nat) : List Nat := []
theorem s54_I6 : LevelNF true s54_T 6 0 s54_st6 := by intro j hj; omega
def s54_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s54_st7 (i : Nat) : List Nat := getW swAt (s54_stT7.get (0,0) i)
def s54_hT7 : BTree (List Nat) := 
L [[1]]
def s54_h7 (i : Nat) : List Nat := s54_hT7.get [] i
def s54_k7 (j : Nat) : Bool := stOKF true s54_T s54_t 6 0 s54_st6 (s54_st7 j) (s54_h7 j)
set_option maxHeartbeats 0 in
theorem s54_C7 : sp s54_k7 1 0 := D (by decide +kernel)
theorem s54_I7 : LevelNF true s54_T 7 1 s54_st7 := levelStepF s54_B s54_W s54_I6 s54_C7
theorem s54_L : LowN true s54_R s54_T 8 := lowSearchF s54_B s54_I7 (by omega) (by decide +kernel)

def s52_T : Nat := dup64 0xa8a8a800a888a000
def s52_R : List Nat := [0, 1, 2, 3, 4, 5]
def s52_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,11,43)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_S0 : SliceN true s52_R s52_T (dup64 0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := ms (w:=1) s52_B s32_B s32_L (by decide +kernel)
def s52_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5])
  | _ => (0,0,[])
theorem s52_Y : ∀ i < 1, SliceN true s52_R s52_T (s52_zAt i) := by
  intro i hi; interval_cases i
  · exact s52_S0
def s52_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s52_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s52_cT.get (0,[]) i
def s52_cutAt (i : Nat) : CutV := mkCutF true s52_zAt (s52_cAt i)
def s52_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s52_kcAt (_ : Nat) : List Nat := []
def s52_permAt (_ : Nat) : List Nat := []
def s52_t : FTabs := ⟨1, s52_cutAt, [(13,8192),(19,524288),(43,0x80000000000),(53,0x20000000000000),(15,32768),(23,8388608),(27,0x8000000),(29,0x20000000),(45,0x200000000000),(51,0x8000000000000)], 0, s52_kwAt, 0, s52_kcAt, 0, s52_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_W : FTabsP true s52_R s52_T s52_t :=
  ⟨cutsGoodF s52_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s52_T (s52_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s52_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s52_T (s52_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s52_st6 (_ : Nat) : List Nat := []
theorem s52_I6 : LevelNF true s52_T 6 0 s52_st6 := by intro j hj; omega
def s52_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s52_st7 (i : Nat) : List Nat := getW swAt (s52_stT7.get (0,0) i)
def s52_hT7 : BTree (List Nat) := 
L [[1]]
def s52_h7 (i : Nat) : List Nat := s52_hT7.get [] i
def s52_k7 (j : Nat) : Bool := stOKF true s52_T s52_t 6 0 s52_st6 (s52_st7 j) (s52_h7 j)
set_option maxHeartbeats 0 in
theorem s52_C7 : sp s52_k7 1 0 := D (by decide +kernel)
theorem s52_I7 : LevelNF true s52_T 7 1 s52_st7 := levelStepF s52_B s52_W s52_I6 s52_C7
theorem s52_L : LowN true s52_R s52_T 8 := lowSearchF s52_B s52_I7 (by omega) (by decide +kernel)

def s53_T : Nat := dup64 0xeeeaeac8eca8a888
def s53_R : List Nat := [0, 1, 2, 3, 4, 5]
def s53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21),(5,6,38)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_S0 : SliceN true s53_R s53_T (dup64 0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := ms (w:=0) s53_B s35_B s35_L (by decide +kernel)
theorem s53_S1 : SliceN true s53_R s53_T (dup64 0xff00ff00ff00ff,7,[0, 1, 2, 5, 4]) := ms (w:=0) s53_B s35_B s35_L (by decide +kernel)
theorem s53_S2 : SliceN true s53_R s53_T (dup64 0xffff0000ffff,7,[0, 1, 2, 5, 3]) := ms (w:=0) s53_B s35_B s35_L (by decide +kernel)
theorem s53_S3 : SliceN true s53_R s53_T (dup64 0xffffffff,7,[0, 1, 3, 4, 2]) := ms (w:=0) s53_B s35_B s35_L (by decide +kernel)
def s53_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5])
  | 1 => (dup64 0xff00ff00ff00ff,7,[0,1,2,5,4])
  | 2 => (dup64 0xffff0000ffff,7,[0,1,2,5,3])
  | 3 => (dup64 0xffffffff,7,[0,1,3,4,2])
  | _ => (0,0,[])
theorem s53_Y : ∀ i < 4, SliceN true s53_R s53_T (s53_zAt i) := by
  intro i hi; interval_cases i
  · exact s53_S0
  · exact s53_S1
  · exact s53_S2
  · exact s53_S3
def s53_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s53_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s53_cT.get (0,[]) i
def s53_cutAt (i : Nat) : CutV := mkCutF true s53_zAt (s53_cAt i)
def s53_kwT : BTree KwD := 
L [(13,50,9,54,5,58),(26,5,18,13,10,21),(21,42,5,58,17,46)]
def s53_kwAt (i : Nat) : KwD := s53_kwT.get (0,0,0,0,0,0) i
def s53_kcT : BTree (List Nat) := 
L [[0,1,2]]
def s53_kcAt (i : Nat) : List Nat := s53_kcT.get [] i
def s53_permAt (_ : Nat) : List Nat := []
def s53_t : FTabs := ⟨4, s53_cutAt, [(3,8),(13,8192),(21,2097152),(38,0x4000000000),(26,67108864),(41,0x20000000000),(7,128),(11,2048),(19,524288),(35,0x800000000),(49,0x2000000000000)], 3, s53_kwAt, 1, s53_kcAt, 0, s53_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_W : FTabsP true s53_R s53_T s53_t :=
  ⟨cutsGoodF s53_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s53_T (s53_kwAt j)) 3 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s53_kcAt j).all (fun e => Nat.blt e 3)) 1 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s53_T (s53_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s53_st7 (_ : Nat) : List Nat := []
theorem s53_I7 : LevelNF true s53_T 7 0 s53_st7 := by intro j hj; omega
def s53_stT8 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s53_st8 (i : Nat) : List Nat := getW swAt (s53_stT8.get (0,0) i)
def s53_hT8 : BTree (List Nat) := 
L [[0x4003002001,20482048]]
def s53_h8 (i : Nat) : List Nat := s53_hT8.get [] i
def s53_k8 (j : Nat) : Bool := stOKF true s53_T s53_t 7 0 s53_st7 (s53_st8 j) (s53_h8 j)
set_option maxHeartbeats 0 in
theorem s53_C8 : sp s53_k8 1 0 := D (by decide +kernel)
theorem s53_I8 : LevelNF true s53_T 8 1 s53_st8 := levelStepF s53_B s53_W s53_I7 s53_C8
theorem s53_L : LowN true s53_R s53_T 9 := lowSearchF s53_B s53_I8 (by omega) (by decide +kernel)

def s58_T : Nat := dup64 0xeaa8c888e0a00000
def s58_R : List Nat := [0, 1, 2, 3, 4, 5]
def s58_E : List (Nat × Nat × Nat) := [(0,20,21),(1,28,30),(2,17,21),(3,22,30),(4,5,21),(5,3,35)]
theorem s58_B : baseOK s58_T s58_R s58_E = true := by decide +kernel
theorem s58_S0 : SliceN true s58_R s58_T (dup64 0xcccccccccccccccc,5,[2, 0, 5, 3, 4]) := ms (w:=2) s58_B s41_B s41_L (by decide +kernel)
theorem s58_S1 : SliceN true s58_R s58_T (dup64 0xaaaaaaaaaaaaaaaa,5,[4, 5, 1, 2, 3]) := ms (w:=1) s58_B s26_B s26_L (by decide +kernel)
theorem s58_S2 : SliceN true s58_R s58_T (dup64 0xf0f0f0f0f0f0f0f0,5,[1, 0, 4, 3, 5]) := ms (w:=4) s58_B s41_B s41_L (by decide +kernel)
theorem s58_S3 : SliceN true s58_R s58_T (dup64 0xff00ff00ff00ff00,7,[0, 1, 2, 4, 5]) := ms (w:=8) s58_B s59_B s59_L (by decide +kernel)
theorem s58_S4 : SliceN true s58_R s58_T (dup64 0xffff0000ffff0000,7,[0, 2, 1, 3, 5]) := ms (w:=16) s58_B s35_B s35_L (by decide +kernel)
theorem s58_S5 : SliceN true s58_R s58_T (dup64 0xffffffff00000000,7,[0, 1, 2, 3, 4]) := ms (w:=32) s58_B s35_B s35_L (by decide +kernel)
theorem s58_S6 : SliceN true s58_R s58_T (dup64 0xaa00aa00aa00aa00,4,[4, 5, 1, 2]) := ms (w:=9) s58_B s3_B s3_L (by decide +kernel)
theorem s58_S7 : SliceN true s58_R s58_T (dup64 0xcccc0000cccc0000,4,[0, 2, 3, 5]) := ms (w:=18) s58_B s3_B s3_L (by decide +kernel)
theorem s58_S8 : SliceN true s58_R s58_T (dup64 0xf000f000f000f000,4,[1, 4, 0, 5]) := ms (w:=12) s58_B s3_B s3_L (by decide +kernel)
theorem s58_S9 : SliceN true s58_R s58_T (dup64 0xf0f0f0f000000000,4,[0, 1, 3, 4]) := ms (w:=36) s58_B s3_B s3_L (by decide +kernel)
def s58_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,5,[2,0,5,3,4])
  | 1 => (dup64 0xaaaaaaaaaaaaaaaa,5,[4,5,1,2,3])
  | 2 => (dup64 0xf0f0f0f0f0f0f0f0,5,[1,0,4,3,5])
  | 3 => (dup64 0xff00ff00ff00ff00,7,[0,1,2,4,5])
  | 4 => (dup64 0xffff0000ffff0000,7,[0,2,1,3,5])
  | 5 => (dup64 0xffffffff00000000,7,[0,1,2,3,4])
  | 6 => (dup64 0xaa00aa00aa00aa00,4,[4,5,1,2])
  | 7 => (dup64 0xcccc0000cccc0000,4,[0,2,3,5])
  | 8 => (dup64 0xf000f000f000f000,4,[1,4,0,5])
  | 9 => (dup64 0xf0f0f0f000000000,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s58_Y : ∀ i < 10, SliceN true s58_R s58_T (s58_zAt i) := by
  intro i hi; interval_cases i
  · exact s58_S0
  · exact s58_S1
  · exact s58_S2
  · exact s58_S3
  · exact s58_S4
  · exact s58_S5
  · exact s58_S6
  · exact s58_S7
  · exact s58_S8
  · exact s58_S9
def s58_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (
L [(0,[]),(1,[]),(2,[]),(3,[(0,0,1)]),(4,[(0,0,2)]),(5,[(0,0,1)]),(5,[(1,0,1)]),(6,[])]) (
L [(3,[]),(4,[]),(5,[]),(3,[(0,1,2)]),(4,[(0,1,2)]),(5,[(0,1,2)]),(4,[(3,1,2)])])) (
L [(5,[(1,0,1),(0,5,3)]),(7,[]),(3,[(0,0,2)]),(8,[]),(4,[(2,0,1)]),(9,[]),(4,[(3,0,2)]),(5,[(3,0,1)])])
def s58_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s58_cT.get (0,[]) i
def s58_cutAt (i : Nat) : CutV := mkCutF true s58_zAt (s58_cAt i)
def s58_kwT : BTree KwD := N (N (
L [(21,42,20,43,17,46),(30,41,28,43,14,57),(30,49,22,57,26,53),(57,22,49,30,56,23),(35,28,34,29,33,30),(30,49,28,51,22,57),(57,7,41,23,25,39),(23,42,22,43,19,46)]) (
L [(46,49,42,53,38,57)])) (
L [(30,49,26,53,22,57),(21,42,17,46,16,43),(35,24,34,29,33,30),(30,49,24,51,26,53),(46,49,44,51,42,53),(46,49,38,57,44,51),(30,49,28,51,26,53),(21,42,17,46,20,43)])
def s58_kwAt (i : Nat) : KwD := s58_kwT.get (0,0,0,0,0,0) i
def s58_kcT : BTree (List Nat) := 
L [[3,4,5],[7,8,3],[9,10,11],[12,8,13],[4,14,15],[4,5,3],[0,16,3]]
def s58_kcAt (i : Nat) : List Nat := s58_kcT.get [] i
def s58_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1,4]
  | _ => []
def s58_t : FTabs := ⟨23, s58_cutAt, [(21,2097152),(30,0x40000000),(35,0x800000000),(57,0x200000000000000),(23,8388608),(46,0x400000000000),(29,0x20000000),(39,0x8000000000),(43,0x80000000000),(51,0x8000000000000),(53,0x20000000000000)], 17, s58_kwAt, 7, s58_kcAt, 2, s58_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s58_W : FTabsP true s58_R s58_T s58_t :=
  ⟨cutsGoodF s58_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s58_T (s58_kwAt j)) 17 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s58_kcAt j).all (fun e => Nat.blt e 17)) 7 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s58_T (s58_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s58_st5 (_ : Nat) : List Nat := []
theorem s58_I5 : LevelNF true s58_T 5 0 s58_st5 := by intro j hj; omega
def s58_stT6 : BTree (Nat × Nat) := 
L [(0x500302d002001,8)]
def s58_st6 (i : Nat) : List Nat := getW swAt (s58_stT6.get (0,0) i)
def s58_hT6 : BTree (List Nat) := 
L [[36866]]
def s58_h6 (i : Nat) : List Nat := s58_hT6.get [] i
def s58_k6 (j : Nat) : Bool := stOKF true s58_T s58_t 5 0 s58_st5 (s58_st6 j) (s58_h6 j)
set_option maxHeartbeats 0 in
theorem s58_C6 : sp s58_k6 1 0 := D (by decide +kernel)
theorem s58_I6 : LevelNF true s58_T 6 1 s58_st6 := levelStepF s58_B s58_W s58_I5 s58_C6
def s58_stT7 : BTree (Nat × Nat) := 
L [(0x4003002001018,32773),(0x4003019002001,32773),(0x4003002001025,32773),(0x400300200100b,32773),(0x400300202e001,32773),(0x4026003002001,32773),(0x400300200102f,32773)]
def s58_st7 (i : Nat) : List Nat := getW swAt (s58_stT7.get (0,0) i)
def s58_hT7 : BTree (List Nat) := 
L [[0x1003005004002001,6,0xfa4f0803e88c2,0x4e2300c03e9b83,4110347],[0x1008003007002001,83927044,0x4e2442c03ea0cb,0xea624301389b0b,0x4e2a438138a10d],[0x100100b00c002003,0xe00600d005004,0xfae02c03e9bc1],[0x101000f004001002,0x6005008003,4111298],[0x1002016015001003,20,0xfa4a0003e8880,0xfae00803eb801],[0xe00a00c003001,4110338],[0x1014002017001003,0xe00600500c004,0x4e2d00c03e9bc0,0xfae01c138bc04]]
def s58_h7 (i : Nat) : List Nat := s58_hT7.get [] i
def s58_k7 (j : Nat) : Bool := stOKF true s58_T s58_t 6 1 s58_st6 (s58_st7 j) (s58_h7 j)
set_option maxHeartbeats 0 in
theorem s58_C7 : sp s58_k7 7 0 := D (by decide +kernel)
theorem s58_I7 : LevelNF true s58_T 7 7 s58_st7 := levelStepF s58_B s58_W s58_I6 s58_C7
def s58_stT8 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s58_st8 (i : Nat) : List Nat := getW swAt (s58_stT8.get (0,0) i)
def s58_hT8 : BTree (List Nat) := 
L [[0x13012011,0xea665003a98840,0xea6ed003a9b240,0xea685043a99041,0xea70d043a9aa41,0xea765143a9c845,0xea7cd143a9ea45]]
def s58_h8 (i : Nat) : List Nat := s58_hT8.get [] i
def s58_k8 (j : Nat) : Bool := stOKF true s58_T s58_t 7 7 s58_st7 (s58_st8 j) (s58_h8 j)
set_option maxHeartbeats 0 in
theorem s58_C8 : sp s58_k8 1 0 := D (by decide +kernel)
theorem s58_I8 : LevelNF true s58_T 8 1 s58_st8 := levelStepF s58_B s58_W s58_I7 s58_C8
theorem s58_L : LowN true s58_R s58_T 9 := lowSearchF s58_B s58_I8 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xfac8eac8f8c8a800 0xeac8e0c0a888a000
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,6,38),(6,11,75)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0xcccccccccccccccc,9,[0, 2, 5, 4, 6, 3]) := ms (w:=2) s0_B s38_B s38_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (dup64 0xaaaaaaaaaaaaaaaa,8,[1, 3, 5, 2, 4, 6]) := ms (w:=1) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (dup64 0x3333333333333333,8,[3, 0, 2, 4, 6, 5]) := ms (w:=0) s0_B s34_B s34_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (dup64 0xf0f0f0f0f0f0f0f0,7,[1, 3, 0, 4, 6, 5]) := ms (w:=4) s0_B s48_B s48_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (dup64 0x3300330033003300,7,[0, 2, 4, 6, 5]) := ms (w:=8) s0_B s35_B s35_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (dup64 0xa0a00000a0a,5,[6, 1, 3, 5]) := ms (w:=1) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (dup64 0x3333333300000000,7,[3, 0, 2, 4, 6]) := ms (w:=32) s0_B s37_B s37_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (mk128 0xa0a0a0a0a0a0a0a 0,5,[1, 3, 5, 4]) := ms (w:=65) s0_B s31_B s31_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (mk128 0xffffffffffffffff 0,9,[0, 2, 1, 3, 4, 5]) := ms (w:=64) s0_B s62_B s62_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (dup64 0xffff0000ffff0000,8,[0, 2, 1, 3, 6, 5]) := ms (w:=16) s0_B s56_B s56_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xffffffffffffffff,9,[0, 1, 2, 5, 3, 4]) := ms (w:=0) s0_B s61_B s61_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (dup64 0xf0f00000f0f00000,5,[1, 3, 0, 6, 5]) := ms (w:=20) s0_B s42_B s42_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (dup64 0xffff0000ffff,8,[0, 1, 5, 2, 3, 6]) := ms (w:=0) s0_B s54_B s54_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,7,[1, 3, 2, 4, 5]) := ms (w:=1) s0_B s32_B s32_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (dup64 0x5050505050505050,5,[1, 4, 6, 3, 5]) := ms (w:=4) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (dup64 0xff000000ff00,7,[0, 2, 1, 5, 6]) := ms (w:=8) s0_B s35_B s35_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (dup64 0x3300000033000000,4,[0, 2, 6, 5]) := ms (w:=24) s0_B s3_B s3_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (dup64 0xffff000000000000,5,[0, 2, 1, 3, 6]) := ms (w:=48) s0_B s57_B s57_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (dup64 0xf0f0f0f0,5,[4, 0, 3, 6, 1]) := ms (w:=4) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xffff0000ffff0000,7,[0, 1, 2, 5, 3]) := ms (w:=16) s0_B s35_B s35_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (dup64 0xcc00cc00cc00cc,7,[0, 2, 5, 4, 6]) := ms (w:=2) s0_B s32_B s32_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (dup64 0xcccccccc,7,[0, 4, 2, 6, 3]) := ms (w:=2) s0_B s35_B s35_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (dup64 0xff00ff00ff00ff,8,[1, 0, 2, 5, 4, 6]) := ms (w:=0) s0_B s52_B s52_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (dup64 0xffff00000000,5,[0, 1, 2, 3, 6]) := ms (w:=32) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (dup64 0xff00ff00ff00ff00,9,[0, 2, 1, 4, 6, 5]) := ms (w:=8) s0_B s53_B s53_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (dup64 0xc0c0c0c0c0c0c0c0,5,[5, 0, 4, 6, 3]) := ms (w:=6) s0_B s39_B s39_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (dup64 0xc0c0c0c0,4,[0, 4, 6, 3]) := ms (w:=6) s0_B s3_B s3_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (dup64 0xffffffff,9,[0, 2, 4, 6, 1, 3]) := ms (w:=0) s0_B s58_B s58_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (mk128 0xff00ff00ff00ff00 0,7,[0, 2, 4, 1, 5]) := ms (w:=72) s0_B s43_B s43_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (mk128 0xffffffff 0,7,[0, 2, 4, 1, 3]) := ms (w:=64) s0_B s59_B s59_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,7,[0, 2, 1, 5, 4]) := ms (w:=8) s0_B s35_B s35_L (by decide +kernel)
theorem s0_S31 : SliceN true s0_R s0_T (dup64 0xff000000ff000000,7,[0, 2, 6, 1, 5]) := ms (w:=24) s0_B s43_B s43_L (by decide +kernel)
theorem s0_S32 : SliceN true s0_R s0_T (dup64 0xff00ff0000000000,7,[0, 2, 1, 4, 6]) := ms (w:=40) s0_B s43_B s43_L (by decide +kernel)
theorem s0_S33 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4]) := ms (w:=4) s0_B s26_B s26_L (by decide +kernel)
theorem s0_S34 : SliceN true s0_R s0_T (dup64 0xff00ff00,7,[0, 2, 4, 6, 1]) := ms (w:=8) s0_B s35_B s35_L (by decide +kernel)
theorem s0_S35 : SliceN true s0_R s0_T (mk128 0xf0f00000f0f 0,5,[0, 1, 3, 5]) := ms (w:=64) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S36 : SliceN true s0_R s0_T (0xffffffff00000000,5,[0, 1, 2, 3, 4]) := ms (w:=32) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S37 : SliceN true s0_R s0_T (mk128 0xffff00000000 0,4,[0, 1, 2, 3]) := ms (w:=96) s0_B s3_B s3_L (by decide +kernel)
theorem s0_S38 : SliceN true s0_R s0_T (dup64 0xff0000000000,4,[0, 2, 1, 6]) := ms (w:=40) s0_B s3_B s3_L (by decide +kernel)
theorem s0_S39 : SliceN true s0_R s0_T (0xffff000000000000,4,[0, 1, 2, 3]) := ms (w:=48) s0_B s3_B s3_L (by decide +kernel)
theorem s0_S40 : SliceN true s0_R s0_T (dup64 0x5050000050500000,4,[1, 6, 3, 5]) := ms (w:=20) s0_B s3_B s3_L (by decide +kernel)
theorem s0_S41 : SliceN true s0_R s0_T (mk128 0x5555555555555555 0,5,[2, 1, 4, 3, 5]) := ms (w:=64) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S42 : SliceN true s0_R s0_T (dup64 0xcc00cc00cc00cc00,7,[0, 2, 5, 4, 6]) := ms (w:=10) s0_B s43_B s43_L (by decide +kernel)
theorem s0_S43 : SliceN true s0_R s0_T (mk128 0xffff0000ffff 0,7,[0, 1, 5, 2, 3]) := ms (w:=64) s0_B s55_B s55_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,9,[0,2,5,4,6,3])
  | 1 => (dup64 0xaaaaaaaaaaaaaaaa,8,[1,3,5,2,4,6])
  | 2 => (dup64 0x3333333333333333,8,[3,0,2,4,6,5])
  | 3 => (dup64 0xf0f0f0f0f0f0f0f0,7,[1,3,0,4,6,5])
  | 4 => (dup64 0x3300330033003300,7,[0,2,4,6,5])
  | 5 => (dup64 0xa0a00000a0a,5,[6,1,3,5])
  | 6 => (dup64 0x3333333300000000,7,[3,0,2,4,6])
  | 7 => (mk128 0xa0a0a0a0a0a0a0a 0,5,[1,3,5,4])
  | 8 => (mk128 0xffffffffffffffff 0,9,[0,2,1,3,4,5])
  | 9 => (dup64 0xffff0000ffff0000,8,[0,2,1,3,6,5])
  | 10 => (0xffffffffffffffff,9,[0,1,2,5,3,4])
  | 11 => (dup64 0xf0f00000f0f00000,5,[1,3,0,6,5])
  | 12 => (dup64 0xffff0000ffff,8,[0,1,5,2,3,6])
  | 13 => (0xaaaaaaaaaaaaaaaa,7,[1,3,2,4,5])
  | 14 => (dup64 0x5050505050505050,5,[1,4,6,3,5])
  | 15 => (dup64 0xff000000ff00,7,[0,2,1,5,6])
  | 16 => (dup64 0x3300000033000000,4,[0,2,6,5])
  | 17 => (dup64 0xffff000000000000,5,[0,2,1,3,6])
  | 18 => (dup64 0xf0f0f0f0,5,[4,0,3,6,1])
  | 19 => (0xffff0000ffff0000,7,[0,1,2,5,3])
  | 20 => (dup64 0xcc00cc00cc00cc,7,[0,2,5,4,6])
  | 21 => (dup64 0xcccccccc,7,[0,4,2,6,3])
  | 22 => (dup64 0xff00ff00ff00ff,8,[1,0,2,5,4,6])
  | 23 => (dup64 0xffff00000000,5,[0,1,2,3,6])
  | 24 => (dup64 0xff00ff00ff00ff00,9,[0,2,1,4,6,5])
  | 25 => (dup64 0xc0c0c0c0c0c0c0c0,5,[5,0,4,6,3])
  | 26 => (dup64 0xc0c0c0c0,4,[0,4,6,3])
  | 27 => (dup64 0xffffffff,9,[0,2,4,6,1,3])
  | 28 => (mk128 0xff00ff00ff00ff00 0,7,[0,2,4,1,5])
  | 29 => (mk128 0xffffffff 0,7,[0,2,4,1,3])
  | 30 => (0xff00ff00ff00ff00,7,[0,2,1,5,4])
  | 31 => (dup64 0xff000000ff000000,7,[0,2,6,1,5])
  | 32 => (dup64 0xff00ff0000000000,7,[0,2,1,4,6])
  | 33 => (0xf0f0f0f0f0f0f0f0,5,[0,1,5,3,4])
  | 34 => (dup64 0xff00ff00,7,[0,2,4,6,1])
  | 35 => (mk128 0xf0f00000f0f 0,5,[0,1,3,5])
  | 36 => (0xffffffff00000000,5,[0,1,2,3,4])
  | 37 => (mk128 0xffff00000000 0,4,[0,1,2,3])
  | 38 => (dup64 0xff0000000000,4,[0,2,1,6])
  | 39 => (0xffff000000000000,4,[0,1,2,3])
  | 40 => (dup64 0x5050000050500000,4,[1,6,3,5])
  | 41 => (mk128 0x5555555555555555 0,5,[2,1,4,3,5])
  | 42 => (dup64 0xcc00cc00cc00cc00,7,[0,2,5,4,6])
  | 43 => (mk128 0xffff0000ffff 0,7,[0,1,5,2,3])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 44, SliceN true s0_R s0_T (s0_zAt i) := by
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
def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (N (N (
L [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
L [(0,[(0,0,3),(3,6,1)]),(27,[(0,0,2),(3,6,1)]),(0,[(0,0,3)]),(27,[(0,0,2)]),(22,[(0,1,4)]),(8,[(3,1,2)]),(10,[(2,1,2)]),(35,[])])) (N (
L [(0,[(0,0,1)]),(24,[(0,0,1)]),(27,[(0,0,1)]),(0,[(0,0,1),(1,6,4)]),(28,[]),(29,[]),(29,[(0,0,1)]),(28,[(0,0,1)])]) (
L [(27,[(3,0,2),(3,6,1)]),(0,[(3,0,3),(3,6,1)]),(0,[(3,0,3)]),(27,[(3,0,2)]),(40,[]),(2,[(3,1,3)]),(41,[]),(42,[])]))) (N (N (
L [(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(8,[(0,0,2)])]) (
L [(2,[(0,1,3)]),(0,[(1,0,3)]),(27,[(1,0,2)]),(27,[(1,0,2),(0,6,1)]),(0,[(1,0,3),(0,6,1)]),(22,[(1,2,3)]),(22,[(1,1,4)]),(27,[(1,0,2),(0,6,5)])])) (N (
L [(27,[(1,0,1)]),(27,[(1,0,1),(0,6,5)]),(27,[(1,0,1),(0,6,2)]),(0,[(1,0,1),(0,6,3)]),(31,[]),(27,[(1,0,1),(2,6,2)]),(0,[(1,0,1),(2,6,3)]),(27,[])]) (
L [(27,[(1,1,2),(0,6,0)]),(0,[(1,1,3),(0,6,0)]),(27,[(1,1,2)]),(27,[(2,1,2),(3,6,0)]),(0,[(2,1,3),(3,6,0)]),(0,[(2,1,3)]),(27,[(2,1,2)]),(27,[(3,1,2),(3,6,0)])])))) (N (N (N (
L [(8,[(0,0,2),(1,6,1)]),(9,[]),(10,[]),(11,[]),(12,[]),(8,[]),(13,[]),(14,[])]) (
L [(36,[]),(10,[(2,1,3)]),(1,[(2,0,2)]),(37,[]),(27,[(2,1,2),(0,0,2)]),(0,[(2,1,3),(0,0,3)]),(38,[]),(10,[(1,2,3)])])) (N (
L [(0,[(0,0,1),(3,6,4)]),(30,[]),(27,[(0,0,1),(3,6,3)]),(30,[(0,0,1)]),(24,[(0,0,1),(1,0,1),(3,6,7)]),(24,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(24,[(1,0,1)])]) (
L [(43,[]),(32,[(0,0,1)]),(34,[(0,0,1)]),(0,[(0,1,3)]),(27,[(0,1,2),(3,6,0)]),(0,[(0,1,3),(3,6,0)]),(27,[(0,1,2)]),(0,[(1,1,3)])]))) (N (N (
L [(22,[(3,2,4)]),(23,[]),(24,[]),(25,[]),(26,[]),(24,[(2,0,1),(0,0,1)]),(0,[(2,0,1)]),(24,[(2,0,1)])]) (
L [(27,[(2,0,2),(3,6,1)]),(0,[(2,0,3),(3,6,1)]),(0,[(2,0,3)]),(27,[(2,0,2)]),(39,[]),(27,[(2,0,2),(0,1,2)]),(0,[(2,0,3),(0,1,3)]),(22,[(2,1,4)])])) (N (
L [(32,[]),(24,[(2,0,1),(3,0,1)]),(27,[(2,0,1)]),(0,[(3,0,1)]),(24,[(3,0,1)]),(27,[(3,0,1)]),(33,[]),(34,[])]) (
L [(0,[(3,1,3),(3,6,0)]),(0,[(3,1,3)]),(27,[(3,1,2)])]))))
def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwT : BTree KwD := N (N (N (N (
L [(19,78,22,75,3,94),(57,7,41,23,25,39),(57,22,25,54,56,19),(19,44,22,45,21,46),(86,60,84,62,22,124),(105,22,41,86,104,19),(86,108,84,110,70,124),(86,11,70,27,22,75)]) (
L [(57,74,25,110,56,75)])) (
L [(86,11,22,75,70,27),(54,25,52,27,22,57),(51,108,49,110,35,124),(99,60,35,124,97,62),(38,25,36,27,6,57),(75,60,11,124,73,62),(124,35,108,51,60,99),(38,25,36,27,34,29)])) (N (
L [(19,108,17,110,3,124),(19,76,3,92,18,77),(57,7,49,15,41,23),(38,25,6,57,36,27),(75,21,73,23,67,29),(19,108,3,124,17,110),(19,108,18,45,17,110),(19,108,3,124,18,45)]) (
L [(19,60,18,57,17,62),(19,78,3,94,18,75),(45,50,41,54,44,51),(19,76,18,77,3,92),(124,35,108,51,120,39),(45,98,41,102,44,99),(23,60,22,61,21,62),(19,60,18,61,17,62)]))) (N (N (
L [(86,60,22,124,84,62),(38,25,34,29,6,57),(99,22,67,54,35,86),(86,11,22,75,82,15),(57,67,49,75,41,83),(57,67,41,83,25,99),(57,7,25,39,49,15),(19,44,18,45,17,46)]) (
L [(13,50,9,54,12,51),(99,44,98,45,97,46),(23,76,7,92,22,77),(19,76,3,92,2,77),(51,44,34,45,49,46),(39,25,37,27,35,29),(39,25,35,29,7,57),(23,44,22,45,21,46)])) (N (
L [(75,28,11,92,74,29),(13,50,12,51,9,54),(86,41,82,45,22,105),(75,22,11,86,74,23),(57,22,56,23,25,54),(75,60,11,124,74,61),(75,60,73,62,11,124),(23,108,21,110,7,124)]) (
L [(99,22,35,86,98,23),(86,11,82,15,22,75),(75,22,11,86,78,19),(51,44,50,45,49,46),(38,73,36,75,34,77),(99,60,35,124,98,61),(99,60,97,62,35,124),(51,74,50,75,35,94)])))
def s0_kwAt (i : Nat) : KwD := s0_kwT.get (0,0,0,0,0,0) i
def s0_kcT : BTree (List Nat) := N (N (N (
L [[0,1,2],[3,4,5],[6,7,8],[9,10,11],[12,13,14],[15,16,17],[18,1,14],[16,1,19]]) (
L [[39,57,37],[0,7,58],[59,60,53],[59,30,61],[47,4,27],[31,1,19],[59,62,27],[15,30,27]])) (
L [[34,7,35],[36,10,37],[16,7,37],[34,38,37],[15,39,40],[41,34,42],[43,44,34],[45,46,19]])) (N (N (
L [[20,18,21],[22,16,23],[24,25,26],[27,28,10],[29,15,30],[31,7,8],[1,10,32],[33,10,8]]) (
L [[60,57,37],[63,1,64]])) (
L [[47,16,42],[48,16,49],[50,51,52],[41,39,53],[15,39,53],[54,4,27],[55,30,56],[55,30,27]]))
def s0_kcAt (i : Nat) : List Nat := s0_kcT.get [] i
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s0_t : FTabs := ⟨123, s0_cutAt, [(13,8192),(19,524288),(38,0x4000000000),(75,mk128 2048 0),(86,mk128 4194304 0),(23,8388608),(57,0x200000000000000),(15,32768),(29,0x20000000),(92,mk128 0x10000000 0),(45,0x200000000000),(99,mk128 0x800000000 0),(27,0x8000000),(39,0x8000000000),(54,0x40000000000000),(51,0x8000000000000),(46,0x400000000000),(83,mk128 524288 0),(77,mk128 8192 0),(124,mk128 0x1000000000000000 0),(105,mk128 0x20000000000 0),(102,mk128 0x4000000000 0),(62,0x4000000000000000),(93,mk128 0x20000000 0),(79,mk128 32768 0),(61,0x2000000000000000),(121,mk128 0x200000000000000 0)], 65, s0_kwAt, 42, s0_kcAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 65 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 65)) 42 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st7 (_ : Nat) : List Nat := []
theorem s0_I7 : LevelNF true s0_T 7 0 s0_st7 := by intro j hj; omega
def s0_stT8 : BTree (Nat × Nat) := 
L [(0x5004003002030,200712),(0x4003002032001,0x31008005),(0x4003002001033,200712)]
def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
def s0_hT8 : BTree (List Nat) := 
L [[0x1002014008004006,0x2d01d01c,0xfa294003e8807],[0x1001003004002006,0x1a061008005016],[0x1014011008004006,118812]]
def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
def s0_k8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 0 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxHeartbeats 0 in
theorem s0_C8 : sp s0_k8 3 0 := D (by decide +kernel)
theorem s0_I8 : LevelNF true s0_T 8 3 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
def s0_stT9 : BTree (Nat × Nat) := N (N (N (N (
L [(0x4034003002001,0x31008005),(0x4003002001035,0x31008005),(0x4003002001018,0x31008036005),(0x3002001018037,0x31008005004),(0x4038003002001,0x31008005),(0x4003002039001,0x31008005),(0x500300203a001,200712),(0x4003002024025,0x31008005)]) (
L [(0x4003002001067,0x31008005),(0x4003002001068,0x31008005),(0x4003002001069,0x31008005),(0x400300200106a,0x31008005),(0x400306b002001,0x31008005),(0x400300200106c,0x31008005),(0x400300200106d,0x31008005),(0x406e003002001,0x31008005)])) (
L [(0x5004003002001,0x3104c00801e),(0x504f003002001,200712),(0x4050003002001,0x31008005),(0x4003051002001,0x31008005),(0x300200102f01f,0x31008005004),(0x300200101f04a,0x31008005004),(0x305200200101f,0x31008004),(0x400300200101f,0x3104c008005)])) (N (
L [(0x4003002001042,200709),(0x4003002001024,0x31008005),(0x4003002043025,0x31008005),(0x4044003002001,0x31008005),(0x4003002001045,0x31008005),(0x4046003002001,0x31008005),(0x4003002001047,0x31008005),(0x4048003002001,0x31008005)]) (
L [(0x4003002001059,0x31008005),(0x400300200105a,0x31008005),(0x400300200105b,0x31008005),(0x405c003002001,0x31008005),(0x400300200105d,0x31008005),(0x500300200105e,200712),(0x400300200105f,0x31008005),(0x4060003002001,0x31008005)]))) (N (N (N (
L [(0x4003002001025,0x31008005),(0x4003002001024,0x3b008005),(0x300200102403c,0x8005004),(0x403d003002024,0x31008005),(0x500400303e001,200712),(0x503f003002001,200712),(0x4040003002001,200712),(0x4003002001041,200712)]) (
L [(0x400306f002001,0x31008005)])) (
L [(0x4053003002001,0x31008005),(0x4003002001054,0x31008005),(0x300200101304a,0x31008005004),(0x4003002001013,0x3104c008005),(0x4003055002001,0x31008005),(0x4003002001056,0x31008005),(0x4057003002001,0x31008005),(0x4003058002001,0x31008005)])) (N (
L [(0x4003002001049,0x31008005),(0x300200101202f,0x31008005004),(0x300200101204a,0x31008005004),(0x300200101204b,0x31008004),(0x4003002001012,0x3104c008005),(0x400300200104a,0x3100801e005),(0x400304d002001,0x31008005),(0x400300200104e,0x31008005)]) (
L [(0x4003061002001,0x31008005),(0x4003002001062,0x31008005),(0x4003002001063,0x31008005),(0x4003002001064,0x31008005),(0x4003052002001,0x31008036),(0x4003002001065,0x31008005),(0x4003002001066,0x31008005),(0x300200103704b,0x31008004)])))
def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
def s0_hT9 : BTree (List Nat) := N (N (N (N (
L [[0x1007006005003004,0x100a009002001008,49163,0x4e24b3c1388881],[0x8007005003006],[0x1008003004010006,0x1015014013012011,0xf007005001],[0x1004008003010006,0x1017007016005001,0x1a01901100f018,0x28f34138b200,43982],[0x1005006003004002,7],[0x1007005003006002,8],[0x1007005006003002,61448],[0x1014008002006004,0x1e01d01c,0xfaa95c03e900e]]) (
L [[0x1003004069011006,0x100800b007017001,495736,4121168],[0x1039010004007006,0x100b00a016065008,103],[0x1001003008007006,0x4002005016],[0x103500a010006007,0xb016004015],[0x1003001008007006,0x35016005],[0x101000a006007004,0x1016005003001002,0x1503500b008,0x4e74220139cbc0],[0x1001003011007006,0x800b002],[0x1001003007004006,17]])) (
L [[0x100700801300c006,0x1056052012053017,0x50004011057039,0x4e6047c1397916,78624],[0x100f00a016002006,360456,20543821],[0x1035015014004006,0x101d01c001003008,0x7017002005016,0x1cc540005815],[0x1003001035008006,0x100701600505a059,23,4112971],[0x100100a00300c006,0x1059013012011005,61448],[0x100a003006013012,0x100f00c00201005c,0x701d00101a008,0x4c73803ec3ca,0x96e480024bce,0xba08803ee81b],[0x5f05e011008006,4123216],[0x105c00700a00c006,0x101106005a012013,32783]])) (N (
L [[0x100f004002007006,32825],[0x1021004008002006,0x1007016005003001,0x2200b00e017],[0x1014008006002004,0x3a01d01c,0xfa40383a98a00,4106839],[0x100c008016006004,0x1003002005014010,0xb00701700a001,0x7ed6c1395081],[0x1003001016008006,0x17007002004],[0x1008016002006004,16789524],[0x1001008016002006,0x17007004003],[0x103f014011004006,0x101d01c001003008,2]]) (
L [[0x8007005003006],[0x1007004005003006,0x100b01000a065008,103],[0x100b007005003006,8],[0x1001005003004006,7],[0x8007005003006],[0x1069007005003006,53320],[0x1010007005003006,0x1500b00400a],[0x1007006005003004,0x100b00101000200a,8,20557954]]))) (N (N (N (
L [[0x1014008006002004,0x101c01f005003001,0x2001e01d],[0x1025027024008006,0x2800b026,0x4e30f0c138bbc1,0xfa4038138d1c5,0xfaa95c03ec250],[0x100e02902b008006,180266,0x4e38f28138dbc8,0xfa404c138e9cc,0xfaa96803ec255],[0x1014008004002006,0x2e01d01c,0xfa20243a98c02,4098647],[0x1004005006003002,0xf008007],[0x100f004016002006,32818,20523346],[0x100f00d004002006,0x8034033011,20525641],[0x100f00400a006002,0x37036035,20527693]]) (
L [[0x1003001008007006,69637]])) (
L [[0x1011008002006004,0x1d01c014001003],[0x1001011008002006,0x100e017007005003,0x6206100b,4123216],[0x101700200304b01a,0x101106506104f006,0x101200800f00a,0xfbaf28000e9ca,0xa02c000b00b,0x4c7380003a0d,0xc4e600024bce,205724],[0x100804f00701a006,0x1004002014039017,0x62066064,61445126],[0x1001008007002006,0x16005003],[0x1001007002004006,0x8005003],[0x1002008006007004,0x100301001700c039,0xb00a005016001,20549761],[0x1003001008007006,0x39004002016005]])) (N (
L [[0x1001041008011006,0x42017007005003,0x4e5675003ec250],[0x1011008003010006,0x100f04201a00a045,0x14007016005001,0x8c838138b200,0x8f038001fbce,148450],[0x101700304400601a,0x1011042002012010,0x100800f00a045,0xfb0f28000e9ca,0xa02c000b00b,0x4c038000380d,0x950380024bce,0x82e600025812,0x98f8803eea9b],[0x104d00f011008006,78,4123220],[0x1004007017010006,0x102601404f039008,0x5101a04405003f,0x4e5b0181395c02,0x8a0700020b93,0x1507c0008b9c,0x1e08c00243e0],[0x100600204b013012,0x100f00a00c017003,0x1605300101a008,0xb06c03ee817,0x923880003b21,0x4c0880025122],[0x1054035008002006,0x1016005055003001,94215,0xfba92c1397288],[0x1035008002004006,0x101c005003001014,29]]) (
L [[0x8007005003006],[0x1001003016008006,0x7017002004],[0x1008010004016006,0x100a00200306502c,0xb06b06a017],[0x1001003011008006,0x6e06d007017,4112976],[0x1014011008006004,118812,61447183],[0x1001004035015006,0x1017007016005003,0x7207100b00e008,4170320],[0x1001003035008006,0x1074007017005016,117,4112976],[0x1014011008006004,118812,61446656]])))
def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
def s0_k9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 3 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxHeartbeats 0 in
theorem s0_c9_0 : sp s0_k9 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_1 : sp s0_k9 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_2 : sp s0_k9 8 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_3 : sp s0_k9 8 24 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_4 : sp s0_k9 8 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_5 : sp s0_k9 8 40 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_6 : sp s0_k9 8 48 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_7 : sp s0_k9 8 56 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_8 : sp s0_k9 8 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c9_9 : sp s0_k9 1 72 := D (by decide +kernel)
theorem s0_C9 : sp s0_k9 73 0 := (rs s0_c9_0 (rs s0_c9_1 (rs s0_c9_2 (rs s0_c9_3 (rs s0_c9_4 (rs s0_c9_5 (rs s0_c9_6 (rs s0_c9_7 (rs s0_c9_8 s0_c9_9)))))))))
theorem s0_I9 : LevelNF true s0_T 9 73 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
def s0_stT10 : BTree (Nat × Nat) := N (N (N (
L [(0x4003002001018,0x31008005),(0x400300200100b,0x31008005),(0x4003002001024,0x31008005),(0x403d003002001,0x31008005),(0x4003002001025,0x31008005),(0x4003002001043,0x31008005),(0x400300200101b,0x31008005),(0x400300200101d,0x31008005)]) (
L [(0x4003002001076,0x31008005)])) (
L [(0x4003002029001,0x31008005),(0x4003002020001,0x31008005),(0x400300200100d,0x31008005),(0x400300200104a,0x31008005),(0x4003072002001,0x31008005),(0x400300200102c,0x31008005),(0x4003052002001,0x31008005),(0x5004003002001,0x31008036)])) (N (
L [(0x4003002001012,0x31008005),(0x5004003002001,0x3100801e),(0x400300200101f,0x31008005),(0x4003002001013,0x31008005),(0x5004003002001,0x31070008),(0x4003002001071,0x31008005),(0x400300202e001,0x31008005),(0x400300200102f,0x31008005)]) (
L [(0x400300200104b,0x31008005),(0x4003002001037,0x31008005),(0x5004003002001,0x3104c008),(0x4003002001073,0x31008005),(0x4010003002001,0x31008005),(0x4003002001023,0x31008005),(0x4003002001074,0x31008005),(0x5004003002001,0x31075008)]))
def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
def s0_hT10 : BTree (List Nat) := N (N (N (
L [[0x1002007005003001,0x100e00d00a01800f,11,0xea64f083a989c2,0x4e280281389808,0xea6654c138a813,61449043],[0x1007006005001002,0x100e00d00a01b008,61451,0xea6cf083a9a9c2,61455363],[0x1023022021008006,0x100d01600300f002,0xe00b00701700a,0xea72f003a9c380,0x4e30d0c138bb41,0xea74618138c945,0x4e2611c3a9db86,0xea70b203a9e1c8,0x4e3292c138c049,0x4e3e138138f24d,0x4e42940139024f,0x4e32550138c352,0x4e4695c1391256,20521305],[0x102f00f004006002,0x1016001003031030,0x1700a00d01b005,0xea7a4203a9e0c1,0x4e40928138f849,0xea72e341390a4b,0xea7e44c3a9f112,0x704503aa0313,0xea82c500003ad4,0x1c0540005815,0x4e5295c1394256,0x105681392159],[0x101f008002004006,0x100100300f03b020,0x1700a00d005016,0xea84f003a9c380,0x160180003805,0x4e2611c0007006,0xea86f203a9c0c8,0x4e3292c138c049,0x4e4093c138f84e,0x4e449581390a50,0x4e485641394a57],[0x103e03d03c006002,0x100500300100800f,0x1700700d00a016,0x1c7183aa13c2,0xea86b200005bc6,0x4e3e138138f24d,0x4e42940139024f,0x4e32550138c352,0x4e4695c1394256,20521305],[0x101100f002005016,0x101b039040025035,0xe01700700a,0xea8af083aa21c2,20496392],[0x100f016006005002,0x100d00a003001008,0x3900b00e017007,0xea8ef083aa31c2,0x229580020354,108569]]) (
L [[0x101500a011007006,0x100d005003002026,45070,0xeaf07083abbbc0,61590466]])) (
L [[0x1011007005003001,0x100203506802502a,0xb00e00d00a,20510722],[0x1007005003006001,0x100e01b015002048,40971,0xeac87203ab1a80,0xeacd0243ab2bc8],[0x100a007005003001,0xb00e002015,0xead07083ab3bc0,0x4e400203ab4bc2],[0x1007017005003001,0x100d00a00202604a,45070,0xea961281390808,0xeaac9283aa714a,0x4e6e04c3aadb4a],[0x101b008005016006,0x100d00202a039040,0xe00b01700700a,0x229583ab5281,108569],[0x102a011005004016,0x1002039040035025,0x1700700a00d003,0x160183ab5bc0,0x4e3002000071c6,55954],[0x100a00801100d006,0x100300201506f06c,0xb017007005001,0xead8a04138a840,0x4e669143aaba84,0x4e6e92c139aa48,0xeada64c0007011,20562260],[0x103501500a004006,0x1001003002073070,0x701700501600d,0xeadc2103a99840,0x4e6e92c139a245,0x160683ab688e,29402]])) (N (
L [[0x100f00a01100d006,0x1003048044043002,0xb017007005001,0xea92f083aa41c2,0x4e2811c0007006,0xea94934139624b,0xea98a4c3aa5a50,61499732],[0x100f03500a006002,0x1001003008053052,0x1701b005016011,0xea9c92c138ba47,0xeaa0e3c3aa788f,0xeaa444c3aa8950,0x160680003ad9,28698],[0x103500200f00a006,0x100d01105c05b015,0x7016005003001,0xeaa8f083aa99c2,0x1c718000bbc5,0x4e2811c0005bc6,0xeaaa9341398a4b,0xeaae24c3aab250,61522260],[0x100f01100a006002,0x1003001008064063,0xe01700700d005,0xeab4f083aac9c2,0x4e2e9340005bc6,0xeab85503aada50],[0x1008039006007002,0x100501600100300f,0xe00b00a00d,0xeabce403aae890],[0x102603900f002007,0x100d00a016005017,0x3800b00e,0xeac0f083aaf9c2,0x4e58128138c808,0x4e6604c1398a4a,20553747],[0x1007005006001003,0x100e00d00a002008,294923,61540992],[0x1004007005003001,0x100d00a002046047,45070,0x4e3c0203ab13c0,0x4e2e0283aa504a,0x4e6a04c3aaaa4a]]) (
L [[0x107707603500a006,0x1001003002015008,0x1700701600500d,0x1c0183ab7bc0,0x4e2a11c0005806,0x4e6892c3aa608a,0x4e6e940139aa4d,0xeae0e4c0008952,20562260],[0x101100a00d004006,0x100207b07a048015,0x17007005001003,0x160183ab8bc0,0xea6811c0007006,0x4e6e9401399a4b,61571731],[0x1026050039004007,0x1005016017038002,0xe00b00a00d,0xea9a10c138c801,0xeab090c3aa8943,0xeae42143aae343,20561934],[0x1038008039006007,0x1016005017003002,0x4800b00e00d00a,61578176],[0x100a00d016005006,0x1040035025015011,0x17007001002039,0x1c7540005815],[0x101501601100500a,0x100d001002039040,0xb00e007,0x4e500201391008],[0x102a011016005007,0x100a002035040025,0xb00e00d,0x4e520201391808],[0x100203501500a007,0xe00b005016,0xeae82141392001,0xeaece403aba890]]))
def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
def s0_k10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 73 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxHeartbeats 0 in
theorem s0_c10_0 : sp s0_k10 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c10_1 : sp s0_k10 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c10_2 : sp s0_k10 8 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c10_3 : sp s0_k10 8 24 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_c10_4 : sp s0_k10 1 32 := D (by decide +kernel)
theorem s0_C10 : sp s0_k10 33 0 := (rs s0_c10_0 (rs s0_c10_1 (rs s0_c10_2 (rs s0_c10_3 s0_c10_4))))
theorem s0_I10 : LevelNF true s0_T 10 33 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
def s0_stT11 : BTree (Nat × Nat) := 
L [(0x5004003002001,200712)]
def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stT11.get (0,0) i)
def s0_hT11 : BTree (List Nat) := 
L [[0x3801b00e00b001,0xea64d003a98840,0xea685043a99841,0xea6cd043a9aa41,0xea70d083a9b842,0xea7450c3a9c843,0xea78d0c3a9da43,0xea7c9103a9e944,0xea809183a9f846,0xea841203aa0847,0xea889243aa1a48,0xea8cd2c3aa284b,0xea905303aa384c,0xea94d303aa4a4c,0xea989343aa594d,0xea9c93c3aa684f,0xeaa05483aa7a50,61508178]]
def s0_h11 (i : Nat) : List Nat := s0_hT11.get [] i
def s0_k11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 33 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxHeartbeats 0 in
theorem s0_C11 : sp s0_k11 1 0 := D (by decide +kernel)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def s97_T : Nat := dup64 0xa8888880a0808080
def s97_R : List Nat := [0, 1, 2, 3, 4, 5]
def s97_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,21,29),(4,13,29),(5,11,43)]
theorem s97_B : baseOK s97_T s97_R s97_E = true := by decide +kernel
theorem s97_L : LowN false s97_R s97_T 8 := lower_down s34_L

def s115_T : Nat := dup64 0xeeeaeac8eca8a888
def s115_R : List Nat := [0, 1, 2, 3, 4, 5]
def s115_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21),(5,6,38)]
theorem s115_B : baseOK s115_T s115_R s115_E = true := by decide +kernel
theorem s115_L : LowN false s115_R s115_T 9 := lower_down s53_L

def s119_T : Nat := dup64 0xeee0eae0ece0a8a0
def s119_R : List Nat := [0, 1, 2, 3, 4, 5]
def s119_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22),(5,6,38)]
theorem s119_B : baseOK s119_T s119_R s119_E = true := by decide +kernel
theorem s119_L : LowN false s119_R s119_T 8 := lower_down s56_L

def s60_T : Nat := dup64 0xeee0eae0eae0c8c0
def s60_R : List Nat := [0, 1, 2, 3, 4, 5]
def s60_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,5,21),(5,5,37)]
theorem s60_B : baseOK s60_T s60_R s60_E = true := by decide +kernel
theorem s60_S0 : SliceN true s60_R s60_T (dup64 0xf0f0f0f0f0f0f0f,7,[3, 0, 1, 4, 5]) := ms (w:=0) s60_B s37_B s37_L (by decide +kernel)
def s60_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,7,[3,0,1,4,5])
  | _ => (0,0,[])
theorem s60_Y : ∀ i < 1, SliceN true s60_R s60_T (s60_zAt i) := by
  intro i hi; interval_cases i
  · exact s60_S0
def s60_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s60_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s60_cT.get (0,[]) i
def s60_cutAt (i : Nat) : CutV := mkCutF true s60_zAt (s60_cAt i)
def s60_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s60_kcAt (_ : Nat) : List Nat := []
def s60_permAt (_ : Nat) : List Nat := []
def s60_t : FTabs := ⟨1, s60_cutAt, [(6,64),(11,2048),(21,2097152),(37,0x2000000000),(58,0x400000000000000),(25,33554432),(7,128),(41,0x20000000000),(14,16384),(22,4194304),(38,0x4000000000)], 0, s60_kwAt, 0, s60_kcAt, 0, s60_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s60_W : FTabsP true s60_R s60_T s60_t :=
  ⟨cutsGoodF s60_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s60_T (s60_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s60_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s60_T (s60_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s60_st6 (_ : Nat) : List Nat := []
theorem s60_I6 : LevelNF true s60_T 6 0 s60_st6 := by intro j hj; omega
def s60_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s60_st7 (i : Nat) : List Nat := getW swAt (s60_stT7.get (0,0) i)
def s60_hT7 : BTree (List Nat) := 
L [[1]]
def s60_h7 (i : Nat) : List Nat := s60_hT7.get [] i
def s60_k7 (j : Nat) : Bool := stOKF true s60_T s60_t 6 0 s60_st6 (s60_st7 j) (s60_h7 j)
set_option maxHeartbeats 0 in
theorem s60_C7 : sp s60_k7 1 0 := D (by decide +kernel)
theorem s60_I7 : LevelNF true s60_T 7 1 s60_st7 := levelStepF s60_B s60_W s60_I6 s60_C7
theorem s60_L : LowN true s60_R s60_T 8 := lowSearchF s60_B s60_I7 (by omega) (by decide +kernel)

def s122_T : Nat := dup64 0xeee0eae0eae0c8c0
def s122_R : List Nat := [0, 1, 2, 3, 4, 5]
def s122_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,5,21),(5,5,37)]
theorem s122_B : baseOK s122_T s122_R s122_E = true := by decide +kernel
theorem s122_L : LowN false s122_R s122_T 8 := lower_down s60_L

def s124_T : Nat := dup64 0xeee0eae0ece0a800
def s124_R : List Nat := [0, 1, 2, 3, 4, 5]
def s124_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,5,21),(5,5,37)]
theorem s124_B : baseOK s124_T s124_R s124_E = true := by decide +kernel
theorem s124_L : LowN false s124_R s124_T 9 := lower_down s62_L

def s28_T : Nat := dup64 0xeae8ea00eae8ea00
def s28_R : List Nat := [0, 1, 2, 3, 4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (dup64 0xff00ff00ff00ff,5,[4, 0, 1, 2]) := ms (w:=0) s28_B s29_B s29_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[4,0,1,2])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 1, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_kcAt (_ : Nat) : List Nat := []
def s28_permAt (_ : Nat) : List Nat := []
def s28_t : FTabs := ⟨1, s28_cutAt, [(9,512),(14,16384),(19,524288),(21,2097152),(11,2048),(13,8192),(22,4194304),(25,33554432)], 0, s28_kwAt, 0, s28_kcAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s28_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st4 (_ : Nat) : List Nat := []
theorem s28_I4 : LevelNF true s28_T 4 0 s28_st4 := by intro j hj; omega
def s28_stT5 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s28_st5 (i : Nat) : List Nat := getW swAt (s28_stT5.get (0,0) i)
def s28_hT5 : BTree (List Nat) := 
L [[1]]
def s28_h5 (i : Nat) : List Nat := s28_hT5.get [] i
def s28_k5 (j : Nat) : Bool := stOKF true s28_T s28_t 4 0 s28_st4 (s28_st5 j) (s28_h5 j)
set_option maxHeartbeats 0 in
theorem s28_C5 : sp s28_k5 1 0 := D (by decide +kernel)
theorem s28_I5 : LevelNF true s28_T 5 1 s28_st5 := levelStepF s28_B s28_W s28_I4 s28_C5
theorem s28_L : LowN true s28_R s28_T 6 := lowSearchF s28_B s28_I5 (by omega) (by decide +kernel)

def s44_T : Nat := dup64 0xa888a880a8880000
def s44_R : List Nat := [0, 1, 2, 3, 4, 5]
def s44_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,25,29),(3,21,29),(4,3,19),(5,7,39)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_S0 : SliceN true s44_R s44_T (dup64 0xaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4, 5]) := ms (w:=1) s44_B s28_B s28_L (by decide +kernel)
def s44_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5])
  | _ => (0,0,[])
theorem s44_Y : ∀ i < 1, SliceN true s44_R s44_T (s44_zAt i) := by
  intro i hi; interval_cases i
  · exact s44_S0
def s44_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s44_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s44_cT.get (0,[]) i
def s44_cutAt (i : Nat) : CutV := mkCutF true s44_zAt (s44_cAt i)
def s44_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s44_kcAt (_ : Nat) : List Nat := []
def s44_permAt (_ : Nat) : List Nat := []
def s44_t : FTabs := ⟨1, s44_cutAt, [(19,524288),(29,0x20000000),(39,0x8000000000),(43,0x80000000000),(23,8388608),(27,0x8000000),(45,0x200000000000),(51,0x8000000000000)], 0, s44_kwAt, 0, s44_kcAt, 0, s44_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s44_W : FTabsP true s44_R s44_T s44_t :=
  ⟨cutsGoodF s44_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s44_T (s44_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s44_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s44_T (s44_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s44_st5 (_ : Nat) : List Nat := []
theorem s44_I5 : LevelNF true s44_T 5 0 s44_st5 := by intro j hj; omega
def s44_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,8)]
def s44_st6 (i : Nat) : List Nat := getW swAt (s44_stT6.get (0,0) i)
def s44_hT6 : BTree (List Nat) := 
L [[1]]
def s44_h6 (i : Nat) : List Nat := s44_hT6.get [] i
def s44_k6 (j : Nat) : Bool := stOKF true s44_T s44_t 5 0 s44_st5 (s44_st6 j) (s44_h6 j)
set_option maxHeartbeats 0 in
theorem s44_C6 : sp s44_k6 1 0 := D (by decide +kernel)
theorem s44_I6 : LevelNF true s44_T 6 1 s44_st6 := levelStepF s44_B s44_W s44_I5 s44_C6
theorem s44_L : LowN true s44_R s44_T 7 := lowSearchF s44_B s44_I6 (by omega) (by decide +kernel)

def s102_T : Nat := dup64 0xa888a880a8880000
def s102_R : List Nat := [0, 1, 2, 3, 4, 5]
def s102_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,25,29),(3,21,29),(4,3,19),(5,7,39)]
theorem s102_B : baseOK s102_T s102_R s102_E = true := by decide +kernel
theorem s102_L : LowN false s102_R s102_T 7 := lower_down s44_L

def s91_T : Nat := dup64 0xeae8ea00eae8ea00
def s91_R : List Nat := [0, 1, 2, 3, 4]
def s91_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s91_B : baseOK s91_T s91_R s91_E = true := by decide +kernel
theorem s91_L : LowN false s91_R s91_T 6 := lower_down s28_L

def s98_T : Nat := dup64 0xeaa8c888eaa8c888
def s98_R : List Nat := [0, 1, 2, 3, 4]
def s98_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s98_B : baseOK s98_T s98_R s98_E = true := by decide +kernel
theorem s98_L : LowN false s98_R s98_T 7 := lower_down s35_L

def s46_T : Nat := dup64 0x8880800088808000
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_S0 : SliceN true s46_R s46_T (dup64 0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := ms (w:=1) s46_B s29_B s29_L (by decide +kernel)
def s46_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | _ => (0,0,[])
theorem s46_Y : ∀ i < 1, SliceN true s46_R s46_T (s46_zAt i) := by
  intro i hi; interval_cases i
  · exact s46_S0
def s46_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s46_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s46_cT.get (0,[]) i
def s46_cutAt (i : Nat) : CutV := mkCutF true s46_zAt (s46_cAt i)
def s46_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s46_kcAt (_ : Nat) : List Nat := []
def s46_permAt (_ : Nat) : List Nat := []
def s46_t : FTabs := ⟨1, s46_cutAt, [(15,32768),(23,8388608),(27,0x8000000)], 0, s46_kwAt, 0, s46_kcAt, 0, s46_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s46_W : FTabsP true s46_R s46_T s46_t :=
  ⟨cutsGoodF s46_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s46_T (s46_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s46_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s46_T (s46_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s46_st4 (_ : Nat) : List Nat := []
theorem s46_I4 : LevelNF true s46_T 4 0 s46_st4 := by intro j hj; omega
def s46_stT5 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s46_st5 (i : Nat) : List Nat := getW swAt (s46_stT5.get (0,0) i)
def s46_hT5 : BTree (List Nat) := 
L [[1]]
def s46_h5 (i : Nat) : List Nat := s46_hT5.get [] i
def s46_k5 (j : Nat) : Bool := stOKF true s46_T s46_t 4 0 s46_st4 (s46_st5 j) (s46_h5 j)
set_option maxHeartbeats 0 in
theorem s46_C5 : sp s46_k5 1 0 := D (by decide +kernel)
theorem s46_I5 : LevelNF true s46_T 5 1 s46_st5 := levelStepF s46_B s46_W s46_I4 s46_C5
theorem s46_L : LowN true s46_R s46_T 6 := lowSearchF s46_B s46_I5 (by omega) (by decide +kernel)

def s104_T : Nat := dup64 0x8880800088808000
def s104_R : List Nat := [0, 1, 2, 3, 4]
def s104_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23)]
theorem s104_B : baseOK s104_T s104_R s104_E = true := by decide +kernel
theorem s104_L : LowN false s104_R s104_T 6 := lower_down s46_L

def s100_T : Nat := dup64 0xa8888880a8888880
def s100_R : List Nat := [0, 1, 2, 3, 4]
def s100_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s100_B : baseOK s100_T s100_R s100_E = true := by decide +kernel
theorem s100_L : LowN false s100_R s100_T 7 := lower_down s37_L

def s94_T : Nat := dup64 0xeae8eae8eae8eae8
def s94_R : List Nat := [0, 1, 2, 3]
def s94_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s94_B : baseOK s94_T s94_R s94_E = true := by decide +kernel
theorem s94_L : LowN false s94_R s94_T 5 := lower_down s31_L

def s101_T : Nat := dup64 0xeeeaeac8eee0eac0
def s101_R : List Nat := [0, 1, 2, 3, 4, 5]
def s101_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s101_B : baseOK s101_T s101_R s101_E = true := by decide +kernel
theorem s101_L : LowN false s101_R s101_T 9 := lower_down s38_L

def s106_T : Nat := dup64 0xeeeaeaeaeec0e0c0
def s106_R : List Nat := [0, 1, 2, 3, 4, 5]
def s106_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,9,25),(5,1,33)]
theorem s106_B : baseOK s106_T s106_R s106_E = true := by decide +kernel
theorem s106_L : LowN false s106_R s106_T 7 := lower_down s48_L

def s82_T : Nat := dup64 0xeeeaece8eeeaec00
def s82_R : List Nat := [0, 1, 2, 3, 4, 5]
def s82_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,1,17),(5,3,35)]
theorem s82_B : baseOK s82_T s82_R s82_E = true := by decide +kernel
theorem s82_L : LowN false s82_R s82_T 8 := lower_down s19_L

def s95_T : Nat := dup64 0xeee0eac0eee0eac0
def s95_R : List Nat := [0, 1, 2, 3, 4]
def s95_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s95_B : baseOK s95_T s95_R s95_E = true := by decide +kernel
theorem s95_L : LowN false s95_R s95_T 7 := lower_down s32_L

def s65_T : Nat := dup64 0xeaaac080eaaac080
def s65_R : List Nat := [0, 1, 2, 3, 4]
def s65_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem s65_B : baseOK s65_T s65_R s65_E = true := by decide +kernel
theorem s65_L : LowN false s65_R s65_T 5 := lower_down s2_L

def s92_T : Nat := dup64 0xa880a880a880a880
def s92_R : List Nat := [0, 1, 2, 3]
def s92_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s92_B : baseOK s92_T s92_R s92_E = true := by decide +kernel
theorem s92_L : LowN false s92_R s92_T 5 := lower_down s29_L

def s76_T : Nat := dup64 0xa888a080a888a080
def s76_R : List Nat := [0, 1, 2, 3, 4]
def s76_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s76_B : baseOK s76_T s76_R s76_E = true := by decide +kernel
theorem s76_L : LowN false s76_R s76_T 5 := lower_down s13_L

def s107_T : Nat := dup64 0xfeeefaeafeeefaea
def s107_R : List Nat := [0, 1, 2, 3, 4]
def s107_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s107_B : baseOK s107_T s107_R s107_E = true := by decide +kernel
theorem s107_L : LowN false s107_R s107_T 5 := lower_down s39_L

def s112_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s112_R : List Nat := [0, 1, 2, 3, 4]
def s112_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s112_B : baseOK s112_T s112_R s112_E = true := by decide +kernel
theorem s112_L : LowN false s112_R s112_T 5 := lower_down s41_L

def s66_T : Nat := dup64 0xeac8eac8eac8eac8
def s66_R : List Nat := [0, 1, 2, 3]
def s66_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s66_B : baseOK s66_T s66_R s66_E = true := by decide +kernel
theorem s66_L : LowN false s66_R s66_T 4 := lower_down s3_L

def s89_T : Nat := dup64 0xeac8eac0eac8eac0
def s89_R : List Nat := [0, 1, 2, 3, 4]
def s89_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s89_B : baseOK s89_T s89_R s89_E = true := by decide +kernel
theorem s89_L : LowN false s89_R s89_T 5 := lower_down s26_L

def s111_T : Nat := dup64 0xeeeaece0eeeaece0
def s111_R : List Nat := [0, 1, 2, 3, 4]
def s111_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
theorem s111_B : baseOK s111_T s111_R s111_E = true := by decide +kernel
theorem s111_L : LowN false s111_R s111_T 5 := lower_down s50_L

def s93_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s93_R : List Nat := [0, 1, 2]
def s93_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s93_B : baseOK s93_T s93_R s93_E = true := by decide +kernel
theorem s93_L : LowN false s93_R s93_T 4 := lower_down s30_L

def s110_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s110_R : List Nat := [0, 1, 2, 3, 4]
def s110_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s110_B : baseOK s110_T s110_R s110_E = true := by decide +kernel
theorem s110_L : LowN false s110_R s110_T 5 := lower_down s42_L

def s114_T : Nat := dup64 0xa8a8a800a888a000
def s114_R : List Nat := [0, 1, 2, 3, 4, 5]
def s114_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,11,43)]
theorem s114_B : baseOK s114_T s114_R s114_E = true := by decide +kernel
theorem s114_L : LowN false s114_R s114_T 8 := lower_down s52_L

def s117_T : Nat := dup64 0xeaa8c080ea00c000
def s117_R : List Nat := [0, 1, 2, 3, 4, 5]
def s117_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,9,25),(5,7,39)]
theorem s117_B : baseOK s117_T s117_R s117_E = true := by decide +kernel
theorem s117_L : LowN false s117_R s117_T 8 := lower_down s54_L

def s121_T : Nat := dup64 0xeaa8c888e0a00000
def s121_R : List Nat := [0, 1, 2, 3, 4, 5]
def s121_E : List (Nat × Nat × Nat) := [(0,20,21),(1,28,30),(2,17,21),(3,22,30),(4,5,21),(5,3,35)]
theorem s121_B : baseOK s121_T s121_R s121_E = true := by decide +kernel
theorem s121_L : LowN false s121_R s121_T 9 := lower_down s58_L

def s99_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s99_R : List Nat := [0, 1, 2, 3]
def s99_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s99_B : baseOK s99_T s99_R s99_E = true := by decide +kernel
theorem s99_L : LowN false s99_R s99_T 6 := lower_down s36_L

def s116_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s116_R : List Nat := [0, 1, 2, 3, 4]
def s116_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s116_B : baseOK s116_T s116_R s116_E = true := by decide +kernel
theorem s116_L : LowN false s116_R s116_T 7 := lower_down s43_L

def s123_T : Nat := dup64 0xeaa8c888e0a0c000
def s123_R : List Nat := [0, 1, 2, 3, 4, 5]
def s123_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,3,35)]
theorem s123_B : baseOK s123_T s123_R s123_E = true := by decide +kernel
theorem s123_L : LowN false s123_R s123_T 9 := lower_down s61_L

def s125_T : Nat := dup64 0xeac8e000eac8e000
def s125_R : List Nat := [0, 1, 2, 3, 4]
def s125_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem s125_B : baseOK s125_T s125_R s125_E = true := by decide +kernel
theorem s125_L : LowN false s125_R s125_T 7 := lower_down s59_L

def s118_T : Nat := dup64 0xeaa8c080eaa8c080
def s118_R : List Nat := [0, 1, 2, 3, 4]
def s118_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s118_B : baseOK s118_T s118_R s118_E = true := by decide +kernel
theorem s118_L : LowN false s118_R s118_T 7 := lower_down s55_L

def s120_T : Nat := dup64 0xeee0eae0eee0eae0
def s120_R : List Nat := [0, 1, 2, 3, 4]
def s120_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s120_B : baseOK s120_T s120_R s120_E = true := by decide +kernel
theorem s120_L : LowN false s120_R s120_T 5 := lower_down s57_L

def s63_T : Nat := mk128 0xfac8eac8f8c8a800 0xeac8e0c0a888a000
def s63_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s63_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,6,38),(6,11,75)]
theorem s63_B : baseOK s63_T s63_R s63_E = true := by decide +kernel
theorem s63_S0 : SliceN false s63_R s63_T (dup64 0x3333333333333333,8,[3, 0, 2, 4, 6, 5]) := ms (w:=0) s63_B s97_B s97_L (by decide +kernel)
theorem s63_S1 : SliceN false s63_R s63_T (dup64 0xff00ff00ff00ff00,9,[0, 2, 1, 4, 6, 5]) := ms (w:=8) s63_B s115_B s115_L (by decide +kernel)
theorem s63_S2 : SliceN false s63_R s63_T (dup64 0xffff0000ffff0000,8,[0, 2, 1, 3, 6, 5]) := ms (w:=16) s63_B s119_B s119_L (by decide +kernel)
theorem s63_S3 : SliceN false s63_R s63_T (dup64 0xffffffff00000000,8,[0, 2, 1, 3, 4, 6]) := ms (w:=32) s63_B s122_B s122_L (by decide +kernel)
theorem s63_S4 : SliceN false s63_R s63_T (mk128 0xffffffffffffffff 0,9,[0, 2, 1, 3, 4, 5]) := ms (w:=64) s63_B s124_B s124_L (by decide +kernel)
theorem s63_S5 : SliceN false s63_R s63_T (dup64 0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 5, 4, 6]) := ms (w:=0) s63_B s102_B s102_L (by decide +kernel)
theorem s63_S6 : SliceN false s63_R s63_T (dup64 0xa0a0a0a0a0a0a0a,6,[1, 3, 5, 4, 6]) := ms (w:=1) s63_B s91_B s91_L (by decide +kernel)
theorem s63_S7 : SliceN false s63_R s63_T (dup64 0x3300330033003300,7,[0, 2, 4, 6, 5]) := ms (w:=8) s63_B s98_B s98_L (by decide +kernel)
theorem s63_S8 : SliceN false s63_R s63_T (dup64 0xf0f00000f0f,6,[0, 6, 1, 3, 5]) := ms (w:=0) s63_B s104_B s104_L (by decide +kernel)
theorem s63_S9 : SliceN false s63_R s63_T (dup64 0x3333333300000000,7,[3, 0, 2, 4, 6]) := ms (w:=32) s63_B s100_B s100_L (by decide +kernel)
theorem s63_S10 : SliceN false s63_R s63_T (mk128 0xa0a0a0a0a0a0a0a 0,5,[1, 3, 5, 4]) := ms (w:=65) s63_B s94_B s94_L (by decide +kernel)
theorem s63_S11 : SliceN false s63_R s63_T (dup64 0xcccccccccccccccc,9,[0, 2, 5, 4, 6, 3]) := ms (w:=2) s63_B s101_B s101_L (by decide +kernel)
theorem s63_S12 : SliceN false s63_R s63_T (dup64 0xf0f0f0f0f0f0f0f0,7,[1, 3, 0, 4, 6, 5]) := ms (w:=4) s63_B s106_B s106_L (by decide +kernel)
theorem s63_S13 : SliceN false s63_R s63_T (dup64 0xaaaaaaaaaaaaaaaa,8,[1, 3, 5, 2, 4, 6]) := ms (w:=1) s63_B s82_B s82_L (by decide +kernel)
theorem s63_S14 : SliceN false s63_R s63_T (0xaaaaaaaaaaaaaaaa,7,[1, 3, 2, 4, 5]) := ms (w:=1) s63_B s95_B s95_L (by decide +kernel)
theorem s63_S15 : SliceN false s63_R s63_T (dup64 0x5050505050505050,5,[1, 4, 6, 3, 5]) := ms (w:=4) s63_B s65_B s65_L (by decide +kernel)
theorem s63_S16 : SliceN false s63_R s63_T (dup64 0xa0a00000a0a,5,[6, 1, 3, 5]) := ms (w:=1) s63_B s92_B s92_L (by decide +kernel)
theorem s63_S17 : SliceN false s63_R s63_T (dup64 0x3333000033330000,5,[3, 0, 2, 6, 5]) := ms (w:=16) s63_B s76_B s76_L (by decide +kernel)
theorem s63_S18 : SliceN false s63_R s63_T (dup64 0xc0c0c0c0c0c0c0c0,5,[5, 0, 4, 6, 3]) := ms (w:=6) s63_B s107_B s107_L (by decide +kernel)
theorem s63_S19 : SliceN false s63_R s63_T (dup64 0xf0f0f0f0,5,[4, 0, 3, 6, 1]) := ms (w:=4) s63_B s112_B s112_L (by decide +kernel)
theorem s63_S20 : SliceN false s63_R s63_T (dup64 0x3300000033000000,4,[0, 2, 6, 5]) := ms (w:=24) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S21 : SliceN false s63_R s63_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4]) := ms (w:=4) s63_B s89_B s89_L (by decide +kernel)
theorem s63_S22 : SliceN false s63_R s63_T (mk128 0xf0f0f0f0f0f0f0f0 0,5,[1, 3, 4, 0, 5]) := ms (w:=68) s63_B s111_B s111_L (by decide +kernel)
theorem s63_S23 : SliceN false s63_R s63_T (mk128 0x3333333333333333 0,5,[3, 0, 2, 4, 5]) := ms (w:=64) s63_B s76_B s76_L (by decide +kernel)
theorem s63_S24 : SliceN false s63_R s63_T (mk128 0xa0a00000a0a 0,4,[1, 3, 5]) := ms (w:=65) s63_B s93_B s93_L (by decide +kernel)
theorem s63_S25 : SliceN false s63_R s63_T (dup64 0xf0f00000f0f00000,5,[1, 3, 0, 6, 5]) := ms (w:=20) s63_B s110_B s110_L (by decide +kernel)
theorem s63_S26 : SliceN false s63_R s63_T (mk128 0x3300330033003300 0,4,[0, 2, 4, 5]) := ms (w:=72) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S27 : SliceN false s63_R s63_T (dup64 0xff00ff00ff00ff,8,[1, 0, 2, 5, 4, 6]) := ms (w:=0) s63_B s114_B s114_L (by decide +kernel)
theorem s63_S28 : SliceN false s63_R s63_T (dup64 0xffff0000ffff,8,[0, 1, 5, 2, 3, 6]) := ms (w:=0) s63_B s117_B s117_L (by decide +kernel)
theorem s63_S29 : SliceN false s63_R s63_T (dup64 0xffffffff,9,[0, 2, 4, 6, 1, 3]) := ms (w:=0) s63_B s121_B s121_L (by decide +kernel)
theorem s63_S30 : SliceN false s63_R s63_T (dup64 0x3300330000000000,6,[0, 2, 4, 6]) := ms (w:=40) s63_B s99_B s99_L (by decide +kernel)
theorem s63_S31 : SliceN false s63_R s63_T (dup64 0xff000000ff000000,7,[0, 2, 6, 1, 5]) := ms (w:=24) s63_B s116_B s116_L (by decide +kernel)
theorem s63_S32 : SliceN false s63_R s63_T (0xffff0000ffff0000,7,[0, 1, 2, 5, 3]) := ms (w:=16) s63_B s98_B s98_L (by decide +kernel)
theorem s63_S33 : SliceN false s63_R s63_T (dup64 0xffff00000000,5,[0, 1, 2, 3, 6]) := ms (w:=32) s63_B s112_B s112_L (by decide +kernel)
theorem s63_S34 : SliceN false s63_R s63_T (0xffffffff00000000,5,[0, 1, 2, 3, 4]) := ms (w:=32) s63_B s112_B s112_L (by decide +kernel)
theorem s63_S35 : SliceN false s63_R s63_T (dup64 0xcccccccc,7,[0, 4, 2, 6, 3]) := ms (w:=2) s63_B s98_B s98_L (by decide +kernel)
theorem s63_S36 : SliceN false s63_R s63_T (mk128 0xffff00000000 0,4,[0, 1, 2, 3]) := ms (w:=96) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S37 : SliceN false s63_R s63_T (dup64 0xff0000000000,4,[0, 2, 1, 6]) := ms (w:=40) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S38 : SliceN false s63_R s63_T (0xffffffffffffffff,9,[0, 1, 2, 5, 3, 4]) := ms (w:=0) s63_B s123_B s123_L (by decide +kernel)
theorem s63_S39 : SliceN false s63_R s63_T (dup64 0xcc00cc00cc00cc,7,[0, 2, 5, 4, 6]) := ms (w:=2) s63_B s95_B s95_L (by decide +kernel)
theorem s63_S40 : SliceN false s63_R s63_T (mk128 0xffffffff 0,7,[0, 2, 4, 1, 3]) := ms (w:=64) s63_B s125_B s125_L (by decide +kernel)
theorem s63_S41 : SliceN false s63_R s63_T (dup64 0x5050000050500000,4,[1, 6, 3, 5]) := ms (w:=20) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S42 : SliceN false s63_R s63_T (0xf0f00000f0f00000,4,[0, 1, 5, 3]) := ms (w:=20) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S43 : SliceN false s63_R s63_T (mk128 0xff000000ff00 0,6,[0, 1, 2, 5]) := ms (w:=72) s63_B s99_B s99_L (by decide +kernel)
theorem s63_S44 : SliceN false s63_R s63_T (mk128 0xf0f0f0f0 0,4,[3, 4, 1, 0]) := ms (w:=68) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S45 : SliceN false s63_R s63_T (mk128 0x5050505050505050 0,4,[1, 4, 3, 5]) := ms (w:=68) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S46 : SliceN false s63_R s63_T (0xff00ff00ff00ff00,7,[0, 2, 1, 5, 4]) := ms (w:=8) s63_B s98_B s98_L (by decide +kernel)
theorem s63_S47 : SliceN false s63_R s63_T (dup64 0xcc00cc00cc00cc00,7,[0, 2, 5, 4, 6]) := ms (w:=10) s63_B s116_B s116_L (by decide +kernel)
theorem s63_S48 : SliceN false s63_R s63_T (dup64 0xcc000000cc00,4,[0, 2, 5, 6]) := ms (w:=10) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S49 : SliceN false s63_R s63_T (dup64 0xc0c0c0c0,4,[0, 4, 6, 3]) := ms (w:=6) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S50 : SliceN false s63_R s63_T (mk128 0xaaaaaaaa 0,4,[1, 3, 2, 4]) := ms (w:=65) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S51 : SliceN false s63_R s63_T (dup64 0xff000000ff00,7,[0, 2, 1, 5, 6]) := ms (w:=8) s63_B s98_B s98_L (by decide +kernel)
theorem s63_S52 : SliceN false s63_R s63_T (mk128 0xffff0000ffff 0,7,[0, 1, 5, 2, 3]) := ms (w:=64) s63_B s118_B s118_L (by decide +kernel)
theorem s63_S53 : SliceN false s63_R s63_T (mk128 0xff00ff00ff00ff00 0,7,[0, 2, 4, 1, 5]) := ms (w:=72) s63_B s116_B s116_L (by decide +kernel)
theorem s63_S54 : SliceN false s63_R s63_T (mk128 0xffff0000 0,4,[1, 2, 3, 0]) := ms (w:=80) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S55 : SliceN false s63_R s63_T (dup64 0xcc00cc00,6,[0, 2, 4, 6]) := ms (w:=10) s63_B s99_B s99_L (by decide +kernel)
theorem s63_S56 : SliceN false s63_R s63_T (0xff000000ff000000,6,[0, 1, 2, 5]) := ms (w:=24) s63_B s99_B s99_L (by decide +kernel)
theorem s63_S57 : SliceN false s63_R s63_T (0xcc00cc00cc00cc00,4,[0, 2, 5, 4]) := ms (w:=10) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S58 : SliceN false s63_R s63_T (dup64 0xffff000000000000,5,[0, 2, 1, 3, 6]) := ms (w:=48) s63_B s120_B s120_L (by decide +kernel)
theorem s63_S59 : SliceN false s63_R s63_T (0xffff000000000000,4,[0, 1, 2, 3]) := ms (w:=48) s63_B s66_B s66_L (by decide +kernel)
theorem s63_S60 : SliceN false s63_R s63_T (dup64 0xff00ff0000000000,7,[0, 2, 1, 4, 6]) := ms (w:=40) s63_B s116_B s116_L (by decide +kernel)
theorem s63_S61 : SliceN false s63_R s63_T (0xff00ff0000000000,4,[0, 2, 1, 4]) := ms (w:=40) s63_B s66_B s66_L (by decide +kernel)
def s63_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,8,[3,0,2,4,6,5])
  | 1 => (dup64 0xff00ff00ff00ff00,9,[0,2,1,4,6,5])
  | 2 => (dup64 0xffff0000ffff0000,8,[0,2,1,3,6,5])
  | 3 => (dup64 0xffffffff00000000,8,[0,2,1,3,4,6])
  | 4 => (mk128 0xffffffffffffffff 0,9,[0,2,1,3,4,5])
  | 5 => (dup64 0xf0f0f0f0f0f0f0f,7,[0,1,3,5,4,6])
  | 6 => (dup64 0xa0a0a0a0a0a0a0a,6,[1,3,5,4,6])
  | 7 => (dup64 0x3300330033003300,7,[0,2,4,6,5])
  | 8 => (dup64 0xf0f00000f0f,6,[0,6,1,3,5])
  | 9 => (dup64 0x3333333300000000,7,[3,0,2,4,6])
  | 10 => (mk128 0xa0a0a0a0a0a0a0a 0,5,[1,3,5,4])
  | 11 => (dup64 0xcccccccccccccccc,9,[0,2,5,4,6,3])
  | 12 => (dup64 0xf0f0f0f0f0f0f0f0,7,[1,3,0,4,6,5])
  | 13 => (dup64 0xaaaaaaaaaaaaaaaa,8,[1,3,5,2,4,6])
  | 14 => (0xaaaaaaaaaaaaaaaa,7,[1,3,2,4,5])
  | 15 => (dup64 0x5050505050505050,5,[1,4,6,3,5])
  | 16 => (dup64 0xa0a00000a0a,5,[6,1,3,5])
  | 17 => (dup64 0x3333000033330000,5,[3,0,2,6,5])
  | 18 => (dup64 0xc0c0c0c0c0c0c0c0,5,[5,0,4,6,3])
  | 19 => (dup64 0xf0f0f0f0,5,[4,0,3,6,1])
  | 20 => (dup64 0x3300000033000000,4,[0,2,6,5])
  | 21 => (0xf0f0f0f0f0f0f0f0,5,[0,1,5,3,4])
  | 22 => (mk128 0xf0f0f0f0f0f0f0f0 0,5,[1,3,4,0,5])
  | 23 => (mk128 0x3333333333333333 0,5,[3,0,2,4,5])
  | 24 => (mk128 0xa0a00000a0a 0,4,[1,3,5])
  | 25 => (dup64 0xf0f00000f0f00000,5,[1,3,0,6,5])
  | 26 => (mk128 0x3300330033003300 0,4,[0,2,4,5])
  | 27 => (dup64 0xff00ff00ff00ff,8,[1,0,2,5,4,6])
  | 28 => (dup64 0xffff0000ffff,8,[0,1,5,2,3,6])
  | 29 => (dup64 0xffffffff,9,[0,2,4,6,1,3])
  | 30 => (dup64 0x3300330000000000,6,[0,2,4,6])
  | 31 => (dup64 0xff000000ff000000,7,[0,2,6,1,5])
  | 32 => (0xffff0000ffff0000,7,[0,1,2,5,3])
  | 33 => (dup64 0xffff00000000,5,[0,1,2,3,6])
  | 34 => (0xffffffff00000000,5,[0,1,2,3,4])
  | 35 => (dup64 0xcccccccc,7,[0,4,2,6,3])
  | 36 => (mk128 0xffff00000000 0,4,[0,1,2,3])
  | 37 => (dup64 0xff0000000000,4,[0,2,1,6])
  | 38 => (0xffffffffffffffff,9,[0,1,2,5,3,4])
  | 39 => (dup64 0xcc00cc00cc00cc,7,[0,2,5,4,6])
  | 40 => (mk128 0xffffffff 0,7,[0,2,4,1,3])
  | 41 => (dup64 0x5050000050500000,4,[1,6,3,5])
  | 42 => (0xf0f00000f0f00000,4,[0,1,5,3])
  | 43 => (mk128 0xff000000ff00 0,6,[0,1,2,5])
  | 44 => (mk128 0xf0f0f0f0 0,4,[3,4,1,0])
  | 45 => (mk128 0x5050505050505050 0,4,[1,4,3,5])
  | 46 => (0xff00ff00ff00ff00,7,[0,2,1,5,4])
  | 47 => (dup64 0xcc00cc00cc00cc00,7,[0,2,5,4,6])
  | 48 => (dup64 0xcc000000cc00,4,[0,2,5,6])
  | 49 => (dup64 0xc0c0c0c0,4,[0,4,6,3])
  | 50 => (mk128 0xaaaaaaaa 0,4,[1,3,2,4])
  | 51 => (dup64 0xff000000ff00,7,[0,2,1,5,6])
  | 52 => (mk128 0xffff0000ffff 0,7,[0,1,5,2,3])
  | 53 => (mk128 0xff00ff00ff00ff00 0,7,[0,2,4,1,5])
  | 54 => (mk128 0xffff0000 0,4,[1,2,3,0])
  | 55 => (dup64 0xcc00cc00,6,[0,2,4,6])
  | 56 => (0xff000000ff000000,6,[0,1,2,5])
  | 57 => (0xcc00cc00cc00cc00,4,[0,2,5,4])
  | 58 => (dup64 0xffff000000000000,5,[0,2,1,3,6])
  | 59 => (0xffff000000000000,4,[0,1,2,3])
  | 60 => (dup64 0xff00ff0000000000,7,[0,2,1,4,6])
  | 61 => (0xff00ff0000000000,4,[0,2,1,4])
  | _ => (0,0,[])
theorem s63_Y : ∀ i < 62, SliceN false s63_R s63_T (s63_zAt i) := by
  intro i hi; interval_cases i
  · exact s63_S0
  · exact s63_S1
  · exact s63_S2
  · exact s63_S3
  · exact s63_S4
  · exact s63_S5
  · exact s63_S6
  · exact s63_S7
  · exact s63_S8
  · exact s63_S9
  · exact s63_S10
  · exact s63_S11
  · exact s63_S12
  · exact s63_S13
  · exact s63_S14
  · exact s63_S15
  · exact s63_S16
  · exact s63_S17
  · exact s63_S18
  · exact s63_S19
  · exact s63_S20
  · exact s63_S21
  · exact s63_S22
  · exact s63_S23
  · exact s63_S24
  · exact s63_S25
  · exact s63_S26
  · exact s63_S27
  · exact s63_S28
  · exact s63_S29
  · exact s63_S30
  · exact s63_S31
  · exact s63_S32
  · exact s63_S33
  · exact s63_S34
  · exact s63_S35
  · exact s63_S36
  · exact s63_S37
  · exact s63_S38
  · exact s63_S39
  · exact s63_S40
  · exact s63_S41
  · exact s63_S42
  · exact s63_S43
  · exact s63_S44
  · exact s63_S45
  · exact s63_S46
  · exact s63_S47
  · exact s63_S48
  · exact s63_S49
  · exact s63_S50
  · exact s63_S51
  · exact s63_S52
  · exact s63_S53
  · exact s63_S54
  · exact s63_S55
  · exact s63_S56
  · exact s63_S57
  · exact s63_S58
  · exact s63_S59
  · exact s63_S60
  · exact s63_S61
def s63_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (N (N (N (
L [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
L [(9,[(0,1,3),(1,5,4)]),(11,[(0,0,4)]),(0,[(0,1,3)]),(7,[(0,0,2)]),(11,[(0,0,3)]),(30,[(0,0,2)]),(38,[(1,1,2)]),(29,[(0,0,2)])])) (N (
L [(45,[]),(46,[]),(30,[(0,1,3)]),(9,[(1,2,4)]),(40,[(0,0,3)]),(9,[(0,3,4)]),(30,[(0,2,3)]),(9,[(1,3,4)])]) (
L [(11,[(0,1,3),(1,6,0)]),(11,[(1,1,3),(0,6,0)]),(38,[(0,1,3),(1,2,3)]),(11,[(0,1,4),(1,6,0)]),(11,[(0,3,4),(1,6,0)]),(11,[(0,3,4),(1,6,2)]),(11,[(0,0,3),(1,6,1)]),(11,[(0,0,4),(1,6,1)])]))) (N (N (
L [(30,[]),(11,[(1,0,3)]),(31,[]),(32,[]),(33,[]),(13,[(1,0,2)]),(11,[(0,3,4)]),(34,[])]) (
L [(58,[]),(31,[(1,1,4)]),(27,[(1,2,3)]),(55,[(1,1,2)]),(55,[(0,1,2)]),(43,[(0,0,3)]),(32,[(0,0,3)]),(55,[(0,1,3)])])) (
L [(51,[(0,0,1)]),(31,[(0,0,1)]),(29,[(1,0,1),(0,6,4)]),(29,[(1,0,1)]),(0,[(1,1,2)]),(1,[(1,0,1)]),(7,[(1,0,1)]),(14,[(0,0,4)])]))) (N (N (N (
L [(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[])]) (
L [(14,[(1,0,4)]),(43,[(1,2,3)]),(11,[(1,0,3),(0,6,1)]),(30,[(1,0,2),(0,4,1)]),(30,[(1,0,2)]),(11,[(1,0,3),(0,6,4)]),(30,[(1,0,2),(0,4,3)]),(39,[(1,0,3)])])) (
L [(47,[(1,1,4)]),(11,[(1,3,4)]),(50,[]),(47,[(1,3,4)]),(51,[]),(52,[]),(53,[]),(29,[(0,0,1)])])) (N (N (
L [(41,[]),(0,[(0,2,3)]),(7,[(0,1,2)]),(9,[(0,2,3)]),(42,[]),(30,[(0,1,2)]),(29,[(0,1,2)]),(43,[(0,0,1)])]) (
L [(7,[(0,0,3)]),(30,[(0,0,3)]),(39,[(0,0,4)]),(32,[(0,1,3)]),(56,[(0,1,3)]),(59,[]),(11,[(1,0,4)]),(11,[(1,0,4),(0,6,1)])])) (
L [(39,[(1,1,3)]),(38,[(1,2,3)]),(39,[(0,1,4)]),(11,[(0,1,4)]),(39,[(1,1,4)]),(27,[(0,4,5)]),(39,[(0,3,4)]),(39,[(1,3,4)])])))) (N (N (N (N (
L [(8,[]),(9,[]),(10,[]),(11,[(1,0,1)]),(12,[]),(11,[]),(13,[]),(14,[])]) (
L [(39,[(0,0,3)]),(35,[(0,0,1)]),(28,[(0,1,2)]),(52,[(0,1,2)]),(29,[(0,0,2),(0,1,2)]),(43,[(0,1,3)]),(40,[(0,0,2)]),(38,[(1,1,3)])])) (N (
L [(47,[]),(48,[]),(11,[(0,1,3)]),(39,[(0,1,3)]),(11,[(1,1,3)]),(49,[]),(47,[(1,1,3)]),(11,[(1,1,4)])]) (
L [(39,[(0,1,4),(1,5,0)]),(11,[(1,1,4),(0,6,0)]),(43,[(1,1,3)]),(11,[(1,3,4),(0,6,0)]),(61,[]),(60,[(1,3,4)])]))) (N (N (
L [(35,[]),(0,[(0,3,4)]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(4,[(0,0,2)])]) (
L [(35,[(0,1,3)]),(55,[(0,2,3)]),(31,[(1,0,4)]),(9,[(0,1,4),(1,5,2)]),(31,[(1,1,3)]),(11,[(0,0,4),(1,6,3)]),(31,[(1,3,4)]),(0,[(0,1,4)])])) (
L [(29,[(1,0,1),(0,6,5)]),(29,[(1,0,1),(0,6,2)]),(29,[(1,0,1),(0,6,3)]),(55,[]),(56,[]),(31,[(1,0,1)]),(40,[(0,0,4)]),(43,[])]))) (N (N (N (
L [(4,[(0,0,2),(1,6,1)]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[])]) (
L [(35,[(1,0,1)]),(47,[(1,0,3)]),(29,[(1,0,2)]),(29,[(1,0,2),(0,6,3)]),(39,[(1,0,3),(0,5,4)]),(57,[]),(29,[(1,0,2),(0,6,1)]),(29,[(1,0,2),(0,6,5)])])) (
L [(0,[(0,1,2)]),(35,[(0,0,2)]),(7,[(0,0,1)]),(40,[(0,0,1)]),(38,[(0,1,3)]),(1,[(0,0,1)]),(11,[(0,0,1)]),(54,[])])) (N (N (
L [(29,[(1,1,2)]),(9,[(1,2,3)]),(30,[(1,1,2)]),(32,[(0,0,1)]),(0,[(0,2,4)]),(7,[(0,1,3)]),(9,[(0,2,4)]),(44,[])]) (
L [(11,[(1,0,4),(0,6,3)]),(39,[(1,0,4)]),(47,[(1,0,4)]),(39,[(1,0,4),(0,5,3)]),(9,[(1,1,4)]),(60,[(1,0,4)]),(9,[(1,1,4),(0,5,3)]),(40,[(0,1,4)])])) (
L [(39,[(1,3,4),(0,5,0)]),(29,[(1,1,2),(0,6,0)]),(9,[(0,1,3),(1,5,2)]),(11,[(1,0,1),(0,6,3)]),(11,[(0,0,3),(1,6,4)]),(40,[(0,1,3)]),(4,[(1,1,2)]),(39,[(0,0,3),(1,5,4)])]))))
def s63_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s63_cT.get (0,[]) i
def s63_cutAt (i : Nat) : CutV := mkCutF false s63_zAt (s63_cAt i)
def s63_kwT : BTree KwD := N (N (N (N (N (N (N (
L [(57,76,56,13,41,92),(57,14,56,13,25,38),(105,28,104,13,41,92),(57,7,41,19,25,38),(86,11,70,19,22,75),(99,22,67,38,35,86),(19,60,22,57,21,38),(19,108,21,38,3,92)]) (
L [(57,67,49,75,25,99),(38,89,6,57,36,19),(92,67,84,75,76,19),(19,108,67,92,17,38),(13,90,12,19,73,92),(19,108,17,38,71,92),(86,35,82,38,71,19),(75,22,11,86,122,19)])) (
L [(92,35,89,38,108,19),(13,106,9,38,12,75),(13,114,12,99,25,38),(19,108,22,13,35,92),(13,106,12,75,9,38),(13,90,12,19,9,92),(92,11,88,13,28,75),(38,73,36,75,35,13)])) (N (
L [(13,50,12,19,25,38),(57,14,58,13,25,38),(75,60,73,38,11,92),(13,90,12,75,9,86),(75,28,74,13,11,92),(38,25,6,57,34,13),(13,50,14,19,41,38),(86,35,114,38,70,19)]) (
L [(75,60,11,92,106,57),(19,108,50,13,81,38),(38,73,100,75,34,13),(38,25,7,57,36,19),(19,76,82,13,3,92),(19,108,82,13,21,38),(13,50,12,19,41,38),(13,82,76,19,9,86)]))) (N (N (N (
L [(19,108,3,92,50,105),(57,76,60,13,41,92),(105,28,41,92,108,13),(75,28,11,92,106,13),(19,60,50,13,49,38),(75,28,11,92,122,13),(19,44,50,13,49,38),(19,76,3,92,50,13)]) (
L [(57,14,56,13,89,38)])) (
L [(13,90,9,86,12,75),(99,44,98,13,53,38),(75,28,11,92,74,13),(99,44,98,13,49,38),(57,14,120,13,25,38),(13,82,14,19,9,86),(38,25,36,19,34,92),(38,25,34,92,6,57)])) (N (
L [(38,89,50,13,6,57),(19,108,18,13,35,92),(92,35,88,38,108,19),(19,78,22,75,3,86),(19,60,26,57,17,38),(19,78,26,75,3,86),(57,30,56,19,25,38),(19,108,50,105,3,92)]) (
L [(13,50,30,19,9,38),(19,78,18,75,3,92),(57,78,56,75,41,86),(57,78,56,75,25,38),(13,50,22,19,9,38),(57,22,50,13,25,38),(75,22,82,13,11,86),(57,14,50,13,25,38)])))) (N (N (N (N (
L [(19,76,18,13,3,92),(19,108,17,38,3,92),(38,25,36,19,6,57),(19,60,18,57,17,38),(19,108,3,92,18,105),(19,44,22,13,17,38),(99,44,98,13,97,38),(38,25,36,19,11,13)]) (
L [(19,108,90,13,17,38),(38,73,106,13,6,105),(38,73,36,75,106,13),(13,90,73,86,12,19),(86,73,84,75,90,13),(92,43,88,13,28,99),(75,30,11,86,74,13),(19,108,35,92,17,38)])) (
L [(13,50,44,19,9,38),(19,108,18,13,3,92),(13,50,9,38,44,19),(13,82,9,86,108,19),(13,50,25,38,44,19),(13,82,73,86,44,19),(38,25,36,19,7,57),(38,25,34,13,7,57)])) (N (
L [(13,50,41,38,60,19),(13,50,41,38,44,19),(13,82,41,86,108,19),(19,108,17,38,7,92),(19,78,7,86,18,75),(13,50,76,19,73,38),(38,73,36,75,34,13),(86,35,82,38,7,19)]) (
L [(92,11,76,19,28,75),(57,78,25,38,56,75),(13,82,76,19,25,86),(13,90,76,19,9,92),(13,50,76,19,41,38),(13,82,25,86,12,19),(57,78,25,38,56,13),(19,108,18,13,21,38)]))) (N (N (
L [(57,76,41,92,56,13),(57,7,41,19,49,13),(57,7,49,13,25,38),(57,7,25,38,41,19),(13,58,12,57,25,38),(38,25,50,13,6,57),(13,58,12,57,11,38),(57,76,43,92,56,13)]) (
L [(13,98,25,38,12,99),(13,90,12,75,9,92),(75,21,73,19,67,13),(92,71,84,13,76,86),(86,108,70,92,84,38),(105,30,104,13,89,38),(86,11,82,13,71,19),(38,89,6,57,34,92)])) (N (
L [(92,11,89,13,76,19),(38,25,35,13,6,57),(75,44,78,13,73,38),(105,14,108,13,73,38),(75,28,78,13,11,92),(13,120,12,105,9,92),(105,14,73,38,104,13),(19,60,22,13,17,38)]) (
L [(38,25,36,19,98,13),(86,41,82,13,22,105),(105,22,73,38,41,86),(38,25,36,19,70,57),(13,58,12,57,41,38),(57,108,41,92,56,13),(19,108,18,13,81,38),(38,89,100,19,50,13)]))))) (N (N (N (N (N (
L [(105,22,41,86,120,19),(19,44,22,13,21,38),(19,76,3,92,22,13),(57,76,120,13,41,92),(57,78,25,38,120,13),(19,76,22,13,3,92),(75,22,78,19,11,86),(75,22,11,86,78,19)]) (
L [(13,58,28,19,9,38),(75,28,11,92,90,13),(19,60,26,13,17,38),(38,25,58,13,6,57),(38,25,36,19,58,13),(13,58,25,38,12,19),(19,78,3,86,22,13),(86,43,82,38,70,19)])) (
L [(19,76,3,92,82,13),(19,108,35,92,18,13),(19,108,17,38,67,92),(19,76,67,92,18,13),(75,60,90,13,73,38),(13,90,28,75,9,86),(99,30,98,13,67,38),(19,60,50,13,17,38)])) (N (
L [(19,108,17,38,35,92),(19,108,35,92,18,105),(19,44,18,13,21,38),(19,76,3,92,18,13),(19,44,18,13,49,38),(13,58,28,57,25,38),(57,30,25,38,56,13),(19,60,18,13,21,38)]) (
L [(86,11,82,13,6,19),(19,14,3,86,82,13),(19,44,82,13,49,38),(19,44,49,38,3,92),(92,41,88,13,76,57),(57,78,41,92,25,38),(75,22,106,19,43,86),(86,11,114,13,70,19)]))) (N (N (
L [(86,35,82,38,70,19),(38,89,34,92,6,57),(86,35,82,38,22,99),(57,14,60,13,25,38),(105,28,108,13,41,92),(99,22,98,19,67,38),(99,22,35,86,98,19),(13,106,12,105,9,38)]) (
L [(13,90,9,92,12,19),(86,11,22,75,82,13),(19,76,67,92,82,13),(13,82,12,19,25,86),(75,60,11,92,25,38),(57,14,25,38,120,13),(99,30,114,13,67,38),(13,90,9,92,12,75)])) (N (
L [(38,25,44,19,14,57),(57,78,35,86,25,38),(38,25,52,19,22,57),(99,22,98,19,71,38),(99,22,71,38,35,86),(19,108,18,105,81,38),(19,108,81,38,3,92),(38,73,100,75,6,105)]) (
L [(38,89,36,75,6,57),(13,106,44,105,9,38),(105,60,41,92,104,13),(105,78,73,38,104,13),(13,106,12,105,41,38),(38,89,52,19,98,13),(57,78,56,13,89,38),(38,89,52,19,70,57)])))) (N (N (N (N (
L [(38,89,36,19,98,13),(13,82,73,86,12,19),(38,25,36,19,34,13),(19,76,22,13,7,92),(19,108,21,38,7,92),(38,73,36,75,6,105),(13,58,12,57,9,38),(38,25,34,13,6,57)]) (
L [(92,35,88,38,76,19),(19,76,35,92,82,13),(38,73,98,13,22,105),(75,60,74,13,11,92),(92,11,108,19,60,75),(57,14,60,13,89,38),(57,7,41,19,89,38),(57,78,25,38,60,13)])) (
L [(19,108,18,13,17,38),(13,50,76,19,9,38),(57,71,25,99,49,13),(57,30,25,38,56,19),(105,28,41,92,104,13),(19,76,7,92,22,13),(99,14,98,13,71,38),(19,78,35,86,50,75)])) (N (
L [(19,108,17,38,11,92),(19,78,11,86,18,75),(13,58,76,57,73,38),(57,78,56,13,25,38),(13,50,78,19,73,38),(19,60,22,57,17,38),(57,22,60,19,25,38),(75,22,90,19,11,86)]) (
L [(86,41,70,57,22,105),(57,108,60,105,41,92),(105,60,41,92,108,57),(86,41,82,13,70,57),(92,35,76,19,60,99),(19,76,7,92,18,13),(57,14,44,13,25,38),(38,89,36,75,50,13)]))) (N (N (
L [(38,89,114,13,6,57),(57,22,58,19,25,38),(75,22,74,19,11,86),(13,90,14,75,9,86),(99,14,98,13,67,38),(75,30,74,13,11,86),(57,22,56,19,25,38),(19,78,18,13,3,86)]) (
L [(75,44,73,38,11,92),(86,11,114,13,22,75),(13,82,28,19,73,86),(75,60,90,13,43,92),(75,60,73,38,43,92),(92,35,88,38,60,99),(75,44,90,13,73,38),(75,28,90,13,11,92)])) (N (
L [(38,25,36,19,22,57),(57,22,25,38,60,19),(86,11,22,75,70,19),(13,98,12,99,9,38),(92,11,89,13,28,75),(38,25,44,19,34,13),(38,25,52,19,34,13),(19,44,18,13,25,38)]) (
L [(86,35,82,38,78,19),(13,114,12,19,9,86),(86,25,84,19,114,13),(92,11,120,13,108,19),(57,22,44,19,25,38),(38,25,50,13,22,57),(38,25,6,57,37,19),(99,108,98,105,97,38)])))))) (N (N (N (N (N (N (
L [(19,78,3,86,22,75),(57,108,56,105,41,92),(105,60,41,92,104,57),(86,60,22,92,84,38),(105,14,104,13,73,38),(75,28,11,92,78,13),(19,60,22,13,21,38),(86,60,84,38,22,92)]) (
L [(19,108,114,13,17,38),(75,21,73,19,7,13),(75,21,67,13,73,19),(13,98,73,38,12,99),(99,22,35,86,7,38),(38,25,98,13,6,57),(13,50,73,38,44,19),(38,89,98,13,22,57)])) (
L [(99,22,35,86,67,38),(19,76,22,13,11,92),(19,76,22,13,67,92),(57,78,60,13,89,38),(38,25,36,19,43,13),(38,25,43,13,6,57),(19,44,50,13,17,38),(19,108,3,92,50,13)])) (N (
L [(86,35,114,38,22,99),(38,25,34,13,22,57),(105,22,89,38,41,86),(57,78,58,13,89,38),(38,73,34,13,70,105),(57,67,41,19,89,99),(13,50,25,38,28,19),(19,78,3,86,18,75)]) (
L [(38,73,36,75,6,57),(19,108,82,13,49,38),(19,12,82,13,3,92),(19,44,17,38,3,92),(57,6,41,86,25,38),(19,44,82,13,21,38),(19,44,21,38,3,92),(19,12,3,92,82,13)]))) (N (N (
L [(19,108,114,13,49,38),(19,76,3,92,114,13),(19,108,49,38,7,92),(19,76,7,92,50,13),(13,82,12,19,9,86),(86,11,82,13,70,19),(19,108,49,38,67,92),(19,76,67,92,50,13)]) (
L [(75,44,78,13,25,38),(105,14,108,13,25,38),(19,60,82,13,17,38),(13,82,28,19,9,86),(57,30,120,13,25,38),(13,98,44,99,9,38),(75,60,106,13,11,92),(19,44,82,13,17,38)])) (N (
L [(75,60,106,57,11,92),(19,108,82,105,17,38),(19,78,82,75,3,86),(57,78,120,75,25,38),(38,25,44,19,6,57),(75,60,74,57,73,38),(75,60,89,38,11,92),(57,30,50,19,25,38)]) (
L [(75,22,74,13,11,86),(57,22,50,19,25,38),(19,108,25,38,11,92),(19,78,35,92,18,75),(19,76,35,92,22,13),(19,76,18,13,35,92),(86,73,116,75,82,13),(92,41,76,57,28,105)])))) (N (N (N (N (
L [(13,98,9,38,12,99),(19,60,18,13,17,38),(13,50,9,38,28,19),(13,50,9,38,12,19),(19,108,82,13,17,38),(13,82,9,86,76,19),(38,25,36,19,50,13),(13,50,25,38,12,19)]) (
L [(75,108,74,13,73,38),(13,90,9,86,76,75),(13,90,12,75,11,86),(13,90,73,86,12,75),(19,78,18,75,35,92),(92,35,76,19,28,99),(19,76,22,13,35,92),(105,30,73,38,104,13)])) (
L [(13,90,14,19,9,92),(92,11,89,13,70,19),(19,108,3,92,25,38),(75,49,67,57,73,19),(57,67,41,19,49,75),(75,60,11,92,73,38),(38,25,6,57,36,19),(19,108,3,92,17,38)])) (N (
L [(86,11,7,19,22,75),(99,22,7,38,35,86),(99,22,98,19,7,38),(19,60,18,57,21,38),(19,60,18,57,25,38),(19,108,25,38,3,92),(38,25,52,19,6,57),(19,60,18,57,49,38)]) (
L [(19,108,18,105,17,38),(13,50,76,19,25,38),(19,108,82,13,35,92),(38,25,36,19,114,13),(38,25,114,13,6,57),(38,25,52,19,50,13),(13,90,73,92,12,19),(99,22,98,19,35,86)]))) (N (N (
L [(86,35,22,99,82,38),(13,120,12,57,9,92),(38,73,6,105,34,13),(38,73,34,13,6,105),(19,44,82,13,81,38),(38,89,36,19,34,13),(38,89,36,19,6,57),(13,120,12,57,89,92)]) (
L [(86,11,71,19,22,75),(19,108,18,105,3,92),(99,14,67,38,114,13),(38,25,37,19,7,57),(99,22,114,19,71,38),(99,14,114,13,71,38),(99,22,114,19,67,38),(75,12,90,13,11,92)])) (N (
L [(38,25,52,19,35,13),(19,108,22,13,81,38),(38,73,100,75,35,13),(92,11,88,13,76,19),(19,44,22,13,25,38),(19,44,22,13,49,38),(19,76,11,92,22,13),(19,108,35,92,22,13)]) (
L [(38,25,100,19,6,57),(19,108,81,38,35,92),(13,50,12,19,89,38),(19,44,18,13,81,38),(19,44,30,13,17,38),(19,76,3,92,30,13),(19,108,35,92,30,13),(19,44,14,13,17,38)]))))) (N (N (N (N (N (
L [(13,106,12,105,73,38),(38,73,98,13,6,105),(57,14,25,38,56,13),(57,7,49,13,41,19),(57,7,25,38,49,13),(19,108,21,38,67,92),(19,76,67,92,22,13),(19,44,18,13,17,38)]) (
L [(19,108,11,92,17,38),(57,70,41,86,25,38),(99,60,98,57,97,38),(19,108,17,38,43,92),(19,108,43,92,18,105),(19,108,43,92,22,13),(13,90,76,19,9,86),(19,76,3,92,90,13)])) (
L [(13,50,9,38,60,19),(13,90,28,19,9,92),(75,22,11,86,90,19),(13,50,28,19,9,38),(13,82,9,86,28,19),(19,108,3,92,22,13),(75,44,106,13,73,38),(13,98,9,38,44,99)])) (N (
L [(75,60,74,13,73,38),(13,50,28,19,25,38),(38,89,36,75,34,13),(19,60,18,13,49,38),(86,60,116,38,22,92),(75,44,74,13,73,38),(38,89,36,19,34,92),(13,90,41,86,44,75)]) (
L [(13,90,9,92,76,19),(57,22,120,19,25,38),(19,60,82,57,21,38),(19,78,82,13,3,86),(57,7,43,19,25,38),(19,108,49,38,35,92),(19,108,35,92,82,13),(99,60,97,38,35,92)]))) (N (N (
L [(13,58,28,57,9,38),(57,30,56,13,25,38),(105,28,120,13,41,92),(19,78,18,75,3,86),(75,22,11,86,74,19),(13,106,76,105,9,38),(57,78,120,13,25,38),(105,22,41,86,104,19)]) (
L [(99,44,98,13,101,38),(75,60,74,13,89,38),(86,35,70,19,22,99),(99,14,71,38,98,13),(105,30,104,13,73,38),(92,41,88,13,28,105),(105,30,73,38,41,92),(13,90,12,75,25,86)])) (N (
L [(19,78,18,75,11,86),(57,78,41,86,25,38),(38,25,36,19,14,57),(19,78,18,75,67,86),(57,67,41,19,25,99),(57,78,56,75,89,38),(38,73,36,75,70,105),(38,25,36,19,35,13)]) (
L [(19,76,30,13,3,92),(38,25,37,19,34,13),(38,25,7,57,37,19),(38,25,100,19,34,13),(38,73,36,75,50,13),(38,73,50,13,6,105),(99,60,35,92,97,38),(19,108,49,38,71,92)])))) (N (N (N (N (
L [(86,11,82,13,22,75),(57,22,25,38,56,19),(57,14,25,38,60,13),(13,50,12,19,9,38),(86,25,84,19,82,13),(13,82,9,86,12,19),(19,60,50,57,49,38),(19,108,49,38,3,92)]) (
L [(92,35,88,38,28,99),(75,28,43,92,90,13),(38,25,50,13,70,57),(38,25,70,57,36,19),(19,44,18,13,53,38),(19,108,53,38,3,92),(38,25,52,19,70,57),(75,60,11,92,74,13)])) (
L [(57,76,41,92,60,13),(19,76,50,13,35,92),(38,25,21,19,34,13),(57,14,122,13,25,38),(75,44,74,13,25,38),(75,60,25,38,11,92),(19,44,114,13,17,38),(105,14,25,38,104,13)])) (N (
L [(19,60,50,57,17,38),(13,50,108,19,73,38),(19,108,50,13,3,92),(86,60,21,38,22,92),(38,89,52,19,34,13),(86,60,53,38,22,92),(13,50,76,19,89,38),(38,89,36,19,50,13)]) (
L [(19,76,18,13,7,92),(19,108,21,38,71,92),(19,76,71,92,18,13),(19,108,21,38,35,92),(19,76,18,13,67,92),(105,22,104,19,41,86),(75,60,74,13,43,92),(99,60,101,38,35,92)]))) (N (N (
L [(19,108,18,105,35,92),(92,35,108,19,28,99),(57,22,25,38,58,19),(99,14,67,38,98,13),(13,50,14,19,9,38),(57,14,25,38,58,13),(13,50,14,19,25,38),(13,82,14,19,73,86)]) (
L [(19,108,3,92,18,13),(105,14,120,13,89,38),(57,14,120,13,89,38),(38,89,34,13,6,57),(38,89,36,19,114,13),(13,82,89,86,12,19),(92,11,88,13,108,19),(19,44,50,13,21,38)])) (N (
L [(38,25,44,19,35,13),(13,58,12,19,9,38),(38,25,36,19,42,13),(86,11,90,13,70,19),(38,73,36,75,98,13),(19,76,18,13,11,92),(86,11,82,13,78,19),(13,82,12,19,73,86)]) (
L [(99,78,67,38,98,75),(92,7,84,13,76,19),(19,108,7,92,17,38),(13,82,12,19,89,86),(38,89,50,13,6,105),(38,89,50,13,70,57),(38,25,35,13,7,57),(99,25,97,19,67,57)]))))))
def s63_kwAt (i : Nat) : KwD := s63_kwT.get (0,0,0,0,0,0) i
def s63_kcT : BTree (List Nat) := N (N (N (N (N (N (N (
L [[0,1,2,3,4,5],[6,7,8],[9,4,10],[7,4,11],[12,5,13],[14,15,16],[17,7,18],[19,3,20]]) (
L [[335,50,421],[0,3,422],[423,7,147],[35,144,273],[424,33,143],[424,91,409,33,34,3],[304,425,409,46,34,101],[304,305,193,50,144,194]])) (
L [[83,65,84,99,5,4],[35,182,91,34,33,99],[223,34,33,225,77,99],[157,131,227,223,34,225],[261,32,114,235,262,4],[157,76,83,263,53,225],[31,83,32,34,33,99],[31,83,114,34,130,5]])) (N (N (
L [[32,118,114,3,168,169],[171,32,114,7,187,168],[35,165,32,109,33,167],[35,165,118,188,174,107],[175,32,114,63,189,168],[35,32,118,33,34,3],[35,190,118,191,34,192],[35,32,114,33,130,168]]) (
L [[146,490,1,191,53,192],[491,128,438,191,53,101],[390,136,92],[492,472,83,33,34,3],[492,33,493],[492,144,494],[31,1,114,34,130,5],[100,55,26]])) (
L [[152,131,348,246,210,137],[152,246,40],[310,212,322],[38,156,322],[38,50,320],[131,116,2,55,349,350],[157,50,257],[157,130,322]]))) (N (N (N (
L [[115,116,117,55,56,5],[35,91,118,33,34,3],[119,4,92],[120,121,92],[91,3,122],[115,55,123],[124,55,125],[126,101,125]]) (
L [[172,216,457,458,34,217],[236,265,83,458,34,217],[175,413,459],[237,413,460],[155,166,42],[157,131,132,166,130,56],[148,166,43],[148,439,47]])) (
L [[144,121,301],[41,283,182,50,34,55],[50,55,302],[60,33,130,77,56,4],[158,80,303],[50,224,303],[304,305,32,50,33,224],[252,25,302]])) (N (N (
L [[37,105,1,223,34,225],[37,105,21,223,33,235],[236,21,83,173,204,3],[226,83,22,53,130,5],[231,83,22,174,206,5],[37,21,83,33,208,209],[231,210,241],[59,32,22,77,56,4]]) (
L [[100,531,26],[424,91,114,33,130,4],[31,532,533],[37,33,534],[31,76,119,60,33,77],[158,535,536],[268,224,536],[37,51,83,163,34,3]])) (
L [[157,130,92],[31,33,376],[157,131,377,50,34,55],[261,262,92],[157,59,114,166,130,56],[50,82,301],[31,50,47],[31,59,114,50,130,56]])))) (N (N (N (N (
L [[62,63,64],[65,4,66],[38,15,67],[68,15,69],[70,63,71],[72,63,73],[70,15,67],[70,74,75]]) (
L [[146,440,1,52,53,3],[146,32,114,7,15,4],[146,441,442],[146,29,275],[146,15,92],[146,130,92],[146,193,114,443,15,121],[146,444,445,29,15,432]])) (
L [[32,3,58],[226,53,58],[32,4,23],[31,144,273],[31,274,275],[31,32,114,33,130,4],[50,34,130,55,56,5],[88,55,150]])) (N (N (
L [[226,227,228,34,130,5],[37,21,22,33,130,4],[21,83,22,3,4,5],[195,3,57],[229,225,230],[231,105,1,232,174,225],[233,105,21,234,214,235],[1,5,23]]) (
L [[35,163,164],[50,163,34,80,55,3],[31,128,470,46,222,509],[223,33,294,77,510,3],[54,501,150],[354,33,511,27,512,220],[31,76,114,60,130,56],[31,76,289,427,33,382]])) (
L [[211,212,282],[31,130,282],[365,212,282],[155,156,282],[155,283,366,166,53,107],[148,32,183,63,156,360],[148,59,367,166,368,56],[41,118,183,34,130,5]]))) (N (N (N (
L [[155,156,92],[41,118,114,34,130,5],[41,130,92],[35,91,114,33,130,4],[37,33,8],[157,158,159],[41,158,160],[158,33,130,80,82,4]]) (
L [[31,32,1,33,208,217],[128,82,92],[41,59,118,246,210,137],[473,295,474],[304,59,32,475,33,407],[59,56,92],[59,119,114,77,56,4],[59,32,431,77,82,346]])) (
L [[321,187,322],[131,56,322],[323,189,322],[316,317,322],[87,324,2,55,56,5],[325,315,117,55,56,5],[326,34,317,327,82,5],[328,329,228,34,317,5]])) (N (N (
L [[226,243,116,50,34,55],[32,83,22,3,4,5],[226,59,83,166,53,55],[31,59,83,50,34,55],[31,128,83,46,34,101],[31,32,22,33,130,4],[31,255,83,252,34,25],[31,59,193,50,144,256]]) (
L [[226,130,13],[50,80,551],[552,50,553],[554,56,322],[552,386,320],[157,252,555],[556,557,92],[558,557,23]])) (
L [[44,391,94,50,34,55],[146,15,95],[374,59,1,166,392,55],[148,78,275],[393,63,272],[335,394,324,395,34,396],[397,398,399],[76,400,401]]))))) (N (N (N (N (N (
L [[38,39,40],[41,39,42],[31,39,43],[44,39,45],[31,46,47],[31,48,49],[38,50,40],[41,50,42]]) (
L [[335,339,324,427,34,428],[157,131,116,50,34,55],[41,429,43],[31,252,430],[32,1,114,3,4,5],[32,1,431,3,346,5],[76,119,1,77,428,3],[9,432,10]])) (
L [[22,32,1,242,264,3],[146,22,32,15,7,242],[31,59,22,50,15,244],[226,59,22,166,130,244],[148,22,32,156,63,242],[37,265,83,176,34,217],[37,21,83,33,218,217],[37,259,22,144,130,121]])) (N (N (
L [[171,91,114,7,15,4],[172,91,118,173,204,3],[205,118,114,53,130,5],[35,118,114,174,206,5],[35,91,207,33,208,209],[35,210,57],[211,212,92],[175,91,114,63,156,4]]) (
L [[50,244,301],[231,240,241],[59,137,57],[31,497,289,498,33,499],[31,289,118,33,240,220],[31,59,500,46,240,501],[31,59,118,50,240,137],[270,46,292]])) (
L [[41,283,183,50,130,56],[358,3,359],[41,34,57],[151,15,282],[358,360,337],[31,15,282],[41,283,118,50,34,55],[276,283,118,166,53,55]]))) (N (N (N (
L [[124,119,139,77,140,141],[91,118,114,3,4,5],[41,50,142],[41,33,143],[35,33,143],[35,144,145],[146,7,147],[59,77,147]]) (
L [[37,21,83,33,34,412],[87,56,308],[227,5,66],[465,56,466],[93,55,467],[468,136,308],[24,25,230],[87,140,467]])) (
L [[83,5,308],[37,163,309],[310,212,92],[237,74,309],[157,131,132,50,130,56],[184,144,311],[226,144,312],[279,50,42]])) (N (N (
L [[231,246,40],[243,224,18],[31,76,32,223,33,77],[31,223,61],[247,248,61],[41,232,61],[247,245,43],[41,246,43]]) (
L [[21,217,58],[37,21,83,33,218,220],[542,77,543],[544,33,543],[24,545,26],[35,118,431,34,15,5],[31,546,547],[32,346,86]])) (
L [[270,186,334,33,130,4],[33,3,387],[146,7,143],[41,206,92],[354,33,294,27,98,3],[270,288,334,50,130,56],[383,15,322],[37,128,1,46,34,101]])))) (N (N (N (N (
L [[87,12,2,55,56,5],[88,89,90,55,56,5],[91,4,92],[93,19,94,77,55,3],[17,15,95],[54,77,96],[97,98,99],[100,101,26]]) (
L [[17,21,83,7,34,3],[172,91,118,173,34,3],[236,21,83,173,34,3],[35,91,118,33,204,3],[37,21,83,33,204,3],[35,118,91,204,33,99],[37,83,21,204,33,99],[35,114,91,130,33,242]])) (
L [[37,33,285],[286,50,287],[41,50,280],[31,288,289,39,33,77],[31,50,290],[44,50,291],[31,46,292],[31,252,293]])) (N (N (
L [[37,144,239],[37,83,22,34,130,5],[236,204,58],[37,218,58],[37,240,241],[37,15,23],[236,130,23],[231,206,23]]) (
L [[31,59,32,50,33,407],[520,33,73],[521,33,34,27,98,3],[33,97,522],[328,228,329,317,34,264],[157,50,40],[31,48,523],[31,59,116,50,53,107]])) (
L [[41,283,371,50,372,373],[41,283,366,50,53,107],[31,289,118,33,294,3],[59,183,1,56,55,264],[41,183,118,130,34,264],[31,59,183,50,130,56],[54,90,1,56,55,264],[35,183,118,130,34,264]]))) (N (N (N (
L [[35,118,114,34,130,169],[35,91,114,33,130,168],[9,168,10],[170,169,86],[91,168,92],[171,7,143],[172,173,143],[35,174,57]]) (
L [[31,76,32,480,33,77],[146,116,114,53,130,5],[402,63,272],[35,119,118,33,34,3],[344,34,123],[87,12,2,55,481,482],[31,32,179,33,483,220],[76,32,2,77,349,463]])) (
L [[335,50,61],[335,324,132,34,317,5],[335,339,324,46,34,101],[326,82,340],[261,55,341],[335,76,332,50,240,137],[276,277,342,50,34,55],[286,333,334,50,130,56]])) (N (N (
L [[37,258,83,46,34,101],[37,130,92],[37,243,259,50,144,256],[87,65,83,224,55,3],[50,33,34,224,55,3],[37,260,21,50,33,224],[21,83,114,3,4,5],[17,21,114,7,15,4]]) (
L [[146,440,445,52,15,432],[151,7,147],[157,464,26],[31,32,565,33,53,566],[50,77,303],[91,220,417],[21,220,567],[283,568,569]])) (
L [[171,7,147],[410,7,272],[335,33,272],[44,391,388,50,33,77],[391,411,94,77,55,412],[175,63,147],[402,413,414],[402,388,132,63,415,416]])))))) (N (N (N (N (N (N (
L [[17,21,22,7,15,4],[17,15,23],[24,25,26],[27,3,28],[17,29,30],[31,32,1,33,34,3],[35,33,36],[37,33,18]]) (
L [[44,391,426,50,144,194],[87,55,341],[37,339,83,427,34,428],[335,76,426,50,144,194],[87,19,324,77,55,3],[335,76,388,50,33,77],[76,411,324,77,55,412],[335,388,324,33,34,3]])) (
L [[22,21,1,242,264,3],[31,59,22,50,130,244],[37,22,83,130,34,264],[31,22,32,130,33,242],[54,84,0,244,224,242],[35,22,91,130,33,242],[50,130,33,244,224,242],[226,228,227,130,34,264]])) (N (N (
L [[35,165,193,166,144,194],[181,195,182,33,34,3],[158,33,34,80,81,3],[196,197,198,33,34,3],[158,34,130,81,82,5],[35,118,183,34,130,5],[184,199,200,33,130,4],[201,202,203,33,34,3]]) (
L [[495,128,438,50,34,55],[31,193,114,144,130,121],[31,490,32,109,33,496],[31,32,470,33,222,141],[223,224,303],[21,3,58],[231,174,241],[41,130,86]])) (
L [[157,351,116,46,34,101],[157,131,132,60,130,56],[157,50,352],[158,82,301],[353,55,347],[354,355,356],[157,243,116,50,34,55],[157,131,357,50,240,137]]))) (N (N (N (
L [[127,25,125],[31,128,129,46,34,101],[31,130,92],[113,91,114,99,5,4],[116,131,132,133,5,56],[134,119,114,135,136,4],[124,113,114,137,56,138],[31,59,129,50,34,55]]) (
L [[148,76,461,462,413,404],[31,32,118,33,240,220],[157,128,1,439,53,101],[76,0,114,404,56,463],[157,59,1,166,53,55],[157,59,1,166,464,55],[87,55,230],[12,5,308]])) (
L [[166,80,303],[50,56,301],[27,220,306],[50,144,130,194,56,121],[50,33,222,77,140,141],[197,3,307],[131,116,132,55,56,5],[157,116,132,34,130,5]])) (N (N (
L [[243,244,92],[243,21,114,224,244,4],[59,22,32,244,224,242],[237,21,22,63,156,4],[233,21,83,214,215,3],[37,243,83,50,34,55],[37,50,40],[236,245,40]]) (
L [[223,224,536],[37,265,83,176,34,537],[538,415,92],[265,217,58],[31,91,118,33,34,3],[35,539,540],[37,539,541],[91,217,307]])) (
L [[31,59,378,50,110,379],[31,380,381],[31,59,289,50,33,382],[383,186,334,7,15,4],[279,288,334,246,206,56],[199,4,384],[243,56,67],[385,288,186,386,214,77]])))) (N (N (N (N (
L [[31,76,32,60,33,77],[70,78,79],[54,0,1,77,55,3],[80,81,82,3,4,5],[65,83,84,3,4,5],[77,55,56,3,4,5],[85,5,86],[54,55,26]]) (
L [[146,32,446,7,447,436],[35,119,1,33,34,3],[35,361,118,33,34,3],[38,243,116,50,34,55],[31,128,1,46,34,101],[31,255,1,48,34,25],[158,80,298],[223,224,298]])) (
L [[231,34,241],[276,277,278,50,34,55],[279,50,280],[281,262,282],[283,56,282],[41,60,284],[41,130,282],[50,33,130,77,56,4]])) (N (N (
L [[21,3,26],[105,225,26],[236,173,18],[231,174,58],[21,4,23],[237,63,18],[37,21,83,33,34,3],[37,176,238]]) (
L [[354,27,303],[195,4,23],[109,379,513],[354,514,515],[516,25,26],[31,517,442],[390,32,431,135,136,346],[231,130,519]])) (
L [[89,5,308],[41,331,114,60,130,56],[41,331,183,60,130,56],[283,55,57],[364,212,92],[59,369,282],[41,370,118,252,34,25],[41,283,85,50,53,107]]))) (N (N (N (
L [[31,158,161],[44,158,162],[31,163,164],[31,91,114,33,130,4],[31,33,143],[35,165,32,166,33,167],[91,3,57],[119,118,114,3,168,169]]) (
L [[63,4,11],[402,109,61],[175,91,114,63,15,4],[148,59,116,476,53,477],[63,416,478],[148,479,442],[31,480,61],[148,156,92]])) (
L [[50,34,317,55,56,5],[330,331,332,50,34,55],[318,333,334,50,317,56],[335,50,336],[327,5,337],[335,274,338],[335,76,324,50,34,55],[330,76,324,246,174,55]])) (N (N (
L [[37,243,21,50,33,224],[37,21,114,33,130,4],[87,55,58],[37,50,257],[17,15,92],[231,243,83,246,174,55],[237,156,92],[37,83,114,34,130,5]]) (
L [[131,137,559],[391,560,561],[146,461,114,443,15,557],[255,562,57],[35,361,118,33,240,220],[146,7,376],[335,76,375,50,317,56],[31,289,563,33,130,564]])) (
L [[402,403,399],[335,395,399],[77,3,359],[59,0,1,404,55,405],[59,32,406,77,82,346],[59,407,147],[44,50,408],[32,409,114,3,4,5]]))))) (N (N (N (N (N (
L [[31,50,43],[44,50,45],[17,51,1,52,53,3],[54,1,2,55,56,5],[35,34,57],[37,34,58],[31,59,1,50,34,55],[31,60,61]]) (
L [[358,412,359],[433,4,434],[9,121,10],[54,435,96],[9,436,10],[31,34,26],[31,163,437],[146,128,438,439,53,101]])) (
L [[266,220,58],[37,21,267,33,222,141],[268,33,34,224,269,3],[65,3,58],[226,34,123],[41,34,241],[270,33,271],[44,33,272]])) (N (N (
L [[213,91,118,214,215,3],[35,216,118,176,34,217],[35,91,198,33,218,217],[35,120,114,144,130,121],[31,59,32,50,33,77],[219,220,57],[35,91,221,33,222,141],[223,33,34,224,225,3]]) (
L [[473,55,502],[50,295,387],[50,34,317,55,82,169],[503,34,504],[354,505,506],[128,101,26],[31,507,1,380,34,112],[31,128,116,46,53,508]])) (
L [[283,118,183,55,56,5],[361,3,57],[131,55,362],[146,32,22,7,15,4],[59,55,26],[255,25,26],[41,363,57],[364,212,282]]))) (N (N (N (
L [[148,63,147],[31,33,147],[35,118,114,34,130,5],[149,55,150],[50,34,130,55,82,5],[151,15,92],[152,153,118,154,53,55],[153,82,92]]) (
L [[41,59,1,246,174,55],[35,118,114,174,130,5],[390,119,114,135,136,4],[41,255,1,469,174,25],[41,59,470,246,471,140],[157,131,12,50,34,55],[41,118,114,210,130,5],[472,4,13]])) (
L [[270,59,313,314,144,80],[270,50,43],[270,46,47],[76,315,132,55,56,5],[316,116,132,34,317,5],[318,131,132,50,317,56],[87,55,319],[316,50,320]])) (N (N (
L [[59,244,23],[148,156,23],[226,50,40],[31,32,83,33,34,3],[31,249,32,250,33,251],[31,252,49],[31,59,253,50,176,254],[35,91,182,33,34,3]]) (
L [[31,548,547],[261,549,86],[59,82,86],[31,15,86],[41,91,118,33,34,3],[157,50,320],[115,56,550],[158,80,551]])) (
L [[270,50,290],[270,59,1,50,34,55],[0,3,26],[33,3,302],[44,388,94,33,34,3],[389,7,272],[32,3,26],[390,135,147]])))) (N (N (N (N (
L [[102,77,103],[55,5,104],[105,0,2,77,56,4],[80,3,106],[54,12,2,107,56,5],[108,54,1,109,110,55],[111,112,26],[91,113,114,3,4,5]]) (
L [[448,113,183,55,56,5],[35,449,118,33,34,3],[157,1,114,53,130,5],[17,51,83,52,53,3],[205,450,451,52,53,3],[146,52,437],[452,453,454,55,56,5],[157,455,456,53,130,5]])) (
L [[50,33,34,77,55,3],[50,33,294,77,295,3],[296,119,116,235,269,3],[248,297,298],[299,27,98,33,204,3],[166,53,130,55,56,5],[211,212,86],[299,33,300]])) (N (N (
L [[22,242,18],[237,156,23],[37,130,23],[181,195,118,33,34,3],[223,33,34,235,225,3],[226,229,12,223,34,225],[37,21,1,33,34,3],[37,1,22,34,130,5]]) (
L [[35,240,57],[35,183,118,130,34,524],[331,525,57],[339,428,26],[270,166,526],[31,255,118,252,240,527],[528,56,529],[530,130,529]])) (
L [[50,130,34,56,55,264],[374,131,375,50,130,56],[31,59,183,50,15,56],[374,59,183,166,130,56],[31,183,1,130,34,264],[31,76,183,60,130,56],[33,4,301],[32,4,92]]))) (N (N (N (
L [[175,63,143],[35,176,177],[178,0,179,167,107,3],[180,119,113,167,107,3],[181,21,182,33,34,3],[166,33,34,167,107,3],[35,118,183,34,130,169],[184,185,186,166,33,167]]) (
L [[17,21,1,7,53,3],[484,135,96],[54,194,485],[486,128,1,487,215,101],[390,32,114,135,136,4],[424,91,118,33,488,3],[304,144,273],[486,59,193,386,489,194]])) (
L [[157,50,343],[344,15,322],[81,5,337],[38,34,123],[38,131,116,50,34,55],[345,131,116,246,174,55],[59,313,132,80,56,346],[157,34,347]])) (N (N (
L [[237,21,114,63,156,4],[83,21,22,99,5,4],[31,76,83,223,34,225],[31,34,58],[247,204,58],[41,174,58],[31,218,58],[31,240,241]]) (
L [[128,570,422],[35,91,451,33,483,220],[33,220,571],[572,573,147],[41,574,422],[146,447,575],[31,490,576,191,53,192]])) (
L [[202,3,417],[44,418,94,46,34,101],[419,407,272],[35,33,147],[304,33,147],[420,32,114,135,136,4],[261,407,272],[335,144,414]]))))))
def s63_kcAt (i : Nat) : List Nat := s63_kcT.get [] i
def s63_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s63_t : FTabs := ⟨206, s63_cutAt, [(13,8192),(19,524288),(38,0x4000000000),(75,mk128 2048 0),(86,mk128 4194304 0),(57,0x200000000000000),(92,mk128 0x10000000 0),(99,mk128 0x800000000 0),(105,mk128 0x20000000000 0)], 577, s63_kwAt, 767, s63_kcAt, 1, s63_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s63_W : FTabsP false s63_R s63_T s63_t :=
  ⟨cutsGoodF s63_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s63_T (s63_kwAt j)) 577 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s63_kcAt j).all (fun e => Nat.blt e 577)) 767 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s63_T (s63_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s63_st7 (_ : Nat) : List Nat := []
theorem s63_I7 : LevelNF false s63_T 7 0 s63_st7 := by intro j hj; omega
def s63_stT8 : BTree (Nat × Nat) := N (N (
L [(0x3078077002001,0x31008005004),(0x4003002001079,0x7a008005),(0x4003002001012,0x3100807b),(0x4003002001079,0x3100800507c),(0x4003002001079,0x3100807c),(0x400300207e07d,0x31008005),(0x5004003002001,0x3104c07b),(0x8000300207f001,0x31008004)]) (
L [(0x4003002087079,0x31008005),(0x5004003002079,0x31008088),(0x4003002001089,0x31008005),(0x4080003002001,0x3108a008),(0x8b004003002001,0x8c008005),(0x5004003002001,0x3100808d),(0x500400300207e,32904),(0x408e00200107e,0x31008005)])) (
L [(0x4081002001079,0x31008005),(0x4003002001079,0x82008005),(0x4083002001079,0x31008005),(0x4003002001079,0x31008005084),(0x4003002001079,0x31008084),(0x4085003002001,0x31008005),(0x4003002079065,0x31008005),(0x4086003002001,0x31008005)])
def s63_st8 (i : Nat) : List Nat := getW swAt (s63_stT8.get (0,0) i)
def s63_hT8 : BTree (List Nat) := N (N (
L [[0x102e01001802f006,33,4557314],[0x101d02f00900b011,0x41045005025024],[0x108c00704a06808b,12430,4153748],[0x1004026010024009,200721],[0x1018031026007041,0x101002502400901d,282629,4495769],[0x1201100b],[0x470040c302f046,0xfd821403f6083],[0x1009018053007040,0x100b01003802c08b,74]]) (
L [[0x31045005004011],[0x2e0c5017026031,4153487],[0x100d00600c001011,0x101000b003009002,0x31045005],[0x101800704a026025,0x1002c00902b],[0x2c017013031025,4417923],[0x100c00100400b007,0x300900201e006,4153483],[0x106d02405301200b,56,4417866],[0x100a00800100b011,110617]])) (
L [[0x102c00d014009011,0xc701802501c],[0x101d02f00900b011,0x41045005025031],[0x101c042014010011,0x310c8018028,21746182],[0x1004026031060009,17],[0x102f00900b031041,0x4502506001d018,0xfd872814bd106,4495769],[0x100100601c00c004,0x100900201e0030c1,65543],[0xc2004003011],[0x100600c011004018,0x101e005040001041,0xd007009002]])
def s63_h8 (i : Nat) : List Nat := s63_hT8.get [] i
def s63_k8 (j : Nat) : Bool := stOKF false s63_T s63_t 7 0 s63_st7 (s63_st8 j) (s63_h8 j)
set_option maxHeartbeats 0 in
theorem s63_c8_0 : sp s63_k8 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c8_1 : sp s63_k8 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c8_2 : sp s63_k8 8 16 := D (by decide +kernel)
theorem s63_C8 : sp s63_k8 24 0 := (rs s63_c8_0 (rs s63_c8_1 s63_c8_2))
theorem s63_I8 : LevelNF false s63_T 8 24 s63_st8 := levelStepF s63_B s63_W s63_I7 s63_C8
def s63_stT9 : BTree (Nat × Nat) := N (N (N (N (N (
L [(0x500400303e001,200712),(0x5004034002001,0x31008036),(0x5004034002001,0x8f031008),(0x5004003002001,200848),(0x5004091002001,200712),(0x5004003002001,200850),(0x8b004003002001,0x31093008005),(0x4094003002001,0x31008005)]) (
L [(0x40c1003002001,0x3108a008005),(0x4003002001065,0x3108a008005),(0x40c3003002001,0x3108a008005),(0x4003002001087,0x3108a008005),(0x8b004003002001,0x8f08a008005),(0x5004003002001,0x3108a008088),(0x8b004003002001,0xb608a008005),(0x400300200107e,0x3108a008005)])) (
L [(0x304d00207f001,0x31008005004),(0x4f00300207f001,0x31008005),(0x400300207f001,0x80ac005),(0x5004003002001,0x8a0080ac),(0x504f003002001,0x3104c008),(0x5004003002001,0x310080ae),(0x5004003002001,0x4c0080ac),(0x504f003002001,32940)])) (N (N (
L [(0xa009f003002001,20484),(0x50040030a3001,200712),(0x50a4003002001,200712),(0xa5004003002001,200712),(0x40a6003002001,0x31008005),(0x503f003002001,200712),(0x504f003002001,200712),(0x50a700200101b,200712)]) (
L [(0x300200107e0d0,0x31008005004),(0x40d1003002001,0x31008005)])) (
L [(0x4026003002001,0x3100800507c),(0x4026003002001,0x3100807c),(0x4003002001079,0xbe031008005),(0x7c004003002001,0x3108a008005),(0x7c004003002001,0x3108a008),(0x7c004003002001,0x3104c008005),(0x7c004003002001,0x3104c008),(0x5004003002001,0x310bf008)]))) (N (N (N (
L [(0x5004003002001,200859),(0x5004003002001,200860),(0x400309d002001,0x31008005),(0x5004003002001,0x3100809e),(0x400300207e024,0x31008005),(0x503f00303e001,200712),(0x404000303e001,200712),(0x409f00303e001,200709)]) (
L [(0x8b004003002001,0x8f04c008005),(0x40ca003002001,0x3100800508b),(0x5004003002001,0x3104c008088),(0x8b004003002001,0xb604c008005),(0x50cb003002001,200712),(0x4080003002001,200712),(0x40c3003002001,0xb6008005),(0x307800200107e,0x8005004)])) (
L [(0x40030020b5001,0xb6031008005),(0x4055052002001,0x31008005),(0x5004003002001,0x310080b7),(0x40260b8002001,0x31008005),(0xb800300207f001,0x31008005004),(0x50040b8002001,0x3104c008),(0x4026003002001,0x310080b9005),(0x400300207f001,0x310080b9005)])) (N (
L [(0x5004048002001,0x3104c008),(0x4040003002001,200712),(0x400300202e001,0x7a008005),(0x4026003002001,0x7a008005),(0x5004003002001,0x7a08a008),(0x5004003002001,0x7a04c008),(0x40030ab002001,0x31008005),(0x5200207f001012,0x31008004003)]) (
L [(0x300207f001065,0x31008005004),(0x300207f001068,0x31005004),(0x307800207f001,0x3104c005004),(0x400300207f001,0x3104c00508b),(0xc300300207f001,0x31008005004),(0x400300207f001,0x31008088005),(0x5004003002001,0x3100807b),(0x30020010790c4,0x31008005004)])))) (N (N (N (N (
L [(0x4095003002001,0x31008005),(0x300200107e018,0x31008005004),(0x4052096002001,0x31008005),(0x3052097002001,0x31005004),(0x4003097002001,0x31036005),(0x4003098002001,0x31008005),(0x4003099002001,0x31008005),(0x9a004003002001,200712)]) (
L [(0x5004003002001,0x3108c008),(0x8b004003002001,0x310c7008005),(0x40c1003002001,0x310c2008005),(0x40c1003002001,0x3104c008005),(0x50c8003002001,200712),(0x3052002001068,0x31008005004),(0x4003002001068,0x310080050c9),(0x4003002001068,0x3100800508b)])) (
L [(0x50040030af001,200712),(0x50040b0002001,200712),(0x50b1003002001,200712),(0x50040b2002001,0x31008036),(0x40b2003002001,0x3100800508b),(0x40b3003002001,0x31008005),(0x40b4003002001,0x31008005),(0x40030020b5001,0x31008036005)])) (N (
L [(0xa800300200101b,200712),(0xa900300200101b,32773),(0x4003077002001,0x31008005),(0x7800207f00101b,0x31008005004003),(0x5004003002001,0x310080aa),(0x400300207e01b,0x31008005),(0x4026048002001,0x31008005),(0x4800300207f001,0x31008005004)]) (
L [(0x400300200107d,0x31008036005),(0x400300200107d,0xb6031008005),(0x26003002001065,0x31008005004),(0x4026003002001,0xb600800508b),(0x2600300200107e,0x31008005004),(0x40030c0002001,0x31008005),(0xc100300207f001,0x31008005004),(0x305200207f001,0x310c2005004)]))) (N (N (N (
L [(0x40a000303e001,32773),(0x4003f003002001,200712),(0x9f03f003002001,200709),(0xa003f003002001,32773),(0x9f040003002001,200708),(0xa0040003002001,32772),(0x50040030a1001,200712),(0x50a2003002001,200712)]) (
L [(0x4003002001087,0x800508b),(0x5004003002001,0x8f008088),(0xcc004003002001,0x3100800508b),(0x40cd003002001,0x31008088005),(0x40030ce002001,0x31008005),(0x50cf003002001,200712),(0x5004003002001,0xb6008088),(0x400300200107e,0x800508b)])) (
L [(0x5004003002001,0x3108a0080b9),(0x5004003002001,0x3104c0080b9),(0x40030020010ba,32892),(0x40030bb002001,0x31008005),(0x30020010ba079,0x31008005004),(0x40bc00202e001,0x31008005),(0x400300202e001,0x3100807c),(0x40bd003002001,0x31008005)])) (N (
L [(0x300207f001012,0x3100808b004),(0x3002001079012,0x31008005004),(0x4003002001012,0x3108a00808b),(0x404d00202e001,0x31008005),(0x4f00300202e001,0x31008005),(0x400300202e001,0x80ac005),(0x40ad003002001,0x31008005),(0x4026003002001,0x80ac005)]) (
L [(0x30020010790c5,0x31008005004),(0x4003002001079,0xc6031008005),(0x3052002001079,0x31008005004),(0x4003002001079,0x31008036005),(0x3078002001079,0x31008005004),(0x4003002001079,0x8f031008005),(0x4003002001079,0x3100800508b),(0x4003002001079,0xb6031008005)]))))
def s63_st9 (i : Nat) : List Nat := getW swAt (s63_stT9.get (0,0) i)
def s63_hT9 : BTree (List Nat) := N (N (N (N (N (
L [[0x100b00a008007001,0x1000d00f],[0x101401101301200d,0x18017001016015],[0x101401501100b00d,0x100101901c01a017,118811,20502679],[0x8004001,0x4e40504138f841,0x4e4450c1390843,0x4e485141391845,0x4e4a530139184c,0x4e4c538139184e,20518931],[0x100d00a008001009,73755],[0x101b008004009001,18],[0x1026004010009025,0x102900102800b027,0x2c00802b01702a,4098448],[0x103100b01201c007,0x103300100c035032,0x402000201e034,0xfa415003e9012,0xa75400080d5,110615]]) (
L [[0x109300100c0c1026,0x107c02502e01c006,0x9090028004020,0xfac07013df118,0x2038c000911f,23011],[0x105800c0010090c2,0x10a102500802e014,0x2f02b028004020,0x2223403eb187,0x16c3383a9f90d,0x1a6600003898,0x667c03eb01c,0x1678c00120e3],[0x10c90900c400c026,0x102e01800602f001,0x42028004020025,0xea8845803f6194,0xfb027014be918,0x4867c000489f,4258208],[0x100c0010ca01102f,0x102500802e014058,0x2b0280040200a1,0xea824341394906,0x1a6600003898,0xfae27003f6099,0x2427c001c19c,0xfd8280001899f,0xa78c00080e3],[0x102f00b03100902b,831511,0xfd821c03f6183,21756195],[0x100c0010900c5026,0x100902f02502e007,0x28004020012,0xfd80443aa1106,0xffe06003f6194,0x530647c043699d],[0x103102c02b009025,0x1c01300b,0x10da21c0436983,61483299],[0x100c00100b02f011,0x109002500802e014,0x790280cc004020,0xea8641803e88c2,0x103e26404078c9,0x4667003ee09c,0x667c000909f,0x2038c04368a0,10723]])) (
L [[0x100600105301309f,0x102305800703101c,0xc00b010003009,0x12664c1457a09,0x1075800170d6,0x2a36000190d7,0x886003e9818,0x34764002e8d9,4102556],[0x10160a005302e013,0x100301202301e007,0x6006809500b010,0x101201003ea802,0xfc204c14519c8,21334420],[0x100705d09c053013,0x1003012023016096,0x9700b010,0x101200c03f0842,0x51647200404804,0xfc204c03f0812,21338517],[0x102609d090028096,0x101001200709709c,11,0xfac00c03eb001,0xfac0381452886,0x516e4601394895],[0x103101c00b012007,0x10a002e0a2035095,0x100030230a3,0x5162228144e085,21356683],[0x103100b01201c007,0x100d00c004035095,0x1009f00300201e,0xfae04c145e88b,10714],[0x109701700b012007,0x100302309601c031,16,0x516622c144e086,0x5164254145f08c],[0x101002300f007003,11,0x507a1281452146,0x507e538145a14a]])) (N (N (
L [[0x101201000d00f007,438283,0x501812413f5147,0x501c5281406949,0x50205441407950,20996436],[0x100b008007004001,0x1000d00f],[0x100b00f00700a004,0x1e01201000d],[0x100b00900a004007,0x1001f00d00f],[0x104006e01b01200b,0x102000901e00100f,16,0xfde52c03eb849],[0x101e01000d00f007,0x2e00b012,20531538],[0x101001e00f007003,188427,21100877],[0x100b01202e008007,0x4206c023021]]) (
L [[0x100800302301100b,0x1b03000a,0xfb87183aa4203],[0x101500d01401200b,0x101e00100301b00f,0x6e020009,4110409]])) (
L [[0x100c01204a007009,0x102401800600100b,0x800501002502f,0xfa88000051df,0xfe888048e9e1],[0x107f04004a009007,0x10380b900b041018,83951663,0x51ee218147d882,0x125256414818d2],[0x1018011007041026,0x100501002401201d,0x3102e00c00a045,0xea6a4803a9a0a0,0x868800148a2],[0x100702602b02f025,0x100c00100900402c,0x2402000801404a,0xffc21c3a9a086,0x2008c03fb991],[0x102b02c0b902502f,0x103800704a0260bc,65545,0xea6a21403f6001,0xfee538147c886,0x520e6581440894],[0x102501202f007009,0x100601400b00402c,0x5010024018021,0xfba234042c18b],[0x102c01802f009007,0x10380b90bf00b041,0x501002b025,0x51f4218142a885,0x521e22c042c149,0x52206581481894,21531031],[0x104101802f012007,0x10920bd02b00b004,0x201e00d00c005,0xfb25241486886,0x665c03ec014]]))) (N (N (N (
L [[0x101e00900600a004,28683],[0x102100900600a004,0x1f00700b],[0x100201e05a059058,0x105b005010003009,92,0xfa800c03ea142,0xfa801803f6804,0xfa813c03ea00e,0xfa804403ed94f,0xfa814c03ea012,0xfa805403ed953,0xfa806003ea856,4104282],[0x100b007060010009,0x500406100200c,0xfd852c03ea008],[0x105c06201b01200b,3,0x101e54003eb84e],[0x101201000d00f007,11,0x4f7651c1390047,0x4f7a12413de148,0x4f8053c13df149,0x4f825481390010],[0x101201000d00f007,11,0x4e4012013de147,0x4f7a12413dd948,0x4f8053c13df149,0x4e4004813e0950],[0x101201000d00f007,405515,0x4e5c12013df147,0x4f7852413e1948,0x4f8a54013e214f,20541778]]) (
L [[0x102f007017012009,0x5010092006,4100237],[0x101e01707600902c,0x102702a0cd00b021,0xd04702e00a046,0x12465004eb984,0x4636000019d7,0xa76400080d9,0x887c00129dc],[0x10c500a00900b007,0x101202f0380a3006,0x72004015,0xfa823403f608c,0x13ae2601458916,0xea8c47c03f60df],[0x102f00b01201c009,0x1b02c013],[0x101001201e00f007,0x6d00b02e,21522765],[0x100b01f00f009007,0x56038055010,0xea7012413a3946,0x53885343aa2149],[0x104006d01200900b,270367,0x538a454040f94b],[0x5702f06d01200b,0x103e54414e2a02]])) (
L [[0x100101300901600b,0x101000701202b003,16425],[0x103400b009007006,12332],[0x103a01b012007009,0x100400200c00b03b,5],[0x101701501100b00d,0x100101c01401b09e,135,0x4ed43481477186],[0x100104000c007015,0x102f01105d01400b,0x1001c01204200d,0x51e086003e88d6,0x1076800170da,0x2676c00458db],[0x101401501100b00d,0x10100ac01c01b017,466984,0x51e02281418186,20664468],[0x100600101b01c00b,0x102e0100530030ad,0x8700a015012008,21467415],[0x100301605300b013,0x102301c02f05d001,0x20015010012,0x10ae66003e9897]])) (N (
L [[0x101401101200d009,0x107b01c017018015,151583,0x50c4250143188a],[0x100d00b00f009007,0x7c06a05501001f],[0x103801d01a00b009,0x7e07d005,21225931],[0x104004a01100b009,0x101f03807f07d031,98351,0x50fc348143e882],[0x108007d02c02502f,0x2403802b00904a,0xfac50c03eb001,0xfa65383a99085,21235860],[0x102c02f01100b009,0x102503807d031081,0x1802b024,0x510a22c1442085,21229716],[0x104e01b012007009,0x101408300c00b001,0x84005004002],[0x100901100708d08b,0x102403802303106a,0x6804a00b,0xfa667c1449210]]) (
L [[0x100701500100907a,0x108300802e05800c,0x1102f05d004013,0x52e880403f6981,0x1683380406807,0x4604400069d0,0x483500001812,0x18466000059d4,4376988],[0x5c05802100a,0xfce51403ea845,0xfaa52403ea846,0xfd8030041180b,0xfb206003f3817,4153435],[0x101400a04002f0c3,258115,4114566],[0x104701400a02f0c3,286759,0xfd821403f6184,0xea6e82c03f6086],[0x1006001053007040,0x1010024009042018,0x2e00c02f0c400b,0x11636c04588c4,0x404703a9c11b,190749],[0x1042038001007053,0x10c500b010024009,0x5d02002f02e,0xfd805c03ea1c9,4153752],[0x104708b06002a02f,0x10c60a900706805d,0x201e00d006,0x101a00803f6001,0xfd21103a99883,0x11f81341394884,0xea6e64003f600f,4147219],[0x102100c00a041011,0x103102c00904a004,0x8501b025,0xea7481c3a9ca03]])))) (N (N (N (N (
L [[0x103c012018007010,0x103f04003e03d00b,0x2000300201e001,0x4e3664413a00c3,0x875003e8812,20578714],[0x100302300101100b,0x103000a00f008007,16,4121030],[0x104a00b009007006,0x4c00304b],[0x100c01203700b007,135242],[0x103901500b007012,0x2100c04d01401b],[0x104d01b012007009,0x100400200c00b001,0x4f04e005],[0x101b04e01200700b,0x100901e014050001,0x10051020],[0x100702e01e006003,147467,0x4ec853413b1844]]) (
L [[0x107804805202f02b,0x10070030040a1054,0x500100200d006,0xfde5040407841,0xea86214040f805,0x51e824403f4850,61483160],[0x100b007004012009,0x100602502a04602e,0x501002c021],[0x100905500b006007,0x101c00401f00a037,18,0xfd803403f608c,0x4e524641394115],[0x100a00b00901c007,0x100401500d0a3006,73842,0xfa823403f608c,0x4ee646014d0115,4108444],[0x101001201e00f007,45102,0x4e5054814d014d],[0x100604a00b031007,0x4021003009023,0xfce24c13b9a02],[0x100d01201100900a,0x101b031007004021,11,20683268],[0x1007010011009012,0x100302307602702a,0xd05a00a046005,0x537681003f6004,0x4266803f6093,8223]])) (
L [[0x1008007004003001,11],[0x100b00600a004003,0x1002100f007],[0x100b00700a004003,0x1001e00f],[0x101801501101200d,0x10a401c017039014,31],[0x100d00702f017012,0x100907601402a011,0x6c005010003,21402143],[0x103100b01201c007,0x100c001004037035,0x300201e00d0a5,0xfae020144b884,0x2035403eb812,10709],[0x102f012018007010,0x10a800c0010a700b,0x300201e00d,0xfb004803ec048],[0x1009016007012013,0x100601100b001003,0x1000400803a00d]])) (N (
L [[0x102101b02e008012,0x4206c023],[0x102302102e008010,442453],[0x100606c02e021008,0x100501000300900d,111,0x101201003ea802,0xfaa0340406806,0x101253c03ea84f,0x104e04c0406811,0x101a0683a98855],[0x104100704002e02f,135234,0x116282c3a98a01],[0x1077060055012010,0x100d00c001038042,67240048,0x114854003ea00a],[0x101b01002301100b,0x1008003002057079,446575,4120901],[0x101401101200d009,0x101c01704a018015,1,21172434],[0x100100d00c007015,0x103807a011014009,0x802e00b01c055,0xfa635813eba0c,0xd406c1431a18,131101]]) (
L [[0x100300d009012011,0xc03a01600600b],[0x100301600903100b,0x100705201102b02f,0x2901202e,0xea6c4381496107],[0x100101100d00c009,0x107f00b00a008006,110714,4108314],[0x104a00b01201c009,110639],[0x100600101201100b,0x107d00a00900800d,0x1002f01b,0xea6c4281496103,4120602],[0x105800b009007006,0x100205a05900c001,83902467],[0x103100101c007053,0x1010009055038006,0x2e00c09f0c100b,0xd406c03f6198,0xba474001011c],[0x100703600a08b034,0x8c00b006,0xfbc21803f6182]]))) (N (N (N (
L [[0x101201000d00f007,11,0x4f8e52013e3048,0x4f9212813e4149,0x4f9654813e514a,0x4f9655013e5813],[0x101201000d00f007,11,0x4fc051c13ef847,0x4fc412413f0948,0x4fbe53c13df149,0x4fbe54813ef810],[0x101201000d00f007,430091,0x4fca51c13f2047,0x4fcc52413b4948,0x4fc854013f214f,20914514],[0x101201000d00f007,11,0x4fce51c1394847,0x4fd212813f4149,0x4e5254013f514a,0x4e525501394811],[0x101201000d00f007,434187,0x4f7c52013de147,0x4f765241390049,0x4f8054013e094f,20513106],[0x101201000d00f007,11,0x4e4012413e4147,0x4f7a12813dd949,0x4f8054013df14a,0x4e4005013e0951],[0x100a008007003001,11],[0x101000d00f007003,0x2e01e00b]]) (
L [[0x102f01b00b012010,0x38070056,0xfd854414e5204],[0x105301200900b007,84115568,0x539446803f614b],[0x100b02102c009017,0x100d02f01402a011,0x15005010023003,0x12666100413083,57762],[0x101e015007042053,0x10240090290080c5,0x402f02c00b010,0xfae048049998f],[0x100f00b009007006,0x500400300200c,0xfd802c03ea009,4110359],[0x101001201e00f007,0x6d00b02e,21334349],[0x102405301200900b,84115541,0x10da52c3aa3906,22018330],[0x101b00301200b010,192547,0xea8e82814ffa04,4417873]])) (
L [[0x102202f0a109000b,0x101300c0010ae031,0x802e09e01c014,0xfa624403ff187,0x5076c0057818,0x36470000909c,0x877800100de,0x687c147a11f,32995],[0x101b0120a201c00b,0x101500300601300a,0x10072004,0x4e5247c042b88c],[0x101205700f010007,45103,0x50fe710147b1c2,0x5102130147b94b,0x51f2538147c14d,0x5102550147d151],[0x104e01401200700b,0x100901e0b000101b,725024],[0x103100b004010011,0x102802403800702f,0x8202100c00a005],[0x101a00b009007006,0x7e0b800501d],[0x101d01a00b009007,0x7e0b9005038,21225931],[0x107f040018012007,0x10bb00c0b700b041,0x200030020ba001,0x87501481086,0xfb456400029d5]])) (N (
L [[0x100b04108b009068,0x104a01008f02f08e,140,0xfd86703a99a12],[0x100f041003009011,0x104a00402100c00a,0xb010025023007,0x10a2603a99207],[0x100b04102f009025,0x1002c02b04a091],[0x101300b009007006,0x94093016003],[0x102e01301200b007,0x16003023,20529611],[0x102301301200b007,0x97096016003,20531660],[0x100b02201200701c,0x1002001098031035,0x5010004099003,315735],[0x103101700b012007,0x109c01000301c096,647325,0x514c3481452882]]) (
L [[0x100a082010031011,0x102404200402100c,266280,0x52f48383a9da03],[0x102f00401100b041,0x102b06001b01d018,0x2e00c00a045026,0x4267414bd106,0xea78280001899f,0x522883a9e920],[0x1037006007011031,0x102500300902300d,0xc00a02600b024,0x9624c3a9f202,0x4275800170d6,0x876000148d8,297177],[0x1006014003009011,0x100a00b03a01600d,0x402902e04d00c,0x820883a9f90c],[0x1031006007041011,0x102400903800d02f,0xa026005010028,0x1863c3aa0202,0x5c358003a093,0x12235c00109d6,0x876000148d8],[0x101403100500b011,0x101c00901d00d006,0xc00a04501002b,0xea824381394907,0x52088001709d],[0x1091011009010031,0x1023076017041027,0x26077005025003,0x52f481003f6004,0xea8482c03f60c9,0x186440005091,0x42668001709a,0x807c00148df],[0x101100300900b031,0x101002b01601802f,0xc00a045026005,0x5c2743aa1907,0x52288001099d,8610]]))))
def s63_h9 (i : Nat) : List Nat := s63_hT9.get [] i
def s63_k9 (j : Nat) : Bool := stOKF false s63_T s63_t 8 24 s63_st8 (s63_st9 j) (s63_h9 j)
set_option maxHeartbeats 0 in
theorem s63_c9_0 : sp s63_k9 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_1 : sp s63_k9 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_2 : sp s63_k9 8 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_3 : sp s63_k9 8 24 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_4 : sp s63_k9 8 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_5 : sp s63_k9 8 40 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_6 : sp s63_k9 8 48 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_7 : sp s63_k9 8 56 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_8 : sp s63_k9 8 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_9 : sp s63_k9 8 72 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_10 : sp s63_k9 8 80 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_11 : sp s63_k9 8 88 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_12 : sp s63_k9 8 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_13 : sp s63_k9 8 104 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_14 : sp s63_k9 8 112 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_15 : sp s63_k9 8 120 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_16 : sp s63_k9 8 128 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_17 : sp s63_k9 8 136 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_18 : sp s63_k9 8 144 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_19 : sp s63_k9 8 152 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c9_20 : sp s63_k9 2 160 := D (by decide +kernel)
theorem s63_C9 : sp s63_k9 162 0 := (rs s63_c9_0 (rs s63_c9_1 (rs s63_c9_2 (rs s63_c9_3 (rs s63_c9_4 (rs s63_c9_5 (rs s63_c9_6 (rs s63_c9_7 (rs s63_c9_8 (rs s63_c9_9 (rs s63_c9_10 (rs s63_c9_11 (rs s63_c9_12 (rs s63_c9_13 (rs s63_c9_14 (rs s63_c9_15 (rs s63_c9_16 (rs s63_c9_17 (rs s63_c9_18 (rs s63_c9_19 s63_c9_20))))))))))))))))))))
theorem s63_I9 : LevelNF false s63_T 9 162 s63_st9 := levelStepF s63_B s63_W s63_I8 s63_C9
def s63_stT10 : BTree (Nat × Nat) := N (N (N (N (N (N (
L [(0x40030020010d2,0x31008005),(0x4034003002001,0x31008005),(0x40030020010d3,0x31008005),(0x40030020010d4,0x31008005),(0x5004003002001,0x31008009),(0x5004003002001,0x31093008),(0x400300201b018,0x31008005),(0x30020010d5018,0x31008005004)]) (
L [(0x4003002001017,0x31008005),(0x4003002121001,0x31008005),(0x4003122002001,0x31008005),(0x123004003002001,0x31008005),(0xcc004003002001,0x31008005),(0x5004003002001,0x31008124),(0x40cd003002001,0x3100800508b),(0x4003002001125,0x31008005)])) (
L [(0x40030020eb001,0x31008005),(0x40030020ec001,0x31008005),(0x400300202e001,0x310080ed005),(0x5004003002001,0x310080ed),(0x5004003002001,0x310ee008),(0x400300202e001,0xef031008005),(0x407200202e001,0x31008005),(0x305200202e001,0x31008005004)])) (N (
L [(0x400300200101b,0x3100800508b),(0x400300200101b,0xb6031008005),(0x40030020df001,0x31008005),(0x40030e0002001,0x31008005),(0xf004003002001,0x31008005),(0x4048003002001,0x31008005),(0x5004003002001,0x310e1008),(0x4003002001012,0x7a008005)]) (
L [(0x5004003002001,0xb603108a008),(0x4003103002001,0x31008005),(0x4104003002001,0x31008005),(0x5004003002001,0x31008105),(0x5004003002001,0x31106008),(0x4003002001107,0x31008005),(0x4003108002001,0x31008005),(0x4109003002001,0x31008005)]))) (N (N (N (
L [(0x400300203e001,0x31008005),(0x403d00303e001,0x31008005),(0x500400303e001,200712),(0x3d00300207f001,0x31008005004),(0x3d03f003002001,0x31008005),(0x403f003002001,0x31008005),(0x503f003002001,200712),(0x3d040003002001,0x31008004)]) (
L [(0x4139003002001,0x31008005),(0x5004003002001,0x3113a008),(0x5004003002001,0x3113b008),(0x5004003002001,0x3113c008),(0x400300200113d,0x31008005),(0x400300213e001,0x31008005),(0x400313f002001,0x31008005),(0x4140003002001,0x31008005)])) (
L [(0xa8004003002001,0x31008005),(0xa8004003002001,200712),(0x28004003002001,200709),(0xa9004003002001,32773),(0x4003014002001,0x31008005),(0x405c003002001,0x31008005),(0xf8003002020001,0x31008005),(0x50f8003002001,200712)])) (N (
L [(0x30520020010d5,0x31008005004),(0x40030020010d5,0x31008036005),(0x30780020010d5,0x31008005004),(0x40030020010d5,0x3100800508b),(0x40030020b5001,0x31008005),(0x4003052002001,0x31070008005),(0x5004003002001,0x31070008036),(0x4003055002001,0x31008005)]) (
L [(0x4114003002001,0x31008005),(0x40cd003002001,0x31008036005),(0x5004003002001,0x31008036115),(0x5004003002001,0x31116008),(0x4117003002001,0x31008005),(0x5004003002001,0x31008118),(0x4003112002001,0x3100800508b),(0x4003002001068,0x3104c008005)])))) (N (N (N (N (
L [(0x400302d002001,0x31008005),(0x400300a002001,0x31008005),(0x4003097002001,200709),(0x3052019002001,0x31008005004),(0x4003019002001,0x31008036005),(0x4003019002001,0x8f031008005),(0x4003019002001,0xb6031008005),(0x40030020010d6,0x31008005)]) (
L [(0x400300212e001,0x31008005),(0x400312f002001,0x31008005),(0x130004003002001,0x31008005),(0x5004003002001,0x31008131),(0x5004003002001,0x31008132),(0x400300200106a,0x31008005),(0x4003002133001,0x31008005),(0x400306b002001,0x31008005)])) (
L [(0x4026003002001,0x31008036005),(0x26003078002001,0x31008005004),(0x4026003002001,0x8f031008005),(0x40f0003002001,0x31008005),(0x40f1003002001,0x31008005),(0x4026003002001,0x3100800508b),(0x4026003002001,0xb6031008005),(0x40030f2002001,0x31008005)])) (N (
L [(0x4003002001012,0x3100808b),(0x400300202e001,0x3100801e005),(0x4026003002001,0x3100801e005),(0x40030020e2001,0x31008005),(0x400300207f001,0x3100801e005),(0x5004003002001,0x3108a00801e),(0x400304d002001,0x31008005),(0x5004003002001,0x3104c00801e)]) (
L [(0x400300210f001,0x31008005),(0x110004003002001,0x31008005),(0xc1003052002001,0x31008005004),(0x40c1003002001,0x31008005),(0x111003052002001,0x31008005004),(0x4003052002001,0x310c2008005),(0x5004003002001,0x310c2008),(0x3112052002001,0x31008005004)]))) (N (N (
L [(0x403d003002001,0xb6031008005),(0x4044003002001,0x31008005),(0x40030020010dc,0x31008005),(0x5004003002001,0x3100800e),(0x5004003002001,0x310dd008),(0x300202e00101b,0x31008005004),(0x2a00300200101b,0x31008005),(0x300207f00101b,0x31008005004)]) (
L [(0x5004003002001,0x310080ff),(0x307200207f001,0x31008005004),(0x305200207f001,0x31008005004),(0x400300207f001,0x31008036005),(0x400300207f001,0x3104c005),(0x307800207f001,0x31008005004),(0x400300207f001,0x3100800508b),(0x4003002001079,0x31008005)])) (N (
L [(0x260030020010ba,0x31008005004),(0x300207f0010ba,0x31008005004),(0x40030020010ba,0x3108a008005),(0x40030020010ba,0x3104c008005),(0x400300202e001,0xbe031008005),(0x4026003002001,0xbe031008005),(0x5004003002001,0xbe03108a008),(0x40030020e8001,0x31008005)]) (
L [(0x5004003002001,0xb603104c008),(0x5004003002001,0x3104c11a008),(0x40c3003002001,0x31008005),(0x5004003002001,0x3100811b),(0x5004003002001,0x3111c008),(0x4003078002001,0x8f008005),(0xcd003078002001,0x31008005004),(0x4003078002001,0xb6008005)]))))) (N (N (N (N (N (
L [(0x400302e001018,0x31008005),(0x3052002001018,0x31008005004),(0x4003002001018,0x31008036005),(0x3078002001018,0x31008005004),(0x4003002001018,0x8f031008005),(0x4003002001018,0x3100800508b),(0x4003002001018,0xb6031008005),(0x4003096002001,0x31008005)]) (
L [(0x4003002126001,0x31008005),(0x4003127002001,0x31008005),(0x128004003002001,0x31008005),(0x129004003002001,0x31008005),(0x12a004003002001,0x31008005),(0x5004003002001,0x3100812b),(0x5004003002001,0x3112c008),(0x400300200112d,0x31008005)])) (
L [(0x400300202e001,0x31008036005),(0x307800202e001,0x31008005004),(0x400300202e001,0x8f031008005),(0x1000300202e001,0x31008005004),(0x400300202e001,0x3100800508b),(0x400300202e001,0xb6031008005),(0x400300200107d,0x31008005),(0x26003052002001,0x31008005004)])) (N (
L [(0x5004003002001,499720),(0x30020010ba012,0x31008005004),(0x300202e001012,0x31008005004),(0x26003002001012,0x31008005004),(0x300207f001012,0x31008005004),(0x4003002001012,0x3108a008005),(0x3052002001012,0x31008004),(0x4003002001012,0x3104c008005)]) (
L [(0x10a004003002001,0x31008005),(0x410b003002001,0x31008005),(0x400310c002001,0x31008005),(0x5004003002001,0x3100810d),(0x5004003002001,0x310c7008),(0x4003072002001,0x3100800508b),(0x4003072002001,0xb6031008005),(0x400300200110e,0x31008005)]))) (N (N (N (
L [(0x4040003002001,0x31008005),(0x4040003002001,200712),(0x5004003002001,0x310080da),(0x3d09f003002001,0x31005004),(0x409f003002001,200709),(0x5004003002001,0x310db008),(0x3d0a0003002001,0x8005004),(0x40a0003002001,32773)]) (
L [(0x141004003002001,0x31008005)])) (
L [(0x5004003002001,0x310f9008),(0x10003002020001,0x31008004),(0x4003002001015,0x31008005),(0x40030fa002001,0x31008005),(0x40fb003002001,0x31008005),(0x40030fc002001,0x31008005),(0x40fd003002001,0x31008005),(0x50fe003002001,200712)])) (N (
L [(0x40e5003002001,0x31008005),(0xe6004003002001,0x31008005),(0x5004003002001,0xb6031070008),(0x40b8003002001,0x31008005),(0x5004003002001,0x310080b9),(0x5004003002001,0x310e7008),(0x40030020010ba,0xbe008005),(0x300202e0010ba,0x31008005004)]) (
L [(0x4003002001068,0x31008005),(0x4003002119001,0x31008005),(0x4003078002001,0x3104c008005),(0x5004003002001,0x8f03104c008),(0x40ca003002001,0x31008005),(0xc9004003002001,0x3104c008005),(0xc9004003002001,0x31008005),(0x8b004003002001,0x3104c008005)])))) (N (N (N (N (
L [(0x40030020010d7,0x31008005),(0x5004003002001,0x310080d8),(0x5004003002001,0x310d9008),(0x4003002001024,0x3b008005),(0x5004003002001,241672),(0x300207f001024,0x31008005004),(0x4003002001024,0x3100800508b),(0x4003002001024,0xb6031008005)]) (
L [(0x4134003002001,0x31008005),(0x5004003002001,0x31008088),(0x5004003002001,0x31008135),(0x5004003002001,0x31136008),(0x8b004003002001,0xb6008005),(0x400300200107e,0x31008005),(0x4003002137001,0x31008005),(0x4003138002001,0x31008005)])) (
L [(0x40f3003002001,0x31008005),(0x40030020f4001,0x31008005),(0x5004003002001,0x310080f5),(0x5004003002001,0x310f6008),(0x40030020010f7,0x31008005),(0x50040030020f7,200712),(0x40030a7002001,0x31008005),(0x50040a7002001,200712)])) (N (
L [(0x404f003002001,0x31008005),(0x504f003002001,0x3100801e),(0x504f003002001,200712),(0x5004003002001,0x310e3008),(0x5004003002001,0x801e0ac),(0x5004003002001,32940),(0x40b2003002001,0x31008005),(0x5004003002001,0x310080e4)]) (
L [(0x4003052002001,0x3104c008005),(0xcd003052002001,0x31008005004),(0x4003002001065,0x31008036005),(0x4003002001065,0x31008005),(0x4003002113001,0x31008036005),(0x4003002113001,0x31008005),(0x4003112002001,0x31008036005),(0x5004003002001,0x3104c008036)]))) (N (N (
L [(0x307200200101b,0x31008005),(0x305200200101b,0x31008005004),(0x400300200101b,0x31008036005),(0x400300200101b,0x3104c008005),(0x307800200101b,0x31008005004),(0x400300200101b,0x8f031008005),(0x1000300200101b,0x31008005),(0xde00300200101b,0x31008005)]) (
L [(0x4003052002001,0x3108a008005),(0x5004003002001,0x3108a008036),(0x4003100002001,0x31008005),(0x4003078002001,0x3108a008005),(0x5004003002001,0x8f03108a008),(0x4101003002001,0x31008005),(0x102004003002001,0x31008005),(0x8b004003002001,0x3108a008005)])) (N (
L [(0x5004003002001,0xbe03104c008),(0x40030bc002001,0x31008005),(0x40e9003002001,0x31008005),(0x50e9003002001,200712),(0x7c004003002001,0x31008005),(0x7c004003002001,200712),(0x30ea00202e001,0x31008005004),(0x40030ea002001,0x31008005)]) (
L [(0x4003002001087,0x31008005),(0x400300211d001,0x31008005),(0x411e003002001,0x31008005),(0x8b004003002001,0x8f008005),(0x11f004003002001,0x31008005),(0x16004003002001,0x31008005),(0x7004003002001,0x31008005),(0x5004003002001,0x31120008)])))))
def s63_st10 (i : Nat) : List Nat := getW swAt (s63_stT10.get (0,0) i)
def s63_hT10 : BTree (List Nat) := N (N (N (N (N (N (
L [[0x100a009008006001,0x100400300200700b,5],[0x100c00a00800d001,0x100301f01e00f00e,0x21005010020,0x4e261081389041,0x4e2a110138a043,0x4e2e114138b144,0x4e30518138b846,0xea62420138c8c8,0x4e3413c138b84e,0x4e2e1403a991cf,0xea66744138b851,0x4e3414c138b852,0x4e2e154138b854,0x4e2e160138d056,0x4e38168138b859,0x4e2e16c138e95a],[0x100400300a008001,5,0xea68814138f1c2,0x4e40520138f848,0x4e50528139384a,0x4e54530139484c,0x4e4a54c1394853,0x4e4c5541394855,20531226],[0x101b00a008009001,0x5004002012,0xea6a80813959c2,61452805],[0x100a023022001003,0x102101e00800e024,65568,0x4e5c5041396841,0x4e5e23c1394845,20545616],[0x100e02100a001004,0x1001f01e008,0x4e645041398841,0x4e6850c1399843,0x4e6c518139a846,0x4e70538139b84e,0x4e6a044139c890,0x4e745603a9b858],[0x202102e008,0x4e80154139f813,0x4e80068138d955],[0x101002902101100a,0xf03002f00e031,0x4e52714138b9c3,0x4e8073013991ca,20584656]]) (
L [[0x1024021003008002,0x5706c055049,0x4ea430814eb042,0x53b070814eb942,0x53b252014eb048,21942728],[0x102400300a002001,0x100404900f057055,5,0x53b850814ed842],[0x100b008003002006,0x104906c021009007,0x1002001f00100f,0xa74413a9081,73819],[0x101201002100700f,0x101f00101e00b020,2,21948558],[0x102f00d02001e021,0x1001f002,0x4ef020c13b2841,0x507e510144c044,0x4eb613c13b5046,0xeb9616813b5051],[0x102402001e021003,0x10002001,0x53be50414ef041,0x4e5e23c1491084],[0x104702304202c02f,0x101002100901e077,0x3029008027055,0xeb9861003eb801,0x51b46443ae598f,0x4037c000119a,8671],[0x1042023004008002,0x5706c055049,0x4ea4308142a842,0x4fd870814ce942,0x533a520142a848]])) (
L [[0x100a009008006001,0x100400300f00700b,5],[0x100a009008006001,0x100400200f00700b,5],[0x100a006008009001,0x1b01200b007],[0x101b00a009001003,0x100e04d008023012,0x2401002002101e,0x52461141491084],[0x100802100a001004,0x1001f01e00e,0x4e4050413b2841,0x4e5050c1444843,0x4e5211813d6885,0x4e52138147f946,0x4e52144139294e,0x4e520601492151],[0x100a00600800b001,0x1b007009],[0x1007021009006008,33742859],[0x103200900b007006,0x100c00302300e001,0x3600a008034033,20531661]])) (N (
L [[0x1076077023012010,0x107002e02f027042,135170,0xfa850813948c1,0x50a661014061c2,0xffe5183aaea04,0x4e8032014229c6,0x4e7e6580406853,4530520],[0x101001b03102300b,0x102f05201e057078,0x6c06d00806f,0x506a70813948c1,0x508a71403ee145,0x50a623813a00c8,0x4e7e2643aaf10e],[0x101000f00a002001,0x1004003049023055,356357,21164098],[0x100700800b002006,0x100f010049021009,0x301f02300106c,0x4034013a9081,10705],[0x100f00801f002009,0x104906c02101001b,0x500402300c],[0x105501b01200d009,0x100201e00c00100f,0x1000402000301f,0x4eda2081430840,0x50c4114139f843,0x50c41243aaf987,0xeac012c13de14a,0x50c4130143214b,0xeac274014000ce,0xeac444c1400093,0x50c415c00029d5,0x4f8a5640038018,21172315],[0x105601f02100a004,0x1001e001,0x50ce5041433041,0x50d22101434143,0x50d41181432885,0x4e72240143594e,21188689],[0x101b01205501f009,229462,0x50da70814361c1,0x50de11c14371c5,0x50e2534143804b,0x50e65401439050,21209428]]) (
L [[0x105404805202b02f,0x102e00b0010a1078,0x1000402000301b,0xfde5040407841,0xeb7021c3ad8085,0x4ed2250147a093,0xeb6e2701394897,0xeb7248800029e1],[0x100800b00f001007,0x10b700c01001200a,0xe02001f01e024,0xa74414c20cd,67607],[0x100800a00100d010,0x101e02d00c00f024,0x6d00502000301f,0x4e3e10813b2841,0x51d810c149d882,0x4ed411414c2844,0x525c13c13b504e,0x4ed414813b5050,0x4ed41501497053,0x4ed41640010817],[0x102300a010001003,0x102101e052024008,57376,0x530c2101396841,0x4e5e23c1394845,20545616],[0x102100a010001004,0x101f01e02d024008,14,0x512a10c13b2841,0x4e5213813d6885,21772432],[0x102901b00e00500b,0x100301f00202e049,49156,0x531270813d68c2,0x531656414c5154],[0x1049007009005006,0x100f02902e00c00e,0x2000301f01e001,0x531c20813d6881,0x87401486950,0x531e5641486954],[0x102900c00800501e,0x104900f06d038021,16387,0x4e4050413b2841]]))) (N (N (N (
L [[0x101000f00a008001,0x5004003002,0x4f6a11013da042,0x4e32734138c9c8,0x4f6e74413db1cf,0x4f7255413dc013,20828506],[0x100b00d01000700f,18,0x4f765241390049,0x4f7a12c13de14a,0x4f7e34813df14b,0x4f8434c3aa3112,0x4f643503aa3913,0xea924543aa4114,0x4e4005c13e0156,20842841],[0x100f01000a008001,33,0x4f9a10813e6041,0x4f6411013e7043,0x4f6c520138c946,0x4f9e12c13db94a,0x4f6413413e800c,0x4fa213c13e794e,0x4fa254c13e9052],[0x106504000c064015,0x104e00105300f007,0x1001206600d068,0xfaa01003ea842,0x4fac82c03ef045,0x1673813eb9cc,0xfaa05813de8d0,0x4f7a66003ef017,0x4f7a26803ea81a,0x4fb046800170da,0xfbc06c00041da,0x4fb236c13de89b,0x4ed076c13ed11b,0xba37413e489d,0x5e77413ed91d,0xce57803ea85e],[0x100b00d01000700f,18,0x4f765201390048,0xea8c42413d9889,0x4f7a12c13de14a,0x4f8054c13df14b,0x4fbc3581390014,0x4fc635c3aa5116,0xea984603aa5917,20842841],[0x100c00f02e01001e,83902467,0x4fd611013b2841,0x4fd86341394845,0x4e5213c13f698e,0x4e60140139294f,0x4fdc54413b5150,0x4f5a75c13f79d6,0x4e5206413d69d8,0x4e5256c139495a],[0x2e01e00f010,0x4fe0104139e840,0x4f5a11013f8843,0x4fe612013f9046,0x4fd852c13ec049,0x4fea53013fa04c,0x4fec534139c84d,0x4fde53c13fb94e,0x4f5a54413d6950,0x4ff054813d6852,0x4f5a55013fa153],[0x100b00d01000700f,18,0x4f6622413de148,0x4e401283aa3909,0x4f7a12c13dd94a,0x4f8054c13df14b,0x4ff235813e0954,0x4ff435c3aa5116,0xea9c4603aa6917,20512793]]) (
L [[0x102f02e02300501e,0x400300c00f,0x4e4050413b2841,0x4ed45401474945],[0x102001201000700f,0x100106c02902400b,0x501f01e042,20615312],[0x100f02402000d010,0x106d02900c00106c,0x301f02d00201e,0x4eca1041475840,0x512010c1476042,0x4ea421413b2845,0x54061241477847,0x4ed4134147784b,0x4ed4150149704e,0xa76c1497057],[0x1024020023010003,0x501e001029,0x4e5a10413a0040,0x51a811c1432885,0x4e5e240139788e],[0x100401b00a00500b,0x100201e00c02f021,12319,0x540870813d68c2,0x540a1241394843,0x4fd053c13b394d],[0x105600a008005001,0x400300200f,0x540e5081503042,0x4e3c7201504144,22038867],[0x1021007009005006,0x100102f00f00a004,0x2000301f01e00c,0x541420813d6881,0x541851c1505843,0x541a52813b3948,21772498],[0x103800a00502101e,0x400300c00f06d,0x4e4050413b2841]])) (
L [[0x100c00801f002009,0x102102901201b023,0x501000400f,21084290],[0x102101f00c008002,0x56042029023,0x528650414a1041,61524098],[0x102302000c008002,0x2f055042,0x528e50414a3041],[0x102900c008002010,0x2d023055021,0xeab420814a4041],[0x101000b00f001007,0x100c02201200a008,0x2102000e01e,21647565],[0x100800a00d001009,0x104d00c00f01201b,0x1002000300e01e,0x529a20814a6181,0x529c114139f843,0x4205c00029d5,0x529c16c0038018],[0x101b00a008009001,352274,0x52a072014a7980],[0x102301f00a002001,0x5606c042049,0x52a450414a8841]])) (N (
L [[0x100b037012007031,0x102400302304b020,0x210a502900a00f,0xeafc80813949c2,0x4e5222413ad9c3,0xfbe150144b88c,0x876013948d6,0x5e76400080d9,340000],[0x103101b039012011,0x10a7020003015009,0xf02402300d04d,0x51ac2303abe202,0x142480052010,0x51ae26c0014992,0x8784001099b,0x5e78800080e2],[0x100b01202f007010,0x10240420740a7040,0x40210a802900a,0x4ed470c3abfa02,20531671],[0x102706001202f010,0x10290aa0a9003023,67244198,0x51b28103abe9c2,0x51b687c146d196],[0x101000f00a008001,0x5004003002,0x51be110146f042,0x4e3814c138c9c8,0x4e385543ac0153,61606234],[0x102c03401200b007,0x902102901f004,0xeb04460138e08d,21112988],[0x103a01b00b007012,0x100d00902903b039,50348065,0x508e2603ac008d,61610271],[0x100400700b009006,0x105800f01000a021,0x301f01e00c001,0x51c410c13a9081,0x51c65201471947,0x40340147214a,0xeb0434c00029d1]]) (
L [[0x102e01b00301e009,0x100100f002024012,0x501000402300c,0x4ed4540146b845],[0x100903b039015023,0x104d06d01204e040,0x302101e00d008,0x51ac21403eb001,0x3676400120d9,0x878400100e1,135394],[0x102301b012003009,0x3904d015],[0x102402100a004003,0x1001e00100d,0x536421414d8841],[0x101201002000700f,0x101e00102906c00b,31,0x4ef823414da0c3],[0x1012023009020003,0x101e00102902401b,16,0x524421014da840,0x534a23c14d308e],[0x102f01001b012009,0x10290aa02700b007,0x4021005024023,21873169],[0x103102101100a004,0x2f07200d041,0x4ed431013b28c2,0xeb7e27c13b99c4,0x537238c03f6060]])))) (N (N (N (N (
L [[0x100f01000c00801e,0x1004003049021029,5,0x4eac11013aa842,0x4eb054c13ab853,0x4eae56813ac955],[0x101b01000f01f009,0x102e03802900c00e,0x500400201e001,0x4eb655013ad1cd],[0x102e00f01002000e,299055,0x4eba11013ae042,0xea7a5403a9e050],[0x104a00c01200b007,0x100803700904b01f,311306,0x4eae3443a9d910,61464851],[0x104d01b00b007012,0x103900300d00900c,0xa04f04e008,0xea7c44813ac0d0,61466899],[0x104e01b01200700b,0x100502f001014050,0x2901002e051,0xea7e45013ac8d0],[0x100105201201b00b,0x102e05405300302f,167952,0x4ec045013ab8d0],[0x102e00b00901e006,0x100300e00c001007,83951620,0xea828143aa0204,0x4eca55013a184b,0x4eca16c13b3159]]) (
L [[0x105500a005002001,0x400304900f023,0x4e4050813b2842],[0x1008007005002006,0x100f04902f021009,0x2000301f023001,20615297],[0x100800501f002009,0x104902f00f021012,67252236],[0x101201002000700f,0x100106c05502900b,127006,21981327],[0x101b01202000d009,0x100c00102906c00f,0x1f07000201e055,0x4f6460414b0040,0x53a4210139f842,0x665813b504c,0xa76800080da],[0x108800302402100a,0x100501f01e00c004,35,0x53dc1081439141,0x513050813d68c2,0x53dc10c14ec1c2,0x53dc51814f7044,0x53e012014f7947,0x53e412414f8948,0x53dc12814328c9,0x53e853414f994c,0x513014814fa951,0x53ec554144b853],[0x102400300a008001,0x500200f004,0x53f050814fb842,0x53f451814fc844,0x53f673414989c8,0x53f855414d1853],[0x100a00b009003006,0x100f024021004007,0x1f01e00c001037,0x53fa20813d6881,0x53fc51c139f843,0x4034014ff148,0xa74400080d1,21833938]])) (
L [[0x101401101200d009,0x104d01c017018015,0x2e024039003001,0xeb362143acc882,0x526045814978d5,0x9e5701498917,0x10e38800148e1],[0x104000b007009006,0x101808704100d017,0x2e00c001035073,0x4e3820c138e181,0x526674800041d1,0x1474c00148d3,0x8476813b50da,0x5e37000121db,0x20374003a1dc,0x13c57c00029dd,21602722],[0x101b01501100d00b,0x107f01c02d014017,0x501002f001050,0x4e3821c138e082,0xa256c13b50d5,0x4e3827c001709d,0x52288149a8a0],[0x102102900c00801e,0x500400304900f,0x4e4050413b2841,0x51465101446044,0x506051813b5046,0x525e53c149704f,0x525c16813b5011,21080410],[0x101200e01b01f009,0x100f03802e00c029,0x1000400201e001,0x526063c149898d,0xa754149b150,176602],[0x1087012017027009,0x103504a01007701b,0x2f00300d0010a9,0x4e38610138e082,0x4e3865013a3885,0xa76414970d5,0x10668001709a,0x1477c00148df,61661602],[0x103101801b05200b,0x100d03501c07f040,0x5402401002f056,0xeb3a21c3acd082,0x4ece250149a093,0x5270464141a8d5,0x10674003c01d,0x522883ace09f,20898],[0x100800b00f001007,0x100c02e01200a010,0x1e02001f00e,21614797]])) (N (
L [[0x100505501f010009,352312,0xead214013a394d,0x513c5503ab5950],[0x100301200900b007,0x1022016023013001,0x2909502e,0xead845c13941cd,0xeadc4883ab691b],[0x100b01c012022007,0x100300d035098031,0x9a00802e01009b,0x4edc2481451082,0x514835c14518d5,0x514836c3ab7917,0x14784004c821,0x10e38814520a2,0xfe7883ab8122],[0x101000a003008001,0x500400200f,0x51561101455042,0x515a14c14561c8,21328213],[0x101602209b053013,0x1023068001003007,0x9500c00b010012,0x101200c03f0842,0x51467240404844,0xfc2054141e8d2,0xfc205c03f0816,0x4ed065c3ab8897,0x5c26c1458198,0xeae446c141e8db,0xc0080000419b,0xba388141e8a2,0x5e7883ab9922],[0x1026098091095022,0x101200802e007099,0x1002f0900040a1,0xfac10c03eb001,0xfac0401452886,0x4ee224403eb011,0xfd855013b4991,0x4e50260145a0d6,0x516827c145a91c,0x5168280145b11f,61579552],[0x100900700b003006,0x100c00100f010023,0x500402001f01e,0x4ea4204145c840,0x4ee6114139f843,0xead822013b7147,0x514612413b7148,0x4ee252c3ab884b,0x517435013b9950,0x4ee615c13b9954],[0x109501c01200b007,0x1029004003035031,0x230210a200d022,0x5160230144e086,0x4ee6244145e08d,0xeaea458141f816,0x136078141f898,0x4ee637c141f89f,0x507e2803abb11f,0xeaee48000390e0,0x2038c00179e0]]) (
L [[0x104202300a002001,0x100304900f057055,20484,0x533c50813bf842],[0x101b00801f002009,0x104906c00f021012,0x501000402300c,135259],[0x105500900b006007,0x3701f012,0x4e80228138e188,0xeb7674c03f600d,0x4e5e474142911a],[0x101205501000700f,0x102001f01e00100b,45,0x5072124138e147,0xeb3e12c14cf94a,0x4ee42343ad894b,0xeb7a4483ade150,0x534215c3ab1113,21827929],[0x101f00b00901c006,0x104a04b035031007,0x37003055056049,0x4e8020c138e181,0x4837413b71d3,0x7057c002605f],[0x100700b00901c006,0x102b02c03403101f,0x5505602104b00a,0x4e522183add981,0xeb4023013b7188,0x4eb666014d188d,0x667c001a85d,73955],[0x105602101f00a004,0x1001e001,0x5082504138f841,0x4f5a2141394143,0x4e4a5381394846,0x534a24014d208f,20531281],[0x103700900b007006,0x102101f0a504b029,50475012,0x534884c14d2a0f,21836311]]))) (N (N (
L [[0x104006e01201b00b,0x101000302402f056,100,0x4fa242413dd089,0xfde53003eb84a,0x4e52354141488e,0xeaaa46413fa115,20512925],[0x100206602e01e00d,0x100301f00c00100f,0x5010004020,0x4eca1041416040,0x505a110139f842,0x4ed41141417144,0x4ed41181417945,0x506211c1418146,0x50641281418848,0x4ed4130141984b,0x4ed4140140604f,0x4fd824813b5051,0x501814c3aab112,0x4ed415413b5054,0x506856413b5059,0x506a568140605a,20664347],[0x101202e01b01e009,0x101000400c00101f,352261,0x4e5212c141b1c2,20664660],[0x102e02402301e003,0x10020001002,0x4e5a104141c040,0x507420c141c941,0x50765141394045,0x507a12c141e047,0x507c14013b908f,0xeaae44c141f950],[0x100202100a01e004,0x1001f001,0x5082504138f841,0x508650c1421043,0x508a1181422084,0x508a1381423146,0x4ef8240142394e,0x50905441422851,21112856],[0x102101202e007008,0x5702300200f00b,0x506270c1425a01,21094853],[0x100202302102e008,0x105706c05504201e,16,0x5098520139f848,0xeab04481426892,0xeab2458141b8d6,61526296],[0x100f02f02102e008,0x6f05702300206c,0x506670c3aada01,0xfaa028141e9c5,0x101a038040480c,0x104e06c14279d0,0x101a0883aae05d]]) (
L [[0x1024023020001003,0x100e01e00a008029,16,0x4fae50413d3041,0x52dc2101448883,21723279],[0x106c00702102e008,0x100e00b0230020c0,47,0xfaa00c14b8182,0xfc251403e9845,0x52e282403e8847,0x52e475c13b51ca,0xfa207403e981b,4710434],[0x103308b04b037032,0x102300100708c006,0xb024003009055,0xfd850813b4082,0xfb610c3acf982,0x104e11003ef143,0xfc25143ab4085,0x4fd072403f6007,0x525c72814b9a09,0x5c358001a153,0x148603ad0198,0x5e764002e8d9,0xfa656c03e981a,0xfd2074143199c,0x11c080001b01f],[0x1016040015039013,0x10010030b404d009,0x1b02402300d012,0x101a00c03ed842,0x101a01403e9844,0x4ed06143ad0885,0xfa60540006192,0x50c666003e9856,0x1066c001709b,0x403840030020,0xba38800021e1,96738],[0x2f02100a,0x4f7a50813d3842,0x51605101449844,0x51e01183ad1085,0xeb461541431813,61677658],[0x106804003d05d02f,0x102404200707403e,0xb500a00800c,0xfb200c3ad2982,0xfd21143aae044,0x4ed472814baa09,0xfa206814bb1d7,0xeb4667003f485b],[0x108b05d02702a02f,0x1023047060010009,0x8003001042,0x101a00c03f6002,0xead22143ad3184,0xeb4e82c14971c9,0x51a0658047e055,61677976],[0x102902e02100c00a,0x100501000301f004,14,0x4f5a30814bc802,0xeb50110138c9c2,0xeb521181452944,0x52f20203ad5146,0xead412814bd8c8,0xeb1a130145294a,0xeb5614c3ac994c,0xeb5a1543ad6153,0xeb5e1683ad7155,61702490]])) (N (
L [[0x108701708201100b,0x100c00101003101b,0xa02900802e00d,0xeb0e7143ac2202,0x51dc638147d88a,0x4876c13b50da,0x16617c00178dc,323935],[0x100b0820b005d02f,0x102404205300800c,0xb50b4005,0xeb0a70c147ea01,0xfd80283ac41c5,0x101a030040680b,0xfa206813b51d0,0x51e067003f605b],[0x10b309002f082028,0x100802e00109e010,0xb0b6091004020,0xeb1271013b49c2,0x10da02c03f6009,0x51ea6383ac688d,0x4e5227003f6056,0xa78c000d89f],[0x101b01707201100b,0x102f0310040280b2,0x2002100d02900a,0xeb147103ac3202,0x50aa2340008006,0x51e0248141818e,0x10464c147f093,0x8467013b509c,74143],[0x100100500b012007,0x107e0b703801d01a,0x2900902e,0xeb1c464147f9cc,0xeb1e480148011d],[0x10b704007f012007,0x10010bb00b041018,0x501002f02400d,0x51dc218147d882,0x50603541480894,0x5c0743ac8119,0xeb2228004ab15e,0x522883ac9120,20898],[0x10260ba0b702b02f,0x101202e0070010bb,0x10004020024,0xeb2621403f6001,0x1032540147a886,0x4e5425c1483094,0xeb2a4743aca09d,21512482],[0x100a00f008005001,0x4003002056,0x50107201484842,20595027]]) (
L [[0x103101801b02f00b,0x105209202b04801c,0x30230ce00d00a,0x537821c14de085,0x506a24c145688c,0x506a25c13b5094,0xeb8827013b5099,0x868000100a0,0x20384141a8a1,0xa7840012121,0x538248813b50a2],[0x107202101700a004,0x1803504102b00d,0x537221814e1185,0x4e5227014df19b,21080477],[0x100b01201000700f,0x101e005001024042,0x2d02001f,0x4e3851c14028c3,0xeb4a12c142b049,0x53725403ad994b,0xeb8a44814e1991,0x50ac15c3ae3113,61749658],[0x101b023009010003,0x2001e005001,0x524421013a0040,0x526651c1394845,0x52fc52c14bb04b,21885264],[0x102402100a010004,0x1f01e02d005001,0x538c10c13b2841,0x4e5213813d6885],[0x102d005009007006,0x4202400d02f,0x5386604138d840,0x5386218142c043,0x4ed252c14e3849],[0x107306d04304202f,0x1021074040029007,147491,0xfae008142b181,20664725],[0x102f00500b024009,0x1f04206d,0xeb8e60413a0040,0x52685203ae4086,0x506a550147a14b]]))))) (N (N (N (N (N (
L [[0x101200a008007001,11,61442561],[0x103200b012007031,0x1003023034033001,0x2e00c00f024037,0x4e8a70813a0182,0x4e3470c3a9c202,0x4e6e71813948c4,0x4e7e32c13a3089,0x1075813a388c,0x1476000148d8,0x6076400080d9,0x70080001b01f,4100195],[0x1016009013012011,0x103c03a00100301b,0xf02403902300d,0xea6480813a4182,0x4e9261413928c3,0x4e7e328139c1c6,0x1864813a508c,0x1066c001709b,0x52384001d81c,0x2038800051e1,98786],[0x103c03d012007010,0x100b04100103f03e,0xa00800c02f042,0xea7280813a0182,0x4e52310138b9c3,0x4e8032c139a9c6,0x4e3667413a01d7,0x4e80688002181f],[0x101001d03001100b,0x100104403101a01b,0xf02f02403800d,0xea66808138d982,0x4e6a71413930c3,0x4e98238138d8ca,0x8a16c138d898,0x10674001709d,0x4e80280138d89f,84130],[0x103802702a012010,0x100800c02f04603c,41031,0x4e3870803e9142,0x4e8061013948c3,0xea6e71813a7204,0x4e9e65813a00ca,0x4e80688138d999],[0x101003101601300b,0x102300104801b030,0x4500c00f02f003,0x4e5230c138e9c2,0x4e80328139d1c5,0x4e802603a9d08e,0x5c27413a0099,0x4e8027c000419d,84130],[0x100e00700b009006,0x102902e00c010049,0x301f01e00100f,0x4034013a9081,0x874013a9950,0xea7634c00029d1,0x4ea856413a9954]]) (
L [[0x104202300a002001,0x100304900f057055,20484,0x53c250814f0042],[0x1009008004002006,0x100f04204900700b,0x301f02300106c,0x53c460813a9081,0x2034400100d0,0xaa34c00029d1],[0x101f004008002009,0x104906c00f01201b,0x4200501002300c],[0x100b01001200700f,0x100503801e02402e,0x202001f001,0x4f2c23814f184b,21963088],[0x102403801e00d010,0x100200102e02d057,0x502000301f,0x4eca10414f2840,0x53ce11414f3083,0x53d012c1477847,21973072],[0x102402301e010003,0x102000507000102e,2,0x4e5a10413a0040,0x4e52114149e084,0x53d612c14f5047,0x4e60140139788f,21979472],[0x102101e00a010004,0x100502d001024038,8223,0x4f5a21413b2841,20564112],[0x101b00800500200b,0x100301f00c02f021,0x23049055004,0x4fd870813a90c2]])) (
L [[0x101b00b012006009,0x100c023014007013,0xa03b008,20523469],[0x100500b009007006,0x103e00c04200103d,0x4300a00803f,20531661],[0x101401b00900600b,0x104e00103801a007,0x2902e01d,21569996],[0x100701b012009008,0xb00a021003023],[0x102702a01b012009,0x100102300b007010,0xa04700800c005,0x4e527341493a0b],[0x100100301300900b,0x102e07e048023016,41,20531660],[0x101f02e02904900e,0x5010004003,0x4ea43081389802,0x5250110138c9c2,0x4e265141494944,0x51f65181494046,0x52545201389848,0x5144528144584a,0x51f6030138994b,0xeb3254c138e053,0x4e380541389954,0x4e381681495959,0x525a56c3acd15a],[0x101c00900700b006,0x104b00d04a035031,0x2900802e00c001,0x4e3860413b3881,0x4e8e214138e083,0x10e35000051d3,0x525c368003f9d4,0x676c00119da,0x48374001b8dc,155743]])) (N (
L [[0x2f01f055005,0x50ec500143a840,0x50f0504143b841,0x50f450c143c842,0xeac6118143d944,0x50fe11c3ab2146,0xeaca5241440148,0x5106530144104b,0x510c5483ab314d],[0x106d01100b01b010,0x1009042082005012,61443,0x101a16014351c6,4417880],[0x100b01201b007009,0x100a00800c001083,0x8608508402300f,0xeac681c3ab3a01,21252563],[0x101b08504a011009,0x100108901f031012,0x2900802e00d00c,0x511460813b38c2,0xfa65183aafa02,0x10e31c00051c6,0xfe71c1438987,0x51162283ab2207,0x4e8e25c000798a,0x4676814460da,0x8207400440dc,0x4e8e38800080dd,282723],[0x100908b085088083,0x105d02e00108c084,0x305502300f02f,0x511e8041439181,0xfa650c13b40c3,0x50e461c3ab01c3,0xfbc528041184a,0x1012530040480b,0x5120740040680e,0x203501448a12,0xfa6068000d9d4,0xfa656c3ab409b,0xfd2074144999c,0x11c080004301f,61556962],[0x104a02b02c085025,0x100c001088089009,0x1f00402000802e,0xfa650813b48c2,0x512861414321c2,0x50e661c00480c7,0xeaca81c00179c7,0xfac52c03eb009,0x10da1383ab508d,0xfa6558144a096,0x512a27003f4819,0x667c001199c,0x2038c3ab58e0,55779],[0x105500b00901f007,0x10038056,0x4e8e11c3ab1202,0x4e8e538144b84b,0x51285403ab4050,21283159],[0x101b02c012011009,0x102b01f004025086,0x2002100d02900a,0x4ed430803e9941,0xeac2808144c182,0x513061413b50c3,0x513661813b50c6,0x50e861c00390c7,0xeacc81c00179c7,0x1e634144e08d,0x51262480018951,0x10a64c144e893,0x5130270144c096,0x124074001199c,0x667c144c0df,0x2038c144f0e0]]) (
L [[0x101200e00501f009,0x100f02e03802900c,0x400201e001,0x532463c14c898e,21797200],[0x101202e01000700f,0x100200106601e00b,131103,0x532a54014b804b,0x532c5643aab112],[0x100b02e00901e006,0x100c00100f01f007,0x56005010004,0x4eb65501394845],[0x101b01201e009003,0x100200102e024023,65568,0x4eda21014cc040,0x52e412c146b845,0x4eb654014cc88e],[0x100102101e00a004,0x1001f002,0x4e4050413b2841,0x507e50c144c043,0x4ed411813bc085,0x4eb61381418146,0x506c23c149794e,0xeb7416013b5011,21080408],[0x104201001b012009,0x107702e02700b007,0x21002005024,0x5336844047e04d,61723091],[0x100302301b00900b,0x10080780c005201e,108,21080530],[0x1042023021008002,0x5706c055049,0x4ea4308139f802,0x4e7e12013f61c2,21817672]]))) (N (N (N (
L [[0x100f01b01001f009,0x101e03800c001055,0x56005004002,0x4ff811413fd840,0x4ffc62813fe947,0x4ffe52c13ec84b,0x500263c140018d,0x50067641401150],[0x5605501f00f010,0x4f341041402040,0x500c1101402843,0x50105181403846,0x4ff212013ff147,0x501252413ed049,0x4f7e130140014b,0x500654013fd00d,20957266],[0x100d00f010007003,0x102001e00102300b,45,0x4ed012c3aa790a,0xeaa044c13b494b],[0x100b00d01000700f,409618,0x501422413df148,0x4e5c1283aa4109,0x4f7852c13e194a,0x4f8a55013e2153,0xea9645814058d6,0xea9a45c14000d7,0x4e5c5643aa8918],[0x106c02900f010020,47,0x50241041408840,0x50281101409843,0x502c124140a846,0x5030034140b84c,20994130],[0x100f01000700a004,0x102101200100d00b,0x2d01f01e,0xeaa64503aa910b,61514007],[0x101201000d00700f,11,0xea92424140c889,0x4f8e52813e304a,0x4f9213013e414b,0x503435813e514c,0x503635c3aa6116,0x50383603aa7117,0x4f965643aa8918,0x4f9656c13e581a],[0x104202402d00f010,109,0x503c104140e840,0x5040110140f843,0x5042118140d045,0x50461201411146,0x4fb61281412049,0x5038130141294a,0x5038038139784d,0x5034150140d053]]) (
L [[0x100400a00501f009,0x102f00f055012021,0x201e00c001,0x541e6381507147]])) (
L [[0x102101f00a001004,0x1000e01e008056,0x52a850414a9841,0x52ac21414aa943,0x52b053814ab846,0x52b424014ac88f,21674065],[0x101201b021009008,0x1f00202e],[0x100302902402300e,0x500401f02e,0x4f5a30814af842,0x52c270814b0142,0x52c451414af844,0x50aa12014af946,0x52be12814b1948,0x52ca53014b214b,0x52cc55014af853,0x52d056c14b3955],[0x100e00b009003006,0x100c02902e023007,0x1f01e00100f024,0x52d420813d6881,0x4ee654000100d0,0x2034400021d0,0x4ee655000029d1],[0x102102300c00801e,0x100f00306d029024,20484,0x4e5c5041396841],[0x101000b00100f007,0x100c02901200a008,0x2000e01f01e,61665485],[0x102902000800100d,0x101e00a00c00f02f,0x501000301f,0x4eca10813b2841,0x509e10c13a9082,0x51465101448044,0x4ed413813b5046,0x4ed4144149704f,0x525c14c13b5052,0x525c15813b5055,0x525c16813b5058],[0x1029020023002001,0xa02f055042,0x4fac50413d2841]])) (N (
L [[0x100f01000a02101e,0x500300c004,0x5084110138f841,0x508e53c142284f,0x508a5681424151],[0x101b01000401f009,0x108805502100f00a,0x500201e00c001,0x51d06381473947],[0x104802f01201b00b,0x302001000a0ab,0x508a25c3ac088c,0x51d44881474899],[0x102401000d01b00b,0x100100f00504202d,0x301f00201e00c,0x51d810c1475840,0x51da61813b5045,0x51de1203ac2187,0xeb0a12c13b5049,0x4e3c33813b494b,0x4ed41483ac31d0,0x4035013b5054,0x4ed415c00021d4],[0x100501002300b003,0x2d02001e024001,0x4e5211413a0040,0xeb0e51c1478986,0xeb1012c1479889,0x4e5e23c3ac494b,61624656],[0x101b02100a00b004,0x1f01e001005010,20564112],[0x101200f010005007,0xb02f024042,0x51e271014769c2,0x4e54138147714d,0x5060550147a950,0x50fe26813cb095,61626650],[0x100101201b00700b,0x102900902e0820b0,729154,0x4e5274c3ac6201]]) (
L [[0x100c00405802100a,0x101000301f01e020,5,0x4e8600813a1941,0x4e8610c13a90c2,0x513851013a1844,0x50aa51813a1846,0x4e8612013a1947,0x50aa12414dd148,0x50aa030144e00a,0x4e8653c13a194d,0x4e865443ad1090,0xeb7c14c13a1852,0x537205414d6953,0x50aa16013a1856,0x53785683ae005a],[0x102000f00a008001,0x5004003002,0x533c50813bf842,0x5178510144e844,0x5216518147f046,0x535c54c1456853,0x537a5541456855,21325850],[0x107200b007009006,0x102802f03f01700d,0xa035043018041,0x537221814dc981,0xeb462300014988,0xe8634145688d,0x537c74400109d0,0x874800100d2,0x8467013b509c,0x506a680001219f,0xa78c00080e3],[0x101b01501100d00b,0x102001c01402f017,0x2d01002b00a044,0x537221c14dc885,0x4ed425c14de88c,0xeb8227013b5099,0x888813ad89d],[0x100f00400a02101e,0x500302000c,0x4e4050413b2841,0x507e510144c044,0x506051813b5046,0x525e53c13ad84f,0xeb8416813b5011,21080410],[0x102100d00a004009,0x2f07201c01201b,0x538060c13b5083,0xeb7e218144c084,0x4e5238c13ad890],[0x101b00400a01f009,0x100f055037012021,0x201e02000c001,0x70054149a947,0xa76000080d8],[0x102c012072017009,0x101002f02504601b,0x2703502900a004,0xeb8660c0452042,0xfd8018144f084,0xeb482303ae0086,0x1a640145688d,0x426543ae0994,0x466603ae1098,0x667c00100db,0xa78c3ae21a0]])))) (N (N (N (N (
L [[0x100700b00901f006,0x100c001038056055,0x501000400201e,0x4e8c11c3aa1205,0x4ece534139484b,0x4ed254013b4050,20664660],[0x101b012023009003,0x1002001e001024,0x4eda21013b6040,0x4edc51c13b1845,0x4ee012c13b7889,0x4ee423c13b894b,20683088],[0x101e00102100a004,65567,0x4eea50413b2841,0x4eee50c13bb043,0x4ef211813bc085,0x4eb613813bd146,0x4ef824013bd94e,0x4ef206013be811],[0x105700700b009006,192598,0x4efe50413bf0c1,0x4ea430c13c01c1,0x4f0271013b2943,0x4f0471413b2945,0x4f0812413c1847,0x4f0c53413c284b,0x4f0e53813b284e,0x4f0a14013c414f,0x4eca14413c4950,0x4eca55013b2952,0x4eca05c13c5156,0x4ecc56413b2858,20654171],[0x5602f057005,0x4f1850013c5840,0x4f1a50413a9041,0x4f1e50c13c7042,0x4f2211813c8144,0x4f2611c13c9146,0x4f2a52413ca148,0x4f2e53013cb04b,0x4f3254813cc14d],[0x102e05c05a059058,0x100702f05d00a008,0x5b05f00b05e,0xea8680413a1981,0xfaa11403ea804,0xfb651413b40c5,0x4e8661813b81c5,0x4f0a61c03ea847,0xfaa02c03ea94a,0xfd8038041180c,0x4f4a84413b29d0,0xfaa06813d31d2,0x4f4e67003ed81b,0xfaa17803ec81d,0xfd818803ec820],[0x1005023027010009,0x5e05f00b007,0x4ef27183aa2204,0xfd804c03ea010,0x4e3e77c03eb81c],[0x106200301b00900b,0x5800502305205c,0x4f5a41c13bc9c5,0xfae1403aa290e,0x4f5c2500407952,20654237]]) (
L [[0x102402300a02101e,0x100400c00f00306d,5,0x53a850413b2841],[0x100b01201000700f,0x100501e001024042,184352,0x50a6120138e147,0xeb6c52c3ad304b,0xeb865403ae688f,0xeb9c44c3ae5191,0xeb9e6603ae6054],[0x102401b01000d009,0x100c00100f005042,0x402000300201e,0x4e7e10813a7840,0x51b411413a9084,0x51a012c146d048,0x51b415013b494b],[0x101f02100a010004,0x501e02d001024,0x51b6210138f841,0x540024013d6885],[0x102301001f009003,47,0xeb9e60c13a0040,0xeb3851c3ae8086,0xeb885403adb94b],[0x102f00301b00500b,0x100201e00c001023,16415,0x4f5a3083ae8841,0x50a610c3ae91c2,0xea8a3203a9d047,0xeabc3241429849,0x50a61383ace94d,0x53785503adc150,0xeba02683ae4095],[0x100a003008005001,0x400200f056,0x505250813d7042,22022600],[0x1009007003005006,0x100c00100f02f023,0x402001f01e,0x4f5a20413a0040,0x540451c139f843,0x4e5212413b3948,0x4e5254013b494b,20664660]])) (
L [[0x104900d01e008001,0x101f00a00c02e06c,65568,0x527620813b2841,0x51465101446044,0x506051813b5046,0x4ed4144149704f,0x506a568149705a],[0x101b00a008009001,0x500400f012,20509128],[0x102401e008001003,0x102000e00a06c02e,16,0x4e5c5041396841,0x4e5e23c149e084],[0x101e00a008001004,0x1001f00e06c,0x4e4050413b2841,0x4e5050c144a843,0x4e5211813d6885,0x4e521381395146,0x4e72240139294e,0x4e4c5441394851,20531224],[0x102102900c008002,0x57055042023,0x4ea4308149f842,0x528270814a0142,0x5284320149f848,0x528672014a0148],[0x102102900c008002,0x57055042023,0x528650414a1041],[0x100700800b002006,0x100f02102900c009,0x1002000301f001,0x528820813a9081,0x509a20c14a2982,0xaa34c00029d1,0x8435400119d3,178645],[0x102102900c008002,0x57055042023,0x528a50414a2041,61522050]])) (N (
L [[0x100f02e01002301e,0x500400c06d003,0x4e501141396841,0x507e540141f050],[0x102300f010007003,11,0x51522281452147,0x516852c141e84b,0x507e540145c08f,0xeaf046814508d9],[0x102300f01e010003,46,0x4f3c10413a1040,0x5142110141d043,0x51501203ab6846,0x514e1303ab9049,0xeaea534145d84d,0x5180148145f94e,21367124],[0x100b00700a004003,0x101e02100100f010,45,0x51862403abc90b,0xeaf64503abd110],[0x101000f023007003,11,0x518822c1452147,0x5168530141e84c,0x507e5441462890,0x518c36c3abc114],[0x2d00f023003010,0x51901041463840,0x519410c1464842,0xeadc1181463045,0x519611c3ab8146,0xeae61281466048,0x519a12c3aba14a,0x519c138139784c,0x518c1443abb94e,21377107],[0x106c02902f02000d,0x100201e00c00100f,0x501000301f,0x4eca1041399040,0x4ef020813a1842,0x51301101467843,0x4ed4118141f944,0x51a01201468047,0x4ed4130146884a,0x4eb613c13b504e,0x4ed41443abe1cf,0x4eb614c13b5052,0x4eb615813b5055,0xeafa16813b5058],[0x1029024023020003,0x1001e001,0x4e5a10413a0040,0x51a620c1397141,0x51a811c1432884,20543631]]) (
L [[0x101c00b009007006,0x102b02c00d034031,0x2002104b02900a,0xeb7860413b5081,0xeb7c218144c084,0x515a234143188c,0x874813ad8d0,0x5e75000390d4,0x4667013ad89c,0x667c001a85d,73955],[0x104c03602303702c,0x100701e06d055038,0x202100604b008,0xfac00814d0981,0x874c00100d3,0x5e75000210d4,0x1236c13ad995,0x1677400019db],[0x102301101b003009,315410,0x521481c14d41c6,0xfac54c0406853],[0x101202301b003009,0x101f01e00c001024,0x5010004020,0x4ea430814d4941,0x535451414001c2,0x4e9411c14d5986,0x51ac12c1429849,0x53581383acd94d,0xeb645403ad0850,0x51ac15c14d6954],[0x101301b012003009,81955,21676493],[0x100a003008009001,0x100400201200f01b,5,21596616],[0x101500b012006009,0x10a404d03900701b,0x4021023029],[0x101401101200d009,0x101c01703a018015,0x2407200300a020,0x535a21814d6884,0x535c234143188c,0x525e26013b5096]]))) (N (N (
L [[0x100b02e01201e007,16,0x50a012c3aab202,0x50a25641428157,21135451],[0x100b023012031007,0x104b06d01e04c055,0x2e00800f024037,0x4e7e60813948c1,0x501870c1429202,0x508a71803ee146,0x104e04c139f8c8,0x2036400109d8,0x70080002b9d9,229600],[0x106d009023012011,0x100d04d01b01e071,0x200800f024039,0xfb851813928c1,0x4e7e32014239c6,0x101a14c142988c,0x4278400360e1,32994],[0x101e041031011021,0x102f07202000d00a,0x1005500f,0x4ed431013b28c2,0x50aa234141f9c4,0x509e3681428095,0x114808014278dd],[0x106d012041007010,0x102f07400b073042,0x2102300202e008,0x50ac60813948c1,0x4ed470c142ba02,0x508a71803ec146,0x500a82413a00c8,0x50b06743aae053],[0x101001b05701100b,0x100d05001e075031,0x806f00f02f024,0xfb051413930c1,0x4e3632014241c5,0x50b0260142c88e,0xe007c001c01d,0x46680002a8a0,221346],[0x101001b02e01e012,446499,0x50b412c3aaba03,21133652],[0x106d07002e01e010,5,0x509e550142d854]]) (
L [[0x104b03402b02c025,0x101f00603704c04a,0x2000802e00c001,0xfac50413b4881,0xfac0083ad8981,0xfac510144a084,0xfd801c3ad5886,0x12035000021d2,0xfa655800179d4,0x4e5227003f4819,0x1227c001199c,0x1678c00120e3],[0x104d07103903a014,0x10010a10090b603b,0x402300800d00c,0xfa610c03eb001,0xeb6421003eb004,0xeb5821813b4984,0xfa6140040c947,0x52f847c1392898,0x5e78000480e0,73955],[0x100400700b009006,0x102902e02100c00a,0x301f01e00100f,0x4034013d6881,0xa74400080d1],[0x107404307302f028,0x109101000609003f,0xb600402002e001,0xfb20083ad9981,0xeb5a21803f4844,0xfd215814bf1d1,0x4e5227013b4999,0x1227c002119c,21471648],[0x104405001402b02f,0x100b00c001051075,0x2002401b02e00d,0xfd850c03ec801,0xeb6821c3ad7085,0x4e4c25c13b4893,0x53002743ada89c,0xa78400080e1,21760290],[0x100402100c00801e,83898383,0x4e4050413b2841,0x4e50510144a844,0x4e545181394846,0x4e4a53c139484f,0x4e4c5441394851,20531226],[0x100a00400c01f009,0x102102902e01201b,0x1000201e00100f,0x5304638145a984,10712],[0x102809002c027025,0x101002f07702b009,0x802e0b6001091,0xeb6c60c03f6001,0xeb5e2183ab5884,0xeb6a65013b4990,0x4036c1394898,0x3e47c000201b,61716896]])) (N (
L [[0x104101801200702f,0x10b70920bd02b00b,0x240380be00d00a,0x5060218142a885,0x5216230042c14a,0x506025c1486094,0x521c4641486899,0xeb2e4743acb09d,0x868000100a0,0xa78400080e1,0xeb3048814868a2],[0x1057009007005006,0x101e00c00100f02f,0x402000301f,0x4ea42041489040,0x4f2c2181476043,0xeb1c2201489947,0x52181241480948,0x520c52c13c414a,0x52185501486150,21537113],[0x105700f02e00501e,0x100300c06d03802f,4,0x521a540148a841],[0x102e02f01e00f005,356438,0x522c10413a2040,0x522e5301480046,0x5230548148714d],[0x105500f00501f009,0x101e00c00103802f,16386,0x50fe218148d040,0x51006283ac8947,0x52366383aca14b,0xeb2c540144198f,21553625],[0x5502f01f00f005,0x4f40104148e840,0xeb162141424842,0xeb245183ac7846,0x523e520148f047,0x524012c3aca949,0xeb2e534149094c,21553490],[0x100a008006001007,0x1200900b,21014808],[0x101000b00700100f,0x100e00c01200a008,0x2102001f01e,61442311]]) (
L [[0x105702f01b00500b,0x100201e02d00c001,0x5600400301f,0x4ea43081396841,0x4e9811c1396843,0x4e38534142c849,0x4f1053c139684e,0x53725503ada150,0x539256414e1895,61753498],[0x105600a008005001,0x400300202d00f,0x533c50813bf842,0x539854c14e5944],[0x102f06d02e00501e,0x100302d00c00f038,4,0x4e4050413b2841,0x4ed454014e6945],[0x102f02d010005009,0x56038070024,0xeb9460c138d840,0x4e3851c3ae4886,0xeb825403ada94b],[0x102f01200501f009,0x100c00100f038055,0x400201e02d,0x526a51c13a0040,0x4eb654014c014b],[0x101201002300700f,0x100200102e01e00b,32,0x4ee423814e784b,0xeaae44814e8150],[0x101202301e00d009,0x100100f00206d01b,0x402000302e00c,0x53a420c14e8840,0x51a012c14e9845,0xa76000080d8],[0x101f02101e00a004,0x1000200106d023,0x53a850413b2841,0x53aa24013d6885]])))))
def s63_h10 (i : Nat) : List Nat := s63_hT10.get [] i
def s63_k10 (j : Nat) : Bool := stOKF false s63_T s63_t 9 162 s63_st9 (s63_st10 j) (s63_h10 j)
set_option maxHeartbeats 0 in
theorem s63_c10_0 : sp s63_k10 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_1 : sp s63_k10 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_2 : sp s63_k10 8 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_3 : sp s63_k10 8 24 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_4 : sp s63_k10 8 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_5 : sp s63_k10 8 40 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_6 : sp s63_k10 8 48 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_7 : sp s63_k10 8 56 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_8 : sp s63_k10 8 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_9 : sp s63_k10 8 72 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_10 : sp s63_k10 8 80 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_11 : sp s63_k10 8 88 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_12 : sp s63_k10 8 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_13 : sp s63_k10 8 104 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_14 : sp s63_k10 8 112 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_15 : sp s63_k10 8 120 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_16 : sp s63_k10 8 128 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_17 : sp s63_k10 8 136 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_18 : sp s63_k10 8 144 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_19 : sp s63_k10 8 152 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_20 : sp s63_k10 8 160 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_21 : sp s63_k10 8 168 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_22 : sp s63_k10 8 176 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_23 : sp s63_k10 8 184 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_24 : sp s63_k10 8 192 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_25 : sp s63_k10 8 200 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_26 : sp s63_k10 8 208 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_27 : sp s63_k10 8 216 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_28 : sp s63_k10 8 224 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_29 : sp s63_k10 8 232 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_30 : sp s63_k10 8 240 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_31 : sp s63_k10 8 248 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_32 : sp s63_k10 8 256 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_33 : sp s63_k10 8 264 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_34 : sp s63_k10 8 272 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_35 : sp s63_k10 8 280 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_36 : sp s63_k10 8 288 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c10_37 : sp s63_k10 1 296 := D (by decide +kernel)
theorem s63_C10 : sp s63_k10 297 0 := (rs s63_c10_0 (rs s63_c10_1 (rs s63_c10_2 (rs s63_c10_3 (rs s63_c10_4 (rs s63_c10_5 (rs s63_c10_6 (rs s63_c10_7 (rs s63_c10_8 (rs s63_c10_9 (rs s63_c10_10 (rs s63_c10_11 (rs s63_c10_12 (rs s63_c10_13 (rs s63_c10_14 (rs s63_c10_15 (rs s63_c10_16 (rs s63_c10_17 (rs s63_c10_18 (rs s63_c10_19 (rs s63_c10_20 (rs s63_c10_21 (rs s63_c10_22 (rs s63_c10_23 (rs s63_c10_24 (rs s63_c10_25 (rs s63_c10_26 (rs s63_c10_27 (rs s63_c10_28 (rs s63_c10_29 (rs s63_c10_30 (rs s63_c10_31 (rs s63_c10_32 (rs s63_c10_33 (rs s63_c10_34 (rs s63_c10_35 (rs s63_c10_36 s63_c10_37)))))))))))))))))))))))))))))))))))))
theorem s63_I10 : LevelNF false s63_T 10 297 s63_st10 := levelStepF s63_B s63_W s63_I9 s63_C10
def s63_stT11 : BTree (Nat × Nat) := N (N (N (
L [(0x4003002001018,0x31008005),(0x4003019002001,0x31008005),(0x4003002001024,0x31008005),(0x403d003002001,0x31008005),(0x400300200101b,0x31008005),(0x1c004003002001,0x31008005),(0x4003002001012,0x31008005),(0x5004003002001,0x3100801e)]) (
L [(0x40cd003002001,0x31008005),(0x5004003002001,0x31145008),(0x40de003002001,0x31008005),(0x5004003002001,0x146031008),(0x147004003002001,0x31008005),(0x5004003002001,0x31075008),(0x8b004003002001,0x31008005),(0x5004003002001,0xb6031008)])) (
L [(0x4003002020001,0x31008005),(0x5004003002001,0x3100800c),(0x400300207f001,0x31008005),(0x5004003002001,0x3108a008),(0x4003002142001,0x31008005),(0x5004003002001,0x143031008),(0x4003072002001,0x31008005),(0x144004003002001,0x31008005)])) (N (N (
L [(0x40030020010d5,0x31008005),(0x5004003002001,0x31070008),(0x40030020010ba,0x31008005),(0x5004003002001,0xbe031008),(0x400300202e001,0x31008005),(0x4026003002001,0x31008005),(0x4003002029001,0x31008005),(0x2a004003002001,0x31008005)]) (
L [(0x5004003002001,0x31008148),(0x5004003002001,0x149031008)])) (
L [(0x4003052002001,0x31008005),(0x5004003002001,0x31008036),(0x4003112002001,0x31008005),(0x5004003002001,0x3104c008),(0x4003078002001,0x31008005),(0x5004003002001,0x8f031008),(0x4010003002001,0x31008005),(0x5004003002001,0x31008022)]))
def s63_st11 (i : Nat) : List Nat := getW swAt (s63_stT11.get (0,0) i)
def s63_hT11 : BTree (List Nat) := N (N (N (
L [[0x100200e00a008001,0x2100502d020,0x4e225083a988c2,0xea6630c3a991c2,0x4e585103a9a0c4,0xea6c7143a9a9c4,0x4e78120139d946,0x4e7c124139e948,0x4e821283a9b8c9,0xea7012c13a114a,0x4e88530139d84c,0x4e221483a9c8cd,0xea7654c3a9d053,0xea7815413a5854,0x4e581583a9e955,0x4e9a164139d858,0xea7e5683a9f05a,20568155],[0x104902900f01000e,0x2d02002e,0x4ea211013a8042,0xea823383aa00cd,0xea864403aa10cf,0xea8a54c3aa2053,0xea8c55413af154,0xea8e56813af959,20646235],[0x502d02000200e,0xea6230413a9041,0x4ea400c13b1141,0x4ea41103aa40c3,0x4ed65103aa48c4,0x4ea41143aa51c4,0xea9671413ba145,0xea9861813a9006,0x4e7811c3aa6a06,0x4f3452013a8147,0x4f3852413cd849,0x4f3c52813ce84a,0x4f3e52c13bc04b,0x4f4053013cd84c,0x4f4253413b104d,0x4f4453813a904e,0x4f4853c13d184f,0x4f505403aa7050,0x4f5254413a9051,0x4ed604c13a9012,0x4ea405413ba014,0x4f5455813b5856,0x4f5655c13ba057,0x4ee816413a9018,0xea9e16813d6159,0x4ea416c3aa815a,20805979],[0x102000200e01000f,20525,0x4f34104139e840,0x4f6211013d8043,0x4f6611c13d9045,0x4f66120138c947,0xeaa43203aa8888,0x4f7e1243aa9908,0x4fa812813e9949,0xeaa812c13ea94a,0x4fba53013ee14b,0x4f8403c13df80e,0x4f7e54413d9010,0xeaaa24813df852,0xeaae4483aab0d2,0xeab024c13e1053,0xeab444c3aac8d3,0x4f641503aad9d3,0xeaba4503aae094,0xeabe2543aaf1d4,0x4f841583ab0115,0x4f6415c1413156,0x4f7e5601413957,0x505056413d9059,0x505456c3ab095a],[0x102000e00202e01e,20525,0xea903083a998c1,0xeac47081415942,0x506e5103ab18c4,0x50805143ab21c4,0x50925183ab29c5,0xea6e31c139f047,0x4f6052013cd848,0x508012c141b80a,0x5092030142514b,0xeace6383ab304d,0xead0140142704f,0xead22481424851,0xead654c3ab5053,0xead8550142a054,0xeadc5543ab6855,0xeae03603ab78d6,0x50b85641420059,0xeae45683ab885a,0x50ba56c142485b],[0x102101000f008002,0x105704906c023055,184352,0xeae622413ce041,0xeaea3583aba08e],[0x100200e05605501f,0x7000502d020,0x50be5043a9a0c1,0x50c05083aa48c2,0xeac630c3abb1c2,0xeaee7141432945,0xeaf28183abc186,0x4ea251c13a0847,0x4f6252013ce848,0x510e528141b849,0x511052c143284b,0xeaf61343abd04c,0x511a1383abe14d,0xeafa140144714f,0x512c1443abf150,0xeafe24c1430052,0x5134150144c953,0x513e1543ac0154,0x51405641432857,0x50ca16c3ac08da],[0x100e00f023003010,0x502d020002,0x4f3c10413a1040,0x510e10c141b842,0xeb0411c1450845,0x514e1203ac1947,0x51521281454049,0xeb0a12c3ac208a,0x51525303ac314b,0x514e138145c04d,0xeb0e23c145c04f,0x51761403aad98f,0x517e5443ac4150,0xeb1434c3ac4893,0x51421503ac5913,0x51421641461057,0xeb1a2683ac61d9,0x518256c3ac711a]]) (
L [[0x102902100202001e,83943471,0x4f6450413ba041,0x50ca1103b1a182,0x4f5a1181450944,0xec1413c3b1a98d,0xec4e1443b0914f,0xec6e1683b1b1d3],[0x1020023004008002,0x2d057055042049,0x504e50413d5841,0xec7222c3b1c085,0xec7625c3b1d090],[0x107001e00202d010,0x2000e02e005024,0x4ea4104139d840,0xeae020c3b1e182,0x524c11c13d6845,0xec7a63414bc04b,0x537e540139c850,0xec7e7503b1f1d3],[0x1023021008005002,0x2005504902f,0x4f7e50413a9041,0xec822303b20086,0xec862603b21091],[0x102f05502901f020,0x507000200e06c,0x4ee810413a6840,0x508010813d9141,0x51845103b22183,0x502a11c13d6846,0x506c13413d684c,0x536053c3b2298e,21905489],[0x102402000302100a,0x102d00202300e004,5,0x4f5810413af940,0x50b81081414141,0x50ca1141450043,0xeb186143b23085,0x526e51c148c946,0x53205303b2388b,0x534e13814cd04d,0xec9024014cd050,0x539c5443b0a190,62015636],[0x102400501f02d010,0x2000200e042,0xea9e1043a9f040,0xec9460c3ab8842,0xeb281143ac0884,0xeb8c51c3ade847,0xebce12c1397848,0xebfc1343af814b,0xec2e1403b2598e,0xec586443b10150,0xec9875c3b1b854,62024090],[0x105600302f023005,32,0xea8e5003a9f840,0xeac25043aa8041,0xeb365103ab9042,0xeb7c11c3b27086,0x4e5e1203ae3947,0xec9e2303af894a,0xec4253c3aff84d,0xeca02443b14090,0xec9a25c3b28895]])) (
L [[0x100e01f00800a001,0x100502d020002056,458785,0x52925003a9a080,0x4f461083aea980,0x509c10c13ea142,0x51aa1141454144,0xeb64320147e046,0xebac72014a5948,0xebae6243ae50c9,0xebb272c3aec209,0x52b654c14a5852,0x52ba15414ae054,0x52bc16c3aed096],[0x100302902402300e,0x2d02002e,0x4faa50413d2041,0xebb62101447043,0x520a518146e945,0xebb823c14b484e,0x52d854414b5950,0x52da56c3aee893],[0x102f00800e020001,0xa005002,0xea9c1083aef180,0xead010c3aaa142,0xeb0a5103abe844,0xebbe7203ad1046,0xebc27283af0209,0xebc614c3af1052,0xebca6503af2153,0x52ee1583af3055,0xebce16814bc058],[0x100402000c00e00a,0x2d02102e,0x4fb850413d4041,0xeb0c50c3abf043,0xeb461183af4085,0xebd21383ad3946,0xebd62403af514e,0xebda5443af6051,0xebde25c3af7094,0xebe25603af8058],[0x100500a02d010001,0x102402000200800e,135277,0x4ea41083af9180,0x512c1101424843,0xebe672013d6845,0xebea72c3afa1ca,0x4e5e14c138f052,0x4f5a16414c4054],[0x102e02904900e005,131158,0x4fba50413d4841,0x51c05101454943,0x53185383afb086,0xebee24414c694f,0x53205583afc095,61851800],[0x102000e00202e01e,20525,0xea902041388840,0xebf460414ca141,0x4f7e50813a9042,0x50c01103ab4883,0x506c114145c144,0x4e3c1181470945,0xeb6221c1476946,0xeb6e2201492848,0xebc412c14a584a,0xebf633c138f04c,0xebf873c14cb94f,0xebfa740141b150,0x532e04c138f151,0x4e3c054141b014,0x5334564141b059,0xebfe5683aff05a,0x533856c138f05b],[0x1042023021008002,0x102005706c055049,45,0x4f7e50413a9041,0xec022243b00083,61870294]])) (N (N (
L [[0x100e02f06c029020,20482,0xeb207103ac79c2,0x4ef01203a9c047,0x508012413d9148,0x5142528143284a,0x502a13413d684c,0x4f5a144146a84f,0xeb2214c141b052,0xeb261543ac9153,0x4f5a160146c056,61644890],[0x100f02100401000a,0x502d00200e020,0x509410813cf841,0x51b851c1444043,0xeb2a22c146e949,0x51c2134147014c,0xeb2e5383acb04e,0xeb302401470850,0x51ca5443aaf190,0xeb322501473052,0xeb3425c1473057,0xeb365603ac6197],[0x102404200502d010,0x6d02000200e,0xeb3a7103ace1c2,0x4e7611c3acf1c5,0x509212413cd848,0x4f5a12c3abd04a,0xeb401343acf98c,0x4f5a1383ad094d,0xeb44140147e04f,0x4e3c1483ad1950,0x4e721501397853,0x4f5a15c3ad2154,20801625],[0x105705602f00f005,32,0x4f4010413a2040,0xeb3e2141424842,0xeb4c51c3ad2847,0x520a5241482048,0xeb502303ad394a,0x5214538147684d,0xeb542443ad494f,0xeb584543ad5895,0xeb5a260148c956,61698328],[0x100200e00a008001,0x2100502d020,0xeb5e5003a98880,0xea722043ad8180,0x4f6650813b1042,0xeaf61103ab3043,0x502a1143ac1144,0xeb4a5183ad0046,0xeb643283ad88c9,0xeb687283ad994a,0xeb6c5303ada9cb,0xeb6e3481492852,0xeb7254c3adc053,0xeb74154140a854,0xeb781583add955,0x502a1641493058,0xeb7c5683ade85a,21014619],[0x102002e02904900e,45,0x4e3250413d0841,0xeaf81103adf882,0x51b85143ac1944,0xeb4c5183ad0846,0xeb8253c3ae004f,0xeb841441499150,0xeb883483ae1951,0x526e5643ae28d3,0xeb8e5683ae305a,21612891],[0x104901e00a002001,0x502d02006c00e,0xeb906003a99880,0x4f7e50813a9042,0x514e5101446844,0x520851813d6846,0xeb927203ad88c8,0xeb967283ae50ca,0x4e5e14c3ae61cb,0x4e5e154149e953,0x4e5e068149f155],[0x102102900c008002,0x1020057055042023,45,0x4fa650413d1041,0xeb9a20c3ab3882,0xeb9e2383ae7103,0xeba23583ae810e,0xeba645c3ae9116,61776152]]) (
L [[0x1029024005020010,0x206d04200e06c,0x4ea4104139d840,0x50ca10c1424842,0x502a11c3b29184,0x4e3c13414af049,0xeca663c139784e,62038422],[0x100402002100a005,86,0x4f5e10413b0940,0x50ba1081415141,0xecaa2181460943,0x52da524149c947,0x53381343b2b08c,0xecae24414d994e,0xecb22603b2c095]])) (
L [[0x100200e05605501f,0x7000502d020,0xea885003a9d040,0xec065043aa4881,0x4ed61083b02181,0xead410c13e1142,0x514e5103abf884,0xeb2c5143ac8845,0xeb6421c1397846,0xeb701203b02947,0x4e5e1243ae0148,0xebc612c14b494a,0x4e5e1303af494b,0xec0c5403afd8ce,0x532e1483b039d0,0xec10150149e953,0x4e5e1543b04954,0x534e5643b05057,20543579],[0x100200e003024023,84070432,0xea8a5003a9d840,0x4f8450413b5841,0x513210c3ab5842,0xec182103b05844,0xeb241143aad984,0x52145183acb945,0xeb8251c3adc847,0x52b6124149e848,0xec1c2283b0684a,0xebd452c3af204b,0x532e13414c614c,0xec1e140149e84e,0x535e5443b08150,0xec241503b08893,0xec2616414d8057,0x536656c3b0a1d9],[0x100e02f06c029020,20482,0xec2a60413a5840,0x4f6450813ba042,0x5134110142a043,0x4e72118145d944,0x52b8128140a848,0xec2c73c14c404c,0xec1014c141b052,0x536c1543b07953,0x4e7216014db856,61913178],[0x100e02002100400a,84070402,0x4ee810413af140,0xead810813d9141,0xeb1050c3ac0043,0xec322143b0c045,0xeb481183aaf185,0x526451c3ad4946,0xebca22814b5949,0x531a5303b0d08b,0xec12138141b04d,0xec361443b0814e,0x52d61483b0e151,0x537e1543b0e894,0xec3e25c3b0f057,0xec401603b0a197,0xec4416c3b10958],[0x102404200502d010,0x6d02000200e,0xec466043a9e040,0xeada10c13a9042,0xeb26114144f844,0xeb845203add048,0x52ba1281397849,0xebd852c3af304b,0xec4a7403b121cf,0x4e5e14c138f052,0xec3655014db054,0xec4e15c3b13195,0xec5066814e4059],[0x2005602f057005,0xea8c5003a9e840,0x4f7e50413a9041,0x517e50c3ab7042,0xec522181472944,0xeb8651c3add847,0x52d8524149f048,0xec542303af694a,0x535e538138f04d,0xec4c2403b0e14f,0x539c5583b15895,0xec5a2603b16097],[0x102e01f00202301e,0x102d02000e05606d,5,0x4ed61041396040,0xeac620813e1141,0xeade20c3b17182,0x51cc514146c045,0xeb942203ade047,0x52ee12c3aed08a,0xec5e6343afd88d,0x52d654014db850,61964756],[0x1024021003008002,0x102005706c055049,45,0x504c50413d5041,0xec642283b18884,61970575]]))
def s63_h11 (i : Nat) : List Nat := s63_hT11.get [] i
def s63_k11 (j : Nat) : Bool := stOKF false s63_T s63_t 10 297 s63_st10 (s63_st11 j) (s63_h11 j)
set_option maxHeartbeats 0 in
theorem s63_c11_0 : sp s63_k11 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c11_1 : sp s63_k11 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c11_2 : sp s63_k11 8 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c11_3 : sp s63_k11 8 24 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c11_4 : sp s63_k11 8 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s63_c11_5 : sp s63_k11 2 40 := D (by decide +kernel)
theorem s63_C11 : sp s63_k11 42 0 := (rs s63_c11_0 (rs s63_c11_1 (rs s63_c11_2 (rs s63_c11_3 (rs s63_c11_4 s63_c11_5)))))
theorem s63_I11 : LevelNF false s63_T 11 42 s63_st11 := levelStepF s63_B s63_W s63_I10 s63_C11
def s63_stT12 : BTree (Nat × Nat) := 
L [(0x5004003002001,200712)]
def s63_st12 (i : Nat) : List Nat := getW swAt (s63_stT12.get (0,0) i)
def s63_hT12 : BTree (List Nat) := 
L [[0,0xea645003a98840,0xea685043a99841,0xea6c5083a9a842,0xea7050c3a9b843,0xea745103a9c844,0xea785143a9d845,0xea7c5183a9e846,0xea8051c3a9f847,0xea845203aa0848,0xea885243aa1849,0xea8c5283aa284a,0xea9052c3aa384b,0xea945303aa484c,0xea985343aa584d,0xea9c5383aa684e,0xeaa053c3aa784f,0xeaa45403aa8850,0xeaa85443aa9851,0xeaac5483aaa852,0xeab054c3aab853,0xeab45503aac854]]
def s63_h12 (i : Nat) : List Nat := s63_hT12.get [] i
def s63_k12 (j : Nat) : Bool := stOKF false s63_T s63_t 11 42 s63_st11 (s63_st12 j) (s63_h12 j)
set_option maxHeartbeats 0 in
theorem s63_C12 : sp s63_k12 1 0 := D (by decide +kernel)
theorem s63_I12 : LevelNF false s63_T 12 1 s63_st12 := levelStepF s63_B s63_W s63_I11 s63_C12
theorem s63_L : LowN false s63_R s63_T 13 := lowSearchF s63_B s63_I12 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 12 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 375792419997177855 1528724955426414591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r (neg graph) = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out; rw [nrm_neg] at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 13 := s63_L
theorem hmon_step (r1 r2 : Row) (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hnm : ∀ g ∈ gs, isNot g = false)
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) :
    ∀ a ∈ execute gs w, bit r1 a = true → bit r2 a = true := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g]) (fun x hx => hleg x (by simp [hx])) (fun x hx => hnm x (by simp [hx]))
    intro a ha h1; rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha h1
    · rw [List.mem_singleton.mp ha] at h1 ⊢
      have hgl := hleg g (by simp); have hgn := hnm g (by simp)
      have hgd : ∀ i, bit r1 (w.getD i zero) = true → bit r2 (w.getD i zero) = true := by
        intro i hi; rw [List.getD_eq_getElem?_getD] at hi ⊢; cases hx : w[i]? with
        | none => rw [hx] at hi; simp [bit_zero] at hi
        | some v => rw [hx] at hi; exact hw v (List.mem_of_getElem? hx) hi
      obtain ⟨op, ins⟩ := g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgl
      rcases hgl.1 with rfl | rfl | rfl
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_one]
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact ⟨hgd i h1.1, hgd j h1.2⟩
        · have := hgl.2; simp at this
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_zero] at h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; rcases h1 with h1 | h1; exact Or.inl (hgd i h1); exact Or.inr (hgd j h1)
        · have := hgl.2; simp at this
      · simp [isNot] at hgn
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs1 ih => exact ih (w ++ [gv w g])
theorem split_one_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧ (∀ q ∈ pre, isNot q = false) ∧ (∀ q ∈ post, isNot q = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    cases hg : isNot g
    · rw [List.countP_cons, hg] at h; simp at h
      obtain ⟨pre, g', post, rfl, hg', hpre, hpost⟩ := ih h
      refine ⟨g :: pre, g', post, rfl, hg', ?_, hpost⟩
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hg; exact hpre q hq
    · rw [List.countP_cons, hg] at h; simp at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      exact h
theorem getD_mon {w : List Sig} {r1 r2 : Row} {i : Nat}
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) (h1 : bit r1 (w.getD i zero) = true) :
    bit r2 (w.getD i zero) = true := by
  rw [List.getD_eq_getElem?_getD] at h1 ⊢; cases hx : w[i]? with
  | none => rw [hx] at h1; simp [bit_zero] at h1
  | some v => rw [hx] at h1; exact hw v (List.mem_of_getElem? hx) h1
theorem in_0_false : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = false := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_0_le (r : Row) : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = true → bit r a = true := fun a ha h1 => by rw [in_0_false a ha] at h1; exact Bool.noConfusion h1
theorem in_127_true : ∀ a ∈ theInputs, bit ⟨127,by omega⟩ a = true := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_le_127 (r : Row) : ∀ a ∈ theInputs, bit r a = true → bit ⟨127,by omega⟩ a = true := fun a ha _ => in_127_true a ha
theorem g_bit0 : bit ⟨0,by omega⟩ graph = false := by unfold graph; rw [bit_W]; decide
theorem g_bit127 : bit ⟨127,by omega⟩ graph = true := by unfold graph; rw [bit_W]; decide
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 13) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 13 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=12) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 12 := by
        have := congrArg List.length hgs; simp at this; omega
      have hleg_pre : ∀ q ∈ pre, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_post : ∀ q ∈ post, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_g : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := legal g (hgs ▸ by simp)
      have hg_op : g.op = GateOp.not := by cases ho : g.op <;> simp [isNot, ho] at hgn ⊢
      have hex : execute C.gates theInputs = execute post (execute pre theInputs ++ [gv (execute pre theInputs) g]) := by
        rw [hgs, execute_append]; rfl
      obtain ⟨op, ins⟩ := g; simp only [] at hg_op; subst hg_op
      cases ins with
      | nil =>
        have hstep : ∀ a ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩], bit ⟨0,by omega⟩ a = true → bit ⟨127,by omega⟩ a = true := by
          intro a ha h0a; rcases List.mem_append.mp ha with ha | ha
          · exact hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_0_le ⟨127,by omega⟩) a ha h0a
          · rw [List.mem_singleton.mp ha]; simp [gv, neg_laws, bit_one]
        have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ post _ hleg_post hpost hstep
        have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩])).getD C.output zero) = true := by
          rw [←hex, goalEq, bit_neg, g_bit0]; rfl
        have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
      | cons i rest =>
        have hgv : gv (execute pre theInputs) ⟨.not, i :: rest⟩ = neg ((execute pre theInputs).getD i zero) := rfl
        have heq_a : (execute pre theInputs).getD i zero = graph := by
          apply bit_ext; intro r
          have h0r := hmon_step ⟨0,by omega⟩ r pre theInputs hleg_pre hpre (in_0_le r)
          have hr63 := hmon_step r ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_le_127 r)
          cases hgr : bit r graph
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · rfl
            · exfalso
              have ha63 := getD_mon hr63 har
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit r v = true → bit ⟨127,by omega⟩ v = true := by
                intro v hv hrv; rcases List.mem_append.mp hv with hv | hv
                · exact hr63 v hv hrv
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har] at hrv; exact Bool.noConfusion hrv
              have hout := hmon_step r ⟨127,by omega⟩ post _ hleg_post hpost hstep
              have hb1 : bit r ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, hgr]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · exfalso
              have ha0 : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero) = false := by
                cases h0a : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero)
                · rfl
                · have := getD_mon h0r h0a; rw [har] at this; exact Bool.noConfusion this
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit ⟨0,by omega⟩ v = true → bit r v = true := by
                intro v hv h0v; rcases List.mem_append.mp hv with hv | hv
                · exact h0r v hv h0v
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har]; rfl
              have hout := hmon_step ⟨0,by omega⟩ r post _ hleg_post hpost hstep
              have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, g_bit0]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, hgr] at hb2; exact Bool.noConfusion hb2
            · rfl
        have b := baseOK_ok stopB
        have out := get_rep (u:=false) (execute pre theInputs) i
        rw [heq_a] at out; unfold Repr at out; simp only [nrm_false] at out
        obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) pre theInputs hleg_pre (fun _ => hpre) graph_proper (out.resolve_right (fun h => h graph_proper))
        have ns : theInputs.all plainWord = true := b.plainR
        rw [nrm_map ns] at sub
        have eq : S = theInputs.toFinset := by
          ext a; constructor
          · exact fun h => List.mem_toFinset.mpr (sub a h)
          · intro ha; obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
        have le := List.countP_le_length (p := fun g => !isNot g) (l := pre)
        exact excludes (u:=false) (L:=13) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [19]⟩], 20⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 14 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 14 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end
end PEqualNP.Outside.V_meta_97435__k14_aux

theorem PEqualNP.Outside.V_meta_97435__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6932146596527911393866376632881078271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6932146596527911393866376632881078271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97435__k14_aux.upper, PEqualNP.Outside.V_meta_97435__k14_aux.lower⟩
