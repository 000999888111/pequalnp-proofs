import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86143.Model
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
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

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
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
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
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
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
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

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
theorem getRep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (getRep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (getRep w i) (getRep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (getRep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extractPlan {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

theorem bRead (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [bRead]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

theorem exeBits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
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
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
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
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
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
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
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
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

theorem canalize_left {R u d} (hd : allowed u d) (w : Bool → Wire R) :
    ∃ t, Constant (comb d (fun _ => t) (w t)) := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨false, false, by funext r; simp [comb, combine]⟩
  · exact ⟨true, true, by funext r; simp [comb, combine]⟩
  · exact ⟨false, false, by funext r; simp [comb, combine]⟩
  · exact ⟨true, false, by funext r; simp [comb, combine, inv]⟩

theorem canalize_right {R u d} (hd : allowed u d) (w : Bool → Wire R) :
    ∃ t, Constant (comb d (w t) (fun _ => t)) := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨false, false, by funext r; simp [comb, combine]⟩
  · exact ⟨true, true, by funext r; simp [comb, combine]⟩
  · exact ⟨true, false, by funext r; simp [comb, combine, inv]⟩
  · exact ⟨false, false, by funext r; simp [comb, combine]⟩

theorem contract_two {R S : Type} {u} {goal pivot : Wire R} {s ws}
    (run : Run u goal s ws) (rows : Bool → S → R)
    (value : ∀ b, restrictRows (rows b) pivot = (fun _ => b))
    (nonconstant : ∀ b, ¬Constant (restrictRows (rows b) goal))
    (occurs : pivot ∈ ws)
    (roots : Bool → List (Wire S)) {p : Nat} (banks : Bool → List (Wire S))
    (reached : ∀ b, Reach u (roots b) p (banks b))
    (supplied : ∀ b, supply u (banks b) (ws.map (restrictRows (rows b)))) :
    ∃ b q next, Reach u (roots b) q next ∧
      Available u next (restrictRows (rows b) goal) ∧ q+2 ≤ p+s := by
  induction run using Run.ind generalizing p banks with
  | stop =>
    have e : pivot = goal := List.mem_singleton.mp occurs
    exact False.elim (nonconstant false ⟨false, e ▸ value false⟩)
  | perm permutation _ ih =>
    apply ih (permutation.mem_iff.mpr occurs) banks reached
    intro b a ha
    exact supplied b a ((permutation.map _).mem_iff.mp ha)
  | @two steps a b rest op hd ka kb tail ih =>
    let next := comb op a b :: kept ka a (kept kb b rest)
    have pairA (t : Bool) : Available u (banks t) (restrictRows (rows t) a) :=
      supplied t _ (List.mem_map_of_mem (by simp))
    have pairB (t : Bool) : Available u (banks t) (restrictRows (rows t) b) :=
      supplied t _ (List.mem_map_of_mem (by simp))
    have held (t : Bool) {pool} (stable : ∀ w, Available u (banks t) w → Available u pool w)
        (head : Available u pool (restrictRows (rows t) (comb op a b))) :
        supply u pool (next.map (restrictRows (rows t))) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      rcases List.mem_cons.mp hv with rfl | keep
      · exact head
      · apply stable
        apply supplied
        apply List.mem_map_of_mem
        rcases mem_kept keep with rfl | keep
        · simp
        · rcases mem_kept keep with rfl | keep
          · simp
          · simp [keep]
    by_cases used : pivot = a ∨ pivot = b
    · have choose : ∃ t, Constant (restrictRows (rows t) (comb op a b)) := by
        rcases used with eq | eq
        · subst a
          obtain ⟨t, hc⟩ := canalize_left hd (fun t => restrictRows (rows t) b)
          refine ⟨t, ?_⟩
          rw [restrict_comb, value]
          exact hc
        · subst b
          obtain ⟨t, hc⟩ := canalize_right hd (fun t => restrictRows (rows t) a)
          refine ⟨t, ?_⟩
          rw [restrict_comb, value]
          exact hc
      obtain ⟨t, hc⟩ := choose
      have sp := held t (fun _ h => h) (Or.inr (Or.inl hc))
      obtain ⟨q, out, reach, found, smaller⟩ :=
        contraction (nonconstant t) (restrict_run (rows t) tail) (roots t) (reached t) sp
      have one : 1 ≤ mass (next.map (restrictRows (rows t))) := by
        classical
        simp [next, mass_cons, cost, hc]
      dsimp only [next] at one
      exact ⟨t, q, out, reach, found, by omega⟩
    · have inRest : pivot ∈ rest := by simpa [List.mem_cons, not_or.mp used] using occurs
      have inNext : pivot ∈ next := by cases ka <;> cases kb <;> simp [next, kept, inRest]
      have all (t : Bool) : ∃ pool, Reach u (roots t) (p+1) pool ∧
          supply u pool (next.map (restrictRows (rows t))) := by
        obtain ⟨binOp, x, y, eq, hx, hy, _, _⟩ := comb_prime hd (pairA t) (pairB t)
        have new := Reach.two binOp (reached t) hx hy
        refine ⟨_, new, held t (fun _ h => available_cons _ h) ?_⟩
        rw [restrict_comb, eq]
        exact Or.inl (by simp)
      choose pools reach sp using all
      obtain ⟨t, q, out, rch, found, smaller⟩ := ih inNext pools reach sp
      exact ⟨t, q, out, rch, found, by omega⟩

abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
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

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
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
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem input_list : List.ofFn (fun j : Fin 6 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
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
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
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
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 64-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(64-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 64 (64-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 64-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 6).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def fixRows (z o : Nat) : List Move :=
  (List.range 6).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 64 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 64 d)

theorem lower_two_slices {u roots T pivot L}
    (properT : proper T) (plainT : plainWord T = true) (plainRoots : roots.all plainWord = true)
    (essential : Essential T roots pivot) (rows : Bool → Row → Row)
    (sub : Bool → List Sig) (goals : Bool → Sig)
    (mapTarget : ∀ b, rename (rows b) T = goals b)
    (mapRoots : ∀ b a, a ∈ roots → Available u ((sub b).map observe) (observe (rename (rows b) a)))
    (value : ∀ b, restrictRows (rows b) (observe pivot) = (fun _ => b))
    (properGoals : ∀ b, proper (goals b))
    (bounds : ∀ b, Lower u (sub b) (goals b) L) :
    Lower u roots T (L+2) := by
  intro p bank reachable hit
  obtain ⟨k, states, le, live, root⟩ := reach_live properT plainT plainRoots reachable hit
  obtain ⟨i, j, different, isolated⟩ := essential
  have pivotMem := raw_required live roots pivot root i j different isolated
  let front := states.toList.map observe
  have run : Run u (observe T) k front :=
    list_run live states.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have occurs : observe pivot ∈ front :=
    List.mem_map_of_mem (Finset.mem_toList.mpr pivotMem)
  have target (b : Bool) : restrictRows (rows b) (observe T) = observe (goals b) :=
    (observe_rename (rows b) T).symm.trans (congrArg observe (mapTarget b))
  have nonconstant (b : Bool) : ¬Constant (restrictRows (rows b) (observe T)) := by
    rw [target]
    exact observe_proper (properGoals b)
  let banks := fun b => (sub b).map observe
  have covered (b : Bool) : supply u (banks b) (front.map (restrictRows (rows b))) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [←observe_rename]
    exact mapRoots b w (root _ (Finset.mem_toList.mp hw))
  obtain ⟨b, q, out, reached, got, weighted⟩ :=
    contract_two run rows value nonconstant occurs banks banks (fun _ => Reach.start) covered
  rw [target] at got
  have enough := bounds b q out reached got
  omega

theorem lower_cubes_two {u raw base0 base1 T G0 G1 j L r s z0 o0 z1 o1}
    (essential : checkEssential T raw [(inputs.getD j zero, r, s)] = true)
    (lowMap : checkMap (fixRows z0 o0) raw T base0 G0 = true)
    (highMap : checkMap (fixRows z1 o1) raw T base1 G1 = true)
    (lowBit : movedWord (fixRows z0 o0) (inputs.getD j zero) = zero)
    (highBit : movedWord (fixRows z1 o1) (inputs.getD j zero) = one)
    (properT : proper T) (proper0 : proper G0) (proper1 : proper G1)
    (low : Lower u base0 G0 L) (high : Lower u base1 G1 L) : Lower u raw T (L+2) := by
  let moves : Bool → List Move := fun b => if b then fixRows z1 o1 else fixRows z0 o0
  let sub : Bool → List Sig := fun b => if b then base1 else base0
  let goal : Bool → Sig := fun b => if b then G1 else G0
  have maps (b : Bool) : checkMap (moves b) raw T (sub b) (goal b) = true := by
    cases b
    · exact lowMap
    · exact highMap
  apply lower_two_slices properT (essential_plain essential).1 (essential_plain essential).2
    (essential_ok essential (inputs.getD j zero) (by simp)) (fun b => movedRow (moves b)) sub goal
  · exact fun b => (map_correct (u:=u) (maps b)).1
  · exact fun b => (map_correct (u:=u) (maps b)).2
  · intro b
    rw [←observe_rename, ←moved_eq_rename]
    cases b <;> change observe (movedWord _ _) = _
    · rw [show movedWord (moves false) (inputs.getD j zero) = zero from lowBit]
      exact funext bit_zero
    · rw [show movedWord (moves true) (inputs.getD j zero) = one from highBit]
      exact funext bit_one
  · intro b
    cases b
    · exact proper0
    · exact proper1
  · intro b
    cases b
    · exact low
    · exact high

theorem lower_fix_two {u raw base0 base1 T G0 G1 j L r s}
    (essential : checkEssential T raw [(inputs.getD j zero, r, s)] = true)
    (lowMap : checkMap (fixRows (1 <<< j) 0) raw T base0 G0 = true)
    (highMap : checkMap (fixRows 0 (1 <<< j)) raw T base1 G1 = true)
    (lowBit : movedWord (fixRows (1 <<< j) 0) (inputs.getD j zero) = zero)
    (highBit : movedWord (fixRows 0 (1 <<< j)) (inputs.getD j zero) = one)
    (properT : proper T) (proper0 : proper G0) (proper1 : proper G1)
    (low : Lower u base0 G0 L) (high : Lower u base1 G1 L) : Lower u raw T (L+2) :=
  lower_cubes_two essential lowMap highMap lowBit highBit properT proper0 proper1 low high

theorem lower_weaken {u roots T m n} (lower : Lower u roots T m) (le : n ≤ m) :
    Lower u roots T n :=
  fun p bank reached hit => le.trans (lower p bank reached hit)

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 128
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 128 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 128 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 128 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 128 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def asRow (cols : Nat → Bits) (i : Fin 128) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 6 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem input_coords : ∀ (j : Fin 6) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 128) (j : Fin 6) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 6 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<6 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693951
  ((n*n % 2305843009213693951)*(n+7)+971*n) % 2305843009213693951
def keySet (xs : List Sig) := xs.foldl (fun n w => n+keyWord w) 0

theorem contract_two_cost {R S : Type} {u} {goal pivot : Wire R} {s ws}
    (run : Run u goal s ws) (rows : Bool → S → R)
    (value : ∀ b, restrictRows (rows b) pivot = (fun _ => b))
    (nonconstant : ∀ b, ¬Constant (restrictRows (rows b) goal))
    (occurs : pivot ∈ ws)
    (roots : Bool → List (Wire S)) {charges : Bool → Nat} (banks : Bool → List (Wire S))
    (reached : ∀ b, Reach u (roots b) (charges b) (banks b))
    (supplied : ∀ b, supply u (banks b) (ws.map (restrictRows (rows b)))) :
    ∃ b q next, Reach u (roots b) q next ∧
      Available u next (restrictRows (rows b) goal) ∧ q+2 ≤ charges b+s := by
  induction run using Run.ind generalizing charges banks with
  | stop =>
    have e : pivot = goal := List.mem_singleton.mp occurs
    exact False.elim (nonconstant false ⟨false, e ▸ value false⟩)
  | perm permutation _ ih =>
    apply ih (permutation.mem_iff.mpr occurs) banks reached
    intro b a ha
    exact supplied b a ((permutation.map _).mem_iff.mp ha)
  | @two steps a b rest op hd ka kb tail ih =>
    let next := comb op a b :: kept ka a (kept kb b rest)
    have pairA (t : Bool) : Available u (banks t) (restrictRows (rows t) a) :=
      supplied t _ (List.mem_map_of_mem (by simp))
    have pairB (t : Bool) : Available u (banks t) (restrictRows (rows t) b) :=
      supplied t _ (List.mem_map_of_mem (by simp))
    have held (t : Bool) {pool} (stable : ∀ w, Available u (banks t) w → Available u pool w)
        (head : Available u pool (restrictRows (rows t) (comb op a b))) :
        supply u pool (next.map (restrictRows (rows t))) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      rcases List.mem_cons.mp hv with rfl | keep
      · exact head
      · apply stable
        apply supplied
        apply List.mem_map_of_mem
        rcases mem_kept keep with rfl | keep
        · simp
        · rcases mem_kept keep with rfl | keep
          · simp
          · simp [keep]
    by_cases used : pivot = a ∨ pivot = b
    · have choose : ∃ t, Constant (restrictRows (rows t) (comb op a b)) := by
        rcases used with eq | eq
        · subst a
          obtain ⟨t, hc⟩ := canalize_left hd (fun t => restrictRows (rows t) b)
          refine ⟨t, ?_⟩
          rw [restrict_comb, value]
          exact hc
        · subst b
          obtain ⟨t, hc⟩ := canalize_right hd (fun t => restrictRows (rows t) a)
          refine ⟨t, ?_⟩
          rw [restrict_comb, value]
          exact hc
      obtain ⟨t, hc⟩ := choose
      have sp := held t (fun _ h => h) (Or.inr (Or.inl hc))
      obtain ⟨q, out, reach, found, smaller⟩ :=
        contraction (nonconstant t) (restrict_run (rows t) tail) (roots t) (reached t) sp
      have one : 1 ≤ mass (next.map (restrictRows (rows t))) := by
        classical
        simp [next, mass_cons, cost, hc]
      dsimp only [next] at one
      exact ⟨t, q, out, reach, found, by omega⟩
    · have inRest : pivot ∈ rest := by simpa [List.mem_cons, not_or.mp used] using occurs
      have inNext : pivot ∈ next := by cases ka <;> cases kb <;> simp [next, kept, inRest]
      have all (t : Bool) : ∃ pool, Reach u (roots t) (charges t+1) pool ∧
          supply u pool (next.map (restrictRows (rows t))) := by
        obtain ⟨binOp, x, y, eq, hx, hy, _, _⟩ := comb_prime hd (pairA t) (pairB t)
        have new := Reach.two binOp (reached t) hx hy
        refine ⟨_, new, held t (fun _ h => available_cons _ h) ?_⟩
        rw [restrict_comb, eq]
        exact Or.inl (by simp)
      choose pools reach sp using all
      obtain ⟨t, q, out, rch, found, smaller⟩ := ih inNext (charges := fun t => charges t + 1) pools reach sp
      exact ⟨t, q, out, rch, found, by omega⟩

def dualPoolCut (c0 c1 : BoundPool) (cap : Nat) (ws : List Sig) : Bool :=
  decide (cap + c0.paid < c0.bound + 2) &&
  (decide (cap + c1.paid < c1.bound + 2) &&
  (ws.all (availableB true c0.domain c0.wires) &&
  (ws.all (availableB true c1.domain c1.wires) &&
  ws.any (fun pivot => masked c0.domain pivot == zero && masked c1.domain pivot == c1.domain))))

theorem dualPoolCut_sound {raw T c0 c1 cap ws}
    (valid0 : ValidPool true raw T c0) (valid1 : ValidPool true raw T c1)
    (nd : ws.Nodup) (test : dualPoolCut c0 c1 cap ws = true) :
    Impossible true T cap ws.toFinset := by
  intro steps hcap run
  simp only [dualPoolCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, beq_iff_eq] at test
  obtain ⟨small0, small1, all0, all1, pivot, hpivot, zeroed, oned⟩ := test
  obtain ⟨f0, roots0, bank0, dom0, nc0, low0, paid0, avail0, _⟩ := valid0
  obtain ⟨f1, roots1, bank1, dom1, nc1, low1, paid1, avail1, _⟩ := valid1
  let rows : Bool → Row → Row := fun b => if b then f1 else f0
  let roots : Bool → List (Wire Row) := fun b => if b then roots1.map observe else roots0.map observe
  let banks : Bool → List (Wire Row) := fun b => if b then bank1 else bank0
  let charges : Bool → Nat := fun b => if b then c1.paid else c0.paid
  have nonconstant (b : Bool) : ¬Constant (restrictRows (rows b) (observe T)) := by
    cases b
    · exact nc0
    · exact nc1
  have value (b : Bool) : restrictRows (rows b) (observe pivot) = (fun _ => b) := by
    cases b
    · exact masked_zero dom0 zeroed
    · exact masked_one dom1 oned
  have reached (b : Bool) : Reach true (roots b) (charges b) (banks b) := by
    cases b
    · exact paid0
    · exact paid1
  have supplied (b : Bool) : supply true (banks b) ((ws.map observe).map (restrictRows (rows b))) := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    cases b
    · exact availableB_sound dom0 avail0 (all0 v hv)
    · exact availableB_sound dom1 avail1 (all1 v hv)
  have occurs : observe pivot ∈ ws.map observe := List.mem_map_of_mem hpivot
  obtain ⟨b, q, next, reach, hit, weighted⟩ :=
    contract_two_cost (list_run run ws nd rfl) rows value nonconstant occurs roots (charges := charges) banks reached supplied
  cases b
  · have enough := low0 q next reach hit
    change q + 2 ≤ c0.paid + steps at weighted
    omega
  · have enough := low1 q next reach hit
    change q + 2 ≤ c1.paid + steps at weighted
    omega

abbrev CutData := BoundPool × Option BoundPool
def ValidCut (u : Bool) (raw : List Sig) (T : Sig) (c : CutData) :=
  ValidPool u raw T c.1 ∧ ∀ b, c.2 = some b → u = true ∧ ValidPool true raw T b

def cutTest (u : Bool) (c : CutData) (k : Nat) (rest : List Sig) (op : Choice) :=
  match c.2 with
  | none => scalarPoolCut u c.1 k rest op
  | some b => dualPoolCut c.1 b k (choiceVal op :: rest)

theorem cutTest_sound {u raw T c k rest op} (v : ValidCut u raw T c)
    (nd : (choiceVal op :: rest).Nodup) (check : cutTest u c k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  cases h : c.2 with
  | none =>
    simp only [cutTest,h] at check
    exact scalarPoolCut_sound v.1 nd check
  | some b =>
    obtain ⟨rfl,hb⟩ := v.2 b h
    simp only [cutTest,h] at check
    exact dualPoolCut_sound v.1 hb nd check

def closeChild (u : Bool) (pools : Nat → List CutData) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || (pools (keySet ws)).any (fun p => cutTest u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ tag p, p ∈ pools tag → ValidCut u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact cutTest_sound (pValid _ _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × (Nat → List CutData) × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 128 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ tag p, p ∈ pools tag → ValidCut u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 128) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 128 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ tag p, p ∈ pools tag → ValidCut u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<6
  · let i : Fin 6 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 64 ≤ 2^j := by
      change 2^6 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

theorem reflectState {u T k} (ws : List Sig) (p : List Move)
    (ok : autoOK T p = true) (low : Impossible u T k ws.toFinset) :
    Impossible u T k (ws.map (movedWord p.reverse)).toFinset := rotate_excluded low p ok

abbrev Observed (p q : Fin 128 → Row) := {v : Decor // faithful p q v}

def inputObserved (m : Nat) (p q : Nat → Bits) (i : Nat) :
    Observed (asRow p) (asRow q) :=
  ⟨(rawDecor m p q).getD i defaultDecor, faithful_get (raw_faithful m p q) i⟩

def combineObserved {p q} (d : Nat) (a b : Observed p q) : Observed p q :=
  ⟨dbin d a.val b.val, faithful_bin d a.property b.property⟩

abbrev Closed (T : Sig) (k : Nat) := { ws : List Sig // Impossible true T k ws.toFinset }
def rotateClosed {T k} (c : Closed T k) (p : List Move)
    (ok : autoOK T p = true) : Closed T k :=
  ⟨c.val.map (movedWord p.reverse), rotate_excluded c.property p ok⟩

abbrev Pool (raw : List Sig) (T : Sig) := { c : BoundPool // ValidPool true raw T c }

def checkedPool {raw T dom n} (slice : Slice true raw T dom n)
    (cs : List Choice) (c : BoundPool) (ok : materialize true raw cs dom n = some c) : Pool raw T :=
  ⟨c, materialize_sound slice ok⟩

def prefixPool {raw T d n} (slice : Slice true raw T d n) (cs : List Choice)
    (ok : makePool true d raw cs = some (cs.reverse.map choiceVal ++ raw)) : Pool raw T :=
  checkedPool slice cs (d,n,cs.length,cs.reverse.map choiceVal ++ raw)
    (by simp only [materialize,ok,Option.map_some,Option.some.injEq])

abbrev ChosenPool (raw : List Sig) (T : Sig) := {c : CutData // ValidCut true raw T c}
def usePool {raw T} (p : Pool raw T) : ChosenPool raw T :=
  ⟨(p.val,none),p.property,by simp⟩
def joinPools {raw T} (p q : Pool raw T) : ChosenPool raw T :=
  ⟨(p.val,some q.val),p.property,by
    intro b hb
    change some q.val = some b at hb
    cases Option.some.inj hb
    exact ⟨rfl,q.property⟩⟩
def stateCheck {p q T raw} (k : Nat) (ws : List (Observed p q))
    (route : Nat → List (ChosenPool raw T) × List (Closed T (k-1))) : Bool :=
  let items := ws.map Subtype.val
  let vs := items.map Prod.fst
  decide vs.Nodup && !vs.contains T &&
    testAll (k, items.length, items, preCov true items, (fun h => (route h).1.map Subtype.val),
      fun h => (route h).2.map Subtype.val) items

def closeState {T raw p q} (pairs : properPairs T p q) (k : Nat) (ws : List (Observed p q))
    (route : Nat → List (ChosenPool raw T) × List (Closed T (k-1)))
    (ok : stateCheck k ws route = true) : Closed T k := by
  let items := ws.map Subtype.val
  refine ⟨items.map Prod.fst, ?_⟩
  simp only [stateCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  apply node_sound (raw := raw) pairs _ ok.1.1 ok.1.2 _ _ ok.2
  · intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact a.property
  · intro _ c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact a.property
  · intro _ ys hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact a.property

def chooseRoute {α β : Type} (p : Array α) (below : Array β) (i : Nat) : List α × List β :=
  if i < p.size then ((p[i]?).toList, []) else ([],(below[i-p.size]?).toList)

theorem fromClosed {raw T k} (c : Closed T k)
    (names : c.val.toFinset = raw.toFinset) (xs : List (Sig × Row × Row))
    (pr : proper T) (check : checkEssential T raw xs = true) (all : xs.map Prod.fst = raw) :
    Lower true raw T (k+1) := by
  apply lower_impossible pr (essential_plain check).1 (essential_plain check).2
  · intro a ha
    exact essential_ok check a (List.mem_toFinset.mpr (all ▸ ha))
  · rw [← names]
    exact c.property

abbrev SwapList (T : Sig) := {xs : List Move // autoOK T xs = true}

structure Archive (raw : List Sig) (T : Sig) (p q : Fin 128 → Row) where
  wires : Array (Observed p q)
  pools : Array (ChosenPool raw T)
  maps : Array (SwapList T)
  width : Nat
  count : Nat → Nat
  row : Nat → Nat → Nat
  address : Nat → Nat → Nat
  candidates : Nat → Nat → Nat → List Nat

def indices (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => if v=0 then [] else ((v &&& ((1 <<< width)-1))-1)::indices width n (v >>> width)

def Archive.items {raw T p q} (g : Archive raw T p q) (k i : Nat) :=
  (indices g.width 20 (g.row k i)).filterMap (fun j => g.wires[j]?)

def Archive.vals {raw T p q} (g : Archive raw T p q) (k i : Nat) :=
  ((g.items k i).map Subtype.val).map Prod.fst

def Archive.pick {raw T p q} (g : Archive raw T p q) (k i tag : Nat) :=
  ((g.candidates k i tag).filterMap (fun n => g.pools[n]?)).map Subtype.val

def Archive.links {raw T p q} (g : Archive raw T p q) (k tag : Nat) : List (List Sig) :=
  let a := g.address k tag
  let n := a/16-1
  let j := n/g.maps.size
  if a<16 ∨ a % 16 ≠ tag % 13 ∨ g.count k ≤ j then [] else
    match g.maps[n % g.maps.size]? with
    | none => []
    | some m => [(g.vals k j).map (movedWord m.val.reverse)]

def Archive.check {raw T p q} (g : Archive raw T p q) (k i : Nat) : Bool :=
  let ws := (g.items k i).map Subtype.val
  decide (g.vals k i).Nodup && !(g.vals k i).contains T &&
    testAll (k,ws.length,ws,preCov true ws,g.pick k i,g.links (k-1)) ws

theorem Archive.sound {raw T p q} (g : Archive raw T p q) (pn : properPairs T p q) (k : Nat)
    (all : ∀ j ≤ k, ∀ i < g.count j, g.check j i = true) :
    ∀ i < g.count k, Impossible true T k (g.vals k i).toFinset := by
  induction k with
  | zero =>
    intro i hi t ht run
    have e : t=0 := by omega
    subst t
    have h := all 0 (by omega) i hi
    simp only [Archive.check,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    generalize he : (g.vals 0 i).toFinset = S at run
    obtain ⟨eq,_⟩ := run
    exact h.1.2 (List.mem_toFinset.mp (by rw [he,eq]; exact Finset.mem_singleton_self _))
  | succ k ih =>
    intro i hi
    have h := all (k+1) (by omega) i hi
    simp only [Archive.check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    apply node_sound (raw := raw) pn _ h.1.1 h.1.2 _ _ h.2
    · intro x hx
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      exact w.property
    · intro tag c hc
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
      exact v.property
    · intro tag xs hx
      unfold Archive.links at hx
      dsimp only at hx
      split at hx
      · simp at hx
      · rename_i hlt
        simp only [not_or,not_le] at hlt
        split at hx
        · simp at hx
        · rename_i m hm
          obtain rfl := List.mem_singleton.mp hx
          exact rotate_excluded (ih (fun j hj => all j (by omega)) _ hlt.2.2) m.val m.property

def scan (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (a+n) && scan f a n

def Span (f : Nat → Bool) (a n : Nat) := ∀ i, a ≤ i → i < a+n → f i = true
theorem scan_ok {f a n} (ok : scan f a n = true) : Span f a n := by
  induction n with
  | zero => intro i lo hi; omega
  | succ n ih =>
    intro i lo hi
    simp only [scan,Bool.and_eq_true] at ok
    by_cases h : i=a+n
    · exact h ▸ ok.1
    · exact ih ok.2 i lo (by omega)

theorem adjacent {f a b c} (x : Span f a b) (y : Span f (a+b) c) : Span f a (b+c) := by
  intro i lo hi
  by_cases h : i<a+b
  · exact x i lo h
  · exact y i (by omega) (by omega)

def fourWords (a b c d : Nat) := (((a <<< 64 ||| b) <<< 64 ||| c) <<< 64) ||| d
def packedEntry (w : Nat → Nat) (pos width : Nat) : Nat :=
  let j := pos/256
  let s := pos % 256
  let mask := (1 <<< width)-1
  let lo := w j >>> s
  if s+width ≤ 256 then lo &&& mask else (lo ||| (w (j+1) <<< (256-s))) &&& mask

def readField (w : Nat → Nat) (p n b : Nat) : List Nat :=
  (List.range n).map (fun j => packedEntry w (p+j*b) b)

def cutPrefix {raw T d n} (s : Slice true raw T d n) (cs : List Choice)
    (ok : makePool true d raw cs = some (cs.reverse.map choiceVal ++ raw) := by decide +kernel) :=
  prefixPool s cs ok

end PEqualNP.Outside.L_meta_86143.Model
namespace PEqualNP.Outside.L_meta_86143
open PEqualNP.Outside.L_meta_86143.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace B0
def R : List Sig := vars 7
def T : Sig := 0xe8e8e8e8e8e8e8e8
def P : Nat → Bits
  | 0 => ((0xbecfbecfbecfbecf : BitVec 64) ++ (0xbecfbecfbecfbecf : BitVec 64))
  | 1 => ((0xdf73df73df73df73 : BitVec 64) ++ (0xdf73df73df73df73 : BitVec 64))
  | 2 => ((0xefbcefbcefbcefbc : BitVec 64) ++ (0xefbcefbcefbcefbc : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x4205420542054205 : BitVec 64) ++ (0x4205420542054205 : BitVec 64))
  | 1 => ((0x2412241224122412 : BitVec 64) ++ (0x2412241224122412 : BitVec 64))
  | 2 => ((0x1828182818281828 : BitVec 64) ++ (0x1828182818281828 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 7 P N 0
def w1 := inputObserved 7 P N 1
def w2 := inputObserved 7 P N 2
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w2]
  (fun _ => ([], [])) (by decide +kernel)
theorem low : Lower true R T 4 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B0

namespace B1
def R : List Sig := vars 14
def T : Sig := 0xfcc0fcc0fcc0fcc0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B1

namespace B2
def R : List Sig := vars 15
def T : Sig := 0xa880a880a880a880
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B2

namespace B3
def R : List Sig := vars 45
def T : Sig := 0xaaa0aaa0a000a000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 81]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B2.low
end B3

namespace B4
def R : List Sig := vars 22
def T : Sig := 0xfcfcc0c0fcfcc0c0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B4

namespace B5
def R : List Sig := vars 31
def T : Sig := 0xa8a8a880a8a8a880
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 8 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xff00ff00ff00ff00, 3, 11)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B4.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7), (0xff00ff00ff00ff00, 3, 11)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B5

namespace B6
def R : List Sig := vars 61
def T : Sig := 0xaaa0aaa0aaa0a000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B5.low
end B6

namespace B7
def R : List Sig := vars 31
def T : Sig := 0xa8808880a8808880
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 17) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xffff0000ffff0000, 13, 29)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7), (0xffff0000ffff0000, 13, 29)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B7

namespace B8
def R : List Sig := vars 62
def T : Sig := 0xccc0c0c0c0c00000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 33, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B7.low
end B8

namespace B9
def R : List Sig := vars 54
def T : Sig := 0xccccc0c0c0c00000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 81, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B2.low
end B9

namespace B10
def R : List Sig := vars 15
def T : Sig := 0xe800e800e800e800
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B2.low
end B10

namespace B11
def R : List Sig := vars 15
def T : Sig := 0xe8a8e8a8e8a8e8a8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 6, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 6, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B11

namespace B12
def R : List Sig := vars 31
def T : Sig := 0xe8a8e800e8a8e800
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 3) (s := 19) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B10.low (by decide))
    (lower_weaken B11.low (by decide))
end B12

namespace B13
def R : List Sig := vars 55
def T : Sig := 0xe8e8e0e0e8e80000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84, swapRows 67, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B12.low
end B13

namespace B14
def R : List Sig := vars 23
def T : Sig := 0xe8e8e0e0e8e8e0e0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B14

namespace B15
def R : List Sig := vars 15
def T : Sig := 0xe080e080e080e080
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B2.low
end B15

namespace B16
def R : List Sig := vars 15
def T : Sig := 0xe888e888e888e888
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 5, 13)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B16

namespace B17
def R : List Sig := vars 31
def T : Sig := 0xe888e080e888e080
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 3) (s := 19) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B15.low (by decide))
    (lower_weaken B16.low (by decide))
end B17

namespace B18
def R : List Sig := vars 47
def T : Sig := 0xeae0eae0a000a000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84, swapRows 81, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B17.low
end B18

namespace B19
def R : List Sig := vars 11
def T : Sig := 0xaa88aa88aa88aa88
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xff00ff00ff00ff00, 1, 9)] (by decide +kernel)
end B19

namespace B20
def R : List Sig := vars 11
def T : Sig := 0xeecceecceecceecc
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xcccccccccccccccc, 0, 2), (0xff00ff00ff00ff00, 1, 9)] (by decide +kernel)
end B20

namespace B21
def R : List Sig := vars 15
def T : Sig := 0xeac8eac8eac8eac8
theorem low : Lower true R T 4 := by
  exact lower_cubes_two (u := true) (j := 2) (r := 2) (s := 6) (L := 2)
    (z0 := 4) (o0 := 0) (z1 := 0) (o1 := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B19.low (by decide))
    (lower_weaken B20.low (by decide))
end B21

namespace B22
def R : List Sig := vars 27
def T : Sig := 0xeeaacc88eeaacc88
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B21.low
end B22

namespace B23
def R : List Sig := vars 13
def T : Sig := 0xfaa0faa0faa0faa0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B23

namespace B24
def R : List Sig := vars 31
def T : Sig := 0xe8a8c880e8a8c880
def P : Nat → Bits
  | 0 => ((0xfffe07fff7c0ffff : BitVec 64) ++ (0xfffc7ffc3e3ffc7f : BitVec 64))
  | 1 => ((0xffffffffefff03ff : BitVec 64) ++ (0xc7fffe1fffc71fff : BitVec 64))
  | 2 => ((0x1fff80ffffffc0f : BitVec 64) ++ (0xf8ff8fe3c7f9e799 : BitVec 64))
  | 3 => ((0x1fffff00ffffff0 : BitVec 64) ++ (0xfff003f9fe07e2 : BitVec 64))
  | 4 => ((0xfe00000017ffffff : BitVec 64) ++ (0xff0001fc01fff804 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x1442312259402cb2 : BitVec 64) ++ (0xc92c12a85a1a6c2f : BitVec 64))
  | 1 => ((0x28a442449a8b0155 : BitVec 64) ++ (0x4254a455a4c511d7 : BitVec 64))
  | 2 => ((0x4d2890e904d55409 : BitVec 64) ++ (0x90990966cf69a698 : BitVec 64))
  | 3 => ((0xb1d12481c7669a60 : BitVec 64) ++ (0xe241bb7bbe0760 : BitVec 64))
  | 4 => ((0xc1e1c70e07b8e38e : BitVec 64) ++ (0x240001dfb5f7d800 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
def w5 := combineObserved 0 w0 w1
def w6 := combineObserved 0 w0 w2
def w7 := combineObserved 0 w1 w2
def v0 : Closed T 4 := closeState (raw := R) properPN 4 [w5, w6, w7, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w8 := combineObserved 2 w1 w3
def w9 := combineObserved 1 w8 w6
def v1 : Closed T 4 := closeState (raw := R) properPN 4 [w9, w0, w1, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
theorem s0 : Slice true R T 0xff000000ff000000 4 :=
  slice_correct (ms := fixRows 0 24) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xaa00aa00aa00aa 4 :=
  slice_correct (ms := fixRows 8 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B4.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xcccc0000cccc 4 :=
  slice_correct (ms := fixRows 16 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B23.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def w10 := combineObserved 0 w5 w2
def v2 : Closed T 5 := closeState (raw := R) properPN 5 [w10, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[] ((((0x201 : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
def w11 := combineObserved 3 w5 w2
def v3 : Closed T 5 := closeState (raw := R) properPN 5 [w11, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v4 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w6, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p2), (usePool p1)] #[v0] ((((0x420 : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def w12 := combineObserved 3 w7 w0
def v5 : Closed T 5 := closeState (raw := R) properPN 5 [w12, w0, w1, w2, w3, w4]
  (fun _ => ([(usePool p2), (usePool p0)], [])) (by decide +kernel)
def w13 := combineObserved 1 w6 w3
def v6 : Closed T 5 := closeState (raw := R) properPN 5 [w6, w0, w1, w2, w13, w4]
  (fun _ => ([(usePool p1)], [])) (by decide +kernel)
def v7 : Closed T 5 := closeState (raw := R) properPN 5 [w6, w0, w7, w1, w3, w4]
  (fun _ => ([(usePool p1)], [v0])) (by decide +kernel)
def w14 := combineObserved 2 w0 w2
def v8 : Closed T 5 := closeState (raw := R) properPN 5 [w14, w0, w7, w1, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w15 := combineObserved 2 w0 w4
def a0 : List Move := [swapRows 67, swapRows 16]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 4 := rotateClosed v1 a0 a0ok
def v9 : Closed T 5 := closeState (raw := R) properPN 5 [w15, w0, w7, w1, w2, w3]
  (fun _ => ([(usePool p0)], [r0])) (by decide +kernel)
def w16 := combineObserved 2 w1 w2
def w17 := combineObserved 3 w16 w0
def v10 : Closed T 5 := closeState (raw := R) properPN 5 [w17, w0, w1, w2, w3, w4]
  (fun _ => ([(usePool p0), (usePool p1)], [])) (by decide +kernel)
def v11 : Closed T 5 := closeState (raw := R) properPN 5 [w15, w16, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
theorem s3 : Slice true R T 0xf0f0f0f0f0f0f0f0 4 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B22.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
def r1 : Closed T 5 := rotateClosed v4 a0 a0ok
def v12 : Closed T 6 := closeState (raw := R) properPN 6 [w5, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p2), (usePool p1), (usePool p3), (usePool p0)] #[v3, v2, v4, r1] ((((((0x5240e1881 : Nat) <<< 64) ||| 0x8442001209031241) >>> (((h / 11 + (((0x214611 : Nat) >>> ((h % 11) * 2)) &&& 3)) % 34) * 3)) &&& 7))) (by decide +kernel)
def r2 : Closed T 5 := rotateClosed v9 a0 a0ok
def r3 : Closed T 5 := rotateClosed v8 a0 a0ok
def r4 : Closed T 5 := rotateClosed v5 a0 a0ok
def v13 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p3), (usePool p1), (usePool p2), (usePool p0)] #[r2, r3, r4, v2, v4, v7, v6] ((((((((0x19 : Nat) <<< 64) ||| 0x71121116311a1000) <<< 64) ||| 0x302532810204301) >>> (((h / 11 + (((0x16a05080103403 : Nat) >>> ((h % 11) * 5)) &&& 31)) % 34) * 4)) &&& 15))) (by decide +kernel)
def r5 : Closed T 5 := rotateClosed v11 a0 a0ok
def r6 : Closed T 5 := rotateClosed v10 a0 a0ok
def v14 : Closed T 6 := closeState (raw := R) properPN 6 [w14, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p3), (usePool p1), (usePool p2), (usePool p0)] #[r5, v8, r6] ((((((0x4125 : Nat) <<< 64) ||| 0x1099661150c0b0d0) >>> (((h / 9 + (((0x4a20d41 : Nat) >>> ((h % 9) * 3)) &&& 7)) % 27) * 3)) &&& 7))) (by decide +kernel)
def w18 := combineObserved 0 w0 w4
def v15 : Closed T 6 := closeState (raw := R) properPN 6 [w18, w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p2), (usePool p1)] #[] ((((((0x1808605 : Nat) <<< 64) ||| 0x42864a9201a15812) >>> (((h / 15 + (((0x8c0104003010043 : Nat) >>> ((h % 15) * 4)) &&& 15)) % 45) * 2)) &&& 3))) (by decide +kernel)
def v16 : Closed T 6 := closeState (raw := R) properPN 6 [w15, w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[v11, v9] ((((((0x20020102008000 : Nat) <<< 64) ||| 0x408200048008058) >>> (((h / 14 + (((0x1362a0010010 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 41) * 3)) &&& 7))) (by decide +kernel)
def r7 : Closed T 6 := rotateClosed v16 a0 a0ok
def r8 : Closed T 6 := rotateClosed v14 a0 a0ok
def r9 : Closed T 6 := rotateClosed v13 a0 a0ok
def r10 : Closed T 6 := rotateClosed v15 a0 a0ok
def v17 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (usePool p2), (usePool p0)] #[v16, r7, v14, r8, v12, v13, r9, v15, r10] ((((((((0x110021220a220 : Nat) <<< 64) ||| 0x2012000b02020015) <<< 64) ||| 0x610202039247181) >>> (((h / 15 + (((0x1977403362176c1 : Nat) >>> ((h % 15) * 4)) &&& 15)) % 45) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 8 :=
  fromClosed v17 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 3, 11), (0xffff0000ffff0000, 3, 19)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B24

namespace B25
def R : List Sig := vars 31
def T : Sig := 0xeae8a000eae8a000
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 65, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B24.low
end B25

namespace B26
def R : List Sig := vars 11
def T : Sig := 0xee88ee88ee88ee88
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B26

namespace B27
def R : List Sig := vars 21
def T : Sig := 0xfafaa0a0fafaa0a0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B27

namespace B28
def R : List Sig := vars 31
def T : Sig := 0xe888a080e888a080
def P : Nat → Bits
  | 0 => ((0xffffffffffc7f03f : BitVec 64) ++ (0xfffffffffffffff0 : BitVec 64))
  | 1 => ((0xfffffff01fffffc0 : BitVec 64) ++ (0xfffff8ff078ffc7f : BitVec 64))
  | 2 => ((0x1ff01fffffffffff : BitVec 64) ++ (0x3f1ffe0fff18fff : BitVec 64))
  | 3 => ((0xe0001fffe03fffff : BitVec 64) ++ (0xfc01ff00f87e0f8f : BitVec 64))
  | 4 => ((0xffffe000003fffff : BitVec 64) ++ (0xfffe001f007ff00f : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x2491451244b9500b : BitVec 64) ++ (0x2cb2592b6ab6b5b0 : BitVec 64))
  | 1 => ((0x49a28a21c90ab2c0 : BitVec 64) ++ (0x5554a8551d8b5c57 : BitVec 64))
  | 2 => ((0x1144d3449214e555 : BitVec 64) ++ (0x2613286b7518aeb : BitVec 64))
  | 3 => ((0x9d8b1c8903af39a6 : BitVec 64) ++ (0x9801c419d9ee0f0d : BitVec 64))
  | 4 => ((0x1e0c1f0e1c37ce38 : BitVec 64) ++ (0xe388001ee67de00e : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0xcc00cc00cc00cc00 4 :=
  slice_correct (ms := fixRows 0 10) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B27.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xf0f00000f0f00000 4 :=
  slice_correct (ms := fixRows 0 20) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B26.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xff000000ff000000 4 :=
  slice_correct (ms := fixRows 0 24) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def v0 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[] ((((((0x62242a : Nat) <<< 64) ||| 0xa242222100682228) >>> (((h / 15 + (((0x1400088812 : Nat) >>> ((h % 15) * 3)) &&& 7)) % 45) * 2)) &&& 3))) (by decide +kernel)
theorem low : Lower true R T 7 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 3, 19)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B28

namespace B29
def R : List Sig := vars 59
def T : Sig := 0xee88aa00aa880000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B28.low
end B29

namespace B30
def R : List Sig := vars 27
def T : Sig := 0xee88aa00ee88aa00
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 66, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B16.low
end B30

namespace B31
def R : List Sig := vars 43
def T : Sig := 0xee88ee88aa88aa88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B31

namespace B32
def R : List Sig := vars 25
def T : Sig := 0xffaaaa00ffaaaa00
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B32

namespace B33
def R : List Sig := vars 31
def T : Sig := 0xeee8eae0eee8eae0
def P : Nat → Bits
  | 0 => ((0xffffc7360ff8ff0f : BitVec 64) ++ (0xfc3ffe3b8d667e67 : BitVec 64))
  | 1 => ((0xf8ff8ebf0ff0ff0 : BitVec 64) ++ (0xffc38fc47299b39f : BitVec 64))
  | 2 => ((0xf00fff0fff000fff : BitVec 64) ++ (0x1ffc0ff87f1fc3e0 : BitVec 64))
  | 3 => ((0xfff000d3fffff000 : BitVec 64) ++ (0x1ffff00783e1fc18 : BitVec 64))
  | 4 => ((0xe3ffffffff : BitVec 64) ++ (0xe000000403fe001f : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0xa20208c002281301 : BitVec 64) ++ (0x240482029c221623 : BitVec 64))
  | 1 => ((0x6414816050590510 : BitVec 64) ++ (0x4c410401f408b29d : BitVec 64))
  | 2 => ((0x129001ea50088aa : BitVec 64) ++ (0x12a829b403154140 : BitVec 64))
  | 3 => ((0x4901923f3992a088 : BitVec 64) ++ (0x1b32609523c1e808 : BitVec 64))
  | 4 => ((0x8e4e249fcee4cecc : BitVec 64) ++ (0x822041264bfe0016 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0xc0c0c0c0c0c0c0c 4 :=
  slice_correct (ms := fixRows 4 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B32.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xff000000ff0000 4 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
def v0 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w3, w4]
  (fun _ => ([(usePool p0), (usePool p1)], [])) (by decide +kernel)
theorem low : Lower true R T 7 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 4, 5), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 3, 19)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B33

namespace B34
def R : List Sig := vars 15
def T : Sig := 0xeae8eae8eae8eae8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 8 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 1, 9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B34

namespace B35
def R : List Sig := vars 15
def T : Sig := 0xeee8eee8eee8eee8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 8 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 1, 9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B35

namespace B36
def R : List Sig := vars 31
def T : Sig := 0xeee8eae8eee8eae8
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 10) (s := 26) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B34.low (by decide))
    (lower_weaken B35.low (by decide))
end B36

namespace B37
def R : List Sig := vars 47
def T : Sig := 0xeee8eee8eae8eae8
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B36.low
end B37

namespace B38
def R : List Sig := vars 11
def T : Sig := 0xffeeffeeffeeffee
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 0, 2), (0xff00ff00ff00ff00, 0, 8)] (by decide +kernel)
end B38

namespace B39
def R : List Sig := vars 15
def T : Sig := 0xfee8fee8fee8fee8
def P : Nat → Bits
  | 0 => ((0xec33efee19e3bbd8 : BitVec 64) ++ (0x67dfdc33c777b0cf : BitVec 64))
  | 1 => ((0xf4ccf7f6667c3de9 : BitVec 64) ++ (0x99efecccf87bd333 : BitVec 64))
  | 2 => ((0xfb0f3bfb879fc1f6 : BitVec 64) ++ (0x1e77f70f3f83ec3c : BitVec 64))
  | 3 => ((0x3f03dfdf81ffe07 : BitVec 64) ++ (0xe07bfbf03ffc0fc0 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x20115020a2008840 : BitVec 64) ++ (0x22a0414401108045 : BitVec 64))
  | 1 => ((0x4044884108841080 : BitVec 64) ++ (0x8910821108210112 : BitVec 64))
  | 2 => ((0x810a048050290102 : BitVec 64) ++ (0x140900a052020428 : BitVec 64))
  | 3 => ((0x2a0030005522005 : BitVec 64) ++ (0x4006000aa4400a80 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
theorem s0 : Slice true R T 0xff00ff00ff00ff 4 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0x3333333333333333 4 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B23.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
def w4 := combineObserved 1 w2 w1
def w5 := combineObserved 1 w3 w1
def w6 := combineObserved 1 w3 w2
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w4, w5, w6]
  (fun _ => ([(usePool p0), (usePool p1)], [])) (by decide +kernel)
theorem s2 : Slice true R T 0x5555555555555555 4 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def w7 := combineObserved 1 w3 w0
def a0 : List Move := [swapRows 32]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 3 := rotateClosed v0 a0 a0ok
def v1 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w7, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p1)] #[r0] ((((0x408 : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
theorem s3 : Slice true R T 0xf0f0f0f0f0f0f0f 4 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B26.low
def p3 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xfefefefefefefefe, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 2 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B38.low
def p4 : Pool R T := prefixPool s4 [] (by decide +kernel)
def w8 := combineObserved 1 w0 w1
def w9 := combineObserved 1 w8 w2
def v2 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w9, w3]
  (fun _ => ([(usePool p0), (joinPools p3 p4)], [])) (by decide +kernel)
def w10 := combineObserved 2 w8 w3
def v3 : Closed T 4 := closeState (raw := R) properPN 4 [w10, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def p5 : Pool R T := prefixPool s3 [] (by decide +kernel)
def a1 : List Move := [swapRows 50]
theorem a1ok : autoOK T a1 = true := by decide +kernel
def r1 : Closed T 4 := rotateClosed v3 a1 a1ok
def r2 : Closed T 4 := rotateClosed v2 a1 a1ok
def a2 : List Move := [swapRows 48]
theorem a2ok : autoOK T a2 = true := by decide +kernel
def r3 : Closed T 4 := rotateClosed v1 a2 a2ok
def a3 : List Move := [swapRows 49]
theorem a3ok : autoOK T a3 = true := by decide +kernel
def r4 : Closed T 4 := rotateClosed v1 a3 a3ok
def a4 : List Move := [swapRows 50, swapRows 32]
theorem a4ok : autoOK T a4 = true := by decide +kernel
def r5 : Closed T 4 := rotateClosed v1 a4 a4ok
def a5 : List Move := [swapRows 50, swapRows 33]
theorem a5ok : autoOK T a5 = true := by decide +kernel
def r6 : Closed T 4 := rotateClosed v1 a5 a5ok
def v4 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w8, w2, w3]
  (fun h => chooseRoute #[(usePool p2), (usePool p1), (usePool p5), (usePool p0)] #[v3, r1, v2, r2, r3, r4, r5, r6] ((((((0x3010054b961 : Nat) <<< 64) ||| 0xa20003000071280) >>> (((h / 8 + (((0x9e2031001 : Nat) >>> ((h % 8) * 5)) &&& 31)) % 27) * 4)) &&& 15))) (by decide +kernel)
def r7 : Closed T 5 := rotateClosed v4 a0 a0ok
def a6 : List Move := [swapRows 33]
theorem a6ok : autoOK T a6 = true := by decide +kernel
def r8 : Closed T 5 := rotateClosed v4 a6 a6ok
def a7 : List Move := [swapRows 33, swapRows 48]
theorem a7ok : autoOK T a7 = true := by decide +kernel
def r9 : Closed T 5 := rotateClosed v4 a7 a7ok
def r10 : Closed T 5 := rotateClosed v4 a2 a2ok
def r11 : Closed T 5 := rotateClosed v4 a3 a3ok
def v5 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p2), (usePool p1), (usePool p5), (usePool p0)] #[v4, r7, r8, r9, r10, r11] ((((((0x13934200 : Nat) <<< 64) ||| 0x1316710020080035) >>> (((h / 8 + (((0x40b1830 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 25) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 7 :=
  fromClosed v5 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B39

namespace B40
def R : List Sig := vars 29
def T : Sig := 0xfffafaa0fffafaa0
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B39.low
end B40

namespace B41
def R : List Sig := vars 31
def T : Sig := 0xeeeaeaa0eeeaeaa0
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 0 2) (raw := R)
    (T := T) (xs := [(0xcccccccccccccccc, 12, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B40.low
  have he : (([(0xcccccccccccccccc, 12, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B41

namespace B42
def R : List Sig := vars 55
def T : Sig := 0xeeeeeaeaeaeaa0a0
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 83]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B41.low
end B42

namespace B43
def R : List Sig := vars 29
def T : Sig := 0xaaaaaaa0aaaaaaa0
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 4, 5), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 1, 17)] (by decide +kernel)
end B43

namespace B44
def R : List Sig := vars 29
def T : Sig := 0xfffafff0fffafff0
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 16, 17), (0xf0f0f0f0f0f0f0f0, 0, 4), (0xff00ff00ff00ff00, 0, 8), (0xffff0000ffff0000, 1, 17)] (by decide +kernel)
end B44

namespace B45
def R : List Sig := vars 31
def T : Sig := 0xeeeaeee0eeeaeee0
theorem low : Lower true R T 5 := by
  exact lower_cubes_two (u := true) (j := 1) (r := 4) (s := 6) (L := 3)
    (z0 := 2) (o0 := 0) (z1 := 0) (o1 := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B43.low (by decide))
    (lower_weaken B44.low (by decide))
end B45

namespace B46
def R : List Sig := vars 59
def T : Sig := 0xeeeeeeeeeeeeaa00
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B45.low
end B46

namespace B47
def R : List Sig := vars 58
def T : Sig := 0xffccff00ffcc0000
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 82, swapRows 49, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B21.low
end B47

namespace B48
def R : List Sig := vars 60
def T : Sig := 0xfff0f0f0f0f00000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 66, swapRows 81, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B48

namespace B49
def R : List Sig := vars 44
def T : Sig := 0xfff0fff0f000f000
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49, swapRows 80]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B49

namespace B50
def R : List Sig := vars 60
def T : Sig := 0xfff0fff0fff0f000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 33, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B35.low
end B50

namespace B51
def R : List Sig := vars 23
def T : Sig := 0xe8e8c8c8e8e8c8c8
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B51

namespace B52
def R : List Sig := vars 27
def T : Sig := 0xee88aa88ee88aa88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B52

namespace B53
def R : List Sig := vars 15
def T : Sig := 0xfee8fee8fee8fee8
def P : Nat → Bits
  | 0 => ((0xec33efee19e3bbd8 : BitVec 64) ++ (0x67dfdc33c777b0cf : BitVec 64))
  | 1 => ((0xf4ccf7f6667c3de9 : BitVec 64) ++ (0x99efecccf87bd333 : BitVec 64))
  | 2 => ((0xfb0f3bfb879fc1f6 : BitVec 64) ++ (0x1e77f70f3f83ec3c : BitVec 64))
  | 3 => ((0x3f03dfdf81ffe07 : BitVec 64) ++ (0xe07bfbf03ffc0fc0 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x20115020a2008840 : BitVec 64) ++ (0x22a0414401108045 : BitVec 64))
  | 1 => ((0x4044884108841080 : BitVec 64) ++ (0x8910821108210112 : BitVec 64))
  | 2 => ((0x810a048050290102 : BitVec 64) ++ (0x140900a052020428 : BitVec 64))
  | 3 => ((0x2a0030005522005 : BitVec 64) ++ (0x4006000aa4400a80 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
theorem s0 : Slice true R T 0x5555555555555555 4 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xff00ff00ff00ff 4 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0x3333333333333333 4 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B23.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def v0 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[] ((((0x1442120181102 : Nat) >>> (((h / 8 + (((0xc189 : Nat) >>> ((h % 8) * 2)) &&& 3)) % 25) * 2)) &&& 3))) (by decide +kernel)
theorem low : Lower true R T 6 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B53

namespace B54
def R : List Sig := vars 31
def T : Sig := 0xfee8eac8fee8eac8
def P : Nat → Bits
  | 0 => ((0xffff8e0383e3c7f1 : BitVec 64) ++ (0xff1ffbf07e67e607 : BitVec 64))
  | 1 => ((0x3f1ffe1c7c03f8fe : BitVec 64) ++ (0x3fe3be0ff9f93e38 : BitVec 64))
  | 2 => ((0xc01ff1e3fffc00ff : BitVec 64) ++ (0xc7fc3c0f819e39c7 : BitVec 64))
  | 3 => ((0xffe001fc7fffff00 : BitVec 64) ++ (0x7ffc1f0061fc1f8 : BitVec 64))
  | 4 => ((0x1ffffffffff : BitVec 64) ++ (0xf800000007e001ff : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0xa0410a800a08130 : BitVec 64) ++ (0x49048890aa226203 : BitVec 64))
  | 1 => ((0x9029014114014842 : BitVec 64) ++ (0x1221102550c90c18 : BitVec 64))
  | 2 => ((0x6520234a9640094 : BitVec 64) ++ (0x8548205a891630c5 : BitVec 64))
  | 3 => ((0xa4032446ce4a5200 : BitVec 64) ++ (0x6920163141d8168 : BitVec 64))
  | 4 => ((0x389c499b7393a4e9 : BitVec 64) ++ (0x2000018c67e001b6 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
def a0 : List Move := []
theorem a0ok : autoOK T a0 = true := by decide +kernel
def w5 := combineObserved 0 w1 w2
def w6 := combineObserved 1 w5 w0
def w7 := combineObserved 0 w6 w3
def w8 := combineObserved 3 w7 w4
def w9 := combineObserved 0 w0 w3
def w10 := combineObserved 1 w9 w1
def w11 := combineObserved 1 w10 w2
def w12 := combineObserved 0 w11 w4
def w13 := combineObserved 1 w1 w2
def w14 := combineObserved 0 w13 w4
def w15 := combineObserved 1 w9 w14
def w16 := combineObserved 1 w0 w3
def w17 := combineObserved 0 w16 w4
def w18 := combineObserved 3 w17 w13
def w19 := combineObserved 1 w1 w17
def w20 := combineObserved 0 w19 w2
def w21 := combineObserved 1 w0 w14
def w22 := combineObserved 2 w21 w3
theorem s0 : Slice true R T 0x5500550055005500 4 :=
  slice_correct (ms := fixRows 1 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B4.low
def p0 := cutPrefix s0 []
theorem s1 : Slice true R T 0xff000000ff0000 4 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p1 := cutPrefix s1 []
theorem s2 : Slice true R T 0xffff0000ffff 4 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B21.low
def p2 := cutPrefix s2 []
def w23 := combineObserved 1 w0 w1
def w24 := combineObserved 0 w2 w3
def w25 := combineObserved 1 w23 w24
def w26 := combineObserved 2 w23 w24
def w27 := combineObserved 3 w1 w3
def w28 := combineObserved 3 w0 w2
def w29 := combineObserved 1 w27 w28
theorem s3 : Slice true R T 0xff00ff00ff00ff 5 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B51.low
def g0 : Choice := (0,0xeecceecceecceecc,0xf0f0f0f0f0f0f0f0)
def g1 : Choice := (1,0xaaaaaaaaaaaaaaaa,0xe0c0e0c0e0c0e0c0)
def p3 := cutPrefix s3 [g0, g1]
def p4 := cutPrefix s0 [g0]
def w30 := combineObserved 0 w10 w2
def a1 : List Move := [swapRows 50, swapRows 16]
theorem a1ok : autoOK T a1 = true := by decide +kernel
def g2 : Choice := (1,0xeecceecceecceecc,0xf0f0f0f0f0f0f0f0)
def g3 : Choice := (3,0xaaaaaaaaaaaaaaaa,0xfefcfefcfefcfefc)
def p5 := cutPrefix s3 [g2, g3]
def p6 := cutPrefix s0 [g2]
def w31 := combineObserved 2 w6 w3
def w32 := combineObserved 3 w10 w2
theorem s4 : Slice true R T 0x3030303030303030 4 :=
  slice_correct (ms := fixRows 2 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B32.low
def p7 := cutPrefix s4 []
theorem s5 : Slice true R T 0xf0f00000f0f0000 4 :=
  slice_correct (ms := fixRows 4 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B26.low
def p8 := cutPrefix s5 []
theorem s6 : Slice true R T 0x3333000033330000 4 :=
  slice_correct (ms := fixRows 2 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B23.low
def p9 := cutPrefix s6 []
def g4 : Choice := (0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0)
def g5 : Choice := (1,0xc0c0c0c0c0c0c0c0,0xaaaaaaaaaaaaaaaa)
def p10 := cutPrefix s3 [g4, g5]
def p11 := cutPrefix s0 [g4]
def w33 := combineObserved 2 w0 w3
def w34 := combineObserved 3 w1 w2
theorem s7 : Slice true R T 0xf0f0f0f0f0f0f0f 5 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B52.low
def g6 : Choice := (0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00)
def g7 : Choice := (1,0xaa00aa00aa00aa00,0xcccccccccccccccc)
def p12 := cutPrefix s7 [g6, g7]
def p13 := cutPrefix s4 [g6]
def w35 := combineObserved 3 w5 w4
def w36 := combineObserved 3 w9 w4
def w37 := combineObserved 1 w9 w5
def w38 := combineObserved 3 w5 w16
def g8 : Choice := (1,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00)
def g9 : Choice := (3,0xcccccccccccccccc,0xffaaffaaffaaffaa)
def p14 := cutPrefix s7 [g8, g9]
def p15 := cutPrefix s4 [g8]
def w39 := combineObserved 3 w1 w16
def w40 := combineObserved 2 w1 w2
def w41 := combineObserved 1 w40 w9
def w42 := combineObserved 0 w13 w16
def w43 := combineObserved 3 w40 w16
def w44 := combineObserved 2 w1 w17
def w45 := combineObserved 1 w14 w3
def w46 := combineObserved 3 w17 w2
def w47 := combineObserved 1 w33 w40
def w48 := combineObserved 1 w0 w24
def w49 := combineObserved 3 w1 w48
theorem s8 : Slice true R T 0x5555000055550000 4 :=
  slice_correct (ms := fixRows 1 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p16 := cutPrefix s8 []
def w50 := combineObserved 0 w0 w1
def w51 := combineObserved 1 w50 w3
def w52 := combineObserved 3 w50 w2
def w53 := combineObserved 3 w50 w4
def g10 : Choice := (1,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa)
def p17 := cutPrefix s3 [g10]
def w54 := combineObserved 0 w23 w2
def g11 : Choice := (1,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc)
def p18 := cutPrefix s7 [g11]
def w55 := combineObserved 3 w23 w2
def p19 := cutPrefix s3 [g11]
def w56 := combineObserved 0 w0 w2
def w57 := combineObserved 1 w56 w1
def w58 := combineObserved 2 w0 w2
def w59 := combineObserved 3 w58 w4
def w60 := combineObserved 1 w27 w0
def w61 := combineObserved 3 w5 w0
def w62 := combineObserved 1 w5 w3
def w63 := combineObserved 3 w5 w3
def w64 := combineObserved 1 w40 w0
def w65 := combineObserved 3 w0 w3
def w66 := combineObserved 1 w2 w3
def w67 := combineObserved 0 w66 w4
def w68 := combineObserved 2 w3 w2
def w69 := combineObserved 1 w68 w0
theorem s9 : Slice true R T 0xffff0000ffff0000 6 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B53.low
def p20 := cutPrefix s9 []
theorem s10 : Slice true R T 0xffff0000ffff0000 7 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B39.low
def p21 := cutPrefix s10 [g11]
def w70 := combineObserved 2 w0 w1
def g12 : Choice := (1,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0)
def p22 := cutPrefix s10 [g12]
def w71 := combineObserved 1 w0 w2
def w72 := combineObserved 2 w1 w3
def g13 : Choice := (1,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0)
def p23 := cutPrefix s10 [g13]
def g14 : Choice := (1,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00)
def p24 := cutPrefix s10 [g14]
def w73 := combineObserved 2 w2 w3
def p25 := cutPrefix s10 []
def data0 : Array Nat := #[fourWords 0x3741442a91ed0b 0x7280000d5335dc74 0xb9000022a2a0ea8d 0x405474785080c101, fourWords 0x2e428406080c70a 0x1019804042840608 0xb3a280251ca4c66 0xa74c7b51d8ab5b00, fourWords 0x202882841c0c1010 0xa101820228284060 0x809c0a1018203242 0x84900c1010a10182, fourWords 0x398305940f09560 0xa1018203282c308 0xc1010a101990404 0x28406080a30a1018, fourWords 0xf00c50826f284070 0x80c53156103ce104 0x8af31401300a179c 0xa101a21580a60956, fourWords 0xfc07c245cbd4268e 0xe4e2b32644cb2c2 0xc97d1e6c609132c3 0x3d056bfcaff3bd9a, fourWords 0xc0cb2f09c9aa3081 0x50000000bc6c0918 0x370660000a8080 0x6369863587038809, fourWords 0xaa592000f2c20872 0x8d00056cea112 0x299036658a380000 0x3480000036281c4, fourWords 0x1018202d80000a10 0x1016a00005680c10 0x10443e9fb3d60a60 0xc569040836ec0001, fourWords 0x142033008085080 0xcc98040428406601 0x1701420330dc101 0xa101980404e0000, fourWords 0x200291060809c0a 0x101820274e000a10 0x1827a0400008f018 0x2020028406e81010, fourWords 0x202900000a0c1018 0x57e0c101000 0x2840609f000a101 0x8704040000a1018b, fourWords 0x30405405080c101 0x148c284060830144 0x1420e060808a0a10 0x1820c04500001018, fourWords 0x284060a081000020 0xf060808522101820 0x28c2841c0c101441 0x48841c0c10100142, fourWords 0x4000881018202002 0x84620c1010a10182 0x309185080c10146 0x8828406080a94400, fourWords 0x50040728025004a6 0x5862802b0940e6 0x98a00b4c5300ac08 0xab0000a101828c0, fourWords 0xde5e1281c6280210 0x18a038405114e628 0xe5080c510407304 0xa5080e6014272942, fourWords 0x9feede5f1fc69fb2 0xdf951f6d5f3ade5f 0x1f131f139ed6deb8 0xde9ade7cde5ede5e, fourWords 0x6192a17ee1609fef 0x2138a12520fd09c5 0x20d560a3207ae05d 0x602b602aa016a002, fourWords 0x2bc160bd8e241828 0x6001ab911354904d 0xb366655409b993a6 0x177bc900df94e1c5, fourWords 0x1000165d38007c40 0x151955000614bd0 0x764fd52e208328 0x7e9b8b384c29d1b4, fourWords 0x809b0a10d030404 0x7b03826876042800 0x5b0001080ea65025 0x43c8000384a80030, fourWords 0x62c0a10a10187048 0x284180c5810a101 0x8b3e04012060809c 0xa10182027828406, fourWords 0x6080a4080c10114 0x90284062c0a30a10 0x18704882841c0c58 0x10a1018704282840, fourWords 0xf060808a0a101860 0x2a028406080a70a1 0x1a6040420304052 0xa3080c1014888884, fourWords 0xf06080a20a11603 0x4048841e0c1010a 0x1158304042840605 0x4230a10182540420, fourWords 0x28406080b0241018 0x202bd7041e0c1012 0x41018202b42161e0 0xc1012410182028c2, fourWords 0xb2c31442080c22a8 0x510027124e61142 0x40050730ca408061 0x8010a1018202c8, fourWords 0xba91b3b1b3b5b9fb 0xb863b811b3b7b72b 0xb591b3b1b3b7b4a7 0xb3b50bf1b3b1b3b7, fourWords 0xb3b1b3b1b3b3be55 0xbf1b3b1b3b5bea1 0xb3b3be55bdb3bd63 0xb817bc75bbd7b2c9, fourWords 0x608093084018202 0x10783160420d062c 0x84061c109d15cc1 0x2134a700007a8621, fourWords 0x0 0x0 0x3c1 0x82025c9042a08084]
def wordAt (i : Nat) : Nat := data0[i % 32]?.getD 0
def countAt : Nat → Nat
  | 4 => 7
  | 5 => 33
  | 6 => 35
  | 7 => 14
  | 8 => 1
  | _ => 0
def rowAt : Nat → Nat → Nat
  | 4, i => packedEntry wordAt (7768+i*35) 35
  | 5, i => packedEntry wordAt (5570+i*42) 42
  | 6, i => packedEntry wordAt (2172+i*49) 49
  | 7, i => packedEntry wordAt (372+i*42) 42
  | 8, i => packedEntry wordAt (0+i*35) 35
  | _, _ => 0
def indexAt : Nat → Nat → Nat
  | 4, tag => let j := (tag / 3 + packedEntry wordAt (7684 + (tag % 3)*4) 4) % 9; packedEntry wordAt (7696 + j*8) 8
  | 5, tag => let j := (tag / 15 + packedEntry wordAt (4897 + (tag % 15)*6) 6) % 53; packedEntry wordAt (4987 + j*11) 11
  | 6, tag => let j := (tag / 15 + packedEntry wordAt (1466 + (tag % 15)*6) 6) % 56; packedEntry wordAt (1556 + j*11) 11
  | 7, tag => let j := (tag / 8 + packedEntry wordAt (53 + (tag % 8)*5) 5) % 31; packedEntry wordAt (93 + j*9) 9
  | _, _ => 0
def candidatesAt : Nat → Nat → Nat → List Nat
  | 5,i,_ => let r := packedEntry wordAt (7156+i*16) 16; readField wordAt (r % 8192) (r / 8192) 5
  | 6,i,_ => let r := packedEntry wordAt (4337+i*16) 16; readField wordAt (r % 8192) (r / 8192) 5
  | 7,i,_ => let r := packedEntry wordAt (1270+i*14) 14; readField wordAt (r % 2048) (r / 2048) 5
  | 8,i,_ => let r := packedEntry wordAt (45+i*8) 8; readField wordAt (r % 64) (r / 64) 5
  | _,_,_ => []
def book : Archive R T (asRow P) (asRow N) := ⟨#[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72, w73], #[(usePool p0), (usePool p1), (usePool p2), (joinPools p3 p4), (joinPools p5 p6), (usePool p7), (usePool p8), (usePool p9), (joinPools p10 p11), (joinPools p12 p13), (joinPools p14 p15), (usePool p16), (joinPools p17 p0), (joinPools p18 p7), (joinPools p19 p0), (usePool p20), (usePool p21), (usePool p22), (usePool p23), (usePool p24), (usePool p25)], #[⟨a0,a0ok⟩, ⟨a1,a1ok⟩], 7, countAt, rowAt, indexAt, candidatesAt⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h4_0 : Span (book.check 4) 0 7 := scan_ok (by decide +kernel)
theorem done4 : Span (book.check 4) 0 7 := h4_0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_0 : Span (book.check 5) 0 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_8 : Span (book.check 5) 8 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_16 : Span (book.check 5) 16 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_24 : Span (book.check 5) 24 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_32 : Span (book.check 5) 32 1 := scan_ok (by decide +kernel)
theorem done5 : Span (book.check 5) 0 33 := (adjacent (adjacent (adjacent h5_0 h5_8) (adjacent h5_16 h5_24)) h5_32)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h6_0 : Span (book.check 6) 0 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h6_8 : Span (book.check 6) 8 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h6_16 : Span (book.check 6) 16 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h6_24 : Span (book.check 6) 24 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h6_32 : Span (book.check 6) 32 3 := scan_ok (by decide +kernel)
theorem done6 : Span (book.check 6) 0 35 := (adjacent (adjacent (adjacent h6_0 h6_8) (adjacent h6_16 h6_24)) h6_32)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h7_0 : Span (book.check 7) 0 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h7_8 : Span (book.check 7) 8 6 := scan_ok (by decide +kernel)
theorem done7 : Span (book.check 7) 0 14 := (adjacent h7_0 h7_8)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h8_0 : Span (book.check 8) 0 1 := scan_ok (by decide +kernel)
theorem done8 : Span (book.check 8) 0 1 := h8_0
theorem allRows : ∀ k ≤ 8, ∀ i < book.count k, book.check k i = true := by
  intro k hk i hi
  have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.not_lt_zero _ hi).elim
  · exact (Nat.not_lt_zero _ hi).elim
  · exact (Nat.not_lt_zero _ hi).elim
  · exact (Nat.not_lt_zero _ hi).elim
  · exact done4 i (Nat.zero_le _) hi
  · exact done5 i (Nat.zero_le _) hi
  · exact done6 i (Nat.zero_le _) hi
  · exact done7 i (Nat.zero_le _) hi
  · exact done8 i (Nat.zero_le _) hi
theorem low : Lower true R T 9 := by
  let c : Closed T 8 := ⟨book.vals 8 0,book.sound properPN 8 allRows 0 (by decide)⟩
  exact fromClosed c (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 5, 21)] (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B54

namespace B55
def R : List Sig := vars 61
def T : Sig := 0xfffafaf0fafaa000
theorem low : Lower true R T 9 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 33, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B54.low
end B55

namespace B56
def R : List Sig := vars 15
def T : Sig := 0xfce8fce8fce8fce8
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B35.low
end B56

namespace B57
def R : List Sig := vars 15
def T : Sig := 0xfeeafeeafeeafeea
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 1 0) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 0, 1)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 0, 1)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B57

namespace B58
def R : List Sig := vars 31
def T : Sig := 0xfeeafce8feeafce8
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 1) (s := 17) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B56.low (by decide))
    (lower_weaken B57.low (by decide))
end B58

namespace B59
def R : List Sig := vars 62
def T : Sig := 0xfffcfff0fffcf000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84, swapRows 83, swapRows 49, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B58.low
end B59

namespace B60
def R : List Sig := vars 63
def T : Sig := 0xeee8eae0eae8a000
def P : Nat → Bits
  | 0 => ((0xfffe0ffffef07e1f : BitVec 64) ++ (0xfd67c7fc71fc7ff8 : BitVec 64))
  | 1 => ((0xf07ff07fc10f81e7 : BitVec 64) ++ (0xe299fb8f8ec78fc7 : BitVec 64))
  | 2 => ((0x7fff8ffe0ff1f8 : BitVec 64) ++ (0x1f1e3c0fff07f1f8 : BitVec 64))
  | 3 => ((0xff80000ffff00e00 : BitVec 64) ++ (0x1fe03ff00ff801ff : BitVec 64))
  | 4 => ((0xfffffff001000fff : BitVec 64) ++ (0xe3ffc0000ffffe07 : BitVec 64))
  | 5 => ((0x1fff000 : BitVec 64) ++ (0x3fffffff0000007 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0xb0960092c2b2fa3b : BitVec 64) ++ (0x6c22c1bc305c36d8 : BitVec 64))
  | 1 => ((0x502a1025407fb7ed : BitVec 64) ++ (0xfc095b8d86c58bc7 : BitVec 64))
  | 2 => ((0x44dad09b5019068 : BitVec 64) ++ (0x37142c06db06d168 : BitVec 64))
  | 3 => ((0x6d00840e395506c0 : BitVec 64) ++ (0xdbc03ed00fe801b3 : BitVec 64))
  | 4 => ((0x8e71ce4011884d96 : BitVec 64) ++ (0x83ff80000db36c05 : BitVec 64))
  | 5 => ((0x801080021ee6917 : BitVec 64) ++ (0x3fff76b60000006 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 63 P N 0
def w1 := inputObserved 63 P N 1
def w2 := inputObserved 63 P N 2
def w3 := inputObserved 63 P N 3
def w4 := inputObserved 63 P N 4
def w5 := inputObserved 63 P N 5
theorem s0 : Slice true R T 0xf0f0f0f0f0f0f0f 7 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B29.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0x5555555555555555 6 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B8.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xaaaaaaaaaaaaaaaa 7 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B59.low
def p2 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p3 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
theorem s3 : Slice true R T 0xff00ff00ff00ff00 8 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B42.low
def p4 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
theorem s4 : Slice true R T 0xff00ff00ff00ff 7 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B13.low
def p5 : Pool R T := prefixPool s4 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
theorem s5 : Slice true R T 0xffff0000ffff0000 7 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B37.low
def p6 : Pool R T := prefixPool s5 [] (by decide +kernel)
theorem s6 : Slice true R T 0xffffffff 8 :=
  slice_correct (ms := fixRows 32 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B25.low
def p7 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def w6 := combineObserved 1 w2 w4
def w7 := combineObserved 0 w0 w6
def w8 := combineObserved 1 w0 w2
def v0 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2), (usePool p3), (usePool p4), (usePool p5), (usePool p6), (usePool p7)] #[] ((((0x18400e478a2da8 : Nat) >>> (((h / 5 + (((0xe : Nat) >>> ((h % 5) * 1)) &&& 1)) % 18) * 3)) &&& 7))) (by decide +kernel)
def p8 : Pool R T := prefixPool s0 [(0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
theorem s7 : Slice true R T 0xffff0000ffff 7 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B18.low
def p9 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
theorem s8 : Slice true R T 0x2222222222222222 5 :=
  slice_correct (ms := fixRows 2 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B50.low
def p10 : Pool R T := prefixPool s8 [] (by decide +kernel)
def p11 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p12 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a, 0xccccc0c0ccccc0c0)] (by decide +kernel)
def p13 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p14 : Pool R T := prefixPool s4 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p15 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p16 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p17 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
theorem s9 : Slice true R T 0xffffffff00000000 7 :=
  slice_correct (ms := fixRows 0 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B33.low
def p18 : Pool R T := prefixPool s9 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
theorem s10 : Slice true R T 0xcccccccccccccccc 9 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B55.low
def p19 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
theorem s11 : Slice true R T 0xf0f0f0f00000000 5 :=
  slice_correct (ms := fixRows 4 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B30.low
def p20 : Pool R T := prefixPool s11 [(0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def w9 := combineObserved 2 w0 w2
def w10 := combineObserved 0 w1 w6
def v1 : Closed T 7 := closeState (raw := R) properPN 7 [w9, w0, w10, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p8), (usePool p9), (usePool p10), (joinPools p11 p12), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p6), (usePool p17), (usePool p18), (usePool p19), (usePool p11), (usePool p20)] #[] ((((((0x7c175d0b7a001a : Nat) <<< 64) ||| 0x690408690083072) >>> (((h / 10 + (((0x3404a303ee0 : Nat) >>> ((h % 10) * 5)) &&& 31)) % 30) * 4)) &&& 15))) (by decide +kernel)
def p21 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p22 : Pool R T := prefixPool s3 [] (by decide +kernel)
def p23 : Pool R T := prefixPool s4 [] (by decide +kernel)
def w11 := combineObserved 0 w0 w4
def w12 := combineObserved 1 w11 w2
def w13 := combineObserved 0 w12 w3
def v2 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w13, w12, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p21), (usePool p22), (usePool p23)] #[] ((((0x4200 : Nat) >>> ((h % 8) * 2)) &&& 3))) (by decide +kernel)
def p24 : Pool R T := prefixPool s10 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p25 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0), (2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
theorem s12 : Slice true R T 0x3333333333333333 6 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B6.low
def p26 : Pool R T := prefixPool s12 [(2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p27 : Pool R T := prefixPool s8 [(2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p28 : Pool R T := prefixPool s0 [(0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0), (2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
theorem s13 : Slice true R T 0xff00ff00000000 5 :=
  slice_correct (ms := fixRows 8 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B14.low
def p29 : Pool R T := prefixPool s13 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def w14 := combineObserved 2 w4 w5
def v3 : Closed T 7 := closeState (raw := R) properPN 7 [w14, w0, w10, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p24), (usePool p25), (usePool p17), (usePool p26), (usePool p27), (usePool p28), (usePool p20), (usePool p29), (usePool p9)] #[] ((((((((((0x322294000 : Nat) <<< 64) ||| 0x1330080051363) <<< 64) ||| 0x7001421030331232) <<< 64) ||| 0x5801034625520076) >>> (((h / 20 + (((((0x31e848984 : Nat) <<< 64) ||| 0x1018008860314c2) >>> ((h % 20) * 5)) &&& 31)) % 61) * 4)) &&& 15))) (by decide +kernel)
def p30 : Pool R T := prefixPool s7 [(3, 0xa0a0aaaaa0a0aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p31 : Pool R T := prefixPool s10 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p32 : Pool R T := prefixPool s0 [(3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa), (3, 0xa0a0aaaaa0a0aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p33 : Pool R T := prefixPool s12 [] (by decide +kernel)
def p34 : Pool R T := prefixPool s1 [(2, 0x4c4c44444c4c4444, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p35 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xa0a0aaaaa0a0aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p36 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa), (3, 0xa0a0aaaaa0a0aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p37 : Pool R T := prefixPool s5 [(3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa), (3, 0xa0a0aaaaa0a0aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p38 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa), (3, 0xa0a0aaaaa0a0aaaa, 0xcccccccccccccccc)] (by decide +kernel)
theorem s14 : Slice true R T 0xf0f00000f0f0000 5 :=
  slice_correct (ms := fixRows 4 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B31.low
def p39 : Pool R T := prefixPool s14 [] (by decide +kernel)
theorem s15 : Slice true R T 0x5500550055005500 5 :=
  slice_correct (ms := fixRows 1 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B9.low
def p40 : Pool R T := prefixPool s15 [] (by decide +kernel)
def w15 := combineObserved 3 w2 w4
def w16 := combineObserved 3 w15 w0
def w17 := combineObserved 3 w16 w1
def v4 : Closed T 7 := closeState (raw := R) properPN 7 [w17, w0, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p30), (usePool p31), (usePool p32), (usePool p33), (joinPools p34 p35), (usePool p36), (usePool p37), (usePool p38), (usePool p35), (usePool p1), (usePool p39), (usePool p40)] #[] ((((((((((0x12571550050870 : Nat) <<< 64) ||| 0x5608630029000307) <<< 64) ||| 0x576065467a797852) <<< 64) ||| 0x328052035a396b21) >>> (((h / 20 + (((((0x6e01800051eb34 : Nat) <<< 64) ||| 0xd71c20025cb080) >>> ((h % 20) * 6)) &&& 63)) % 62) * 4)) &&& 15))) (by decide +kernel)
def p41 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p42 : Pool R T := prefixPool s10 [] (by decide +kernel)
def p43 : Pool R T := prefixPool s2 [] (by decide +kernel)
def p44 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p45 : Pool R T := prefixPool s7 [] (by decide +kernel)
def p46 : Pool R T := prefixPool s6 [] (by decide +kernel)
def p47 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p48 : Pool R T := prefixPool s9 [] (by decide +kernel)
def p49 : Pool R T := prefixPool s11 [] (by decide +kernel)
def v5 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p41), (usePool p42), (usePool p43), (usePool p23), (usePool p1), (usePool p22), (usePool p44), (usePool p45), (usePool p6), (usePool p46), (usePool p47), (usePool p48), (usePool p40), (usePool p39), (usePool p49)] #[] ((((((((((((((((0x5870 : Nat) <<< 64) ||| 0x30400517700b031b) <<< 64) ||| 0xb1111a5a00110c01) <<< 64) ||| 0x701b190003bb010f) <<< 64) ||| 0xe0511d5050109b4c) <<< 64) ||| 0x72016300103012e0) <<< 64) ||| 0xf01b031173713615) >>> (((h / 33 + (((((((0x20135e1406003640 : Nat) <<< 64) ||| 0x5004106f2c214028) <<< 64) ||| 0x144082401001003) >>> ((h % 33) * 6)) &&& 63)) % 100) * 4)) &&& 15))) (by decide +kernel)
def p50 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p51 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
theorem s16 : Slice true R T 0x4444444444444444 5 :=
  slice_correct (ms := fixRows 1 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B48.low
def p52 : Pool R T := prefixPool s16 [] (by decide +kernel)
def p53 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p54 : Pool R T := prefixPool s2 [(3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
theorem s17 : Slice true R T 0x333300003333 5 :=
  slice_correct (ms := fixRows 18 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B3.low
def p55 : Pool R T := prefixPool s17 [] (by decide +kernel)
def w18 := combineObserved 0 w0 w2
def w19 := combineObserved 3 w18 w1
def v6 : Closed T 8 := closeState (raw := R) properPN 8 [w19, w0, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p1), (usePool p50), (usePool p0), (usePool p33), (usePool p51), (usePool p52), (usePool p53), (usePool p54), (usePool p55), (usePool p39), (usePool p49)] #[] ((((((((((((0x40 : Nat) <<< 64) ||| 0xa404429001203100) <<< 64) ||| 0x5610861002a06060) <<< 64) ||| 0x3232472126120554) <<< 64) ||| 0x4176250402670407) >>> (((h / 20 + (((((0xb0600300100048 : Nat) <<< 64) ||| 0x9680040008102000) >>> ((h % 20) * 6)) &&& 63)) % 66) * 4)) &&& 15))) (by decide +kernel)
def p56 : Pool R T := prefixPool s0 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p57 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p58 : Pool R T := prefixPool s10 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p59 : Pool R T := prefixPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p60 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a0, 0xff000000ff000000)] (by decide +kernel)
def p61 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p62 : Pool R T := prefixPool s6 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p63 : Pool R T := prefixPool s9 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p64 : Pool R T := prefixPool s2 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p65 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xff000000ff000000)] (by decide +kernel)
def p66 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p67 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p68 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w20 := combineObserved 0 w3 w4
def v7 : Closed T 8 := closeState (raw := R) properPN 8 [w18, w0, w1, w2, w20, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p56), (usePool p40), (usePool p57), (usePool p58), (usePool p55), (usePool p0), (joinPools p59 p60), (usePool p59), (usePool p23), (usePool p61), (usePool p22), (usePool p6), (usePool p45), (usePool p62), (usePool p63), (usePool p64), (usePool p43), (joinPools p59 p65), (usePool p50), (usePool p66), (usePool p67), (usePool p68)] #[] ((((((((((((((0x1002805 : Nat) <<< 64) ||| 0x2c20124af02c020) <<< 64) ||| 0x8a773440154ca65) <<< 64) ||| 0x2a290129990a0825) <<< 64) ||| 0x281946000000709a) <<< 64) ||| 0x2129002801c4f2) >>> (((h / 22 + (((((0x670c58 : Nat) <<< 64) ||| 0x4d6908936023024) >>> ((h % 22) * 4)) &&& 15)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p69 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p70 : Pool R T := prefixPool s3 [(2, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p71 : Pool R T := prefixPool s4 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p72 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p73 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p74 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p75 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p76 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p77 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf000f000f000f00, 0xffff0000ffff0000)] (by decide +kernel)
def p78 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p79 : Pool R T := prefixPool s9 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p80 : Pool R T := prefixPool s10 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p81 : Pool R T := prefixPool s7 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p82 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p83 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p84 : Pool R T := prefixPool s9 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w21 := combineObserved 3 w2 w3
def v8 : Closed T 8 := closeState (raw := R) properPN 8 [w21, w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p69), (usePool p43), (usePool p70), (joinPools p71 p72), (usePool p71), (usePool p73), (usePool p74), (usePool p75), (usePool p23), (usePool p22), (usePool p0), (usePool p76), (joinPools p71 p77), (usePool p78), (usePool p79), (usePool p80), (usePool p81), (usePool p82), (usePool p83), (usePool p84)] #[] ((((((((((((((0x326b : Nat) <<< 64) ||| 0x8cc8f519003a0015) <<< 64) ||| 0x1de938012388874a) <<< 64) ||| 0x1a051d2368200395) <<< 64) ||| 0x4991dc901c052915) <<< 64) ||| 0x13a480704ca39ca0) >>> (((h / 22 + (((((((0x1 : Nat) <<< 64) ||| 0x80b0d24940004005) <<< 64) ||| 0x6086446048040187) >>> ((h % 22) * 6)) &&& 63)) % 68) * 5)) &&& 31))) (by decide +kernel)
def p85 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p86 : Pool R T := prefixPool s10 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p87 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p88 : Pool R T := prefixPool s4 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p89 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p90 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p91 : Pool R T := prefixPool s9 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v9 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w8, w3, w4, w6, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p2), (usePool p76), (usePool p43), (usePool p85), (usePool p86), (usePool p10), (usePool p74), (usePool p87), (usePool p88), (usePool p89), (usePool p45), (usePool p6), (usePool p90), (usePool p91), (usePool p71), (usePool p75), (usePool p49), (usePool p78), (usePool p79)] #[v0] ((((((((((((((0x8100c33 : Nat) <<< 64) ||| 0x828612408280d2) <<< 64) ||| 0x12077304d42a4221) <<< 64) ||| 0x40b2b0e100802208) <<< 64) ||| 0x630053300840009c) <<< 64) ||| 0x233280010e27b051) >>> (((h / 24 + (((((((0x3020 : Nat) <<< 64) ||| 0xe02200c25d0684c) <<< 64) ||| 0xd0c124d040081) >>> ((h % 24) * 6)) &&& 63)) % 70) * 5)) &&& 31))) (by decide +kernel)
def p92 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p93 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p94 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p95 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p96 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p97 : Pool R T := prefixPool s10 [(1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p98 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p99 : Pool R T := prefixPool s4 [(1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p100 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p101 : Pool R T := prefixPool s7 [(1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p102 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p103 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p104 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p105 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def w22 := combineObserved 1 w2 w5
def v10 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w8, w3, w4, w5, w22]
  (fun h => chooseRoute #[(usePool p0), (usePool p92), (joinPools p93 p79), (usePool p79), (usePool p94), (joinPools p95 p79), (usePool p96), (usePool p97), (usePool p74), (usePool p98), (usePool p78), (usePool p99), (usePool p100), (usePool p101), (usePool p102), (usePool p46), (usePool p48), (joinPools p103 p79), (usePool p75), (joinPools p104 p79), (joinPools p105 p79)] #[] ((((((((((((0x3640544c752a806 : Nat) <<< 64) ||| 0xc00789e31b01350) <<< 64) ||| 0xa350d0a4aa0b185) <<< 64) ||| 0x50529e473cc3004b) <<< 64) ||| 0x70d06304021a8f2) >>> (((h / 22 + (((((0x1c118805d98e : Nat) <<< 64) ||| 0x280c4220c0508061) >>> ((h % 22) * 5)) &&& 31)) % 65) * 5)) &&& 31))) (by decide +kernel)
def p106 : Pool R T := prefixPool s2 [(2, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p107 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p108 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff000000ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p109 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff000000ff00, 0xfafafafafafafafa)] (by decide +kernel)
def p110 : Pool R T := prefixPool s0 [(2, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p111 : Pool R T := prefixPool s10 [(2, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p112 : Pool R T := prefixPool s6 [(2, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p113 : Pool R T := prefixPool s9 [(2, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def w23 := combineObserved 2 w3 w4
def v11 : Closed T 8 := closeState (raw := R) properPN 8 [w23, w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p76), (usePool p43), (usePool p106), (usePool p107), (usePool p74), (joinPools p71 p108), (usePool p0), (usePool p6), (joinPools p71 p109), (usePool p75), (usePool p78), (usePool p79), (usePool p110), (usePool p111), (usePool p39), (usePool p71), (usePool p22), (usePool p45), (usePool p112), (usePool p113)] #[] ((((((((((((0x340000229080f21 : Nat) <<< 64) ||| 0x9c883880a4807028) <<< 64) ||| 0x94c02d268046903d) <<< 64) ||| 0x24980004800e0018) <<< 64) ||| 0x99c4001da358820) >>> (((h / 21 + (((((0xb304601042 : Nat) <<< 64) ||| 0x89f0010188201a0a) >>> ((h % 21) * 5)) &&& 31)) % 63) * 5)) &&& 31))) (by decide +kernel)
def p114 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p115 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p116 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p117 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p118 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p119 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xfafafafafafafafa)] (by decide +kernel)
def p120 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xfafafafafafafafa)] (by decide +kernel)
def p121 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p122 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p123 : Pool R T := prefixPool s2 [(2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p124 : Pool R T := prefixPool s0 [(2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p125 : Pool R T := prefixPool s10 [(2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p126 : Pool R T := prefixPool s7 [(2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p127 : Pool R T := prefixPool s5 [(2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def w24 := combineObserved 2 w3 w5
def v12 : Closed T 8 := closeState (raw := R) properPN 8 [w24, w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p79), (joinPools p114 p79), (joinPools p115 p79), (usePool p116), (usePool p74), (joinPools p117 p79), (joinPools p118 p79), (usePool p48), (joinPools p119 p79), (joinPools p120 p79), (usePool p78), (usePool p75), (joinPools p121 p79), (joinPools p122 p79), (usePool p123), (usePool p124), (usePool p125), (usePool p49), (usePool p71), (usePool p22), (usePool p126), (usePool p127), (usePool p46)] #[] ((((((((((((((0x19ac6e : Nat) <<< 64) ||| 0x589f259d60501e0b) <<< 64) ||| 0x14060009392d105) <<< 64) ||| 0x804181c71a8cb050) <<< 64) ||| 0xa02eaa400a06811) <<< 64) ||| 0x5bc157415301d20) >>> (((h / 23 + (((((((0x140 : Nat) <<< 64) ||| 0x80005c173c14c210) <<< 64) ||| 0x154a140001040000) >>> ((h % 23) * 6)) &&& 63)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p128 : Pool R T := prefixPool s2 [(1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p129 : Pool R T := prefixPool s0 [(1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p130 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xaaaaaaaaaaaaaaaa, 0xffffffffffff0000)] (by decide +kernel)
def p131 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaaaaaaaaaa, 0xffffffffffff0000)] (by decide +kernel)
def p132 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p133 : Pool R T := prefixPool s10 [(1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p134 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xffffffffffff0000)] (by decide +kernel)
def p135 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xffffffffffff0000)] (by decide +kernel)
def p136 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffffffff0000)] (by decide +kernel)
def p137 : Pool R T := prefixPool s4 [(1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p138 : Pool R T := prefixPool s3 [(1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p139 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xfafafafafafafafa, 0xffffffffffff0000)] (by decide +kernel)
def p140 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xfafafafafafafafa, 0xffffffffffff0000)] (by decide +kernel)
def p141 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xffffffffffff0000)] (by decide +kernel)
def w25 := combineObserved 1 w4 w5
def v13 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w8, w3, w4, w5, w25]
  (fun h => chooseRoute #[(usePool p128), (usePool p129), (usePool p79), (usePool p78), (joinPools p130 p79), (joinPools p131 p79), (usePool p132), (usePool p133), (joinPools p134 p79), (usePool p74), (usePool p39), (usePool p76), (joinPools p135 p79), (joinPools p136 p79), (usePool p137), (usePool p138), (usePool p6), (usePool p46), (usePool p48), (joinPools p139 p79), (joinPools p140 p79), (joinPools p141 p79), (usePool p75)] #[] ((((((((((((((0x130d8e1be5400a00 : Nat) <<< 64) ||| 0x91860108c010a232) <<< 64) ||| 0x8502502867c48230) <<< 64) ||| 0x2658e723c123009) <<< 64) ||| 0x75000c018240b285) <<< 64) ||| 0x214c675b4064d862) >>> (((h / 26 + (((((0xd31c0d021577982 : Nat) <<< 64) ||| 0x190003252b40800) >>> ((h % 26) * 5)) &&& 31)) % 77) * 5)) &&& 31))) (by decide +kernel)
def p142 : Pool R T := prefixPool s0 [(1, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p143 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p144 : Pool R T := prefixPool s2 [(1, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p145 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p146 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
theorem s18 : Slice true R T 0xffff000000000000 5 :=
  slice_correct (ms := fixRows 0 48) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B35.low
def p147 : Pool R T := prefixPool s18 [] (by decide +kernel)
def p148 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p149 : Pool R T := prefixPool s4 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p150 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p151 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p152 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w26 := combineObserved 1 w9 w4
def v14 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w26, w5]
  (fun h => chooseRoute #[(usePool p142), (usePool p143), (usePool p144), (usePool p1), (usePool p145), (usePool p40), (usePool p16), (usePool p6), (usePool p45), (usePool p146), (usePool p147), (usePool p0), (usePool p43), (usePool p148), (usePool p39), (usePool p149), (usePool p150), (usePool p151), (usePool p152)] #[] ((((((((((((0x92c204 : Nat) <<< 64) ||| 0x8423590c0384068b) <<< 64) ||| 0x40178c4669846301) <<< 64) ||| 0x8334951700d00a44) <<< 64) ||| 0x31918058067804a8) >>> (((h / 18 + (((((0xb496c470d00 : Nat) <<< 64) ||| 0xb184006144540000) >>> ((h % 18) * 6)) &&& 63)) % 56) * 5)) &&& 31))) (by decide +kernel)
def p153 : Pool R T := prefixPool s0 [(3, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p154 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p155 : Pool R T := prefixPool s2 [(3, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p156 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
def p157 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p158 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffff0000ffff0000)] (by decide +kernel)
theorem s19 : Slice true R T 0xf0f000000000000 4 :=
  slice_correct (ms := fixRows 4 48) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B26.low
def p159 : Pool R T := prefixPool s19 [] (by decide +kernel)
theorem s20 : Slice true R T 0xf0f0f0f0f0f0f0f0 5 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B46.low
def p160 : Pool R T := prefixPool s20 [] (by decide +kernel)
def w27 := combineObserved 3 w9 w4
def v15 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w27, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p153), (usePool p154), (usePool p155), (usePool p6), (usePool p1), (usePool p16), (usePool p156), (usePool p40), (usePool p45), (usePool p157), (usePool p158), (usePool p159), (usePool p0), (usePool p43), (usePool p148), (usePool p160), (usePool p149), (usePool p150), (usePool p151), (usePool p152)] #[] ((((((((((((0x21c12b085589a13 : Nat) <<< 64) ||| 0x3251100217340950) <<< 64) ||| 0xc200826020147810) <<< 64) ||| 0xf000200a1a09100) <<< 64) ||| 0xc034130312280086) >>> (((h / 18 + (((((0x8 : Nat) <<< 64) ||| 0xfb70030014b1517) >>> ((h % 18) * 4)) &&& 15)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p161 : Pool R T := prefixPool s0 [(1, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p162 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p163 : Pool R T := prefixPool s2 [(1, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p164 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p165 : Pool R T := prefixPool s13 [] (by decide +kernel)
def p166 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xffffffff0a0a0a0a)] (by decide +kernel)
def p167 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xffff0000ffff0000, 0xffffffff0a0a0a0a)] (by decide +kernel)
def p168 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xffff0000ffff0000, 0xffffffff0a0a0a0a)] (by decide +kernel)
def w28 := combineObserved 1 w9 w5
def v16 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w5, w28]
  (fun h => chooseRoute #[(usePool p161), (usePool p162), (usePool p163), (usePool p1), (usePool p164), (usePool p165), (usePool p147), (usePool p159), (usePool p151), (usePool p48), (usePool p152), (usePool p46), (usePool p47), (usePool p43), (usePool p148), (usePool p0), (joinPools p166 p152), (usePool p150), (joinPools p167 p152), (joinPools p168 p152)] #[] ((((((((((((0x14204c115 : Nat) <<< 64) ||| 0x394840028410e54a) <<< 64) ||| 0xa0e3002c7a90b030) <<< 64) ||| 0x2c0c5081224a0b46) <<< 64) ||| 0xa0a86a00c0311108) >>> (((h / 20 + (((((0x9300100804247 : Nat) <<< 64) ||| 0x70c6040106241006) >>> ((h % 20) * 6)) &&& 63)) % 59) * 5)) &&& 31))) (by decide +kernel)
def p169 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p170 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p171 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf000f000f000f00, 0xffff0000ffff0000)] (by decide +kernel)
def v17 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w21, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p23), (usePool p1), (usePool p22), (usePool p150), (usePool p44), (usePool p75), (usePool p43), (usePool p0), (usePool p169), (usePool p80), (usePool p69), (usePool p149), (usePool p81), (usePool p82), (usePool p83), (usePool p84), (joinPools p149 p170), (usePool p148), (usePool p16), (joinPools p149 p171), (usePool p151), (usePool p152)] #[] ((((((((((((((0x16302841 : Nat) <<< 64) ||| 0x59c6442ce390c700) <<< 64) ||| 0x87261d607bda619) <<< 64) ||| 0x18e5d26da9ce9444) <<< 64) ||| 0x74180c35a00500a2) <<< 64) ||| 0x50404941c00121c6) >>> (((h / 23 + (((((((0x90 : Nat) <<< 64) ||| 0x780530b628000104) <<< 64) ||| 0x3187209004000440) >>> ((h % 23) * 6)) &&& 63)) % 71) * 5)) &&& 31))) (by decide +kernel)
def v18 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w6, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p19), (usePool p86), (usePool p2), (usePool p88), (usePool p89), (usePool p16), (usePool p6), (usePool p45), (usePool p160), (usePool p1), (usePool p43), (usePool p90), (usePool p91), (usePool p148), (usePool p149), (usePool p150), (usePool p49), (usePool p151), (usePool p152)] #[v1] ((((((((((((((0x49c1000c4 : Nat) <<< 64) ||| 0x38200380aa000a13) <<< 64) ||| 0x3cc4549a85ad8718) <<< 64) ||| 0x50e0382a598019c5) <<< 64) ||| 0x2001cd3300060341) <<< 64) ||| 0x43198100a07118e1) >>> (((h / 23 + (((((((0x230 : Nat) <<< 64) ||| 0xb60d84184d0c700) <<< 64) ||| 0x514504018e080) >>> ((h % 23) * 6)) &&& 63)) % 71) * 5)) &&& 31))) (by decide +kernel)
def p172 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p173 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p174 : Pool R T := prefixPool s10 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p175 : Pool R T := prefixPool s4 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p176 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p177 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p178 : Pool R T := prefixPool s9 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p179 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v19 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p45), (usePool p1), (usePool p6), (usePool p43), (usePool p172), (usePool p0), (usePool p173), (usePool p174), (usePool p175), (usePool p176), (usePool p39), (usePool p157), (usePool p177), (usePool p178), (usePool p148), (usePool p16), (usePool p149), (usePool p150), (usePool p151), (usePool p152), (usePool p179)] #[] ((((((((((((((0x3152c : Nat) <<< 64) ||| 0x280ab290e24c0c07) <<< 64) ||| 0x8623120002028e19) <<< 64) ||| 0x4c312c4b78113051) <<< 64) ||| 0xa69194684573134a) <<< 64) ||| 0x10854260e402b8e3) >>> (((h / 22 + (((((0x10c4008004305 : Nat) <<< 64) ||| 0x7e123083004582) >>> ((h % 22) * 6)) &&& 63)) % 68) * 5)) &&& 31))) (by decide +kernel)
def p180 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p181 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p182 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p183 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p184 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p185 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def v20 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w5, w22]
  (fun h => chooseRoute #[(usePool p0), (usePool p180), (usePool p97), (usePool p92), (usePool p99), (usePool p100), (usePool p101), (usePool p102), (usePool p46), (usePool p48), (usePool p152), (usePool p151), (usePool p47), (usePool p78), (usePool p1), (joinPools p181 p152), (joinPools p182 p152), (usePool p148), (joinPools p183 p152), (usePool p150), (joinPools p184 p152), (joinPools p185 p152)] #[] ((((((((((((((0x53 : Nat) <<< 64) ||| 0x5bca8504d00114a5) <<< 64) ||| 0xb0e050d6850a2b2b) <<< 64) ||| 0x81053c080864a01c) <<< 64) ||| 0x11a2d804a96d4cda) <<< 64) ||| 0x12012008100aa0c0) >>> (((h / 22 + (((((0x1a547443000c : Nat) <<< 64) ||| 0xc00d357828308409) >>> ((h % 22) * 5)) &&& 31)) % 66) * 5)) &&& 31))) (by decide +kernel)
def p186 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p187 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xff000000ff000000)] (by decide +kernel)
def p188 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a, 0xff000000ff000000)] (by decide +kernel)
def p189 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xff000000ff000000)] (by decide +kernel)
def p190 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000)] (by decide +kernel)
def v21 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w20, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p56), (usePool p186), (usePool p58), (usePool p64), (usePool p75), (usePool p23), (usePool p149), (joinPools p149 p187), (joinPools p149 p188), (usePool p150), (usePool p22), (usePool p45), (usePool p6), (usePool p62), (usePool p63), (usePool p43), (joinPools p149 p189), (usePool p148), (usePool p0), (joinPools p149 p190), (usePool p16), (usePool p39), (usePool p44), (usePool p151), (usePool p152)] #[] ((((((((((((0xe7b564498207 : Nat) <<< 64) ||| 0x1986c28078a068b8) <<< 64) ||| 0x8c02bcebbcb09024) <<< 64) ||| 0x25a00c96820c9a6a) <<< 64) ||| 0x8a51524a001836) >>> (((h / 20 + (((((0x2005862c0 : Nat) <<< 64) ||| 0x1614844842901b28) >>> ((h % 20) * 5)) &&& 31)) % 62) * 5)) &&& 31))) (by decide +kernel)
def p191 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff000000ff00, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p192 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff000000ff00, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p193 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff000000ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p194 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p195 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff000000ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v22 : Closed T 8 := closeState (raw := R) properPN 8 [w23, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p16), (joinPools p149 p191), (joinPools p149 p192), (usePool p43), (joinPools p149 p193), (usePool p194), (usePool p148), (joinPools p149 p195), (usePool p0), (usePool p40), (usePool p150), (usePool p44), (usePool p151), (usePool p152), (usePool p110), (usePool p61), (usePool p111), (usePool p106), (usePool p22), (usePool p112), (usePool p113), (usePool p149)] #[] ((((((((((((((0x15 : Nat) <<< 64) ||| 0x2168006314277) <<< 64) ||| 0x88060224c32e940d) <<< 64) ||| 0x9640394168022749) <<< 64) ||| 0xf158563980350016) <<< 64) ||| 0x348173848e100220) >>> (((h / 20 + (((((0xe8000412724dd0 : Nat) <<< 64) ||| 0x80c000004c0020c0) >>> ((h % 20) * 6)) &&& 63)) % 65) * 5)) &&& 31))) (by decide +kernel)
def p196 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p197 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p198 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p199 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p200 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p201 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p202 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p203 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p204 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def v23 : Closed T 8 := closeState (raw := R) properPN 8 [w24, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (usePool p152), (joinPools p196 p152), (joinPools p197 p152), (joinPools p198 p152), (joinPools p199 p152), (usePool p200), (usePool p148), (joinPools p201 p152), (joinPools p202 p152), (usePool p151), (usePool p47), (joinPools p203 p152), (joinPools p204 p152), (usePool p150), (usePool p44), (usePool p124), (usePool p125), (usePool p123), (usePool p22), (usePool p126), (usePool p127), (usePool p46), (usePool p149)] #[] ((((((((((((((0x402000aa0 : Nat) <<< 64) ||| 0x1ac1702a1080300) <<< 64) ||| 0x16ca9b9e7701c822) <<< 64) ||| 0x54174ce188466502) <<< 64) ||| 0xcc942329186a0396) <<< 64) ||| 0x608286150000b4d7) >>> (((h / 23 + (((((((0x10 : Nat) <<< 64) ||| 0x25cd381110049d4) <<< 64) ||| 0x90481c0a0e082040) >>> ((h % 23) * 6)) &&& 63)) % 71) * 5)) &&& 31))) (by decide +kernel)
def p205 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p206 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a, 0xffffffffffff0000)] (by decide +kernel)
def p207 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffffffffff0000)] (by decide +kernel)
def p208 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xaaaaaaaaaaaaaaaa, 0xffffffffffff0000)] (by decide +kernel)
def p209 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaaaaaaaaaa, 0xffffffffffff0000)] (by decide +kernel)
def p210 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xffffffffffff0000)] (by decide +kernel)
def p211 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xffffffffffff0000)] (by decide +kernel)
def p212 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffffffff0000)] (by decide +kernel)
def p213 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xffffffffffff0000)] (by decide +kernel)
def v24 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w5, w25]
  (fun h => chooseRoute #[(usePool p129), (usePool p205), (usePool p133), (usePool p128), (usePool p137), (usePool p138), (usePool p16), (usePool p6), (usePool p46), (usePool p48), (usePool p152), (usePool p151), (joinPools p206 p152), (joinPools p207 p152), (joinPools p208 p152), (joinPools p209 p152), (joinPools p210 p152), (usePool p148), (usePool p39), (joinPools p211 p152), (joinPools p212 p152), (joinPools p213 p152), (usePool p150), (usePool p47), (usePool p49)] #[] ((((((((((((((((0x7e04a1816 : Nat) <<< 64) ||| 0x82a22c0020c1ad4a) <<< 64) ||| 0x95674ba88d32c0aa) <<< 64) ||| 0x5acb49da60062a02) <<< 64) ||| 0x811080002854e081) <<< 64) ||| 0x203294a08c814082) <<< 64) ||| 0x99a8e90ac2b58140) >>> (((h / 28 + (((((((0x1 : Nat) <<< 64) ||| 0x42284203182308c8) <<< 64) ||| 0x709c80d082214921) >>> ((h % 28) * 5)) &&& 31)) % 84) * 5)) &&& 31))) (by decide +kernel)
def p214 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xffff0000, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p215 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xffff0000, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p216 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xffff0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p217 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xffff0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p218 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p219 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xffff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p220 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xffff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p221 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xffff0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p222 : Pool R T := prefixPool s0 [(2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p223 : Pool R T := prefixPool s10 [(2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p224 : Pool R T := prefixPool s2 [(2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p225 : Pool R T := prefixPool s4 [(2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p226 : Pool R T := prefixPool s3 [(2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def v25 : Closed T 8 := closeState (raw := R) properPN 8 [w14, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (usePool p152), (joinPools p214 p152), (joinPools p215 p152), (joinPools p216 p152), (joinPools p217 p152), (usePool p218), (usePool p148), (joinPools p219 p152), (joinPools p220 p152), (usePool p150), (joinPools p221 p152), (usePool p151), (usePool p47), (usePool p39), (usePool p222), (usePool p223), (usePool p224), (usePool p78), (usePool p225), (usePool p226), (usePool p45), (usePool p6), (usePool p46), (usePool p49), (usePool p157)] #[] ((((((((((((((0x2f198140 : Nat) <<< 64) ||| 0x3040135b07580110) <<< 64) ||| 0xa2c36402932a4111) <<< 64) ||| 0x98c03874a8186800) <<< 64) ||| 0xa6a99e7001e11302) <<< 64) ||| 0x60802163724bce80) >>> (((h / 21 + (((((0x400004a0008442c : Nat) <<< 64) ||| 0x31400401c100308b) >>> ((h % 21) * 6)) &&& 63)) % 72) * 5)) &&& 31))) (by decide +kernel)
def p227 : Pool R T := prefixPool s3 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p228 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0x5050505050505050, 0xff00ff00ff00ff00)] (by decide +kernel)
def p229 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0x5050505050505050, 0xff00ff00ff00ff00)] (by decide +kernel)
def w29 := combineObserved 3 w0 w2
def w30 := combineObserved 3 w29 w3
def v26 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w30, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p43), (usePool p227), (usePool p228), (usePool p0), (usePool p229), (usePool p23), (usePool p39), (usePool p49)] #[] ((((((((((0xa : Nat) <<< 64) ||| 0xe28a26180986000) <<< 64) ||| 0x20007eb6908c2a9) <<< 64) ||| 0x702010a135694f2) >>> (((h / 20 + (((((0xd1a6 : Nat) <<< 64) ||| 0x210e21102e56705) >>> ((h % 20) * 4)) &&& 15)) % 66) * 3)) &&& 7))) (by decide +kernel)
def p230 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p231 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p232 : Pool R T := prefixPool s10 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p233 : Pool R T := prefixPool s4 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p234 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p235 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p236 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xaa00aa00aa00aa00, 0xf0f00000f0f00000)] (by decide +kernel)
def p237 : Pool R T := prefixPool s2 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p238 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xaa00aa00aa00aa00, 0xffff0000ffff0000)] (by decide +kernel)
def p239 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p240 : Pool R T := prefixPool s9 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p241 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p242 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p243 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p244 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p245 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p246 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def w31 := combineObserved 0 w0 w3
def w32 := combineObserved 0 w2 w4
def v27 : Closed T 8 := closeState (raw := R) properPN 8 [w31, w0, w1, w32, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p230), (usePool p231), (usePool p232), (joinPools p233 p234), (usePool p233), (usePool p0), (usePool p235), (joinPools p233 p236), (usePool p23), (usePool p237), (usePool p6), (joinPools p233 p238), (usePool p239), (usePool p240), (usePool p43), (usePool p1), (usePool p241), (usePool p242), (usePool p22), (usePool p243), (usePool p244), (usePool p165), (usePool p245), (usePool p246)] #[] ((((((((((((((((0x3040 : Nat) <<< 64) ||| 0xa900055366c20026) <<< 64) ||| 0x1102002280882c76) <<< 64) ||| 0x80d0022eb28000a0) <<< 64) ||| 0xb63501501a52000) <<< 64) ||| 0x6300c2780468102) <<< 64) ||| 0xc345c53240388105) >>> (((h / 26 + (((((((0x258000003b00a0 : Nat) <<< 64) ||| 0x8380141c29e44b00) <<< 64) ||| 0x209860008302) >>> ((h % 26) * 7)) &&& 127)) % 80) * 5)) &&& 31))) (by decide +kernel)
def p247 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xf0f00000f0f0000, 0xaa00aa00aa00aa00)] (by decide +kernel)
def p248 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xf0f00000f0f0000, 0xaa00aa00aa00aa00)] (by decide +kernel)
def p249 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p250 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p251 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p252 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xaa00aa00aa00aa00, 0xffff0000ffff0000)] (by decide +kernel)
def p253 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p254 : Pool R T := prefixPool s13 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v28 : Closed T 8 := closeState (raw := R) properPN 8 [w15, w31, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p23), (usePool p175), (joinPools p175 p247), (joinPools p175 p248), (usePool p243), (usePool p43), (usePool p1), (usePool p249), (usePool p241), (usePool p242), (usePool p176), (usePool p22), (usePool p235), (usePool p244), (usePool p245), (usePool p174), (joinPools p175 p250), (usePool p0), (joinPools p175 p251), (usePool p172), (usePool p6), (joinPools p175 p252), (usePool p177), (usePool p178), (usePool p253), (usePool p254)] #[] ((((((((((((((((0x1d4 : Nat) <<< 64) ||| 0x1581b74a8e000ac1) <<< 64) ||| 0x630210b8273c00ab) <<< 64) ||| 0xa831a1c2a1e01560) <<< 64) ||| 0x16022502280126a9) <<< 64) ||| 0xe8481d45594a2926) <<< 64) ||| 0xb0d00f3ab23ac4c1) >>> (((h / 26 + (((((((0x24e00000803c2 : Nat) <<< 64) ||| 0x8e151a0828548003) <<< 64) ||| 0x840b000030a10405) >>> ((h % 26) * 7)) &&& 127)) % 79) * 5)) &&& 31))) (by decide +kernel)
def p255 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p256 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p257 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xfafaf0f0fafaf0f0)] (by decide +kernel)
def p258 : Pool R T := prefixPool s5 [(1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p259 : Pool R T := prefixPool s2 [(1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p260 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v29 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w12, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p255), (usePool p1), (usePool p256), (usePool p2), (usePool p6), (joinPools p257 p258), (usePool p0), (usePool p258), (usePool p21), (usePool p259), (usePool p45), (usePool p260), (usePool p42), (usePool p160), (usePool p76), (usePool p23), (usePool p22), (usePool p43), (usePool p46), (usePool p48), (usePool p159)] #[v2] ((((((((((((((((((((0x15051 : Nat) <<< 64) ||| 0x1400200039c13508) <<< 64) ||| 0xb1012459da8a3c0) <<< 64) ||| 0x8d14c2217348040) <<< 64) ||| 0x89e50085405a00d0) <<< 64) ||| 0x210d580a01000700) <<< 64) ||| 0xe000000a401100) <<< 64) ||| 0x2022800381684010) <<< 64) ||| 0xd4bd550014343006) >>> (((h / 36 + (((((((((0x1d5780 : Nat) <<< 64) ||| 0x2c02090c32001941) <<< 64) ||| 0xd30930060a514518) <<< 64) ||| 0x1005001049000020) >>> ((h % 36) * 6)) &&& 63)) % 108) * 5)) &&& 31))) (by decide +kernel)
def p261 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa0000, 0xffffffff00000000)] (by decide +kernel)
def p262 : Pool R T := prefixPool s2 [(1, 0xaaaa0000aaaa0000, 0xffffffff00000000)] (by decide +kernel)
def p263 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa0000, 0xffffffff00000000)] (by decide +kernel)
def p264 : Pool R T := prefixPool s5 [(1, 0xaaaa0000aaaa0000, 0xffffffff00000000)] (by decide +kernel)
def p265 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def w33 := combineObserved 1 w11 w5
def v30 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w4, w33]
  (fun h => chooseRoute #[(usePool p261), (usePool p1), (usePool p262), (usePool p263), (usePool p45), (usePool p264), (usePool p48), (usePool p265), (usePool p49), (usePool p165)] #[] ((((((((((0x23397415066020 : Nat) <<< 64) ||| 0x600331576052368) <<< 64) ||| 0x125000600604604) <<< 64) ||| 0x4600030060000) >>> (((h / 21 + (((((0x486891903 : Nat) <<< 64) ||| 0x300003180a008000) >>> ((h % 21) * 5)) &&& 31)) % 62) * 4)) &&& 15))) (by decide +kernel)
def p266 : Pool R T := prefixPool s5 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p267 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p268 : Pool R T := prefixPool s10 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p269 : Pool R T := prefixPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p270 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa0000, 0xf000f000f000f000)] (by decide +kernel)
def p271 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (2, 0xaaaa0000aaaa0000, 0xf000f000f000f000)] (by decide +kernel)
def p272 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p273 : Pool R T := prefixPool s2 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p274 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p275 : Pool R T := prefixPool s7 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p276 : Pool R T := prefixPool s9 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p277 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def p278 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p279 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf000f000f000f000, 0xffff0000ffff0000)] (by decide +kernel)
def p280 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def w34 := combineObserved 0 w2 w3
def v31 : Closed T 8 := closeState (raw := R) properPN 8 [w11, w0, w1, w34, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p266), (usePool p267), (usePool p268), (usePool p0), (usePool p256), (joinPools p269 p270), (joinPools p269 p271), (usePool p272), (usePool p22), (usePool p273), (usePool p274), (usePool p49), (usePool p275), (usePool p276), (usePool p43), (joinPools p269 p277), (usePool p278), (usePool p6), (joinPools p269 p279), (usePool p265), (usePool p280)] #[] ((((((((((((((0x3a4006008a20008 : Nat) <<< 64) ||| 0x10e8d828e4028077) <<< 64) ||| 0x1c00000544800004) <<< 64) ||| 0xc243c4e368213000) <<< 64) ||| 0x6784852c4805846) <<< 64) ||| 0x7418810242190064) >>> (((h / 21 + (((((0x2e9644018410010 : Nat) <<< 64) ||| 0x31800410030420c1) >>> ((h % 21) * 6)) &&& 63)) % 76) * 5)) &&& 31))) (by decide +kernel)
def p281 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf000f000f000f00, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p282 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf000f000f000f00, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p283 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p284 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p285 : Pool R T := prefixPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf000f000f000f00, 0xffff0000ffff0000)] (by decide +kernel)
def v32 : Closed T 8 := closeState (raw := R) properPN 8 [w21, w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p23), (usePool p269), (joinPools p269 p281), (joinPools p269 p282), (usePool p43), (joinPools p269 p283), (usePool p284), (usePool p278), (usePool p272), (usePool p256), (usePool p6), (joinPools p269 p285), (usePool p265), (usePool p280), (usePool p82), (usePool p80), (usePool p0), (usePool p160), (usePool p81), (usePool p22), (usePool p69), (usePool p83), (usePool p165), (usePool p84)] #[] ((((((((((((((0x5076ba00c08277 : Nat) <<< 64) ||| 0x141c467b5c83) <<< 64) ||| 0x64d31a0e706882c) <<< 64) ||| 0x2603c413a128acd) <<< 64) ||| 0x525d2ae8a07504d8) <<< 64) ||| 0x802a420c401000) >>> (((h / 24 + (((((((0x4d0 : Nat) <<< 64) ||| 0xe301ba01800c52c) <<< 64) ||| 0x70040001441a410c) >>> ((h % 24) * 6)) &&& 63)) % 75) * 5)) &&& 31))) (by decide +kernel)
def p286 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p287 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xaaaa0000aaaa0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p288 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xaaaa0000aaaa0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p289 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p290 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p291 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xff00ff00ff00ff00, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p292 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p293 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def v33 : Closed T 8 := closeState (raw := R) properPN 8 [w11, w0, w1, w2, w3, w4, w5, w22]
  (fun h => chooseRoute #[(usePool p102), (usePool p286), (usePool p97), (usePool p0), (usePool p160), (usePool p101), (usePool p99), (usePool p100), (usePool p92), (usePool p46), (usePool p48), (usePool p280), (usePool p265), (joinPools p287 p280), (joinPools p288 p280), (joinPools p289 p280), (joinPools p290 p280), (usePool p278), (joinPools p291 p280), (usePool p272), (joinPools p292 p280), (joinPools p293 p280)] #[] ((((((((((((((0x2c8542623191 : Nat) <<< 64) ||| 0x9bc2b3822d431805) <<< 64) ||| 0x89eb59dcba2ead02) <<< 64) ||| 0x9200011252c60721) <<< 64) ||| 0x20a082b5a41000c0) <<< 64) ||| 0x16194c02d8b54d45) >>> (((h / 24 + (((((((0x69 : Nat) <<< 64) ||| 0x8c10214500824108) <<< 64) ||| 0x7200011029142149) >>> ((h % 24) * 6)) &&& 63)) % 74) * 5)) &&& 31))) (by decide +kernel)
def p294 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p295 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p296 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p297 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p298 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (2, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p299 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p300 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p301 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p302 : Pool R T := prefixPool s5 [(2, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p303 : Pool R T := prefixPool s10 [(2, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p304 : Pool R T := prefixPool s4 [(2, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p305 : Pool R T := prefixPool s3 [(2, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p306 : Pool R T := prefixPool s2 [(2, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def w35 := combineObserved 2 w2 w5
def v34 : Closed T 8 := closeState (raw := R) properPN 8 [w35, w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (usePool p280), (joinPools p294 p280), (joinPools p295 p280), (joinPools p296 p280), (joinPools p297 p280), (usePool p298), (usePool p278), (usePool p265), (usePool p272), (joinPools p299 p280), (joinPools p300 p280), (joinPools p301 p280), (usePool p302), (usePool p303), (usePool p0), (usePool p256), (usePool p304), (usePool p305), (usePool p306), (usePool p46)] #[] ((((((((((((((0x1121c00 : Nat) <<< 64) ||| 0x90021850400a4133) <<< 64) ||| 0x190008000080682a) <<< 64) ||| 0xa14684479190d41a) <<< 64) ||| 0x899a101084085840) <<< 64) ||| 0xe181808bd00305e0) >>> (((h / 22 + (((((0x2144305604a0001c : Nat) <<< 64) ||| 0x1461850000c3003) >>> ((h % 22) * 6)) &&& 63)) % 70) * 5)) &&& 31))) (by decide +kernel)
def p307 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p308 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p309 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p310 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p311 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p312 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p313 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p314 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p315 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def v35 : Closed T 8 := closeState (raw := R) properPN 8 [w24, w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (usePool p280), (joinPools p307 p280), (joinPools p308 p280), (joinPools p309 p280), (joinPools p310 p280), (usePool p311), (usePool p278), (joinPools p312 p280), (joinPools p313 p280), (usePool p265), (usePool p272), (joinPools p314 p280), (joinPools p315 p280), (usePool p127), (usePool p125), (usePool p124), (usePool p159), (usePool p126), (usePool p22), (usePool p123), (usePool p46), (usePool p269)] #[] ((((((((((((((0xc152a41 : Nat) <<< 64) ||| 0x636c0018005006e5) <<< 64) ||| 0x42f5800f32c0532) <<< 64) ||| 0xc2b7016218635480) <<< 64) ||| 0x2a3a0440cc140517) <<< 64) ||| 0x351c10aeb382d61) >>> (((h / 23 + (((((0x820bcdf0116 : Nat) <<< 64) ||| 0xa7000a11acb708e1) >>> ((h % 23) * 5)) &&& 31)) % 71) * 5)) &&& 31))) (by decide +kernel)
def p316 : Pool R T := prefixPool s0 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p317 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p318 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p319 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def w36 := combineObserved 1 w0 w4
def w37 := combineObserved 3 w2 w36
def v36 : Closed T 8 := closeState (raw := R) properPN 8 [w37, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p43), (usePool p316), (usePool p317), (usePool p42), (usePool p6), (usePool p23), (usePool p39), (usePool p22), (usePool p318), (usePool p46), (usePool p319), (usePool p48), (usePool p147)] #[] ((((((((((((((((0x5a35038b0030b429 : Nat) <<< 64) ||| 0x921003595117313) <<< 64) ||| 0x53d75135b355733) <<< 64) ||| 0x59913b31db2956d) <<< 64) ||| 0x3b3b590033112a38) <<< 64) ||| 0x5b350c390515309b) <<< 64) ||| 0x3600c0553145051) >>> (((h / 36 + (((((((0xb2b279a800280 : Nat) <<< 64) ||| 0xa10c2eaf5c26044) <<< 64) ||| 0x9180230988004c00) >>> ((h % 36) * 5)) &&& 31)) % 112) * 4)) &&& 15))) (by decide +kernel)
def p320 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p321 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p322 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa)] (by decide +kernel)
def w38 := combineObserved 0 w3 w36
def v37 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w38, w4, w5]
  (fun h => chooseRoute #[(usePool p320), (usePool p43), (usePool p321), (usePool p6), (usePool p322), (usePool p23), (usePool p147)] #[] ((((((((0x83000230812280 : Nat) <<< 64) ||| 0x1da0021d0f420) <<< 64) ||| 0x6b1c0214580038d8) >>> (((h / 20 + (((((0x1009 : Nat) <<< 64) ||| 0xaf0013880b036421) >>> ((h % 20) * 4)) &&& 15)) % 63) * 3)) &&& 7))) (by decide +kernel)
def p323 : Pool R T := prefixPool s7 [(3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p324 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p325 : Pool R T := prefixPool s2 [(3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p326 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p327 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
theorem s21 : Slice true R T 0xff0000 4 :=
  slice_correct (ms := fixRows 40 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p328 : Pool R T := prefixPool s21 [] (by decide +kernel)
def w39 := combineObserved 2 w0 w4
def w40 := combineObserved 3 w39 w1
def v38 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w40, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p323), (usePool p324), (usePool p1), (usePool p325), (usePool p326), (usePool p6), (usePool p327), (usePool p33), (usePool p52), (usePool p147), (usePool p39), (usePool p328)] #[] ((((((((((((0x76000 : Nat) <<< 64) ||| 0xa143859624806645) <<< 64) ||| 0x7530186690056055) <<< 64) ||| 0x7327006400054110) <<< 64) ||| 0x60049550b124020) >>> (((h / 20 + (((((0xb4404100004108 : Nat) <<< 64) ||| 0x44000002140040) >>> ((h % 20) * 6)) &&& 63)) % 69) * 4)) &&& 15))) (by decide +kernel)
def p329 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p330 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p331 : Pool R T := prefixPool s2 [(1, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p332 : Pool R T := prefixPool s7 [(1, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p333 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0fafaf0f0fafa)] (by decide +kernel)
def p334 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p335 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w41 := combineObserved 1 w39 w2
def v39 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w41, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p329), (usePool p1), (usePool p330), (usePool p331), (usePool p45), (joinPools p332 p333), (usePool p0), (usePool p332), (usePool p334), (usePool p6), (usePool p335), (usePool p42), (usePool p39), (usePool p147), (usePool p23), (usePool p22), (usePool p46), (usePool p48)] #[] ((((((((((((((((((((0x8 : Nat) <<< 64) ||| 0x149025a020410600) <<< 64) ||| 0x202120145296a10) <<< 64) ||| 0x35380b3a54002dec) <<< 64) ||| 0x4a801481ac480091) <<< 64) ||| 0x3526021290252048) <<< 64) ||| 0x1494000278110400) <<< 64) ||| 0xa6028000914948d4) <<< 64) ||| 0x8181498a1c000000) >>> (((h / 35 + (((((((((0xc028 : Nat) <<< 64) ||| 0x18014804045988a1) <<< 64) ||| 0x430422cb7112c014) <<< 64) ||| 0xc2017140280002) >>> ((h % 35) * 6)) &&& 63)) % 104) * 5)) &&& 31))) (by decide +kernel)
def p336 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0x5555000055550000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p337 : Pool R T := prefixPool s0 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p338 : Pool R T := prefixPool s5 [(1, 0x5555000055550000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p339 : Pool R T := prefixPool s3 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0x5555000055550000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p340 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0x5555000055550000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s22 : Slice true R T 0xa0a0a0a0a0a0a0a 4 :=
  slice_correct (ms := fixRows 4 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B47.low
def p341 : Pool R T := prefixPool s22 [] (by decide +kernel)
def w42 := combineObserved 3 w0 w4
def w43 := combineObserved 1 w42 w2
def v40 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w43, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p336), (usePool p337), (usePool p43), (usePool p0), (usePool p6), (usePool p338), (usePool p339), (usePool p340), (usePool p42), (usePool p160), (usePool p45), (usePool p16), (usePool p23), (usePool p341), (usePool p22), (usePool p46), (usePool p48), (usePool p159)] #[] ((((((((((((((((((((0x4800000 : Nat) <<< 64) ||| 0x5420000001dd0289) <<< 64) ||| 0x220014101c0b0298) <<< 64) ||| 0x300020094001845) <<< 64) ||| 0x2a40001c40899e20) <<< 64) ||| 0x10062b4060380a0a) <<< 64) ||| 0x92431c0008082000) <<< 64) ||| 0x45018e2621433188) <<< 64) ||| 0x300e089de70220a) >>> (((h / 35 + (((((((0x2c0000060180 : Nat) <<< 64) ||| 0xe83b400988c018c4) <<< 64) ||| 0x908a862800108800) >>> ((h % 35) * 5)) &&& 31)) % 108) * 5)) &&& 31))) (by decide +kernel)
def p342 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p343 : Pool R T := prefixPool s4 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p344 : Pool R T := prefixPool s3 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0x5555000055550000, 0xf000f000f000f000)] (by decide +kernel)
def p345 : Pool R T := prefixPool s3 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p346 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p347 : Pool R T := prefixPool s3 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf000f000f000f000, 0xffff0000ffff0000)] (by decide +kernel)
def p348 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p349 : Pool R T := prefixPool s9 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def v41 : Closed T 8 := closeState (raw := R) properPN 8 [w42, w0, w1, w34, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p266), (usePool p342), (usePool p268), (usePool p0), (usePool p337), (joinPools p343 p344), (usePool p273), (usePool p43), (usePool p345), (usePool p22), (usePool p272), (usePool p274), (usePool p276), (usePool p346), (usePool p69), (usePool p6), (joinPools p343 p347), (usePool p348), (usePool p349)] #[] ((((((((((((0x679198f404040 : Nat) <<< 64) ||| 0xe68824e218a000) <<< 64) ||| 0x1107a12723429192) <<< 64) ||| 0x2159002219421918) <<< 64) ||| 0x32206f6910b80c24) >>> (((h / 20 + (((((0x834810 : Nat) <<< 64) ||| 0x3b80d3006acb1e5) >>> ((h % 20) * 5)) &&& 31)) % 62) * 5)) &&& 31))) (by decide +kernel)
def p350 : Pool R T := prefixPool s3 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf000f000f000f00, 0x5555000055550000)] (by decide +kernel)
def p351 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p352 : Pool R T := prefixPool s3 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf000f000f000f00, 0xffff0000ffff0000)] (by decide +kernel)
def v42 : Closed T 8 := closeState (raw := R) properPN 8 [w21, w42, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p43), (usePool p69), (joinPools p343 p350), (usePool p343), (usePool p23), (usePool p351), (usePool p346), (usePool p345), (usePool p337), (usePool p273), (usePool p6), (joinPools p343 p352), (usePool p348), (usePool p349), (usePool p82), (usePool p80), (usePool p0), (usePool p160), (usePool p22), (usePool p272), (usePool p83), (usePool p84)] #[] ((((((((((((((0x28c7a8020 : Nat) <<< 64) ||| 0x60007000a0080ae6) <<< 64) ||| 0x494380f24a08e3a) <<< 64) ||| 0x88f3c02e01dc3088) <<< 64) ||| 0xf09028308c2d044b) <<< 64) ||| 0x29bcf50040b684c1) >>> (((h / 22 + (((((0x491800c211a : Nat) <<< 64) ||| 0x4008b83983228040) >>> ((h % 22) * 5)) &&& 31)) % 71) * 5)) &&& 31))) (by decide +kernel)
def p353 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p354 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0x5555000055550000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p355 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0x5555000055550000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p356 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p357 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p358 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xff00ff00ff00ff00, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p359 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p360 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def v43 : Closed T 8 := closeState (raw := R) properPN 8 [w42, w0, w1, w2, w3, w4, w5, w22]
  (fun h => chooseRoute #[(usePool p102), (usePool p353), (usePool p97), (usePool p0), (usePool p160), (usePool p92), (usePool p100), (usePool p99), (usePool p265), (usePool p46), (usePool p48), (usePool p349), (usePool p348), (joinPools p354 p349), (joinPools p355 p349), (joinPools p356 p349), (joinPools p357 p349), (usePool p346), (joinPools p358 p349), (usePool p345), (joinPools p359 p349), (joinPools p360 p349), (usePool p306)] #[] ((((((((((((((0x64c2b : Nat) <<< 64) ||| 0x281a0a3c0a006c94) <<< 64) ||| 0x3d8484d4129a5118) <<< 64) ||| 0x9c05ac40582a058d) <<< 64) ||| 0x6a02d6063570594e) <<< 64) ||| 0xc62d513158b73029) >>> (((h / 22 + (((((0xa219061027a : Nat) <<< 64) ||| 0x9694a04084048101) >>> ((h % 22) * 5)) &&& 31)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p361 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0, 0x5555000055550000)] (by decide +kernel)
def p362 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0x5555000055550000)] (by decide +kernel)
def p363 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p364 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p365 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (2, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p366 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p367 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p368 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v44 : Closed T 8 := closeState (raw := R) properPN 8 [w35, w42, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (usePool p349), (joinPools p361 p349), (joinPools p362 p349), (joinPools p363 p349), (joinPools p364 p349), (usePool p365), (usePool p346), (usePool p348), (usePool p345), (joinPools p366 p349), (joinPools p367 p349), (joinPools p368 p349), (usePool p92), (usePool p302), (usePool p303), (usePool p0), (usePool p337), (usePool p306), (usePool p305), (usePool p304), (usePool p265), (usePool p46)] #[] ((((((((((((0x49100186910 : Nat) <<< 64) ||| 0xc4368210540a6132) <<< 64) ||| 0x2f9c8234c9c643c) <<< 64) ||| 0xcd055c7132000000) <<< 64) ||| 0x3202a0d8013b960) >>> (((h / 20 + (((((0x2650b80 : Nat) <<< 64) ||| 0x10c5a3094838c8a) >>> ((h % 20) * 5)) &&& 31)) % 60) * 5)) &&& 31))) (by decide +kernel)
def p369 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0x5555000055550000)] (by decide +kernel)
def p370 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0x5555000055550000)] (by decide +kernel)
def p371 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p372 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p373 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (2, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p374 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p375 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p376 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p377 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def v45 : Closed T 8 := closeState (raw := R) properPN 8 [w24, w42, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (usePool p349), (joinPools p369 p349), (joinPools p370 p349), (joinPools p371 p349), (joinPools p372 p349), (usePool p373), (usePool p346), (joinPools p374 p349), (joinPools p375 p349), (usePool p348), (usePool p345), (joinPools p376 p349), (joinPools p377 p349), (usePool p127), (usePool p125), (usePool p124), (usePool p159), (usePool p123), (usePool p22), (usePool p126), (usePool p46), (usePool p343)] #[] ((((((((((((((0x2108c0e : Nat) <<< 64) ||| 0x1d4c50adb20014b0) <<< 64) ||| 0x85c00ae6054df608) <<< 64) ||| 0x280019403996e0b0) <<< 64) ||| 0x9016b5800a444c) <<< 64) ||| 0xb82444ac8353aa01) >>> (((h / 23 + (((((0x12d1e8290800 : Nat) <<< 64) ||| 0x21c101540208443) >>> ((h % 23) * 5)) &&& 31)) % 70) * 5)) &&& 31))) (by decide +kernel)
def p378 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p379 : Pool R T := prefixPool s10 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p380 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf000f000f000f00, 0xffff0000ffff0000)] (by decide +kernel)
def p381 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v46 : Closed T 8 := closeState (raw := R) properPN 8 [w21, w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p176), (usePool p22), (usePool p6), (usePool p82), (usePool p175), (usePool p172), (joinPools p175 p378), (usePool p379), (usePool p174), (usePool p0), (joinPools p175 p380), (usePool p177), (usePool p178), (usePool p81), (usePool p69), (usePool p39), (usePool p80), (usePool p23), (usePool p83), (usePool p84), (usePool p381)] #[] ((((((((((((((0x20138a6e : Nat) <<< 64) ||| 0x1b68319480012250) <<< 64) ||| 0x29cc0800a1050b1a) <<< 64) ||| 0x4840f6243339e) <<< 64) ||| 0x8118880001e05820) <<< 64) ||| 0x692522252411800) >>> (((h / 24 + (((((((0x6c42 : Nat) <<< 64) ||| 0x4ac8600800008c30) <<< 64) ||| 0xf00d6c2002004540) >>> ((h % 24) * 6)) &&& 63)) % 70) * 5)) &&& 31))) (by decide +kernel)
def p382 : Pool R T := prefixPool s10 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xaaaaaaaaaaaaaaaa, 0xf0f00000f0f00000)] (by decide +kernel)
def p383 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f00000f0f00000)] (by decide +kernel)
def p384 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xaaaaaaaaaaaaaaaa, 0xf0f00000f0f00000)] (by decide +kernel)
def p385 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xaaaaaaaaaaaaaaaa, 0xf0f00000f0f00000)] (by decide +kernel)
def w44 := combineObserved 2 w0 w32
def v47 : Closed T 8 := closeState (raw := R) properPN 8 [w44, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p382), (usePool p42), (usePool p6), (usePool p383), (usePool p23), (usePool p1), (usePool p22), (usePool p384), (usePool p45), (usePool p46), (usePool p385), (usePool p48), (usePool p237), (usePool p49)] #[] ((((((((((((((((0xb49b668b : Nat) <<< 64) ||| 0x111cb74ddd19801) <<< 64) ||| 0x100089710661310) <<< 64) ||| 0x8119080100100033) <<< 64) ||| 0x53491b0681b8e46) <<< 64) ||| 0x9088104110090001) <<< 64) ||| 0x9402a4b9c020100) >>> (((h / 35 + (((((((0xe810496188c : Nat) <<< 64) ||| 0x11004450366000c4) <<< 64) ||| 0x50060004100021) >>> ((h % 35) * 5)) &&& 31)) % 105) * 4)) &&& 15))) (by decide +kernel)
def p386 : Pool R T := prefixPool s10 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f00000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p387 : Pool R T := prefixPool s5 [(3, 0xf0f00000f0f00000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p388 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f00000, 0xff00ff00ff00ff00)] (by decide +kernel)
def w45 := combineObserved 3 w32 w3
def v48 : Closed T 8 := closeState (raw := R) properPN 8 [w45, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p23), (usePool p386), (usePool p387), (usePool p230), (usePool p0), (usePool p388), (usePool p45), (usePool p49)] #[] ((((((((0x26a00c08420c9840 : Nat) <<< 64) ||| 0x5d08022d12945de7) <<< 64) ||| 0x422a1cc448144c41) >>> (((h / 20 + (((((0x95601b80 : Nat) <<< 64) ||| 0x304c0b80254ac05) >>> ((h % 20) * 5)) &&& 31)) % 65) * 3)) &&& 7))) (by decide +kernel)
def p389 : Pool R T := prefixPool s10 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xf0f00000f0f00000, 0xffffffff00000000)] (by decide +kernel)
def p390 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xf0f00000f0f00000, 0xffffffff00000000)] (by decide +kernel)
def p391 : Pool R T := prefixPool s5 [(1, 0xf0f00000f0f00000, 0xffffffff00000000)] (by decide +kernel)
def w46 := combineObserved 1 w32 w5
def v49 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w4, w46]
  (fun h => chooseRoute #[(usePool p389), (usePool p0), (usePool p165), (usePool p390), (usePool p45), (usePool p391), (usePool p48), (usePool p239)] #[] ((((((((0x48b7bb00c066103 : Nat) <<< 64) ||| 0x83008000c050c0cf) <<< 64) ||| 0x568884e0600c67b8) >>> (((h / 21 + (((((0xe180c1f82e : Nat) <<< 64) ||| 0x38020414050a0e3) >>> ((h % 21) * 5)) &&& 31)) % 63) * 3)) &&& 7))) (by decide +kernel)
def p392 : Pool R T := prefixPool s10 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p393 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p394 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def v50 : Closed T 8 := closeState (raw := R) properPN 8 [w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p392), (usePool p42), (usePool p0), (usePool p3), (usePool p45), (joinPools p257 p258), (usePool p393), (usePool p23), (usePool p1), (usePool p22), (usePool p394), (usePool p46), (usePool p7), (usePool p48), (usePool p2), (usePool p40), (usePool p147)] #[v0] ((((((((((((((((((((0x10245800004 : Nat) <<< 64) ||| 0x40f02d206854d906) <<< 64) ||| 0x307b409085c80ac0) <<< 64) ||| 0xa5600b4cb0248d) <<< 64) ||| 0x4812100c01381225) <<< 64) ||| 0x858e0048d0800000) <<< 64) ||| 0x1600016102da1014) <<< 64) ||| 0x10012f18001008a) <<< 64) ||| 0x1600015340d00510) >>> (((h / 36 + (((((((((0x981203 : Nat) <<< 64) ||| 0x800860121422960) <<< 64) ||| 0x130000328600100) <<< 64) ||| 0x187040140002000) >>> ((h % 36) * 6)) &&& 63)) % 112) * 5)) &&& 31))) (by decide +kernel)
def v51 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w10, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p33), (usePool p10), (usePool p8), (usePool p328), (usePool p15), (usePool p6), (usePool p17), (usePool p147), (usePool p86), (usePool p9)] #[v3, v1] ((((((((((0x54458546b56562 : Nat) <<< 64) ||| 0x4720380908a7557) <<< 64) ||| 0x5485015460402068) <<< 64) ||| 0x6135634465270018) >>> (((h / 21 + (((((0x2e4c00d0c01470c : Nat) <<< 64) ||| 0x80490040000c508d) >>> ((h % 21) * 6)) &&& 63)) % 62) * 4)) &&& 15))) (by decide +kernel)
def p395 : Pool R T := prefixPool s6 [(1, 0xffff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p396 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xffff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p397 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p398 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xffff0000, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p399 : Pool R T := prefixPool s13 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v52 : Closed T 8 := closeState (raw := R) properPN 8 [w14, w0, w1, w2, w3, w6, w5]
  (fun h => chooseRoute #[(usePool p91), (usePool p24), (usePool p395), (joinPools p396 p91), (usePool p397), (joinPools p398 p91), (usePool p90), (usePool p222), (usePool p49), (usePool p399), (usePool p6), (usePool p45), (usePool p46)] #[v3] ((((((((((((((0x10141001c870 : Nat) <<< 64) ||| 0x100a000001910816) <<< 64) ||| 0xa4060144000061) <<< 64) ||| 0x1766a0a562010014) <<< 64) ||| 0x10410ba6a6600080) <<< 64) ||| 0xa1716d1114916463) >>> (((h / 30 + (((((((0x76f0000a50421 : Nat) <<< 64) ||| 0x4100400100000108) <<< 64) ||| 0x801934d145042) >>> ((h % 30) * 6)) &&& 63)) % 92) * 4)) &&& 15))) (by decide +kernel)
def p400 : Pool R T := prefixPool s10 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p401 : Pool R T := prefixPool s3 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p402 : Pool R T := prefixPool s6 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p403 : Pool R T := prefixPool s2 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def w47 := combineObserved 2 w2 w4
def w48 := combineObserved 3 w47 w0
def v53 : Closed T 8 := closeState (raw := R) properPN 8 [w48, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p400), (usePool p42), (usePool p0), (usePool p23), (usePool p1), (usePool p22), (usePool p401), (usePool p46), (usePool p402), (usePool p48), (usePool p403), (usePool p147)] #[] ((((((((((((((((0x3500a17 : Nat) <<< 64) ||| 0x111994330121191) <<< 64) ||| 0x9306080700010210) <<< 64) ||| 0x59005471331773) <<< 64) ||| 0x1011395301671003) <<< 64) ||| 0x7b000b9013115003) <<< 64) ||| 0x1000080ac0771750) >>> (((h / 35 + (((((((0x3742064440a0 : Nat) <<< 64) ||| 0x1800c80a28000) <<< 64) ||| 0x200540052208862) >>> ((h % 35) * 5)) &&& 31)) % 103) * 4)) &&& 15))) (by decide +kernel)
def p404 : Pool R T := prefixPool s0 [(3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p405 : Pool R T := prefixPool s5 [(3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p406 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p407 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def v54 : Closed T 8 := closeState (raw := R) properPN 8 [w16, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p45), (usePool p31), (usePool p42), (usePool p1), (usePool p0), (usePool p404), (usePool p6), (joinPools p332 p333), (usePool p405), (usePool p23), (usePool p22), (usePool p406), (usePool p46), (usePool p407), (usePool p48), (usePool p39), (usePool p172), (usePool p40)] #[v4] ((((((((((((((((((((0x380b06c06121 : Nat) <<< 64) ||| 0x211802d02401080) <<< 64) ||| 0x2b015cd080a51ad6) <<< 64) ||| 0x30406e105e000806) <<< 64) ||| 0x3002021400500010) <<< 64) ||| 0x8c200a828921a102) <<< 64) ||| 0x1ec3090068180585) <<< 64) ||| 0x6418020800c02b56) <<< 64) ||| 0xd00121445611a00b) >>> (((h / 36 + (((((((0x848d20ce8588 : Nat) <<< 64) ||| 0x300421988210bc4) <<< 64) ||| 0x2034101086238041) >>> ((h % 36) * 5)) &&& 31)) % 114) * 5)) &&& 31))) (by decide +kernel)
def p408 : Pool R T := prefixPool s10 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p409 : Pool R T := prefixPool s3 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p410 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f00000f0f0000, 0xffffffffffff0000)] (by decide +kernel)
def p411 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xf0f0f0f0f0f0f0f0, 0xffffffffffff0000)] (by decide +kernel)
def p412 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffffffff0000)] (by decide +kernel)
def v55 : Closed T 8 := closeState (raw := R) properPN 8 [w15, w0, w1, w2, w3, w5, w25]
  (fun h => chooseRoute #[(usePool p45), (usePool p408), (usePool p6), (usePool p90), (usePool p409), (usePool p177), (usePool p46), (usePool p178), (joinPools p410 p178), (usePool p129), (usePool p39), (usePool p254), (joinPools p411 p178), (usePool p412)] #[] ((((((((((((((((0x1bd5 : Nat) <<< 64) ||| 0x514501145417b504) <<< 64) ||| 0x7a1750071a0a5100) <<< 64) ||| 0x705135149754075) <<< 64) ||| 0x5111515010147101) <<< 64) ||| 0x159071c004012178) <<< 64) ||| 0x7520514094617501) >>> (((h / 33 + (((((((((0x1d : Nat) <<< 64) ||| 0x432c20c03840c10) <<< 64) ||| 0x9604818011748200) <<< 64) ||| 0x1c0184180982000) >>> ((h % 33) * 6)) &&& 63)) % 100) * 4)) &&& 15))) (by decide +kernel)
def v56 : Closed T 9 := closeState (raw := R) properPN 9 [w18, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p50), (usePool p42), (usePool p22), (usePool p61), (usePool p23), (usePool p6), (usePool p45), (usePool p46), (usePool p67), (usePool p48), (usePool p43), (usePool p1), (usePool p39), (usePool p49)] #[v5, v6, v7] ((((((((((((((((((((0x490c022 : Nat) <<< 64) ||| 0x842584200002d620) <<< 64) ||| 0x2000400000016080) <<< 64) ||| 0xd58480005210b984) <<< 64) ||| 0x40009024080206) <<< 64) ||| 0xb490600a56100) <<< 64) ||| 0x900100088785) <<< 64) ||| 0x2608123001253840) <<< 64) ||| 0xac0e024110402a) >>> (((h / 35 + (((((((((0x2c6 : Nat) <<< 64) ||| 0x80802c00c00009) <<< 64) ||| 0xdd00100400109000) <<< 64) ||| 0x4c50c00d61d02c1) >>> ((h % 35) * 6)) &&& 63)) % 108) * 5)) &&& 31))) (by decide +kernel)
theorem s23 : Slice true R T 0x222200002222 4 :=
  slice_correct (ms := fixRows 18 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B49.low
def p413 : Pool R T := prefixPool s23 [] (by decide +kernel)
def v57 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p74), (usePool p43), (usePool p0), (usePool p75), (usePool p78), (usePool p42), (usePool p413), (usePool p23), (usePool p22), (usePool p45), (usePool p6), (usePool p46), (usePool p48)] #[v12, v11, v5, v8, v9, v10, v13] ((((((((((((((((((0x3084200060200 : Nat) <<< 64) ||| 0x8181581aa2900) <<< 64) ||| 0x3000880082008826) <<< 64) ||| 0x102b71020304021) <<< 64) ||| 0x4c52214030880000) <<< 64) ||| 0x60a03c0008083004) <<< 64) ||| 0x2000400000600800) <<< 64) ||| 0x308c01400870c409) >>> (((h / 33 + (((((((0xf02113102 : Nat) <<< 64) ||| 0xc408448029432800) <<< 64) ||| 0x1a8014001b400) >>> ((h % 33) * 5)) &&& 31)) % 100) * 5)) &&& 31))) (by decide +kernel)
def v58 : Closed T 9 := closeState (raw := R) properPN 9 [w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p148), (usePool p42), (usePool p43), (usePool p23), (usePool p1), (usePool p22), (usePool p150), (usePool p40), (usePool p45), (usePool p6), (usePool p46), (usePool p151), (usePool p48)] #[v23, v25, v22, v17, v19, v15, v21, v14, v18, v16, v20, v24] ((((((((((((((((((0xaa4e418000b14 : Nat) <<< 64) ||| 0x273c80c00c2c6042) <<< 64) ||| 0x10acab0002103401) <<< 64) ||| 0x3802c0a8230018c0) <<< 64) ||| 0x940f80d010d2f828) <<< 64) ||| 0x205308d3880130c) <<< 64) ||| 0x110806008b277002) <<< 64) ||| 0xc01421394e129833) >>> (((h / 33 + (((((((0x20135e1406002640 : Nat) <<< 64) ||| 0x5004106f2c914028) <<< 64) ||| 0x1441c24c100a003) >>> ((h % 33) * 6)) &&& 63)) % 100) * 5)) &&& 31))) (by decide +kernel)
def p414 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p415 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v59 : Closed T 9 := closeState (raw := R) properPN 9 [w29, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p43), (usePool p414), (usePool p42), (usePool p22), (usePool p227), (usePool p23), (usePool p6), (usePool p45), (usePool p46), (usePool p415), (usePool p48), (usePool p413), (usePool p39), (usePool p49)] #[v26] ((((((((((((((((0xa500c0227a : Nat) <<< 64) ||| 0x5b002d001540120) <<< 64) ||| 0x403220a5a7122024) <<< 64) ||| 0xe00aa0231250b2) <<< 64) ||| 0x8f222a0920a56002) <<< 64) ||| 0x2020020029e5005) <<< 64) ||| 0x1201120a0d210) >>> (((h / 34 + (((((((0x164301a9000 : Nat) <<< 64) ||| 0x2604c66008001948) <<< 64) ||| 0x1b00c0004538003) >>> ((h % 34) * 5)) &&& 31)) % 106) * 4)) &&& 15))) (by decide +kernel)
def p416 : Pool R T := prefixPool s3 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p417 : Pool R T := prefixPool s3 [(1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p418 : Pool R T := prefixPool s3 [(3, 0xaa00aa00aa00aa00, 0xffff0000ffff0000)] (by decide +kernel)
def v60 : Closed T 9 := closeState (raw := R) properPN 9 [w31, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p22), (usePool p241), (usePool p42), (joinPools p23 p416), (usePool p23), (usePool p0), (joinPools p23 p417), (usePool p43), (usePool p6), (joinPools p23 p418), (usePool p46), (usePool p244), (usePool p48), (usePool p1), (usePool p328), (usePool p165)] #[v28, v27] ((((((((((((((((((((0x22210010800a24 : Nat) <<< 64) ||| 0x4285ac24001a7200) <<< 64) ||| 0x200406001c2b0010) <<< 64) ||| 0x10800adab00402) <<< 64) ||| 0x400390800012e0) <<< 64) ||| 0x80ed139e00102103) <<< 64) ||| 0x250ac0b08407284) <<< 64) ||| 0xa0196469c20585e) <<< 64) ||| 0x78401201840042f) >>> (((h / 37 + (((((((((0x504e04c : Nat) <<< 64) ||| 0x8842c20810030901) <<< 64) ||| 0x801c71421801cc00) <<< 64) ||| 0x8047001002000) >>> ((h % 37) * 6)) &&& 63)) % 114) * 5)) &&& 31))) (by decide +kernel)
def p419 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p420 : Pool R T := prefixPool s3 [(1, 0x5500550055005500, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p421 : Pool R T := prefixPool s3 [(3, 0x5500550055005500, 0xffff0000ffff0000)] (by decide +kernel)
def p422 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def w49 := combineObserved 3 w0 w3
def v61 : Closed T 9 := closeState (raw := R) properPN 9 [w49, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p22), (usePool p419), (usePool p42), (usePool p0), (usePool p43), (joinPools p23 p420), (usePool p6), (joinPools p23 p421), (usePool p46), (usePool p422), (usePool p48), (usePool p413), (usePool p328), (usePool p165)] #[] ((((((((((((((((0x1100 : Nat) <<< 64) ||| 0x709046600202040a) <<< 64) ||| 0xd1490441011190bd) <<< 64) ||| 0x9400004409001141) <<< 64) ||| 0x10309010a4104090) <<< 64) ||| 0x14440830100c581) <<< 64) ||| 0xb4c1114041104104) >>> (((h / 33 + (((((((0x8284614 : Nat) <<< 64) ||| 0x6c00104000801a72) <<< 64) ||| 0x1000001040000806) >>> ((h % 33) * 5)) &&& 31)) % 100) * 4)) &&& 15))) (by decide +kernel)
def v62 : Closed T 9 := closeState (raw := R) properPN 9 [w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p278), (usePool p42), (usePool p0), (usePool p45), (usePool p23), (usePool p22), (usePool p272), (usePool p43), (usePool p46), (usePool p265), (usePool p48), (usePool p1)] #[v34, v35, v32, v31, v33, v29, v30] ((((((((((((((((((((0x2 : Nat) <<< 64) ||| 0x4804282141001905) <<< 64) ||| 0x212300401c412382) <<< 64) ||| 0x802821030e82054d) <<< 64) ||| 0x205030a804128e12) <<< 64) ||| 0x8084a019d6001) <<< 64) ||| 0x8800102762820098) <<< 64) ||| 0x81224b09854b881e) <<< 64) ||| 0x54040000380e0) >>> (((h / 35 + (((((((((0x381 : Nat) <<< 64) ||| 0x7960401400270887) <<< 64) ||| 0x4d00824310a00c45) <<< 64) ||| 0x32c27c110105e009) >>> ((h % 35) * 6)) &&& 63)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p423 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p424 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def v63 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w36, w5]
  (fun h => chooseRoute #[(usePool p423), (usePool p43), (usePool p321), (usePool p6), (usePool p424), (usePool p42), (usePool p39), (usePool p328), (usePool p0), (usePool p147), (usePool p23), (usePool p22), (usePool p46), (usePool p48)] #[v36, v37] ((((((((((((((((0x93143100 : Nat) <<< 64) ||| 0x20391323302418a0) <<< 64) ||| 0x3344000330d03051) <<< 64) ||| 0x1333cb3c4900200) <<< 64) ||| 0x2402213072310b00) <<< 64) ||| 0x3e0d030610) <<< 64) ||| 0x140304f450b03323) >>> (((h / 34 + (((((((0x123099e5400 : Nat) <<< 64) ||| 0x4bb918f180201800) <<< 64) ||| 0x1b4400800002c00) >>> ((h % 34) * 5)) &&& 31)) % 104) * 4)) &&& 15))) (by decide +kernel)
def p425 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p426 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def v64 : Closed T 9 := closeState (raw := R) properPN 9 [w39, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p45), (usePool p324), (usePool p42), (usePool p0), (usePool p22), (usePool p425), (usePool p23), (usePool p46), (usePool p426), (usePool p48), (usePool p1), (usePool p43), (usePool p39), (usePool p328), (usePool p147)] #[v38, v39] ((((((((((((((((((0x4072c00134c62b0 : Nat) <<< 64) ||| 0xe21a40f125823018) <<< 64) ||| 0x2344a00012200040) <<< 64) ||| 0x10000100401882b0) <<< 64) ||| 0x1e6524001196878) <<< 64) ||| 0x49408495808c488) <<< 64) ||| 0x900922608003280) <<< 64) ||| 0x8001184610203) >>> (((h / 35 + (((((((((0x1540 : Nat) <<< 64) ||| 0x3ca5401f02440830) <<< 64) ||| 0x4001104e00208000) <<< 64) ||| 0x20000420c0103047) >>> ((h % 35) * 6)) &&& 63)) % 103) * 5)) &&& 31))) (by decide +kernel)
def v65 : Closed T 9 := closeState (raw := R) properPN 9 [w42, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p346), (usePool p42), (usePool p0), (usePool p43), (usePool p22), (usePool p345), (usePool p23), (usePool p45), (usePool p46), (usePool p348), (usePool p48)] #[v44, v45, v42, v41, v43, v40] ((((((((((((((((((0x2022884004 : Nat) <<< 64) ||| 0x2840881028c0201a) <<< 64) ||| 0x1500260042058026) <<< 64) ||| 0x6401089200065) <<< 64) ||| 0x1026244201008a08) <<< 64) ||| 0x88228c10842a530) <<< 64) ||| 0xa03102022de8384c) <<< 64) ||| 0x4014904b90a31023) >>> (((h / 33 + (((((((0x659003e0c : Nat) <<< 64) ||| 0xa0098002cca50052) <<< 64) ||| 0x3381a01044169dc1) >>> ((h % 33) * 5)) &&& 31)) % 98) * 5)) &&& 31))) (by decide +kernel)
def p427 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p428 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p429 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xffffffffaaaaaaaa)] (by decide +kernel)
def p430 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffffaaaaaaaa)] (by decide +kernel)
def p431 : Pool R T := prefixPool s6 [(0, 0xff00ff00ff00ff00, 0xffffffffaaaaaaaa)] (by decide +kernel)
def p432 : Pool R T := prefixPool s6 [(0, 0xffff0000ffff0000, 0xffffffffaaaaaaaa)] (by decide +kernel)
def p433 : Pool R T := prefixPool s6 [(3, 0xffff0000ffff0000, 0xffffffffaaaaaaaa)] (by decide +kernel)
def w50 := combineObserved 1 w0 w5
def v66 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w5, w50]
  (fun h => chooseRoute #[(usePool p427), (usePool p43), (usePool p428), (usePool p46), (usePool p48), (usePool p42), (usePool p49), (usePool p165), (usePool p147), (usePool p413), (joinPools p429 p48), (joinPools p430 p48), (joinPools p431 p48), (usePool p22), (joinPools p432 p48), (joinPools p433 p48)] #[] ((((((((((((((((0xf050706b3 : Nat) <<< 64) ||| 0x340143080341080d) <<< 64) ||| 0x320034010112020) <<< 64) ||| 0x40470806240003c0) <<< 64) ||| 0x5140d00000423914) <<< 64) ||| 0x1a33104c3320433) <<< 64) ||| 0x3002e3003400d442) >>> (((h / 35 + (((((((0xa4110161002 : Nat) <<< 64) ||| 0x8338842018891282) <<< 64) ||| 0x829005085e328820) >>> ((h % 35) * 5)) &&& 31)) % 105) * 4)) &&& 15))) (by decide +kernel)
def p434 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p435 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p436 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p437 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p438 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p439 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p440 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def w51 := combineObserved 2 w0 w5
def v67 : Closed T 9 := closeState (raw := R) properPN 9 [w51, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p46), (usePool p434), (usePool p42), (usePool p48), (joinPools p435 p48), (joinPools p436 p48), (usePool p22), (usePool p437), (joinPools p438 p48), (joinPools p439 p48), (joinPools p440 p48), (usePool p1), (usePool p43), (usePool p49), (usePool p165), (usePool p147), (usePool p159)] #[] ((((((((((((((((((0xa826080230b8 : Nat) <<< 64) ||| 0x202c232842c380e) <<< 64) ||| 0xb08c207b60308c07) <<< 64) ||| 0x60027300610100b0) <<< 64) ||| 0x7580000242700) <<< 64) ||| 0x670006008c0070c) <<< 64) ||| 0x17b4e21b0204058) <<< 64) ||| 0x13bd8018ce102c03) >>> (((h / 34 + (((((((((0x18200384000 : Nat) <<< 64) ||| 0x2480160804105080) <<< 64) ||| 0xc501004600506002) <<< 64) ||| 0x32003000208081) >>> ((h % 34) * 7)) &&& 127)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p441 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def p442 : Pool R T := prefixPool s3 [(3, 0xf000f000f000f000, 0xffff0000ffff0000)] (by decide +kernel)
def v68 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w34, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p268), (usePool p0), (usePool p43), (joinPools p23 p441), (usePool p22), (usePool p39), (usePool p274), (usePool p49), (usePool p42), (usePool p6), (joinPools p23 p442), (usePool p46), (usePool p48)] #[v41, v31] ((((((((((((((((0x10 : Nat) <<< 64) ||| 0x6160001b46011164) <<< 64) ||| 0x101640400904) <<< 64) ||| 0x44e0004604716780) <<< 64) ||| 0x4400489104a50000) <<< 64) ||| 0x14cb030c10504016) <<< 64) ||| 0x1210401070d11004) >>> (((h / 33 + (((((((0x101403010 : Nat) <<< 64) ||| 0x681a71900403c4) <<< 64) ||| 0x2382880d40008001) >>> ((h % 33) * 5)) &&& 31)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p443 : Pool R T := prefixPool s3 [(3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p444 : Pool R T := prefixPool s3 [(3, 0xf000f000f000f00, 0xffff0000ffff0000)] (by decide +kernel)
def v69 : Closed T 9 := closeState (raw := R) properPN 9 [w21, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p23), (usePool p43), (joinPools p23 p443), (usePool p80), (usePool p42), (usePool p22), (usePool p0), (usePool p6), (joinPools p23 p444), (usePool p46), (usePool p83), (usePool p48), (usePool p328), (usePool p165)] #[v17, v46, v42, v32, v8] ((((((((((((((((((((0x3 : Nat) <<< 64) ||| 0x4c30288a618031a8) <<< 64) ||| 0x6051c60900a25800) <<< 64) ||| 0x280030140018083) <<< 64) ||| 0x60ca06956018c0e4) <<< 64) ||| 0xa8051954d68daf1b) <<< 64) ||| 0xa530c25014c3280) <<< 64) ||| 0x500c00024602c0a) <<< 64) ||| 0x6044a5414e028463) >>> (((h / 35 + (((((((((0x1c98300002801 : Nat) <<< 64) ||| 0xc30000148c72c3) <<< 64) ||| 0x408a026c1010c003) <<< 64) ||| 0x800c080010800607) >>> ((h % 35) * 7)) &&& 127)) % 103) * 5)) &&& 31))) (by decide +kernel)
def v70 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w32, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p232), (usePool p0), (usePool p43), (usePool p230), (usePool p413), (usePool p45), (usePool p6), (usePool p239), (usePool p49), (usePool p42), (usePool p22), (usePool p23), (usePool p46), (usePool p48)] #[v47, v48, v27, v49] ((((((((((((((((((((0x708 : Nat) <<< 64) ||| 0x1881a083804c1680) <<< 64) ||| 0x31c2b00ce01800) <<< 64) ||| 0x5000212800102406) <<< 64) ||| 0x20002b00f328c10) <<< 64) ||| 0x9ce018da90142308) <<< 64) ||| 0x3986209801039) <<< 64) ||| 0x400842a08c070018) <<< 64) ||| 0x7300c029e2108001) >>> (((h / 35 + (((((((0x3d202a004c48 : Nat) <<< 64) ||| 0xc09c14d08001b886) <<< 64) ||| 0x30052410c0310021) >>> ((h % 35) * 5)) &&& 31)) % 105) * 5)) &&& 31))) (by decide +kernel)
def v71 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w6, w5]
  (fun h => chooseRoute #[(usePool p86), (usePool p0), (usePool p328), (usePool p89), (usePool p6), (usePool p43), (usePool p90), (usePool p147), (usePool p42), (usePool p45), (usePool p23), (usePool p22), (usePool p46), (usePool p48)] #[v52, v18, v50, v51, v9] ((((((((((((((((((0x2008838c0010c : Nat) <<< 64) ||| 0x80700860100d0010) <<< 64) ||| 0x631181180c019244) <<< 64) ||| 0x2246000160010008) <<< 64) ||| 0x51480881a478) <<< 64) ||| 0x20010e301983008) <<< 64) ||| 0xc820ce020ce42004) <<< 64) ||| 0x6191640000020420) >>> (((h / 35 + (((((((((0x1043 : Nat) <<< 64) ||| 0x420409052421) <<< 64) ||| 0x8e1411800431c40c) <<< 64) ||| 0x241241000002008) >>> ((h % 35) * 6)) &&& 63)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p445 : Pool R T := prefixPool s10 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p446 : Pool R T := prefixPool s3 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p447 : Pool R T := prefixPool s6 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v72 : Closed T 9 := closeState (raw := R) properPN 9 [w47, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p43), (usePool p445), (usePool p42), (usePool p0), (usePool p22), (usePool p446), (usePool p23), (usePool p46), (usePool p447), (usePool p48), (usePool p328), (usePool p147)] #[v53] ((((((((((((((((0x202 : Nat) <<< 64) ||| 0x640404a0c0002b2) <<< 64) ||| 0xb20900000002449) <<< 64) ||| 0x8213640622204089) <<< 64) ||| 0x9227699002d09c06) <<< 64) ||| 0x4902042c90200a02) <<< 64) ||| 0x3050246056062000) >>> (((h / 33 + (((((((0x114104f000 : Nat) <<< 64) ||| 0x4843080284c00841) <<< 64) ||| 0x51808420260000c0) >>> ((h % 33) * 5)) &&& 31)) % 99) * 4)) &&& 15))) (by decide +kernel)
def v73 : Closed T 9 := closeState (raw := R) properPN 9 [w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p45), (usePool p43), (usePool p174), (usePool p42), (usePool p6), (usePool p23), (usePool p22), (usePool p176), (usePool p0), (usePool p46), (usePool p177), (usePool p48), (usePool p413), (usePool p159)] #[v19, v46, v28, v55, v54] ((((((((((((((((((0x6014220c02711 : Nat) <<< 64) ||| 0xa050812521a24284) <<< 64) ||| 0x160d0103c001080c) <<< 64) ||| 0x110c240a20208421) <<< 64) ||| 0x463a00001ce800) <<< 64) ||| 0x924008a211ca4389) <<< 64) ||| 0x500090356b5004) <<< 64) ||| 0x128003c04438004) >>> (((h / 33 + (((((((((0x1 : Nat) <<< 64) ||| 0x30001c518108e0) <<< 64) ||| 0xa52710844800822c) <<< 64) ||| 0x186002000012003) >>> ((h % 33) * 6)) &&& 63)) % 100) * 5)) &&& 31))) (by decide +kernel)
def p448 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p449 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p450 : Pool R T := prefixPool s6 [(0, 0xff00ff00ff00ff00, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p451 : Pool R T := prefixPool s6 [(0, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def p452 : Pool R T := prefixPool s6 [(3, 0xffff0000ffff0000, 0xfffffffff0f0f0f0)] (by decide +kernel)
def v74 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w5, w22]
  (fun h => chooseRoute #[(usePool p97), (usePool p0), (usePool p165), (usePool p100), (usePool p147), (usePool p46), (joinPools p448 p48), (usePool p48), (joinPools p449 p48), (usePool p42), (usePool p159), (joinPools p450 p48), (usePool p22), (joinPools p451 p48), (joinPools p452 p48)] #[v20, v43, v33, v10] ((((((((((((((((((0x60380e01c4 : Nat) <<< 64) ||| 0xe029420000e72b00) <<< 64) ||| 0x3804200005548e7) <<< 64) ||| 0x214a0294e5015e33) <<< 64) ||| 0x8c2400567008a480) <<< 64) ||| 0x8028060321c500c) <<< 64) ||| 0x2500c0d08cac0000) <<< 64) ||| 0x5000693800238127) >>> (((h / 33 + (((((((((0x13020a3870 : Nat) <<< 64) ||| 0x200180200038b0a3) <<< 64) ||| 0xc781060040110000) <<< 64) ||| 0x208001050204081) >>> ((h % 33) * 7)) &&& 127)) % 99) * 5)) &&& 31))) (by decide +kernel)
def p453 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p454 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p455 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p456 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p457 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v75 : Closed T 9 := closeState (raw := R) properPN 9 [w35, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (joinPools p453 p48), (joinPools p454 p48), (usePool p303), (usePool p42), (usePool p46), (usePool p22), (usePool p305), (joinPools p455 p48), (joinPools p456 p48), (joinPools p457 p48), (usePool p0), (usePool p165), (usePool p147)] #[v44, v34] ((((((((((((((((0xcd560003 : Nat) <<< 64) ||| 0x3001070306535b9b) <<< 64) ||| 0x350f73505e4c575) <<< 64) ||| 0x5db0533dbc533500) <<< 64) ||| 0xb70b305033503b0b) <<< 64) ||| 0xb03a300250037408) <<< 64) ||| 0x3073030775b0755) >>> (((h / 34 + (((((((0x9908cd04c : Nat) <<< 64) ||| 0x2078016128807284) <<< 64) ||| 0x739350300000841a) >>> ((h % 34) * 5)) &&& 31)) % 104) * 4)) &&& 15))) (by decide +kernel)
def p458 : Pool R T := prefixPool s3 [(2, 0xaaaaaaaaaaaaaaaa, 0xff000000ff000000)] (by decide +kernel)
def p459 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000)] (by decide +kernel)
def v76 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w20, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p58), (usePool p413), (usePool p23), (usePool p43), (joinPools p23 p458), (usePool p22), (usePool p45), (usePool p6), (usePool p62), (usePool p165), (usePool p42), (usePool p0), (joinPools p23 p459), (usePool p46), (usePool p48)] #[v21, v7] ((((((((((((((((((0xca7419ad009 : Nat) <<< 64) ||| 0x203ca000049120c) <<< 64) ||| 0x7280e00144829502) <<< 64) ||| 0x8140530007000a50) <<< 64) ||| 0x8800300a57000000) <<< 64) ||| 0xc28800000a0009) <<< 64) ||| 0x4b28000110a30884) <<< 64) ||| 0xb301094880e00125) >>> (((h / 33 + (((((((((0xf : Nat) <<< 64) ||| 0x1600711418ea011) <<< 64) ||| 0xd708300027805611) <<< 64) ||| 0x504104620c000010) >>> ((h % 33) * 6)) &&& 63)) % 99) * 5)) &&& 31))) (by decide +kernel)
def p460 : Pool R T := prefixPool s3 [(3, 0xff000000ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p461 : Pool R T := prefixPool s3 [(1, 0xff000000ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v77 : Closed T 9 := closeState (raw := R) properPN 9 [w23, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p43), (joinPools p23 p460), (usePool p111), (usePool p42), (joinPools p23 p461), (usePool p0), (usePool p22), (usePool p46), (usePool p112), (usePool p48), (usePool p39), (usePool p147), (usePool p23)] #[v22, v11] ((((((((((((((((0x937 : Nat) <<< 64) ||| 0x3707070393300770) <<< 64) ||| 0x1c733004a5c9077f) <<< 64) ||| 0x7030009d3070030) <<< 64) ||| 0x3c73e30009977730) <<< 64) ||| 0x6943300c07b3a837) <<< 64) ||| 0x9380000000320730) >>> (((h / 33 + (((((((((0x23 : Nat) <<< 64) ||| 0x1080000040c004e0) <<< 64) ||| 0xc248200f0c810508) <<< 64) ||| 0x22400c0045201095) >>> ((h % 33) * 6)) &&& 63)) % 99) * 4)) &&& 15))) (by decide +kernel)
def p462 : Pool R T := prefixPool s6 [(1, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p463 : Pool R T := prefixPool s6 [(3, 0xff00ff00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p464 : Pool R T := prefixPool s6 [(1, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p465 : Pool R T := prefixPool s6 [(3, 0xff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p466 : Pool R T := prefixPool s6 [(1, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p467 : Pool R T := prefixPool s6 [(3, 0xff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def v78 : Closed T 9 := closeState (raw := R) properPN 9 [w24, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (joinPools p462 p48), (joinPools p463 p48), (usePool p125), (usePool p42), (joinPools p464 p48), (joinPools p465 p48), (usePool p46), (usePool p22), (joinPools p466 p48), (joinPools p467 p48), (usePool p49), (usePool p147), (usePool p23), (usePool p159)] #[v23, v45, v35, v12] ((((((((((((((((((((0x38 : Nat) <<< 64) ||| 0x6302c601a004380) <<< 64) ||| 0x8401c00006838c0) <<< 64) ||| 0x444e8001a048de8) <<< 64) ||| 0x206c1ace0380e84) <<< 64) ||| 0x684000301c0361) <<< 64) ||| 0x803380e3930e181c) <<< 64) ||| 0x4a18d081810b3a10) <<< 64) ||| 0xc4100040c0540103) >>> (((h / 35 + (((((((((0x7086 : Nat) <<< 64) ||| 0x141102b0a0843c01) <<< 64) ||| 0x100000004000204) <<< 64) ||| 0x538308014200118b) >>> ((h % 35) * 6)) &&& 63)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p468 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffffffff0000)] (by decide +kernel)
def p469 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffffffffffff0000)] (by decide +kernel)
def p470 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xffffffffffff0000)] (by decide +kernel)
def p471 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xffffffffffff0000)] (by decide +kernel)
def p472 : Pool R T := prefixPool s6 [(0, 0xff00ff00ff00ff00, 0xffffffffffff0000)] (by decide +kernel)
def v79 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w5, w25]
  (fun h => chooseRoute #[(usePool p133), (usePool p39), (usePool p165), (usePool p138), (usePool p6), (usePool p46), (usePool p48), (joinPools p468 p48), (joinPools p469 p48), (joinPools p470 p48), (usePool p42), (joinPools p471 p48), (joinPools p412 p48), (joinPools p472 p48), (usePool p22)] #[v24, v55, v13] ((((((((((((((((((((0x9036000020 : Nat) <<< 64) ||| 0xa60006522480314) <<< 64) ||| 0xa100005310c5300c) <<< 64) ||| 0xb718a30140600146) <<< 64) ||| 0x200ce04000019441) <<< 64) ||| 0x840300caa8880501) <<< 64) ||| 0x804210c301001034) <<< 64) ||| 0xa630085298e01980) <<< 64) ||| 0x294a6314002bca2) >>> (((h / 38 + (((((((0xa0010833888e01c : Nat) <<< 64) ||| 0x6091025081805902) <<< 64) ||| 0x6188003840110105) >>> ((h % 38) * 5)) &&& 31)) % 114) * 5)) &&& 31))) (by decide +kernel)
def p473 : Pool R T := prefixPool s6 [(1, 0xffff0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p474 : Pool R T := prefixPool s6 [(3, 0xffff0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p475 : Pool R T := prefixPool s6 [(3, 0xffff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p476 : Pool R T := prefixPool s6 [(3, 0xffff0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def v80 : Closed T 9 := closeState (raw := R) properPN 9 [w14, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (joinPools p473 p48), (joinPools p474 p48), (usePool p223), (usePool p42), (joinPools p395 p48), (joinPools p475 p48), (usePool p22), (usePool p226), (joinPools p476 p48), (usePool p46), (usePool p49), (usePool p413), (usePool p165), (usePool p45), (usePool p6)] #[v25, v52] ((((((((((((((((((((0x294042 : Nat) <<< 64) ||| 0x9f15286043c80420) <<< 64) ||| 0xb6800360d25189e) <<< 64) ||| 0x340c6a18d40) <<< 64) ||| 0x438e358c00028000) <<< 64) ||| 0xed0286a5014018) <<< 64) ||| 0xd087814050c0f238) <<< 64) ||| 0x6a1a0c01a0635814) <<< 64) ||| 0x18dce0400e1b420) >>> (((h / 34 + (((((((0x2f28c61280 : Nat) <<< 64) ||| 0x234984a186630140) <<< 64) ||| 0x1c802018003100c7) >>> ((h % 34) * 5)) &&& 31)) % 107) * 5)) &&& 31))) (by decide +kernel)
def v81 : Closed T 10 := closeState (raw := R) properPN 10 [w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p42), (usePool p22), (usePool p46)] #[v67, v75, v78, v80, v64, v72, v77, v58, v69, v73, v59, v61, v65, v56, v60, v62, v68, v70, v57, v76, v63, v71, v66, v74, v79] ((((((((((((((0xb : Nat) <<< 64) ||| 0xc2b8322004810) <<< 64) ||| 0xc9a17801a1000103) <<< 64) ||| 0x8002a4e00050008c) <<< 64) ||| 0x1000110081580a9) <<< 64) ||| 0xb058009e00c00142) >>> (((h / 20 + (((((0xa00000d6 : Nat) <<< 64) ||| 0x5094a02007418004) >>> ((h % 20) * 5)) &&& 31)) % 66) * 5)) &&& 31))) (by decide +kernel)
theorem low : Lower true R T 11 :=
  fromClosed v81 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 12, 13), (0xcccccccccccccccc, 17, 19), (0xf0f0f0f0f0f0f0f0, 9, 13), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 3, 19), (0xffffffff00000000, 5, 37)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B60

def fullRoots : List Sig := inputs
def fullWord : Sig := 0xeee8eae0eae8a000
theorem fullBound : Lower true fullRoots fullWord 11 := by
  intro p bank h hit
  have hlow := B60.low p bank h hit
  omega
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241888 * 2 ^ 32 + 3941113856)
  (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample6 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
theorem table6 : ∀ r, posted (sample6 r) = bit r fullWord := by decide +kernel
theorem raw6 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval6 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample6 r) = fullRoots.map (bit r) := by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample6 r)).trans (table6 r)
theorem binaryLower (low : Lower true fullRoots fullWord 11)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 11 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_86143.Model.Repr at out
  rw [nrm_id (by decide +kernel : bit 0 fullWord=false)] at out
  obtain ⟨k,S,hk,run,sub⟩ := extractPlan gs fullRoots legal (by simp) pg (out.resolve_right (fun h => h pg))
  rw [nrm_map (by decide +kernel : fullRoots.all plainWord=true)] at sub
  have rr := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied : supply true (fullRoots.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩ := contraction (observe_proper pg) rr _ Reach.start supplied
  have bound := low q B hr hit
  omega

def mono : List Gate := [⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono, 17⟩ (List.ofFn x) = posted x := by decide +kernel

theorem solve (low : Lower true fullRoots fullWord 11) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241888 * 2 ^ 32 + 3941113856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241888 * 2 ^ 32 + 3941113856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨⟨gs, o⟩, legal, hsize, correct⟩ := hs
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨⟨gs, o⟩, ?_, hsize, correct⟩
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    refine ⟨?_, len⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg)))
  · push Not at clean
    obtain ⟨a, ha, hop⟩ := clean
    have lo := binaryLower low gs o legal (fun x => correct x)
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot, hop] at e
    refine ⟨⟨mono, 17⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 12 := rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.L_meta_86143

open PEqualNP.Outside.L_meta_86143 in
theorem PEqualNP.Outside.L_meta_86143 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241888 * 2 ^ 32 + 3941113856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241888 * 2 ^ 32 + 3941113856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve fullBound
