import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86957.Model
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

end PEqualNP.Outside.L_meta_86957.Model
namespace PEqualNP.Outside.L_meta_86957
open PEqualNP.Outside.L_meta_86957.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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
def R : List Sig := vars 31
def T : Sig := 0xa888a880a888a880
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 16 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xffff0000ffff0000, 3, 19)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7), (0xffff0000ffff0000, 3, 19)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B4

namespace B5
def R : List Sig := vars 61
def T : Sig := 0xaaa0aaa0aa00a000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B4.low
end B5

namespace B6
def R : List Sig := vars 31
def T : Sig := 0xa8808880a8808880
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 17) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xffff0000ffff0000, 13, 29)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7), (0xffff0000ffff0000, 13, 29)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B6

namespace B7
def R : List Sig := vars 62
def T : Sig := 0xccc0c000c0c0c000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 84, swapRows 66, swapRows 33, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B6.low
end B7

namespace B8
def R : List Sig := vars 30
def T : Sig := 0xccc0c000ccc0c000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 65, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B2.low
end B8

namespace B9
def R : List Sig := vars 31
def T : Sig := 0xe888a000e888a000
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 24) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 3, 19)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 3, 19)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B9

namespace B10
def R : List Sig := vars 55
def T : Sig := 0xe8e8a0a0c0c00000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B9.low
end B10

namespace B11
def R : List Sig := vars 15
def T : Sig := 0xe888e888e888e888
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 5, 13)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B11

namespace B12
def R : List Sig := vars 23
def T : Sig := 0xe8e8a0a0e8e8a0a0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B12

namespace B13
def R : List Sig := vars 39
def T : Sig := 0xe8e8e8e8c0c0c0c0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B13

namespace B14
def R : List Sig := vars 15
def T : Sig := 0xe080e080e080e080
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B2.low
end B14

namespace B15
def R : List Sig := vars 31
def T : Sig := 0xe888e080e888e080
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 3) (s := 19) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B14.low (by decide))
    (lower_weaken B11.low (by decide))
end B15

namespace B16
def R : List Sig := vars 47
def T : Sig := 0xeaa0eaa0e000e000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84, swapRows 83, swapRows 49, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B15.low
end B16

namespace B17
def R : List Sig := vars 31
def T : Sig := 0xe8a8c800e8a8c800
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 24) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 3, 11), (0xffff0000ffff0000, 3, 19)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 3, 11), (0xffff0000ffff0000, 3, 19)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B17

namespace B18
def R : List Sig := vars 31
def T : Sig := 0xeac0e000eac0e000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 67, swapRows 66, swapRows 33, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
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
def R : List Sig := vars 23
def T : Sig := 0xeaeae0e0eaeae0e0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 67, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B21.low
end B22

namespace B23
def R : List Sig := vars 11
def T : Sig := 0x8800880088008800
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 10, 11), (0xcccccccccccccccc, 9, 11), (0xff00ff00ff00ff00, 3, 11)] (by decide +kernel)
end B23

namespace B24
def R : List Sig := vars 11
def T : Sig := 0xee88ee88ee88ee88
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B24

namespace B25
def R : List Sig := vars 13
def T : Sig := 0xfaa0faa0faa0faa0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B25

namespace B26
def R : List Sig := vars 15
def T : Sig := 0xe880e880e880e880
def P : Nat → Bits
  | 0 => ((0xfc7fefee3fff8ff8 : BitVec 64) ++ (0xffdfdc7fff1ff1ff : BitVec 64))
  | 1 => ((0xff8ff7f7c7fff1ff : BitVec 64) ++ (0x1fefef8fffe3fe3f : BitVec 64))
  | 2 => ((0x1ff1fbfbf8fffe3f : BitVec 64) ++ (0xe3f7f7f1fffc7fc7 : BitVec 64))
  | 3 => ((0xe3fe3dfdff1fffc7 : BitVec 64) ++ (0xfc7bfbfe3fff8ff8 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x2436d021c9258248 : BitVec 64) ++ (0x6da043924b0490db : BitVec 64))
  | 1 => ((0x498b48407a4a9093 : BitVec 64) ++ (0x169080f49521262d : BitVec 64))
  | 2 => ((0x12d1848097932425 : BitVec 64) ++ (0xa309012f26484b46 : BitVec 64))
  | 3 => ((0x836c030124fc4906 : BitVec 64) ++ (0xd8060249f8920db0 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
theorem s0 : Slice true R T 0xcccccccccccccccc 4 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B25.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xaaaaaaaaaaaaaaaa 4 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
def w4 := combineObserved 0 w0 w1
def w5 := combineObserved 0 w0 w2
def w6 := combineObserved 0 w1 w2
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w4, w5, w6, w3]
  (fun _ => ([(usePool p0), (usePool p1)], [])) (by decide +kernel)
theorem s2 : Slice true R T 0xff00ff00ff00ff00 4 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
theorem s3 : Slice true R T 0xf0f0f0f0f0f0f0f 2 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B23.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 4 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B24.low
def p4 : Pool R T := prefixPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8080808080808080, 0xff00ff00ff00ff00)] (by decide +kernel)
def w7 := combineObserved 0 w4 w2
def v1 : Closed T 4 := closeState (raw := R) properPN 4 [w7, w0, w1, w2, w3]
  (fun _ => ([(usePool p2), (joinPools p3 p4)], [])) (by decide +kernel)
def w8 := combineObserved 0 w2 w3
def w9 := combineObserved 3 w8 w0
def v2 : Closed T 4 := closeState (raw := R) properPN 4 [w9, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def p5 : Pool R T := prefixPool s4 [] (by decide +kernel)
def v3 : Closed T 4 := closeState (raw := R) properPN 4 [w4, w5, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p5)] #[v0] ((((0x84 : Nat) >>> ((h % 9) * 2)) &&& 3))) (by decide +kernel)
def a0 : List Move := [swapRows 33, swapRows 48]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 4 := rotateClosed v2 a0 a0ok
def a1 : List Move := [swapRows 49, swapRows 32]
theorem a1ok : autoOK T a1 = true := by decide +kernel
def r1 : Closed T 4 := rotateClosed v2 a1 a1ok
def a2 : List Move := [swapRows 50]
theorem a2ok : autoOK T a2 = true := by decide +kernel
def r2 : Closed T 4 := rotateClosed v1 a2 a2ok
def a3 : List Move := [swapRows 16]
theorem a3ok : autoOK T a3 = true := by decide +kernel
def r3 : Closed T 4 := rotateClosed v3 a3 a3ok
def r4 : Closed T 4 := rotateClosed v3 a2 a2ok
def a4 : List Move := [swapRows 50, swapRows 16]
theorem a4ok : autoOK T a4 = true := by decide +kernel
def r5 : Closed T 4 := rotateClosed v3 a4 a4ok
def v4 : Closed T 5 := closeState (raw := R) properPN 5 [w4, w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p5), (usePool p2)] #[r0, r1, v1, r2, v3, r3, r4, r5] ((((((0x10b1119302 : Nat) <<< 64) ||| 0x8a21010740315600) >>> (((h / 8 + (((0xec000a : Nat) >>> ((h % 8) * 3)) &&& 7)) % 26) * 4)) &&& 15))) (by decide +kernel)
def a5 : List Move := [swapRows 32]
theorem a5ok : autoOK T a5 = true := by decide +kernel
def r6 : Closed T 5 := rotateClosed v4 a5 a5ok
def a6 : List Move := [swapRows 33]
theorem a6ok : autoOK T a6 = true := by decide +kernel
def r7 : Closed T 5 := rotateClosed v4 a6 a6ok
def r8 : Closed T 5 := rotateClosed v4 a0 a0ok
def a7 : List Move := [swapRows 48]
theorem a7ok : autoOK T a7 = true := by decide +kernel
def r9 : Closed T 5 := rotateClosed v4 a7 a7ok
def a8 : List Move := [swapRows 49]
theorem a8ok : autoOK T a8 = true := by decide +kernel
def r10 : Closed T 5 := rotateClosed v4 a8 a8ok
def v5 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p1), (usePool p0), (usePool p5), (usePool p2)] #[v4, r6, r7, r8, r9, r10] ((((((0x320367108 : Nat) <<< 64) ||| 0x2350104030391) >>> (((h / 8 + (((0x360b0231 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 25) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 7 :=
  fromClosed v5 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 3, 11)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B26

namespace B27
def R : List Sig := vars 31
def T : Sig := 0xe8808880e8808880
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 0 16) (raw := R)
    (T := T) (xs := [(0xffff0000ffff0000, 13, 29)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B26.low
  have he : (([(0xffff0000ffff0000, 13, 29)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B27

namespace B28
def R : List Sig := vars 59
def T : Sig := 0xee88aa00aa000000
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B27.low
end B28

namespace B29
def R : List Sig := vars 27
def T : Sig := 0xee88aa00ee88aa00
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 66, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B29

namespace B30
def R : List Sig := vars 43
def T : Sig := 0xeeaaeeaaee00ee00
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 82, swapRows 49, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B21.low
end B30

namespace B31
def R : List Sig := vars 27
def T : Sig := 0xeeccee00eeccee00
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B21.low
end B31

namespace B32
def R : List Sig := vars 11
def T : Sig := 0xffeeffeeffeeffee
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 0, 2), (0xff00ff00ff00ff00, 0, 8)] (by decide +kernel)
end B32

namespace B33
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
    (by decide +kernel) (proper_of _ (by decide)) B25.low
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
    (by decide +kernel) (proper_of _ (by decide)) B24.low
def p3 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xfefefefefefefefe, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 2 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B32.low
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
end B33

namespace B34
def R : List Sig := vars 29
def T : Sig := 0xfffafaa0fffafaa0
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B33.low
end B34

namespace B35
def R : List Sig := vars 31
def T : Sig := 0xeee8eaa0eee8eaa0
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 0 2) (raw := R)
    (T := T) (xs := [(0xcccccccccccccccc, 12, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B34.low
  have he : (([(0xcccccccccccccccc, 12, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B35

namespace B36
def R : List Sig := vars 29
def T : Sig := 0xaaa0aa00aaa0aa00
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xf0f0f0f0f0f0f0f0, 17, 21), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 5, 21)] (by decide +kernel)
end B36

namespace B37
def R : List Sig := vars 22
def T : Sig := 0xfcfcc0c0fcfcc0c0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B37

namespace B38
def R : List Sig := vars 25
def T : Sig := 0xffaaaa00ffaaaa00
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B38

namespace B39
def R : List Sig := vars 15
def T : Sig := 0xfeeafeeafeeafeea
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 1 0) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 0, 1)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 0, 1)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B39

namespace B40
def R : List Sig := vars 29
def T : Sig := 0xfffafaf0fffafaf0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 65, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B39.low
end B40

namespace B41
def R : List Sig := vars 31
def T : Sig := 0xeee8eac0eee8eac0
def P : Nat → Bits
  | 0 => ((0xffffc1f41ff8ff87 : BitVec 64) ++ (0xfe1fff0f82c9fe1f : BitVec 64))
  | 1 => ((0x1f8ffe6fe0ff0ff8 : BitVec 64) ++ (0xffe1c7f07d3667e7 : BitVec 64))
  | 2 => ((0xe00ff98fff000fff : BitVec 64) ++ (0x1ffe07e87e3f8798 : BitVec 64))
  | 3 => ((0xfff00617fffff000 : BitVec 64) ++ (0x1ffff81787c7f860 : BitVec 64))
  | 4 => ((0x7e7ffffffff : BitVec 64) ++ (0xe000001807f8007f : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x45020ea005281381 : BitVec 64) ++ (0x260241059840ae1b : BitVec 64))
  | 1 => ((0xc81483c0a0590488 : BitVec 64) ++ (0x4a208202e81262e5 : BitVec 64))
  | 2 => ((0x329003d4b008952 : BitVec 64) ++ (0x155414d9162d8508 : BitVec 64))
  | 3 => ((0x9201905e7292a040 : BitVec 64) ++ (0x1999305a27875020 : BitVec 64))
  | 4 => ((0x1c4e251f9ce4ce64 : BitVec 64) ++ (0x8110209c47f80056 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0x3333333333333333 3 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B36.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xc0c0c0c0c0c0c0c 4 :=
  slice_correct (ms := fixRows 4 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B38.low
def p1 : Pool R T := prefixPool s1 [(0, 0x8888888888888888, 0xffff0000ffff0000)] (by decide +kernel)
def p2 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xcccccccccccccccc 5 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B40.low
def p3 : Pool R T := prefixPool s2 [(0, 0x8888888888888888, 0xffff0000ffff0000), (1, 0x8888000088880000, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s3 : Slice true R T 0xff000000ff0000 4 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p4 : Pool R T := prefixPool s3 [] (by decide +kernel)
def w5 := combineObserved 0 w0 w1
def w6 := combineObserved 0 w5 w4
def v0 : Closed T 5 := closeState (raw := R) properPN 5 [w6, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(joinPools p0 p1), (usePool p2), (joinPools p0 p3), (usePool p4)] #[] ((((0x4c8 : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def w7 := combineObserved 3 w5 w4
def v1 : Closed T 5 := closeState (raw := R) properPN 5 [w7, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w8 := combineObserved 0 w1 w4
def w9 := combineObserved 3 w8 w0
def v2 : Closed T 5 := closeState (raw := R) properPN 5 [w9, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
theorem s4 : Slice true R T 0xaa00aa00aa00aa 4 :=
  slice_correct (ms := fixRows 8 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B37.low
def p5 : Pool R T := prefixPool s4 [] (by decide +kernel)
def w10 := combineObserved 0 w0 w4
def v3 : Closed T 5 := closeState (raw := R) properPN 5 [w10, w0, w8, w1, w2, w3]
  (fun _ => ([(usePool p5), (usePool p2)], [])) (by decide +kernel)
def v4 : Closed T 6 := closeState (raw := R) properPN 6 [w5, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p2), (usePool p5), (usePool p4)] #[v1, v0] ((((0x1024029a000301 : Nat) >>> (((h / 6 + (((0x29240 : Nat) >>> ((h % 6) * 3)) &&& 7)) % 18) * 3)) &&& 7))) (by decide +kernel)
def w11 := combineObserved 2 w1 w3
def v5 : Closed T 6 := closeState (raw := R) properPN 6 [w11, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p5), (usePool p4), (usePool p2)] #[] ((((((0x1 : Nat) <<< 64) ||| 0x2400010184810a04) >>> ((h % 34) * 2)) &&& 3))) (by decide +kernel)
theorem s5 : Slice true R T 0xf0f00000f0f0000 4 :=
  slice_correct (ms := fixRows 4 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B24.low
def p6 : Pool R T := prefixPool s5 [] (by decide +kernel)
def a0 : List Move := [swapRows 50, swapRows 16]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 5 := rotateClosed v2 a0 a0ok
def v6 : Closed T 6 := closeState (raw := R) properPN 6 [w10, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p4), (usePool p2), (usePool p6), (usePool p5)] #[r0, v0, v3] ((((((0x2800004604000200 : Nat) <<< 64) ||| 0x4200000c018002) >>> ((h % 44) * 3)) &&& 7))) (by decide +kernel)
def w12 := combineObserved 1 w2 w3
def v7 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w3, w12, w4]
  (fun h => chooseRoute #[(usePool p5), (usePool p4), (usePool p2)] #[] ((((((0x2255000855 : Nat) <<< 64) ||| 0x2094004408001609) >>> ((h % 51) * 2)) &&& 3))) (by decide +kernel)
def r1 : Closed T 6 := rotateClosed v5 a0 a0ok
def r2 : Closed T 6 := rotateClosed v6 a0 a0ok
def v8 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p5), (usePool p2), (usePool p4), (usePool p6)] #[v5, r1, v4, v6, r2, v7] ((((((((0x21613001 : Nat) <<< 64) ||| 0x2427111150001002) <<< 64) ||| 0x12002910822200) >>> (((h / 14 + (((0xc0806107710003 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 41) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 8 :=
  fromClosed v8 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 3, 19)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B41

namespace B42
def R : List Sig := vars 47
def T : Sig := 0xeee8eee8eac0eac0
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 84]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B41.low
end B42

namespace B43
def R : List Sig := vars 15
def T : Sig := 0xe8a8e8a8e8a8e8a8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 6, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 6, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B43

namespace B44
def R : List Sig := vars 51
def T : Sig := 0xeeeeaaaaaaaa0000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B43.low
end B44

namespace B45
def R : List Sig := vars 15
def T : Sig := 0xeae0eae0eae0eae0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B21.low
end B45

namespace B46
def R : List Sig := vars 15
def T : Sig := 0xeeeaeeeaeeeaeeea
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xff00ff00ff00ff00, 2, 10)] (by decide +kernel)
end B46

namespace B47
def R : List Sig := vars 23
def T : Sig := 0xeeeeeaeaeeeeeaea
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xffff0000ffff0000, 2, 18)] (by decide +kernel)
end B47

namespace B48
def R : List Sig := vars 31
def T : Sig := 0xeeeaeae0eeeaeae0
def P : Nat → Bits
  | 0 => ((0x1ffff1db07f1fc3f : BitVec 64) ++ (0xfe1fff1de2a7cfcc : BitVec 64))
  | 1 => ((0xe0f1fe25f8fe1fc3 : BitVec 64) ++ (0x8fe1c7e21d5b3673 : BitVec 64))
  | 2 => ((0xff01ffc7ff001ffc : BitVec 64) ++ (0xffe07fc1f9c387c : BitVec 64))
  | 3 => ((0xfffe0029ffffe000 : BitVec 64) ++ (0xffff80261e03f83 : BitVec 64))
  | 4 => ((0x31ffffffff : BitVec 64) ++ (0xf000000381ffc003 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x4200022000102404 : BitVec 64) ++ (0x82024100a60142c4 : BitVec 64))
  | 1 => ((0xc642a06028720c41 : BitVec 64) ++ (0x6208201fe0b1653 : BitVec 64))
  | 2 => ((0x825401f530112a8 : BitVec 64) ++ (0x295414da01942828 : BitVec 64))
  | 3 => ((0x14a0649f9da54220 : BitVec 64) ++ (0x4d99304a49e03d01 : BitVec 64))
  | 4 => ((0x98c9891fe6c99b32 : BitVec 64) ++ (0x6110209311fe8002 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0xc0c0c0c0c0c0c0c 4 :=
  slice_correct (ms := fixRows 4 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B38.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
def w5 := combineObserved 3 w0 w1
def v0 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w0, w2, w3, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
theorem s1 : Slice true R T 0xffff0000ffff 4 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B45.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xff00ff00ff00ff 4 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B22.low
def p2 : Pool R T := prefixPool s2 [(2, 0xffaaffaaffaaffaa, 0xffff0000ffff0000)] (by decide +kernel)
theorem s3 : Slice true R T 0xff00ff00ff00ff00 3 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B47.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
def w6 := combineObserved 1 w0 w3
def v1 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3, w6, w4]
  (fun _ => ([(usePool p1), (joinPools p2 p3)], [])) (by decide +kernel)
def p4 : Pool R T := prefixPool s1 [(3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
theorem s4 : Slice true R T 0xffff0000ffff0000 3 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B46.low
def p5 : Pool R T := prefixPool s4 [] (by decide +kernel)
def w7 := combineObserved 2 w0 w4
def v2 : Closed T 5 := closeState (raw := R) properPN 5 [w7, w0, w1, w2, w3, w4]
  (fun _ => ([(usePool p0), (joinPools p4 p5)], [])) (by decide +kernel)
def p6 : Pool R T := prefixPool s2 [] (by decide +kernel)
def w8 := combineObserved 1 w3 w4
def v3 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3, w4, w8]
  (fun _ => ([(usePool p6)], [])) (by decide +kernel)
def a0 : List Move := [swapRows 67]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 5 := rotateClosed v2 a0 a0ok
def r1 : Closed T 5 := rotateClosed v1 a0 a0ok
def v4 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p6), (usePool p1)] #[v2, r0, v0, v1, r1, v3] ((((((((0x3000804260 : Nat) <<< 64) ||| 0x20000000101000) <<< 64) ||| 0x7002005000000001) >>> (((h / 16 + (((0x6022080801000140 : Nat) >>> ((h % 16) * 4)) &&& 15)) % 46) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 7 :=
  fromClosed v4 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 4, 5), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 1, 17)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B48

namespace B49
def R : List Sig := vars 55
def T : Sig := 0xeeeeeaeaeaeae0e0
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 83]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B48.low
end B49

namespace B50
def R : List Sig := vars 23
def T : Sig := 0xeaeae0e0eaeae0e0
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 4, 5), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xffff0000ffff0000, 1, 17)] (by decide +kernel)
end B50

namespace B51
def R : List Sig := vars 23
def T : Sig := 0xeeeeececeeeeecec
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 4, 5), (0xcccccccccccccccc, 0, 2), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xffff0000ffff0000, 1, 17)] (by decide +kernel)
end B51

namespace B52
def R : List Sig := vars 31
def T : Sig := 0xeeeaece0eeeaece0
theorem low : Lower true R T 5 := by
  exact lower_cubes_two (u := true) (j := 3) (r := 2) (s := 10) (L := 3)
    (z0 := 8) (o0 := 0) (z1 := 0) (o1 := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B50.low (by decide))
    (lower_weaken B51.low (by decide))
end B52

namespace B53
def R : List Sig := vars 59
def T : Sig := 0xeeeeeeaaeeccee00
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B52.low
end B53

namespace B54
def R : List Sig := vars 54
def T : Sig := 0xfcfcf0f0c0c00000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 33, swapRows 80]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B11.low
end B54

namespace B55
def R : List Sig := vars 38
def T : Sig := 0xfcfcfcfcc0c0c0c0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 80]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B55

namespace B56
def R : List Sig := vars 30
def T : Sig := 0xffc0f000ffc0f000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 65, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B43.low
end B56

namespace B57
def R : List Sig := vars 58
def T : Sig := 0xffccff00ff000000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 65, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B43.low
end B57

namespace B58
def R : List Sig := vars 60
def T : Sig := 0xfff0f000f0f0f000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 65, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B43.low
end B58

namespace B59
def R : List Sig := vars 21
def T : Sig := 0xfafaa0a0fafaa0a0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B59

namespace B60
def R : List Sig := vars 15
def T : Sig := 0xe880e880e880e880
def P : Nat → Bits
  | 0 => ((0xfc7fefee3fff8ff8 : BitVec 64) ++ (0xffdfdc7fff1ff1ff : BitVec 64))
  | 1 => ((0xff8ff7f7c7fff1ff : BitVec 64) ++ (0x1fefef8fffe3fe3f : BitVec 64))
  | 2 => ((0x1ff1fbfbf8fffe3f : BitVec 64) ++ (0xe3f7f7f1fffc7fc7 : BitVec 64))
  | 3 => ((0xe3fe3dfdff1fffc7 : BitVec 64) ++ (0xfc7bfbfe3fff8ff8 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x2436d021c9258248 : BitVec 64) ++ (0x6da043924b0490db : BitVec 64))
  | 1 => ((0x498b48407a4a9093 : BitVec 64) ++ (0x169080f49521262d : BitVec 64))
  | 2 => ((0x12d1848097932425 : BitVec 64) ++ (0xa309012f26484b46 : BitVec 64))
  | 3 => ((0x836c030124fc4906 : BitVec 64) ++ (0xd8060249f8920db0 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
theorem s0 : Slice true R T 0xaaaaaaaaaaaaaaaa 4 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xff00ff00ff00ff00 4 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xcccccccccccccccc 4 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B25.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def v0 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[] ((((0x1442120181102 : Nat) >>> (((h / 8 + (((0xc189 : Nat) >>> ((h % 8) * 2)) &&& 3)) % 25) * 2)) &&& 3))) (by decide +kernel)
theorem low : Lower true R T 6 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 3, 11)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B60

namespace B61
def R : List Sig := vars 30
def T : Sig := 0xfcc0c000fcc0c000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B60.low
end B61

namespace B62
def R : List Sig := vars 30
def T : Sig := 0xfcc0c000fcc0c000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B26.low
end B62

namespace B63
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
    (by decide +kernel) (proper_of _ (by decide)) B25.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def v0 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[] ((((0x1442120181102 : Nat) >>> (((h / 8 + (((0xc189 : Nat) >>> ((h % 8) * 2)) &&& 3)) % 25) * 2)) &&& 3))) (by decide +kernel)
theorem low : Lower true R T 6 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B63

namespace B64
def R : List Sig := vars 23
def T : Sig := 0xfefee8e8fefee8e8
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 67]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B63.low
end B64

namespace B65
def R : List Sig := vars 23
def T : Sig := 0xfefee8e8fefee8e8
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 67]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B33.low
end B65

namespace B66
def R : List Sig := vars 26
def T : Sig := 0xffcccc00ffcccc00
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B66

namespace B67
def R : List Sig := vars 28
def T : Sig := 0xfff0f000fff0f000
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B67

namespace B68
def R : List Sig := vars 31
def T : Sig := 0xfee8e8a8fee8e8a8
def P : Nat → Bits
  | 0 => ((0xfff003c000f8f8fe : BitVec 64) ++ (0x3ff1ffffffff81c0 : BitVec 64))
  | 1 => ((0xfc707c3fff00ff1f : BitVec 64) ++ (0xc7fe3f41f3398e3f : BitVec 64))
  | 2 => ((0xff8f803fffff001f : BitVec 64) ++ (0xf8ffc7be0cce703f : BitVec 64))
  | 3 => ((0xfffc3ffffffe0 : BitVec 64) ++ (0xfff80000f07fc7 : BitVec 64))
  | 4 => ((0xffffc3fffffff : BitVec 64) ++ (0xff0000000f007ff8 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x4805281040282824 : BitVec 64) ++ (0x9204914a55280c0 : BitVec 64))
  | 1 => ((0x908a85448b00510a : BitVec 64) ++ (0x425212035229061b : BitVec 64))
  | 2 => ((0x2010d68915510012 : BitVec 64) ++ (0x9094842a188c302d : BitVec 64))
  | 3 => ((0x392318ee669a9a40 : BitVec 64) ++ (0xe9200c60f05b46 : BitVec 64))
  | 4 => ((0xc24c6333b8e4e49d : BitVec 64) ++ (0x240000318f006db0 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0x4444444444444444 4 :=
  slice_correct (ms := fixRows 1 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B67.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0x3300330033003300 4 :=
  slice_correct (ms := fixRows 2 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B59.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
def w5 := combineObserved 0 w1 w2
def w6 := combineObserved 1 w1 w2
def v0 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w5, w6, w3, w4]
  (fun _ => ([(usePool p0), (usePool p1)], [])) (by decide +kernel)
theorem s2 : Slice true R T 0x5555555555555555 7 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B62.low
def p2 : Pool R T := prefixPool s2 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s3 : Slice true R T 0x5050505050505050 4 :=
  slice_correct (ms := fixRows 1 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B66.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
theorem s4 : Slice true R T 0x3333000033330000 4 :=
  slice_correct (ms := fixRows 2 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B25.low
def p4 : Pool R T := prefixPool s4 [] (by decide +kernel)
theorem s5 : Slice true R T 0xff000000ff0000 4 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p5 : Pool R T := prefixPool s5 [] (by decide +kernel)
theorem s6 : Slice true R T 0x5500550055005500 4 :=
  slice_correct (ms := fixRows 1 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B37.low
def p6 : Pool R T := prefixPool s6 [] (by decide +kernel)
def v1 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w5, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p2), (usePool p1), (usePool p3), (usePool p4), (usePool p5), (usePool p6)] #[v0] ((((((((((0xd345d : Nat) <<< 64) ||| 0x400480a024268000) <<< 64) ||| 0x8041a002e120f401) <<< 64) ||| 0x3742100810482a1b) >>> (((h / 24 + (((((((0x1210 : Nat) <<< 64) ||| 0x908100900000240) <<< 64) ||| 0x10000040120c0186) >>> ((h % 24) * 6)) &&& 63)) % 71) * 3)) &&& 7))) (by decide +kernel)
theorem s7 : Slice true R T 0xffff0000ffff 5 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B43.low
def p7 : Pool R T := prefixPool s7 [] (by decide +kernel)
theorem s8 : Slice true R T 0xffff0000ffff0000 7 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B33.low
def p8 : Pool R T := prefixPool s8 [(1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v2 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w6, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p3), (usePool p5), (usePool p6), (usePool p7), (usePool p8), (usePool p1), (usePool p4)] #[v0] ((((((((((((0x10500010000 : Nat) <<< 64) ||| 0x1000000000000000) <<< 64) ||| 0x110360000000) <<< 64) ||| 0x100100002000014) <<< 64) ||| 0x720000800062) >>> (((h / 25 + (((((0x108560180020a06 : Nat) <<< 64) ||| 0x40c030802005c01) >>> ((h % 25) * 5)) &&& 31)) % 77) * 4)) &&& 15))) (by decide +kernel)
def w7 := combineObserved 2 w1 w2
def v3 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p3), (usePool p1), (usePool p5), (usePool p6), (usePool p4)] #[] ((((((((((0x51 : Nat) <<< 64) ||| 0x84505010400480) <<< 64) ||| 0x1821264821904104) <<< 64) ||| 0x902b208280041080) >>> (((h / 24 + (((((0x44 : Nat) <<< 64) ||| 0x74d404526b288600) >>> ((h % 24) * 3)) &&& 7)) % 73) * 3)) &&& 7))) (by decide +kernel)
theorem s9 : Slice true R T 0x5555555555555555 6 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B61.low
def p9 : Pool R T := prefixPool s9 [] (by decide +kernel)
def p10 : Pool R T := prefixPool s2 [] (by decide +kernel)
theorem s10 : Slice true R T 0xff00ff00ff00ff00 6 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B64.low
def p11 : Pool R T := prefixPool s10 [] (by decide +kernel)
theorem s11 : Slice true R T 0xffff0000ffff0000 6 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B63.low
def p12 : Pool R T := prefixPool s11 [] (by decide +kernel)
def p13 : Pool R T := prefixPool s8 [] (by decide +kernel)
theorem s12 : Slice true R T 0xff00ff00ff00ff00 7 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B65.low
def p14 : Pool R T := prefixPool s12 [] (by decide +kernel)
def a0 : List Move := [swapRows 33]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 7 := rotateClosed v3 a0 a0ok
def v4 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p9), (usePool p10), (usePool p11), (usePool p12), (usePool p13), (usePool p14)] #[v3, r0, v1, v2] ((((((((0x106024542 : Nat) <<< 64) ||| 0x3050408700302094) <<< 64) ||| 0x1003031231455240) >>> (((h / 14 + (((((0x6 : Nat) <<< 64) ||| 0x700cb01c415cc05) >>> ((h % 14) * 5)) &&& 31)) % 41) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 9 :=
  fromClosed v4 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 6, 14), (0xffff0000ffff0000, 6, 22)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B68

namespace B69
def R : List Sig := vars 61
def T : Sig := 0xfffafaa0faf0f000
theorem low : Lower true R T 9 := by
  exact lower_map (ms := [swapRows 83, swapRows 66, swapRows 49, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B68.low
end B69

namespace B70
def R : List Sig := vars 31
def T : Sig := 0xfee8eae8fee8eae8
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 0 16) (raw := R)
    (T := T) (xs := [(0xffff0000ffff0000, 10, 26)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B33.low
  have he : (([(0xffff0000ffff0000, 10, 26)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B70

namespace B71
def R : List Sig := vars 62
def T : Sig := 0xfffcfff0ffc0f000
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 84, swapRows 67, swapRows 81, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B70.low
end B71

namespace B72
def R : List Sig := vars 63
def T : Sig := 0xeee8eaa0eac0e000
def P : Nat → Bits
  | 0 => ((0xfffff07e0fbfff00 : BitVec 64) ++ (0x1d638fff9ffc638f : BitVec 64))
  | 1 => ((0x1f83fffff04000ff : BitVec 64) ++ (0xe29c771c671ffc7f : BitVec 64))
  | 2 => ((0xe003ffffff83e0ff : BitVec 64) ++ (0xff1ff81ff81fff80 : BitVec 64))
  | 3 => ((0xfffc007ffffc1f03 : BitVec 64) ++ (0xffe07fe07fe07ff0 : BitVec 64))
  | 4 => ((0xffffff8000401ffc : BitVec 64) ++ (0x3ff80007fff807f : BitVec 64))
  | 5 => ((0x7fe000 : BitVec 64) ++ (0x3ffffff8000007f : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x6584b01600aef71c : BitVec 64) ++ (0x7c21836d8b7c6187 : BitVec 64))
  | 1 => ((0xa8150aa101dabef : BitVec 64) ++ (0xec0c371c270dec7b : BitVec 64))
  | 2 => ((0xa0226d4dad416455 : BitVec 64) ++ (0x3716d816d816b680 : BitVec 64))
  | 3 => ((0xd3680471ce540922 : BitVec 64) ++ (0xcbc06da075a05b30 : BitVec 64))
  | 4 => ((0x1c738e0084625eb8 : BitVec 64) ++ (0x93fb80007edb005d : BitVec 64))
  | 5 => ((0x400801087b90c3 : BitVec 64) ++ (0x3ff7edb0000006e : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 63 P N 0
def w1 := inputObserved 63 P N 1
def w2 := inputObserved 63 P N 2
def w3 := inputObserved 63 P N 3
def w4 := inputObserved 63 P N 4
def w5 := inputObserved 63 P N 5
theorem s0 : Slice true R T 0xffff0000ffff 7 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B16.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
def p1 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
theorem s1 : Slice true R T 0xffff0000ffff0000 8 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B42.low
def p2 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000), (1, 0xf5f5f5f500000000, 0xff000000ff000000)] (by decide +kernel)
def p3 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000), (2, 0xf5f5f5f500000000, 0xff000000ff000000)] (by decide +kernel)
theorem s2 : Slice true R T 0xffffffff00000000 8 :=
  slice_correct (ms := fixRows 0 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B35.low
def p4 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p5 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000), (3, 0xff000000ff000000, 0xffffffff00000000)] (by decide +kernel)
def w6 := combineObserved 2 w0 w2
def w7 := combineObserved 3 w6 w5
def w8 := combineObserved 0 w3 w4
def v0 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w7, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (joinPools p1 p2), (joinPools p1 p3), (usePool p4), (joinPools p1 p5)] #[] ((((0x3401100 : Nat) >>> (((h / 2 + (((0x2 : Nat) >>> ((h % 2) * 1)) &&& 1)) % 13) * 3)) &&& 7))) (by decide +kernel)
theorem s3 : Slice true R T 0x3333333333333333 6 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B5.low
def p6 : Pool R T := prefixPool s3 [] (by decide +kernel)
theorem s4 : Slice true R T 0x4444444444444444 5 :=
  slice_correct (ms := fixRows 1 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B58.low
def p7 : Pool R T := prefixPool s4 [] (by decide +kernel)
theorem s5 : Slice true R T 0xaaaaaaaaaaaaaaaa 8 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B71.low
def p8 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p9 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p10 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
theorem s6 : Slice true R T 0xf0f0f0f0f0f0f0f 8 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B28.low
def p11 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
theorem s7 : Slice true R T 0xff00ff00ff00ff 6 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B10.low
def p12 : Pool R T := prefixPool s7 [] (by decide +kernel)
theorem s8 : Slice true R T 0xff00ff00ff00ff00 7 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B49.low
def p13 : Pool R T := prefixPool s8 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p14 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p15 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p16 : Pool R T := prefixPool s8 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def w9 := combineObserved 3 w2 w5
def w10 := combineObserved 0 w0 w3
def w11 := combineObserved 3 w10 w1
def v1 : Closed T 7 := closeState (raw := R) properPN 7 [w9, w11, w0, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p7), (usePool p8), (usePool p9), (usePool p10), (usePool p11), (usePool p12), (usePool p13), (usePool p14), (usePool p15), (usePool p16)] #[] ((((((0x52050221084065 : Nat) <<< 64) ||| 0x207a815399367000) >>> (((h / 9 + (((0x5c0b2c0 : Nat) >>> ((h % 9) * 3)) &&& 7)) % 30) * 4)) &&& 15))) (by decide +kernel)
theorem s9 : Slice true R T 0xffffffff 6 :=
  slice_correct (ms := fixRows 32 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B18.low
def p17 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s10 : Slice true R T 0x5555555555555555 6 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B7.low
def p18 : Pool R T := prefixPool s10 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p19 : Pool R T := prefixPool s5 [] (by decide +kernel)
theorem s11 : Slice true R T 0xcccccccccccccccc 9 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B69.low
def p20 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p21 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p22 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p23 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p24 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p25 : Pool R T := prefixPool s2 [] (by decide +kernel)
def p26 : Pool R T := prefixPool s8 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p27 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def w12 := combineObserved 0 w0 w5
def v2 : Closed T 7 := closeState (raw := R) properPN 7 [w9, w10, w12, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p17), (usePool p18), (usePool p19), (usePool p20), (usePool p21), (usePool p22), (usePool p23), (usePool p24), (usePool p25), (usePool p26), (usePool p27)] #[] ((((((((0x60a8 : Nat) <<< 64) ||| 0x56a3012873098900) <<< 64) ||| 0x340215034730) >>> (((h / 11 + (((0xa2405006410 : Nat) >>> ((h % 11) * 4)) &&& 15)) % 36) * 4)) &&& 15))) (by decide +kernel)
def p28 : Pool R T := prefixPool s10 [] (by decide +kernel)
def p29 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p30 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s12 : Slice true R T 0xf0f0f0f0f0f0f0f0 5 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B53.low
def p31 : Pool R T := prefixPool s12 [] (by decide +kernel)
def p32 : Pool R T := prefixPool s9 [] (by decide +kernel)
def p33 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p34 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w13 := combineObserved 1 w12 w2
def w14 := combineObserved 1 w2 w3
def v3 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w13, w3, w14, w4, w5]
  (fun h => chooseRoute #[(usePool p28), (usePool p29), (usePool p30), (usePool p31), (usePool p12), (usePool p32), (usePool p33), (usePool p34)] #[] ((((((0x3 : Nat) <<< 64) ||| 0x9a908d2a78c80e16) >>> (((h / 7 + (((0x118c0 : Nat) >>> ((h % 7) * 3)) &&& 7)) % 22) * 3)) &&& 7))) (by decide +kernel)
def p35 : Pool R T := prefixPool s8 [] (by decide +kernel)
def p36 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s13 : Slice true R T 0xf0f00000f0f0 4 :=
  slice_correct (ms := fixRows 16 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B30.low
def p37 : Pool R T := prefixPool s13 [] (by decide +kernel)
def w15 := combineObserved 0 w13 w3
def v4 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w15, w13, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p32), (usePool p33), (usePool p31), (usePool p35), (usePool p36), (usePool p37), (usePool p12)] #[] ((((0x601a250a20 : Nat) >>> ((h % 16) * 3)) &&& 7))) (by decide +kernel)
def w16 := combineObserved 2 w13 w3
def v5 : Closed T 7 := closeState (raw := R) properPN 7 [w16, w0, w1, w2, w13, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p33), (usePool p30), (usePool p12), (usePool p35), (usePool p31)] #[] ((((0x622c0 : Nat) >>> ((h % 7) * 3)) &&& 7))) (by decide +kernel)
def p38 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00), (1, 0x55005500ff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p39 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00), (1, 0x55005500ff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p40 : Pool R T := prefixPool s11 [] (by decide +kernel)
def p41 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p42 : Pool R T := prefixPool s6 [] (by decide +kernel)
def p43 : Pool R T := prefixPool s1 [] (by decide +kernel)
def p44 : Pool R T := prefixPool s2 [(3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00), (1, 0x55005500ff00ff00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w17 := combineObserved 3 w12 w3
def w18 := combineObserved 1 w17 w2
def v6 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w18, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p38), (usePool p19), (usePool p39), (usePool p40), (usePool p41), (usePool p12), (usePool p42), (usePool p0), (usePool p43), (usePool p44), (usePool p25)] #[] ((((((0x5400057a4620298 : Nat) <<< 64) ||| 0x560101303800497a) >>> (((h / 8 + (((0xa01900 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 32) * 4)) &&& 15))) (by decide +kernel)
def p45 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p46 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p47 : Pool R T := prefixPool s2 [(3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v7 : Closed T 7 := closeState (raw := R) properPN 7 [w17, w0, w1, w2, w14, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p42), (usePool p12), (usePool p45), (usePool p46), (usePool p47)] #[] ((((((0x1012 : Nat) <<< 64) ||| 0x14020060b000150) >>> ((h % 29) * 3)) &&& 7))) (by decide +kernel)
def p48 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaaaaaa00000000, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p49 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaaaaaa00000000, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p50 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xaaaaaaaa00000000, 0xfff0fff0fff0fff0)] (by decide +kernel)
theorem s14 : Slice true R T 0xf0f0f0f0 4 :=
  slice_correct (ms := fixRows 32 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B31.low
def p51 : Pool R T := prefixPool s14 [] (by decide +kernel)
def p52 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaaaaaa00000000, 0xfff0fff0fff0fff0)] (by decide +kernel)
def w19 := combineObserved 3 w12 w14
def v8 : Closed T 7 := closeState (raw := R) properPN 7 [w19, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p48), (usePool p19), (usePool p49), (usePool p40), (usePool p42), (usePool p50), (usePool p41), (usePool p45), (usePool p0), (usePool p43), (usePool p25), (usePool p51), (usePool p52)] #[] ((((((((0x30 : Nat) <<< 64) ||| 0x26549bc58049214) <<< 64) ||| 0x205a101a437218) >>> (((h / 10 + (((0x4b149000a1 : Nat) >>> ((h % 10) * 4)) &&& 15)) % 34) * 4)) &&& 15))) (by decide +kernel)
def p53 : Pool R T := prefixPool s5 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p54 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p55 : Pool R T := prefixPool s6 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p56 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p57 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xff000000ff000000)] (by decide +kernel)
def p58 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (2, 0xaaaaaaaa00000000, 0xff000000ff000000)] (by decide +kernel)
def v9 : Closed T 7 := closeState (raw := R) properPN 7 [w9, w12, w0, w1, w2, w8, w3, w4]
  (fun h => chooseRoute #[(usePool p53), (usePool p54), (usePool p55), (joinPools p56 p57), (joinPools p56 p58)] #[] ((((0x2220b : Nat) >>> ((h % 7) * 3)) &&& 7))) (by decide +kernel)
def p59 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000)] (by decide +kernel)
def p60 : Pool R T := prefixPool s5 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000)] (by decide +kernel)
def p61 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p62 : Pool R T := prefixPool s8 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000)] (by decide +kernel)
def p63 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000)] (by decide +kernel)
def p64 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000)] (by decide +kernel)
def w20 := combineObserved 0 w3 w5
def w21 := combineObserved 1 w2 w20
def v10 : Closed T 7 := closeState (raw := R) properPN 7 [w12, w0, w1, w2, w3, w21, w4]
  (fun h => chooseRoute #[(usePool p59), (usePool p60), (usePool p32), (usePool p61), (usePool p62), (usePool p23), (usePool p19), (usePool p63), (usePool p64), (usePool p25), (usePool p54)] #[] ((((((((0x30008602291a04 : Nat) <<< 64) ||| 0x250a105001240007) <<< 64) ||| 0x1723600700503733) >>> (((h / 10 + (((0x701a202 : Nat) >>> ((h % 10) * 3)) &&& 7)) % 46) * 4)) &&& 15))) (by decide +kernel)
def p65 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p66 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p67 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p68 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
theorem s15 : Slice true R T 0xaa00aa00aa00aa 5 :=
  slice_correct (ms := fixRows 8 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B54.low
def p69 : Pool R T := prefixPool s15 [] (by decide +kernel)
def w22 := combineObserved 3 w3 w5
def w23 := combineObserved 3 w9 w3
def v11 : Closed T 7 := closeState (raw := R) properPN 7 [w22, w0, w1, w23, w2, w4]
  (fun h => chooseRoute #[(usePool p26), (usePool p65), (usePool p66), (usePool p12), (usePool p67), (usePool p68), (usePool p69)] #[] ((((((((0x1494282c280b8442 : Nat) <<< 64) ||| 0x13acd00042242059) <<< 64) ||| 0x281230409882c882) >>> (((h / 20 + (((((0x5020 : Nat) <<< 64) ||| 0x746890230201010) >>> ((h % 20) * 4)) &&& 15)) % 63) * 3)) &&& 7))) (by decide +kernel)
def w24 := combineObserved 0 w0 w21
def v12 : Closed T 7 := closeState (raw := R) properPN 7 [w24, w0, w1, w2, w3, w21, w4, w5]
  (fun h => chooseRoute #[(usePool p60), (usePool p19), (usePool p28)] #[] ((((0x1080 : Nat) >>> ((h % 9) * 2)) &&& 3))) (by decide +kernel)
def p70 : Pool R T := prefixPool s5 [(0, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p71 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p72 : Pool R T := prefixPool s5 [(0, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00), (3, 0xa000a000a000a00, 0xcccccccccccccccc)] (by decide +kernel)
def p73 : Pool R T := prefixPool s6 [(0, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p74 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p75 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p76 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p77 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s16 : Slice true R T 0xff000000ff0000 5 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B13.low
def p78 : Pool R T := prefixPool s16 [] (by decide +kernel)
def w25 := combineObserved 0 w6 w3
def v13 : Closed T 8 := closeState (raw := R) properPN 8 [w25, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p70), (usePool p71), (usePool p40), (joinPools p28 p72), (usePool p73), (usePool p0), (usePool p43), (usePool p74), (usePool p25), (usePool p75), (usePool p32), (usePool p76), (usePool p77), (usePool p78)] #[] ((((((((((((((0x5121c05d2221130 : Nat) <<< 64) ||| 0x2521852905007a03) <<< 64) ||| 0x2a1220052aa8002) <<< 64) ||| 0x1312658d2e42208) <<< 64) ||| 0x152925521226220) <<< 64) ||| 0x1101b0221781a00a) >>> (((h / 33 + (((((((0x4a8206c8c : Nat) <<< 64) ||| 0x600844060c010440) <<< 64) ||| 0x500400000002a8a3) >>> ((h % 33) * 5)) &&& 31)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p79 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p80 : Pool R T := prefixPool s5 [(3, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p81 : Pool R T := prefixPool s6 [(3, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p82 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def p83 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xff00ff00ff00ff00)] (by decide +kernel)
def w26 := combineObserved 3 w6 w3
def v14 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w26, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p79), (usePool p80), (usePool p19), (usePool p40), (usePool p42), (usePool p81), (usePool p12), (usePool p0), (usePool p43), (usePool p82), (usePool p25), (usePool p83), (usePool p32), (usePool p77), (usePool p78)] #[] ((((((((((((((((0x2000000b : Nat) <<< 64) ||| 0x10051005015093) <<< 64) ||| 0x606000d51519676) <<< 64) ||| 0xab950508726301b2) <<< 64) ||| 0x15050140500b600) <<< 64) ||| 0x60c1e61911d10008) <<< 64) ||| 0xa1005b901111b10) >>> (((h / 35 + (((((((((0x3dc81 : Nat) <<< 64) ||| 0xcd0c030154d01e0) <<< 64) ||| 0x4604924008c04) <<< 64) ||| 0x3410000021804c7) >>> ((h % 35) * 6)) &&& 63)) % 104) * 4)) &&& 15))) (by decide +kernel)
def p84 : Pool R T := prefixPool s5 [(0, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p85 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p86 : Pool R T := prefixPool s6 [(0, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p87 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def w27 := combineObserved 0 w6 w5
def v15 : Closed T 8 := closeState (raw := R) properPN 8 [w27, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p32), (usePool p84), (usePool p85), (usePool p40), (usePool p86), (usePool p12), (usePool p35), (usePool p0), (usePool p43), (usePool p87), (usePool p4), (usePool p27), (usePool p37)] #[] ((((((((((((((((0x4a : Nat) <<< 64) ||| 0x4100a0460221212) <<< 64) ||| 0x1120c05230007240) <<< 64) ||| 0xa492a912028a2a4) <<< 64) ||| 0x1212021a00212220) <<< 64) ||| 0xa91c181ba2270340) <<< 64) ||| 0x5410000040441206) >>> (((h / 31 + (((((0x2f160c350000587 : Nat) <<< 64) ||| 0x9540c41005e00020) >>> ((h % 31) * 4)) &&& 15)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p88 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p89 : Pool R T := prefixPool s5 [(3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p90 : Pool R T := prefixPool s6 [(3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
def p91 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffffff00000000)] (by decide +kernel)
theorem s17 : Slice true R T 0xff00ff00 4 :=
  slice_correct (ms := fixRows 32 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B22.low
def p92 : Pool R T := prefixPool s17 [] (by decide +kernel)
def v16 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w7, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p88), (usePool p89), (usePool p19), (usePool p40), (usePool p42), (usePool p90), (usePool p12), (usePool p32), (usePool p35), (usePool p0), (usePool p43), (usePool p91), (usePool p4), (usePool p92)] #[v0] ((((((((((((((((0x50c17 : Nat) <<< 64) ||| 0x179810c71000b0b0) <<< 64) ||| 0x115091b01ae50075) <<< 64) ||| 0x151c551600c00042) <<< 64) ||| 0xa11710001c803501) <<< 64) ||| 0x1120155b731206d0) <<< 64) ||| 0xc02010050007c01c) >>> (((h / 35 + (((((((0xe1720567390 : Nat) <<< 64) ||| 0x43000f00c0423d0) <<< 64) ||| 0x90ca30c000400a1) >>> ((h % 35) * 5)) &&& 31)) % 105) * 4)) &&& 15))) (by decide +kernel)
def p93 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p94 : Pool R T := prefixPool s11 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p95 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p96 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xff000000ff000000)] (by decide +kernel)
def p97 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a, 0xff000000ff000000)] (by decide +kernel)
def p98 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p99 : Pool R T := prefixPool s2 [(0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p100 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p101 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff000000ff000000, 0xffffffff00000000)] (by decide +kernel)
def v17 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p55), (usePool p53), (usePool p93), (usePool p94), (usePool p0), (usePool p95), (joinPools p95 p96), (joinPools p95 p97), (usePool p12), (usePool p35), (usePool p98), (usePool p43), (usePool p37), (usePool p99), (usePool p19), (usePool p100), (usePool p42), (usePool p4), (joinPools p95 p101)] #[v0] ((((((((((((0xad101530c4226 : Nat) <<< 64) ||| 0x896a5240679c2790) <<< 64) ||| 0xc05238ca2c220094) <<< 64) ||| 0x42500a86042b0008) <<< 64) ||| 0x10e0f4a0801280e) >>> (((h / 20 + (((((0xc00a405e0c130 : Nat) <<< 64) ||| 0x510b1810470082c8) >>> ((h % 20) * 6)) &&& 63)) % 62) * 5)) &&& 31))) (by decide +kernel)
def p102 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff000000ff0000, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p103 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff000000ff0000, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p104 : Pool R T := prefixPool s5 [(3, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p105 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p106 : Pool R T := prefixPool s6 [(3, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p107 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff000000ff0000, 0xffffffff00000000)] (by decide +kernel)
def p108 : Pool R T := prefixPool s11 [(3, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p109 : Pool R T := prefixPool s2 [(3, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def w28 := combineObserved 3 w3 w4
def v18 : Closed T 8 := closeState (raw := R) properPN 8 [w28, w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p95), (joinPools p95 p102), (joinPools p95 p103), (usePool p104), (usePool p19), (usePool p105), (usePool p100), (usePool p42), (usePool p106), (usePool p98), (usePool p4), (joinPools p95 p107), (usePool p108), (usePool p77), (usePool p35), (usePool p43), (usePool p37), (usePool p109), (usePool p92)] #[] ((((((((((((0x2929426411 : Nat) <<< 64) ||| 0x806538e45048339) <<< 64) ||| 0x2065188f03c0a006) <<< 64) ||| 0x2022473414850194) <<< 64) ||| 0x103560332014924e) >>> (((h / 20 + (((((0xa4900a47078214 : Nat) <<< 64) ||| 0x300210004600d080) >>> ((h % 20) * 6)) &&& 63)) % 60) * 5)) &&& 31))) (by decide +kernel)
def p110 : Pool R T := prefixPool s6 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p111 : Pool R T := prefixPool s5 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p112 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p113 : Pool R T := prefixPool s11 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
theorem s18 : Slice true R T 0xa0a0a0a0a0a0a0a 5 :=
  slice_correct (ms := fixRows 4 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B57.low
def p114 : Pool R T := prefixPool s18 [] (by decide +kernel)
def p115 : Pool R T := prefixPool s0 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p116 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def v19 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w20, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p110), (usePool p111), (usePool p112), (usePool p113), (usePool p12), (usePool p28), (usePool p114), (usePool p69), (usePool p35), (usePool p115), (usePool p116), (usePool p4), (usePool p25), (usePool p19), (usePool p100), (usePool p42), (usePool p95), (usePool p98), (usePool p77)] #[] ((((((((((((((0xc : Nat) <<< 64) ||| 0xac003040c2006d2) <<< 64) ||| 0xade008622918020a) <<< 64) ||| 0x52e03e301088b280) <<< 64) ||| 0x65084d39160584e) <<< 64) ||| 0xa090a81842e82164) >>> (((h / 20 + (((((0x78d6222e8 : Nat) <<< 64) ||| 0x3088001344302842) >>> ((h % 20) * 5)) &&& 31)) % 65) * 5)) &&& 31))) (by decide +kernel)
def p117 : Pool R T := prefixPool s5 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p118 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p119 : Pool R T := prefixPool s6 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p120 : Pool R T := prefixPool s11 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p121 : Pool R T := prefixPool s0 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p122 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def v20 : Closed T 8 := closeState (raw := R) properPN 8 [w22, w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p77), (usePool p114), (usePool p28), (usePool p117), (usePool p19), (usePool p118), (usePool p100), (usePool p42), (usePool p119), (usePool p4), (usePool p95), (usePool p98), (usePool p120), (usePool p121), (usePool p122), (usePool p25)] #[] ((((((((((((0x3120045202a0 : Nat) <<< 64) ||| 0x292d3c0c1301ea21) <<< 64) ||| 0x1000926635c9028) <<< 64) ||| 0x802040b51c8a00dc) <<< 64) ||| 0x57a52c58001304aa) >>> (((h / 21 + (((((0x21453491a1b4204 : Nat) <<< 64) ||| 0x4150060c2003481) >>> ((h % 21) * 6)) &&& 63)) % 61) * 5)) &&& 31))) (by decide +kernel)
def p123 : Pool R T := prefixPool s6 [(0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p124 : Pool R T := prefixPool s5 [(0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p125 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p126 : Pool R T := prefixPool s11 [(0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p127 : Pool R T := prefixPool s8 [(0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p128 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a, 0xffff000000000000)] (by decide +kernel)
def p129 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a, 0xffff000000000000)] (by decide +kernel)
def p130 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def p131 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def w29 := combineObserved 0 w4 w5
def v21 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w3, w29, w4, w5]
  (fun h => chooseRoute #[(usePool p123), (usePool p124), (usePool p125), (usePool p126), (usePool p78), (usePool p127), (usePool p0), (usePool p95), (joinPools p95 p128), (joinPools p95 p129), (usePool p98), (usePool p43), (usePool p4), (usePool p25), (usePool p19), (usePool p100), (usePool p42), (joinPools p95 p130), (joinPools p95 p131)] #[] ((((((((((((((0x9cc3 : Nat) <<< 64) ||| 0x200803c1ca502080) <<< 64) ||| 0x9d023324109d267b) <<< 64) ||| 0x52c6800200861639) <<< 64) ||| 0x678b020280a062c4) <<< 64) ||| 0x3042380c17a981) >>> (((h / 20 + (((((0x70476000e : Nat) <<< 64) ||| 0x10084211c20) >>> ((h % 20) * 5)) &&& 31)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p132 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s19 : Slice true R T 0x333300003333 5 :=
  slice_correct (ms := fixRows 18 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B3.low
def p133 : Pool R T := prefixPool s19 [] (by decide +kernel)
def v22 : Closed T 8 := closeState (raw := R) properPN 8 [w11, w0, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p132), (usePool p11), (usePool p7), (usePool p6), (usePool p15), (usePool p10), (usePool p13), (usePool p12), (usePool p133)] #[v1] ((((((((((0x8650701020062 : Nat) <<< 64) ||| 0x500111884607025) <<< 64) ||| 0x22010300502a3051) <<< 64) ||| 0x5066240270919600) >>> (((h / 20 + (((((0x1800c00033c484 : Nat) <<< 64) ||| 0x15800124c100144) >>> ((h % 20) * 6)) &&& 63)) % 62) * 4)) &&& 15))) (by decide +kernel)
def p134 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc), (1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p135 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc), (3, 0xaa00aa00aa00aa00, 0xffff0000ffff0000)] (by decide +kernel)
def p136 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc), (3, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
theorem s20 : Slice true R T 0xff00ff00000000 5 :=
  slice_correct (ms := fixRows 8 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B12.low
def p137 : Pool R T := prefixPool s20 [] (by decide +kernel)
def v23 : Closed T 8 := closeState (raw := R) properPN 8 [w11, w10, w0, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p40), (usePool p132), (usePool p9), (usePool p11), (usePool p7), (usePool p15), (usePool p10), (usePool p13), (joinPools p28 p134), (usePool p12), (joinPools p28 p135), (joinPools p28 p136), (usePool p28), (usePool p78), (usePool p137)] #[] ((((((((((((((((0x6 : Nat) <<< 64) ||| 0x2308e03590354203) <<< 64) ||| 0x5097549d99211623) <<< 64) ||| 0x2a1022019350102) <<< 64) ||| 0x2217651491212532) <<< 64) ||| 0x9074263245696610) <<< 64) ||| 0x623309bc2d764292) >>> (((h / 33 + (((((((((0x151da830 : Nat) <<< 64) ||| 0xa303820634780060) <<< 64) ||| 0x4721000c00302180) <<< 64) ||| 0x400042830020080) >>> ((h % 33) * 7)) &&& 127)) % 97) * 4)) &&& 15))) (by decide +kernel)
def p138 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p139 : Pool R T := prefixPool s5 [(1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p140 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p141 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p142 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p143 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p144 : Pool R T := prefixPool s8 [(1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s21 : Slice true R T 0xff000000000000 4 :=
  slice_correct (ms := fixRows 8 48) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p145 : Pool R T := prefixPool s21 [] (by decide +kernel)
def w30 := combineObserved 1 w10 w2
def v24 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w30, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p138), (usePool p139), (usePool p19), (usePool p40), (usePool p12), (usePool p73), (usePool p140), (usePool p141), (usePool p142), (usePool p143), (usePool p42), (usePool p0), (usePool p37), (usePool p43), (usePool p31), (usePool p32), (usePool p51), (usePool p25), (usePool p144), (usePool p145)] #[] ((((((((((((((((((((0x3c0800 : Nat) <<< 64) ||| 0x40c004420099) <<< 64) ||| 0x6085a1400c602c4) <<< 64) ||| 0x6710294824030428) <<< 64) ||| 0x2429214f2618211) <<< 64) ||| 0x8022012200182900) <<< 64) ||| 0xb03dc000420028) <<< 64) ||| 0x8018cd301212000) <<< 64) ||| 0x1219039a40110420) >>> (((h / 36 + (((((((((0x26700f : Nat) <<< 64) ||| 0x5c01c21841c00070) <<< 64) ||| 0x10208000d0c635) <<< 64) ||| 0x108a0061d83030c4) >>> ((h % 36) * 6)) &&& 63)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p146 : Pool R T := prefixPool s5 [(1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0), (3, 0xaa00aa00aa00aa00, 0xffff0000ffff0000)] (by decide +kernel)
def p147 : Pool R T := prefixPool s5 [(1, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0), (3, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p148 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p149 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s22 : Slice true R T 0xaaaaaaaa 5 :=
  slice_correct (ms := fixRows 32 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B56.low
def p150 : Pool R T := prefixPool s22 [] (by decide +kernel)
def v25 : Closed T 8 := closeState (raw := R) properPN 8 [w10, w0, w1, w2, w30, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p144), (usePool p139), (usePool p138), (joinPools p28 p134), (usePool p12), (usePool p140), (usePool p73), (usePool p42), (usePool p142), (joinPools p28 p146), (usePool p143), (joinPools p28 p147), (usePool p19), (usePool p28), (usePool p132), (usePool p70), (usePool p148), (usePool p149), (usePool p150), (usePool p21)] #[] ((((((((((((0x3000021425014202 : Nat) <<< 64) ||| 0x85cc185a40880460) <<< 64) ||| 0x8330424c08945085) <<< 64) ||| 0xd08a24210081080a) <<< 64) ||| 0x84a9f1014eb11453) >>> (((h / 22 + (((((((0x2 : Nat) <<< 64) ||| 0xc0140a0104608788) <<< 64) ||| 0x10450030c0881080) >>> ((h % 22) * 6)) &&& 63)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p151 : Pool R T := prefixPool s5 [(0, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p152 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p153 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa0000000000, 0xcccccccccccccccc)] (by decide +kernel)
def p154 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p155 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa0000000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p156 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p157 : Pool R T := prefixPool s8 [(0, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def w31 := combineObserved 0 w10 w5
def v26 : Closed T 8 := closeState (raw := R) properPN 8 [w31, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p151), (usePool p152), (usePool p40), (joinPools p32 p153), (usePool p42), (usePool p154), (joinPools p32 p155), (usePool p0), (usePool p43), (usePool p156), (usePool p21), (usePool p111), (usePool p157), (usePool p78)] #[] ((((((((((((((((0x51b1b2202 : Nat) <<< 64) ||| 0xa11054000216c210) <<< 64) ||| 0x2d11102b0a27560) <<< 64) ||| 0x8202023120029000) <<< 64) ||| 0xb3bb0003622eb09c) <<< 64) ||| 0x1b1126b7d0a0202) <<< 64) ||| 0x16a2b26608208a9b) >>> (((h / 35 + (((((((((0x1164e : Nat) <<< 64) ||| 0x1449c014508f0115) <<< 64) ||| 0x4a04530018100000) <<< 64) ||| 0x41000104040302) >>> ((h % 35) * 6)) &&& 63)) % 105) * 4)) &&& 15))) (by decide +kernel)
def p158 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p159 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p160 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p161 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0x55ff55ff00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p162 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def p163 : Pool R T := prefixPool s8 [(3, 0xaa00aa00aa00aa00, 0xffffffff00000000)] (by decide +kernel)
def w32 := combineObserved 3 w10 w5
def v27 : Closed T 8 := closeState (raw := R) properPN 8 [w32, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p158), (usePool p19), (usePool p159), (usePool p40), (usePool p42), (usePool p160), (joinPools p32 p161), (usePool p32), (usePool p25), (usePool p21), (usePool p0), (usePool p43), (usePool p162), (usePool p12), (usePool p163), (usePool p145)] #[] ((((((((((((((((0x71522003c09 : Nat) <<< 64) ||| 0x22d952200950109c) <<< 64) ||| 0xd292c9402900750b) <<< 64) ||| 0x9c98c50bce20000) <<< 64) ||| 0x722000209225e007) <<< 64) ||| 0x932d000da2f27045) <<< 64) ||| 0x220250000092160a) >>> (((h / 36 + (((((((0x28ca358424106 : Nat) <<< 64) ||| 0xba0024394010006) <<< 64) ||| 0x27000a10c0488460) >>> ((h % 36) * 5)) &&& 31)) % 107) * 4)) &&& 15))) (by decide +kernel)
def p164 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p165 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def v28 : Closed T 8 := closeState (raw := R) properPN 8 [w10, w12, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p21), (usePool p25), (usePool p35), (usePool p45), (usePool p164), (usePool p28), (usePool p22), (usePool p23), (usePool p19), (usePool p165), (usePool p17), (usePool p145)] #[v2] ((((((((((((((((0x407894964100 : Nat) <<< 64) ||| 0x4a404b6004054910) <<< 64) ||| 0x50900401460940) <<< 64) ||| 0x2b60406900359427) <<< 64) ||| 0x8045470400404324) <<< 64) ||| 0x5516800340004065) <<< 64) ||| 0x68706484047478c0) >>> (((h / 34 + (((((((((0x183 : Nat) <<< 64) ||| 0x400a040ac00020) <<< 64) ||| 0x840c408530c08008) <<< 64) ||| 0x40ca000000202600) >>> ((h % 34) * 6)) &&& 63)) % 108) * 4)) &&& 15))) (by decide +kernel)
def p166 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf0f00000f0f0000, 0xaa00aa00aa00aa00)] (by decide +kernel)
def p167 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f00000f0f0000, 0xaa00aa00aa00aa00)] (by decide +kernel)
def p168 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p169 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p170 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p171 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p172 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f00000f0f0000, 0xffffffff00000000)] (by decide +kernel)
def p173 : Pool R T := prefixPool s8 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p174 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p175 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def w33 := combineObserved 3 w2 w4
def v29 : Closed T 8 := closeState (raw := R) properPN 8 [w33, w10, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p148), (joinPools p148 p166), (joinPools p148 p167), (usePool p168), (usePool p19), (usePool p169), (usePool p132), (usePool p149), (usePool p140), (joinPools p148 p170), (joinPools p148 p171), (usePool p21), (joinPools p148 p172), (usePool p173), (usePool p174), (usePool p133), (usePool p78), (usePool p42), (usePool p73), (usePool p43), (usePool p175), (usePool p145)] #[] ((((((((((((((0x19b12640105 : Nat) <<< 64) ||| 0x1812003c0b08281a) <<< 64) ||| 0x150f05a24084e640) <<< 64) ||| 0x4434aa022655685) <<< 64) ||| 0xc0010c92244f3d8c) <<< 64) ||| 0x1028cc20c3002634) >>> (((h / 24 + (((((0xeb22b13 : Nat) <<< 64) ||| 0x7a6140531540c142) >>> ((h % 24) * 4)) &&& 15)) % 73) * 5)) &&& 31))) (by decide +kernel)
theorem s23 : Slice true R T 0xf0f0f0f00000000 5 :=
  slice_correct (ms := fixRows 4 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B29.low
def p176 : Pool R T := prefixPool s23 [] (by decide +kernel)
def p177 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p178 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p179 : Pool R T := prefixPool s0 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p180 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def v30 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w10, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p32), (usePool p176), (usePool p150), (usePool p137), (usePool p84), (usePool p19), (usePool p27), (usePool p177), (usePool p132), (usePool p21), (usePool p140), (usePool p35), (usePool p148), (usePool p149), (usePool p26), (usePool p178), (usePool p42), (usePool p73), (usePool p179), (usePool p180), (usePool p25)] #[v1, v2] ((((((((((((((0x29ef83ae4194c7 : Nat) <<< 64) ||| 0xa450b4016001e609) <<< 64) ||| 0x80144b970b1d4045) <<< 64) ||| 0x40d09c085ac2c3ac) <<< 64) ||| 0x40a8ec0200d9263) <<< 64) ||| 0x538cc218003a9cea) >>> (((h / 25 + (((((((0x11081 : Nat) <<< 64) ||| 0x8f18178100301004) <<< 64) ||| 0x1a04002287003543) >>> ((h % 25) * 6)) &&& 63)) % 75) * 5)) &&& 31))) (by decide +kernel)
def p181 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p182 : Pool R T := prefixPool s5 [(1, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p183 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p184 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p185 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s24 : Slice true R T 0xaa000000aa0000 4 :=
  slice_correct (ms := fixRows 8 17) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B55.low
def p186 : Pool R T := prefixPool s24 [] (by decide +kernel)
def w34 := combineObserved 2 w0 w3
def w35 := combineObserved 1 w34 w2
def v31 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w35, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p181), (usePool p182), (usePool p70), (usePool p19), (usePool p12), (usePool p40), (usePool p139), (usePool p35), (usePool p183), (usePool p76), (usePool p80), (usePool p0), (usePool p69), (usePool p43), (usePool p184), (usePool p32), (usePool p25), (usePool p185), (usePool p186)] #[] ((((((((((((((((((((0x72 : Nat) <<< 64) ||| 0x1684802168000031) <<< 64) ||| 0xc7081d0002210450) <<< 64) ||| 0x1404050346838008) <<< 64) ||| 0xac0863c23006246) <<< 64) ||| 0xc10940f0041200) <<< 64) ||| 0x4018800008c) <<< 64) ||| 0x41400e03840c0460) <<< 64) ||| 0xe00200772820) >>> (((h / 35 + (((((((((0xe335 : Nat) <<< 64) ||| 0x6821000800c104c1) <<< 64) ||| 0xcb0220401040803c) <<< 64) ||| 0x904b10a3c0188003) >>> ((h % 35) * 6)) &&& 63)) % 104) * 5)) &&& 31))) (by decide +kernel)
def p187 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xffffffff00000000)] (by decide +kernel)
def p188 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa, 0xffffffff00000000)] (by decide +kernel)
def p189 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xffffffff00000000)] (by decide +kernel)
def p190 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xff55ff5500000000)] (by decide +kernel)
def p191 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xffffffff00000000)] (by decide +kernel)
def p192 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def w36 := combineObserved 3 w34 w5
def v32 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w36, w4, w5]
  (fun h => chooseRoute #[(usePool p187), (usePool p188), (usePool p35), (usePool p21), (usePool p19), (usePool p151), (usePool p40), (usePool p189), (usePool p42), (joinPools p32 p190), (usePool p32), (usePool p191), (usePool p186), (usePool p192), (usePool p25), (usePool p0), (usePool p43), (usePool p158)] #[] ((((((((((((((((((((0x200200080 : Nat) <<< 64) ||| 0x20501a700000000) <<< 64) ||| 0x40044002c200340) <<< 64) ||| 0x709c000840873401) <<< 64) ||| 0x12cef68401036000) <<< 64) ||| 0x4000b00112d2551) <<< 64) ||| 0x8006bc2052c44088) <<< 64) ||| 0x70b4040a9a40ac0) <<< 64) ||| 0x309c2d0040054400) >>> (((h / 35 + (((((((((0xd8c0 : Nat) <<< 64) ||| 0x2c01000442864020) <<< 64) ||| 0x4008a01300900a04) <<< 64) ||| 0x2005040182041341) >>> ((h % 35) * 6)) &&& 63)) % 112) * 5)) &&& 31))) (by decide +kernel)
def p193 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p194 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa, 0xf0f00000f0f0000)] (by decide +kernel)
def p195 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xaa00aa00aa00aa, 0xf0f00000f0f0000)] (by decide +kernel)
def p196 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p197 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p198 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p199 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p200 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p201 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f00000f0f0000, 0xffffffff00000000)] (by decide +kernel)
def v33 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w33, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p193), (joinPools p193 p194), (joinPools p193 p195), (usePool p173), (usePool p168), (usePool p196), (usePool p174), (usePool p42), (usePool p183), (usePool p197), (usePool p43), (usePool p175), (usePool p186), (usePool p19), (usePool p198), (joinPools p193 p199), (joinPools p193 p200), (usePool p192), (joinPools p193 p201)] #[] ((((((((((((0x4948c000654c9263 : Nat) <<< 64) ||| 0x8101028a60304059) <<< 64) ||| 0x8c9515a651a6408c) <<< 64) ||| 0x217a56f280c0038e) <<< 64) ||| 0x22a831716080c921) >>> (((h / 21 + (((((0x1c15a90003 : Nat) <<< 64) ||| 0xc06eb238041a3400) >>> ((h % 21) * 5)) &&& 31)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p202 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def v34 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p26), (usePool p69), (usePool p150), (usePool p32), (usePool p27), (usePool p202), (usePool p178), (usePool p42), (usePool p183), (usePool p179), (usePool p180), (usePool p192), (usePool p25), (usePool p84), (usePool p19), (usePool p198), (usePool p193), (usePool p197)] #[] ((((((((((((((0xc04906d : Nat) <<< 64) ||| 0x29d210b171305254) <<< 64) ||| 0x99c43a9a54c54f4b) <<< 64) ||| 0x120ac010800f021) <<< 64) ||| 0x8501800084a50180) <<< 64) ||| 0x1140c0c80669608) >>> (((h / 23 + (((((((0x2f1 : Nat) <<< 64) ||| 0x214608654304220) <<< 64) ||| 0x510014e00335500d) >>> ((h % 23) * 6)) &&& 63)) % 70) * 5)) &&& 31))) (by decide +kernel)
def p203 : Pool R T := prefixPool s11 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p204 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa, 0xffff000000000000)] (by decide +kernel)
def p205 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xaa00aa00aa00aa, 0xffff000000000000)] (by decide +kernel)
def p206 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xffff000000000000)] (by decide +kernel)
def p207 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def p208 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def v35 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w0, w1, w2, w3, w29, w4, w5]
  (fun h => chooseRoute #[(usePool p127), (usePool p124), (usePool p203), (usePool p126), (usePool p123), (usePool p186), (usePool p0), (usePool p193), (joinPools p193 p204), (joinPools p193 p205), (usePool p197), (usePool p43), (usePool p192), (usePool p25), (usePool p19), (usePool p198), (usePool p183), (joinPools p193 p206), (joinPools p193 p207), (joinPools p193 p208)] #[] ((((((((((((0x19ced73c4c018a01 : Nat) <<< 64) ||| 0x820a3480e685f108) <<< 64) ||| 0x42a385890b187224) <<< 64) ||| 0x4059800010476000) <<< 64) ||| 0x162d868226838940) >>> (((h / 20 + (((((0xe011 : Nat) <<< 64) ||| 0x11ff364901308310) >>> ((h % 20) * 4)) &&& 15)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p209 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p210 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p211 : Pool R T := prefixPool s11 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p212 : Pool R T := prefixPool s0 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p213 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p214 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p215 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p216 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p217 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xaaaa0000aaaa0000, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p218 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaa0000aaaa0000, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p219 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p220 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaa0000aaaa0000, 0xffffffff00000000)] (by decide +kernel)
def p221 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p222 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p223 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def w37 := combineObserved 0 w0 w4
def v36 : Closed T 8 := closeState (raw := R) properPN 8 [w37, w0, w1, w2, w3, w14, w4, w5]
  (fun h => chooseRoute #[(usePool p209), (usePool p141), (usePool p210), (usePool p211), (usePool p42), (joinPools p212 p213), (usePool p212), (usePool p214), (joinPools p212 p215), (joinPools p212 p216), (usePool p0), (joinPools p212 p217), (joinPools p212 p218), (usePool p219), (joinPools p212 p220), (usePool p28), (usePool p221), (usePool p19), (usePool p222), (usePool p43), (usePool p150), (usePool p223)] #[] ((((((((((((((0x22801c7578002 : Nat) <<< 64) ||| 0x5989308660904027) <<< 64) ||| 0xc000b20b318c289) <<< 64) ||| 0x4466c0c9a194a01c) <<< 64) ||| 0xe09c6503d4ec2344) <<< 64) ||| 0x6528ea0800711c01) >>> (((h / 24 + (((((((0x7c40 : Nat) <<< 64) ||| 0x14000318c0304) <<< 64) ||| 0xc0072c6040101186) >>> ((h % 24) * 6)) &&& 63)) % 74) * 5)) &&& 31))) (by decide +kernel)
def p224 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (1, 0xf0f0f0f00000000, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p225 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (2, 0xf0f0f0f00000000, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p226 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p227 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (1, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p228 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def v37 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w37, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p179), (joinPools p179 p224), (joinPools p179 p225), (usePool p84), (usePool p19), (usePool p27), (usePool p226), (usePool p222), (usePool p223), (usePool p214), (usePool p69), (usePool p221), (usePool p180), (usePool p43), (usePool p178), (usePool p42), (joinPools p179 p227), (joinPools p179 p228), (usePool p25), (usePool p150)] #[] ((((((((((((((((0x214a3b56 : Nat) <<< 64) ||| 0x6080c00028502400) <<< 64) ||| 0x628320a00e3800d0) <<< 64) ||| 0x4ce3100070992d00) <<< 64) ||| 0x3254001a003bc) <<< 64) ||| 0x689ccb5002c9800) <<< 64) ||| 0x14c0af208ca53943) >>> (((h / 21 + (((((0xa2d09384c : Nat) <<< 64) ||| 0x2014032944258825) >>> ((h % 21) * 5)) &&& 31)) % 83) * 5)) &&& 31))) (by decide +kernel)
def p229 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xff00ff00000000, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p230 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (2, 0xff00ff00000000, 0xaaaa0000aaaa0000)] (by decide +kernel)
def p231 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p232 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p233 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p234 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p235 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xaaaa0000aaaa0000, 0xffffffff00000000)] (by decide +kernel)
def v38 : Closed T 8 := closeState (raw := R) properPN 8 [w22, w37, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p121), (joinPools p121 p229), (joinPools p121 p230), (usePool p117), (usePool p19), (usePool p231), (usePool p222), (usePool p214), (usePool p145), (usePool p221), (usePool p223), (usePool p122), (usePool p43), (usePool p120), (usePool p119), (joinPools p121 p232), (joinPools p121 p233), (joinPools p121 p234), (usePool p25), (joinPools p121 p235), (usePool p150)] #[] ((((((((((((((((0x316d34d6 : Nat) <<< 64) ||| 0x621d0c5040f21800) <<< 64) ||| 0x26058024000c05) <<< 64) ||| 0x9820680000040003) <<< 64) ||| 0xe80300e0004a95ce) <<< 64) ||| 0xa440562181c422e1) <<< 64) ||| 0x25002e5859159462) >>> (((h / 22 + (((((((0x2 : Nat) <<< 64) ||| 0x4c8c05c804000200) <<< 64) ||| 0x408500128c000081) >>> ((h % 22) * 6)) &&& 63)) % 83) * 5)) &&& 31))) (by decide +kernel)
def p236 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p237 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p238 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p239 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v39 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w13, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p236), (usePool p237), (usePool p19), (usePool p40), (usePool p4), (usePool p32), (usePool p86), (usePool p33), (usePool p238), (usePool p239), (usePool p12), (usePool p35), (usePool p31), (usePool p0), (usePool p37), (usePool p43), (usePool p36), (usePool p42)] #[v5, v4, v3] ((((((((((((((((((((0x22109c2c0300001 : Nat) <<< 64) ||| 0xd20484603ac00090) <<< 64) ||| 0xe00002a385200000) <<< 64) ||| 0x748c00081a601c07) <<< 64) ||| 0x7882193921040010) <<< 64) ||| 0x2401001730502d70) <<< 64) ||| 0x4283c00004e0400) <<< 64) ||| 0x2e028213a5250843) <<< 64) ||| 0x48400000e060001) >>> (((h / 35 + (((((((0x28529229060 : Nat) <<< 64) ||| 0x210844509c042050) <<< 64) ||| 0x5800e3010120003) >>> ((h % 35) * 5)) &&& 31)) % 114) * 5)) &&& 31))) (by decide +kernel)
def p240 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0), (1, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p241 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p242 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaa00000000, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaa00000000, 0xffff0000ffff0000)] (by decide +kernel)
def p243 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def p244 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)] (by decide +kernel)
def v40 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w0, w1, w2, w13, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p239), (usePool p237), (usePool p236), (usePool p33), (usePool p32), (usePool p86), (usePool p42), (joinPools p32 p240), (joinPools p32 p241), (usePool p36), (joinPools p32 p242), (usePool p19), (usePool p28), (usePool p243), (usePool p84), (usePool p51), (usePool p238), (usePool p69), (usePool p45), (usePool p54), (usePool p244)] #[] ((((((((((((((0xf0acc1 : Nat) <<< 64) ||| 0x208210803442c942) <<< 64) ||| 0xdc0004030104364) <<< 64) ||| 0x4d480a0505a9880) <<< 64) ||| 0x240cc609002200a4) <<< 64) ||| 0x210c8b18e2121c43) >>> (((h / 23 + (((((((0x1cb : Nat) <<< 64) ||| 0x9f04030109218444) <<< 64) ||| 0x190ca2410c0200) >>> ((h % 23) * 6)) &&& 63)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p245 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p246 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p247 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p248 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p249 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p250 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00), (3, 0xaaaaaaaa00000000, 0xffff0000ffff0000)] (by decide +kernel)
def w38 := combineObserved 1 w12 w3
def v41 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w0, w1, w2, w3, w38, w4, w5]
  (fun h => chooseRoute #[(usePool p245), (usePool p246), (usePool p247), (usePool p248), (joinPools p32 p240), (usePool p32), (usePool p45), (usePool p35), (usePool p12), (usePool p249), (joinPools p32 p250), (usePool p28), (usePool p25), (usePool p19), (usePool p243), (usePool p51), (usePool p33), (usePool p54), (usePool p244)] #[] ((((((((((((((0x12822600c00099a0 : Nat) <<< 64) ||| 0x485a70102050a0d7) <<< 64) ||| 0x5e60010e698c030) <<< 64) ||| 0xa0b034a11164513c) <<< 64) ||| 0xa1100ec004cc8852) <<< 64) ||| 0x5082426882219425) >>> (((h / 24 + (((((((0xb862 : Nat) <<< 64) ||| 0xd00454100024004) <<< 64) ||| 0x5010cc0800c5040) >>> ((h % 24) * 6)) &&& 63)) % 77) * 5)) &&& 31))) (by decide +kernel)
def p251 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p252 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p253 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p254 : Pool R T := prefixPool s2 [(3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def v42 : Closed T 8 := closeState (raw := R) properPN 8 [w17, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p251), (usePool p19), (usePool p252), (usePool p40), (usePool p42), (usePool p41), (usePool p12), (usePool p21), (usePool p0), (usePool p43), (usePool p253), (usePool p25), (usePool p254), (usePool p32), (usePool p45), (usePool p78)] #[v7, v6] ((((((((((((((((((((0x280 : Nat) <<< 64) ||| 0x1000c01448128) <<< 64) ||| 0x53084c298460100) <<< 64) ||| 0x9130453044c00140) <<< 64) ||| 0x13d6c12620300000) <<< 64) ||| 0x94c0019400004001) <<< 64) ||| 0x441281c060800300) <<< 64) ||| 0x139804080011c0) <<< 64) ||| 0xc52c04619a32886c) >>> (((h / 35 + (((((((((0x2c1ae : Nat) <<< 64) ||| 0x6400f0c60030400) <<< 64) ||| 0x840f500000110004) <<< 64) ||| 0x408000300b5812c0) >>> ((h % 35) * 6)) &&& 63)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p255 : Pool R T := prefixPool s2 [(3, 0xaaaaaaaa00000000, 0xff00ff00ff00ff00), (3, 0xaaaaaaaa00000000, 0xffff0000ffff0000)] (by decide +kernel)
def v43 : Closed T 8 := closeState (raw := R) properPN 8 [w17, w12, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p45), (usePool p25), (usePool p254), (usePool p251), (usePool p19), (usePool p252), (usePool p243), (usePool p33), (usePool p51), (usePool p69), (usePool p32), (usePool p151), (usePool p54), (usePool p244), (usePool p246), (usePool p41), (joinPools p32 p241), (usePool p12), (usePool p253), (joinPools p32 p255), (usePool p28), (usePool p23)] #[] ((((((((((((((0x2a0942896080c8d : Nat) <<< 64) ||| 0x4c1664808018672) <<< 64) ||| 0x14a1710cb18cab3a) <<< 64) ||| 0xdd2489a010224328) <<< 64) ||| 0xc6210c0006643156) <<< 64) ||| 0x15da045556923c64) >>> (((h / 24 + (((((((0x130 : Nat) <<< 64) ||| 0x5a14c14645398828) <<< 64) ||| 0x505000151600d101) >>> ((h % 24) * 6)) &&& 63)) % 76) * 5)) &&& 31))) (by decide +kernel)
def p256 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaa00000000, 0xffff0000ffff0000)] (by decide +kernel)
def p257 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xaaaaaaaa00000000, 0xffff0000ffff0000)] (by decide +kernel)
def p258 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0x55550000ffff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p259 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0x55550000ffff0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p260 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0x55550000ffff0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p261 : Pool R T := prefixPool s2 [(3, 0xaaaaaaaa00000000, 0xffff0000ffff0000)] (by decide +kernel)
def p262 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xaaaaaaaa00000000, 0xffff0000ffff0000)] (by decide +kernel)
def w39 := combineObserved 3 w12 w4
def v44 : Closed T 8 := closeState (raw := R) properPN 8 [w39, w12, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p43), (usePool p244), (usePool p256), (usePool p19), (usePool p257), (usePool p243), (usePool p33), (joinPools p54 p258), (usePool p54), (joinPools p54 p259), (joinPools p54 p260), (usePool p25), (usePool p261), (usePool p262), (joinPools p32 p242), (usePool p32), (joinPools p32 p250), (joinPools p32 p255), (usePool p0), (usePool p28)] #[] ((((((((((((((((((0x9 : Nat) <<< 64) ||| 0xe809000009401000) <<< 64) ||| 0x2110626850093c04) <<< 64) ||| 0x9b08018800130116) <<< 64) ||| 0x104603c010900058) <<< 64) ||| 0xa02386063ce8208) <<< 64) ||| 0x424082c4342f0800) <<< 64) ||| 0x20c700240400426) >>> (((h / 24 + (((((0xba018702 : Nat) <<< 64) ||| 0xa3d0e063020b3028) >>> ((h % 24) * 4)) &&& 15)) % 91) * 5)) &&& 31))) (by decide +kernel)
def p263 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v45 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w0, w1, w2, w3, w14, w4, w5]
  (fun h => chooseRoute #[(usePool p219), (usePool p141), (usePool p263), (usePool p211), (usePool p42), (usePool p51), (usePool p33), (usePool p86), (usePool p157), (usePool p35), (usePool p45), (usePool p32), (usePool p212), (usePool p209), (usePool p28), (usePool p19), (usePool p243), (usePool p54), (usePool p244), (usePool p25)] #[v7, v8, v3] ((((((((((((((((0x26582c0 : Nat) <<< 64) ||| 0xa18c925002f53020) <<< 64) ||| 0x18b6129e0598d16) <<< 64) ||| 0x54021280f3c43308) <<< 64) ||| 0x4255344b08120316) <<< 64) ||| 0x614d249000ca485c) <<< 64) ||| 0x6229006a4c049202) >>> (((h / 28 + (((((((((0x7 : Nat) <<< 64) ||| 0x1258025a0c299020) <<< 64) ||| 0x4040ca0258080) <<< 64) ||| 0xa207870e14083) >>> ((h % 28) * 7)) &&& 127)) % 82) * 5)) &&& 31))) (by decide +kernel)
theorem s25 : Slice true R T 0xf000f000f000f00 5 :=
  slice_correct (ms := fixRows 4 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B44.low
def p264 : Pool R T := prefixPool s25 [] (by decide +kernel)
def p265 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p266 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p267 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p268 : Pool R T := prefixPool s0 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p269 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w40 := combineObserved 3 w2 w3
def v46 : Closed T 8 := closeState (raw := R) properPN 8 [w40, w12, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p32), (usePool p264), (usePool p69), (usePool p51), (usePool p70), (usePool p19), (usePool p76), (usePool p265), (usePool p243), (usePool p45), (usePool p33), (usePool p54), (usePool p244), (usePool p23), (usePool p266), (usePool p25), (usePool p267), (usePool p42), (usePool p86), (usePool p35), (usePool p268), (usePool p269), (usePool p145)] #[] ((((((((((((((0x9ac0b332564bcd5 : Nat) <<< 64) ||| 0x5d050621f1b9c032) <<< 64) ||| 0x1c87958611950169) <<< 64) ||| 0xc08725ce42200380) <<< 64) ||| 0x1c0147c50b0041) <<< 64) ||| 0x4001eb054e0029e1) >>> (((h / 25 + (((((((0x3208a0 : Nat) <<< 64) ||| 0x210204730800100) <<< 64) ||| 0xa3db7070c83911c4) >>> ((h % 25) * 6)) &&& 63)) % 78) * 5)) &&& 31))) (by decide +kernel)
def p270 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xf0f00000f0f0000, 0xaaaaaaaa00000000)] (by decide +kernel)
def p271 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f00000f0f0000, 0xaaaaaaaa00000000)] (by decide +kernel)
def p272 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p273 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p274 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def v47 : Closed T 8 := closeState (raw := R) properPN 8 [w33, w12, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p54), (joinPools p54 p270), (joinPools p54 p271), (usePool p168), (usePool p19), (usePool p272), (usePool p243), (usePool p244), (usePool p33), (joinPools p54 p273), (joinPools p54 p274), (usePool p175), (usePool p25), (usePool p174), (usePool p42), (usePool p86), (usePool p78), (usePool p173), (usePool p43), (usePool p145), (usePool p186)] #[] ((((((((((((((((0xcaa2605bd4 : Nat) <<< 64) ||| 0x7315883200418020) <<< 64) ||| 0x490cd70489300cd4) <<< 64) ||| 0xa4226c8342008501) <<< 64) ||| 0xc098b021801d3011) <<< 64) ||| 0x18404980068800) <<< 64) ||| 0xc09242499e06050c) >>> (((h / 26 + (((((((0x20030cd8480005 : Nat) <<< 64) ||| 0xcd84040520100280) <<< 64) ||| 0x900a105830a2c080) >>> ((h % 26) * 7)) &&& 127)) % 85) * 5)) &&& 31))) (by decide +kernel)
def p275 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def p276 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000)] (by decide +kernel)
def v48 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w12, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p27), (usePool p19), (usePool p42), (usePool p33), (usePool p32), (usePool p275), (usePool p25), (usePool p237), (usePool p69), (usePool p54), (usePool p276), (usePool p26), (usePool p92)] #[v2, v9] ((((((((((((((((0x9431b34544 : Nat) <<< 64) ||| 0x3a0315365d505545) <<< 64) ||| 0x7500003a550) <<< 64) ||| 0x30045654000a4509) <<< 64) ||| 0x454501538500a2c) <<< 64) ||| 0x4034e30035500014) <<< 64) ||| 0x3200545b5302a) >>> (((h / 34 + (((((((0x1e : Nat) <<< 64) ||| 0x4041e00291f030d5) <<< 64) ||| 0x93a3102203a71b2) >>> ((h % 34) * 4)) &&& 15)) % 106) * 4)) &&& 15))) (by decide +kernel)
def p277 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p278 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xaaaaaaaa00000000, 0xff000000ff000000)] (by decide +kernel)
def p279 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (2, 0xaaaaaaaa00000000, 0xff000000ff000000)] (by decide +kernel)
def p280 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000)] (by decide +kernel)
def v49 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p99), (usePool p53), (usePool p277), (usePool p94), (usePool p55), (usePool p37), (usePool p0), (usePool p54), (joinPools p54 p278), (joinPools p54 p279), (usePool p12), (usePool p35), (usePool p244), (usePool p43), (usePool p19), (usePool p23), (usePool p243), (usePool p33), (joinPools p54 p280), (usePool p25)] #[v9] ((((((((((((((((0x42 : Nat) <<< 64) ||| 0xf3ace04b0ce0048c) <<< 64) ||| 0x324709860314021) <<< 64) ||| 0x41800b2800091011) <<< 64) ||| 0x669784001022b01c) <<< 64) ||| 0xc07440c9894411d4) <<< 64) ||| 0x1d933a020685a0) >>> (((h / 24 + (((((0x50b653212a0950 : Nat) <<< 64) ||| 0x188655152022400) >>> ((h % 24) * 5)) &&& 31)) % 79) * 5)) &&& 31))) (by decide +kernel)
def p281 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xff000000ff0000, 0xaaaaaaaa00000000)] (by decide +kernel)
def p282 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xff000000ff0000, 0xaaaaaaaa00000000)] (by decide +kernel)
def p283 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xff000000ff0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p284 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p285 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xff000000ff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p286 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (3, 0xff000000ff0000, 0xffffffff00000000)] (by decide +kernel)
def v50 : Closed T 8 := closeState (raw := R) properPN 8 [w28, w12, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p54), (joinPools p54 p281), (joinPools p54 p282), (usePool p104), (usePool p19), (joinPools p54 p283), (usePool p284), (usePool p243), (usePool p33), (joinPools p54 p285), (usePool p244), (usePool p109), (usePool p25), (joinPools p54 p286), (usePool p108), (usePool p106), (usePool p37), (usePool p157), (usePool p35), (usePool p45), (usePool p43), (usePool p92)] #[] ((((((((((((((((((0x2 : Nat) <<< 64) ||| 0xc1c460215616ac9) <<< 64) ||| 0x5258935c0eb59cab) <<< 64) ||| 0x200122500800) <<< 64) ||| 0x540c03a29030070a) <<< 64) ||| 0x2168173a3c14601) <<< 64) ||| 0xa421427585006308) <<< 64) ||| 0x1a2eb23102761de1) >>> (((h / 27 + (((((((0x2400438803040 : Nat) <<< 64) ||| 0x410c441400100001) <<< 64) ||| 0x80045c2000004011) >>> ((h % 27) * 7)) &&& 127)) % 90) * 5)) &&& 31))) (by decide +kernel)
def p287 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p288 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def v51 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w0, w1, w2, w20, w3, w4]
  (fun h => chooseRoute #[(usePool p25), (usePool p111), (usePool p287), (usePool p61), (usePool p32), (usePool p19), (usePool p35), (usePool p45), (usePool p23), (usePool p288), (usePool p186), (usePool p54)] #[v10] ((((((((((((((((0x920 : Nat) <<< 64) ||| 0x3122021121518030) <<< 64) ||| 0xb50042b291282010) <<< 64) ||| 0x1202271457289194) <<< 64) ||| 0x10742659a432121) <<< 64) ||| 0x220401c242910493) <<< 64) ||| 0x1324017038623083) >>> (((h / 33 + (((((((0x8 : Nat) <<< 64) ||| 0x2190441810023056) <<< 64) ||| 0x8403423000001203) >>> ((h % 33) * 4)) &&& 15)) % 100) * 4)) &&& 15))) (by decide +kernel)
def p289 : Pool R T := prefixPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p290 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p291 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xffff000000000000)] (by decide +kernel)
def p292 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000), (2, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def v52 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w0, w1, w2, w3, w29, w4]
  (fun h => chooseRoute #[(usePool p25), (usePool p124), (usePool p289), (usePool p290), (usePool p32), (usePool p19), (usePool p43), (usePool p244), (usePool p54), (usePool p145), (usePool p51), (joinPools p54 p291), (joinPools p54 p292), (usePool p256)] #[] ((((((((((((((((0x701 : Nat) <<< 64) ||| 0xc021172209b2081) <<< 64) ||| 0x2401a38205108722) <<< 64) ||| 0x8162698481400521) <<< 64) ||| 0x2024580000037431) <<< 64) ||| 0x817271172872731) <<< 64) ||| 0x221d110330123530) >>> (((h / 33 + (((((((((0x112342800 : Nat) <<< 64) ||| 0x1e48604083020e0) <<< 64) ||| 0x4000020000114000) <<< 64) ||| 0x8000240820408280) >>> ((h % 33) * 7)) &&& 127)) % 99) * 4)) &&& 15))) (by decide +kernel)
def p293 : Pool R T := prefixPool s11 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p294 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p295 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p296 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
theorem s26 : Slice true R T 0x5555555500000000 5 :=
  slice_correct (ms := fixRows 1 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B8.low
def p297 : Pool R T := prefixPool s26 [] (by decide +kernel)
def w41 := combineObserved 0 w0 w14
def v53 : Closed T 8 := closeState (raw := R) properPN 8 [w41, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p139), (usePool p141), (usePool p293), (usePool p40), (usePool p19), (usePool p73), (usePool p12), (usePool p294), (usePool p42), (usePool p0), (usePool p28), (usePool p43), (usePool p295), (usePool p32), (usePool p25), (usePool p296), (usePool p297)] #[] ((((((((((((((((((((0x1a24206222 : Nat) <<< 64) ||| 0x5a82010b18868634) <<< 64) ||| 0xb40c43109608004) <<< 64) ||| 0x4238cb0008c0) <<< 64) ||| 0x7004018043100231) <<< 64) ||| 0xc44c589a51844012) <<< 64) ||| 0xa3440631820f2c1) <<< 64) ||| 0x3821ee0000b1084) <<< 64) ||| 0x3581080a80850da3) >>> (((h / 37 + (((((((((0x568105a : Nat) <<< 64) ||| 0x4450021c78860430) <<< 64) ||| 0x8410808500110220) <<< 64) ||| 0x8002542240043085) >>> ((h % 37) * 6)) &&& 63)) % 110) * 5)) &&& 31))) (by decide +kernel)
def p298 : Pool R T := prefixPool s11 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xfff0fff0fff0fff0, 0xffffffff00000000)] (by decide +kernel)
def p299 : Pool R T := prefixPool s6 [(0, 0xfff0fff0fff0fff0, 0xffffffff00000000)] (by decide +kernel)
def p300 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xfff0fff0fff0fff0, 0xffffffff00000000)] (by decide +kernel)
def p301 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xfff0fff000000000)] (by decide +kernel)
def p302 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xfff0fff0fff0fff0, 0xffffffff00000000)] (by decide +kernel)
def w42 := combineObserved 0 w14 w5
def v54 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w42, w4, w5]
  (fun h => chooseRoute #[(usePool p298), (usePool p299), (usePool p300), (usePool p35), (usePool p32), (usePool p19), (joinPools p32 p301), (usePool p150), (usePool p302), (usePool p219), (usePool p40), (usePool p89), (usePool p42), (usePool p188), (usePool p25), (usePool p0), (usePool p43)] #[] ((((((((((((((((((((0x5e3524250812448 : Nat) <<< 64) ||| 0x830018100020000) <<< 64) ||| 0xc102c80408032800) <<< 64) ||| 0x9080000800f00000) <<< 64) ||| 0x240020a40019c024) <<< 64) ||| 0x4020111220800000) <<< 64) ||| 0x1c94052000800484) <<< 64) ||| 0x414052d4b1010000) <<< 64) ||| 0xc224600000102840) >>> (((h / 37 + (((((((0x1561 : Nat) <<< 64) ||| 0x1410b375c40942) <<< 64) ||| 0x2102551332000020) >>> ((h % 37) * 4)) &&& 15)) % 115) * 5)) &&& 31))) (by decide +kernel)
def p303 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xffff000000000000)] (by decide +kernel)
def p304 : Pool R T := prefixPool s11 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xffff0000ffff0000, 0xffffffff00000000)] (by decide +kernel)
def p305 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xffff000000000000)] (by decide +kernel)
def p306 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def p307 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def p308 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xfff0fff0fff0fff0, 0xffff000000000000)] (by decide +kernel)
def p309 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xfff0fff0fff0fff0, 0xffff000000000000)] (by decide +kernel)
def v55 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w14, w29, w4, w5]
  (fun h => chooseRoute #[(usePool p297), (usePool p124), (usePool p127), (usePool p212), (usePool p141), (joinPools p212 p303), (usePool p51), (usePool p219), (usePool p304), (usePool p126), (usePool p211), (usePool p123), (usePool p42), (joinPools p212 p305), (joinPools p212 p306), (joinPools p212 p307), (usePool p0), (joinPools p212 p308), (joinPools p212 p309), (usePool p209), (usePool p43), (usePool p32), (usePool p25)] #[] ((((((((((((((0x44605156f04067 : Nat) <<< 64) ||| 0x219761806b09d229) <<< 64) ||| 0xadb498c165c1f371) <<< 64) ||| 0x1163c84b4016b450) <<< 64) ||| 0xe00546ca1c5238e0) <<< 64) ||| 0xa744284818364267) >>> (((h / 25 + (((((((0x11010 : Nat) <<< 64) ||| 0x8007318305904014) <<< 64) ||| 0x30075a82c420400e) >>> ((h % 25) * 6)) &&& 63)) % 75) * 5)) &&& 31))) (by decide +kernel)
def p310 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p311 : Pool R T := prefixPool s6 [(3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p312 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p313 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p314 : Pool R T := prefixPool s8 [(3, 0xf000f000f000f00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def w43 := combineObserved 3 w40 w0
def v56 : Closed T 8 := closeState (raw := R) properPN 8 [w43, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p70), (usePool p310), (usePool p40), (usePool p19), (usePool p76), (usePool p182), (usePool p139), (usePool p311), (usePool p80), (usePool p0), (usePool p28), (usePool p43), (usePool p312), (usePool p32), (usePool p25), (usePool p313), (usePool p314), (usePool p297)] #[] ((((((((((((((((((((0x91de200 : Nat) <<< 64) ||| 0xa20340b42188110) <<< 64) ||| 0xf288a10080b8184) <<< 64) ||| 0x2601c2494481410d) <<< 64) ||| 0x288051954b28d024) <<< 64) ||| 0x85100800009002a) <<< 64) ||| 0x505954029411288) <<< 64) ||| 0x44110409051140) <<< 64) ||| 0xe2000d214a08080d) >>> (((h / 35 + (((((((((0x20992001c0800 : Nat) <<< 64) ||| 0x41821028282255) <<< 64) ||| 0x20ca0004041) <<< 64) ||| 0xc02044801a00080) >>> ((h % 35) * 7)) &&& 127)) % 108) * 5)) &&& 31))) (by decide +kernel)
def p315 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p316 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f0000000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p317 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p318 : Pool R T := prefixPool s6 [(0, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p319 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p320 : Pool R T := prefixPool s8 [(0, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def w44 := combineObserved 0 w40 w5
def v57 : Closed T 8 := closeState (raw := R) properPN 8 [w44, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p19), (usePool p315), (joinPools p32 p316), (usePool p317), (usePool p40), (usePool p299), (usePool p318), (usePool p0), (usePool p43), (usePool p319), (usePool p266), (usePool p110), (usePool p26), (usePool p69), (usePool p32), (usePool p320)] #[] ((((((((((((((((((0x16401482200 : Nat) <<< 64) ||| 0x70008c108eb5840) <<< 64) ||| 0x5008b51c8039164) <<< 64) ||| 0x5081023c0b02ce03) <<< 64) ||| 0x8484610905150701) <<< 64) ||| 0x87010432248759c) <<< 64) ||| 0x869d4e010e00108) <<< 64) ||| 0x202d6901c4202cc0) >>> (((h / 33 + (((((((0x90a10192c : Nat) <<< 64) ||| 0x20099512804408d2) <<< 64) ||| 0x80008114a711161) >>> ((h % 33) * 5)) &&& 31)) % 98) * 5)) &&& 31))) (by decide +kernel)
def p321 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p322 : Pool R T := prefixPool s6 [(3, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p323 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p324 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xf0fff0ff00000000)] (by decide +kernel)
def p325 : Pool R T := prefixPool s8 [(3, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def p326 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f00, 0xffffffff00000000)] (by decide +kernel)
def w45 := combineObserved 3 w40 w5
def v58 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w45, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p321), (usePool p322), (usePool p323), (usePool p32), (usePool p19), (joinPools p32 p324), (usePool p12), (usePool p325), (usePool p150), (usePool p326), (usePool p266), (usePool p40), (usePool p89), (usePool p42), (usePool p219), (usePool p25), (usePool p158), (usePool p0), (usePool p43), (usePool p299)] #[] ((((((((((((((((((((0x2 : Nat) <<< 64) ||| 0x83100c0008021080) <<< 64) ||| 0x12800100000182) <<< 64) ||| 0x4099e02000a52401) <<< 64) ||| 0x1040a1812a125670) <<< 64) ||| 0x60180cd2c00000) <<< 64) ||| 0x1461042100dc1636) <<< 64) ||| 0x61000019082a6a54) <<< 64) ||| 0x70044a92c4802811) >>> (((h / 35 + (((((((((0xd100 : Nat) <<< 64) ||| 0x8a54d0d105c00c0) <<< 64) ||| 0x40a10150001401c) <<< 64) ||| 0x80144089043041) >>> ((h % 35) * 6)) &&& 63)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p327 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p328 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p329 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f00000f0f0000, 0xff00ff0000000000)] (by decide +kernel)
def p330 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xf0f00000f0f0000, 0xff00ff0000000000)] (by decide +kernel)
def p331 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p332 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def v59 : Closed T 8 := closeState (raw := R) properPN 8 [w33, w0, w1, w2, w20, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p115), (usePool p111), (joinPools p115 p327), (usePool p328), (usePool p113), (usePool p116), (usePool p110), (usePool p0), (joinPools p115 p329), (joinPools p115 p330), (joinPools p115 p331), (joinPools p115 p332), (usePool p175), (usePool p25), (usePool p78), (usePool p168), (usePool p186), (usePool p174), (usePool p42), (usePool p318), (usePool p43), (usePool p173)] #[] ((((((((((((((0x1580 : Nat) <<< 64) ||| 0x9498b19e2a38c118) <<< 64) ||| 0x34e063280008c460) <<< 64) ||| 0x1e76d02e42525030) <<< 64) ||| 0xc301de5304c5018a) <<< 64) ||| 0x86560330c0004c94) >>> (((h / 22 + (((((((0x3 : Nat) <<< 64) ||| 0x23dd4d60c01c690) <<< 64) ||| 0x31460254401c0026) >>> ((h % 22) * 6)) &&& 63)) % 67) * 5)) &&& 31))) (by decide +kernel)
def p333 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xff00ff00000000, 0xf0f00000f0f0000)] (by decide +kernel)
def p334 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (2, 0xff00ff00000000, 0xf0f00000f0f0000)] (by decide +kernel)
def p335 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p336 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p337 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p338 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def v60 : Closed T 8 := closeState (raw := R) properPN 8 [w22, w33, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p121), (joinPools p121 p333), (joinPools p121 p334), (usePool p173), (usePool p168), (usePool p145), (usePool p335), (usePool p174), (usePool p42), (usePool p119), (usePool p175), (usePool p122), (usePool p43), (usePool p117), (joinPools p121 p336), (usePool p120), (joinPools p121 p337), (joinPools p121 p338), (usePool p25)] #[] ((((((((((((0xe9600e2004235 : Nat) <<< 64) ||| 0xaa61331ab5c8ef88) <<< 64) ||| 0x46a62a6872d4a4a9) <<< 64) ||| 0x8429d703816d5044) <<< 64) ||| 0xe2c0e40802b5a900) >>> (((h / 21 + (((((0xc80501504000004 : Nat) <<< 64) ||| 0x1246e45358100288) >>> ((h % 21) * 6)) &&& 63)) % 63) * 5)) &&& 31))) (by decide +kernel)
def p339 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p340 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p341 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p342 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
theorem s27 : Slice true R T 0xf0f000000000000 4 :=
  slice_correct (ms := fixRows 4 48) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B24.low
def p343 : Pool R T := prefixPool s27 [] (by decide +kernel)
def w46 := combineObserved 3 w9 w0
def v61 : Closed T 8 := closeState (raw := R) properPN 8 [w46, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p32), (usePool p4), (usePool p84), (usePool p339), (usePool p40), (usePool p19), (usePool p27), (usePool p237), (usePool p340), (usePool p12), (usePool p28), (usePool p35), (usePool p0), (usePool p43), (usePool p341), (usePool p89), (usePool p342), (usePool p343)] #[] ((((((((((((((((((((0x186680 : Nat) <<< 64) ||| 0xcaa01868030681aa) <<< 64) ||| 0x6800d0020ec30db) <<< 64) ||| 0x700633206634503) <<< 64) ||| 0x320055414d584604) <<< 64) ||| 0x406849868238c033) <<< 64) ||| 0xa25418c841163318) <<< 64) ||| 0xc54380a181e900d4) <<< 64) ||| 0x6041000006330cc2) >>> (((h / 35 + (((((((0x444870142018 : Nat) <<< 64) ||| 0x1324014909a6880) <<< 64) ||| 0x10806c1800000000) >>> ((h % 35) * 5)) &&& 31)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p344 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p345 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p346 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p347 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p348 : Pool R T := prefixPool s2 [(3, 0xf0f0f0f00000000, 0xff00ff00ff00ff00)] (by decide +kernel)
def v62 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w23, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p344), (usePool p12), (usePool p19), (usePool p345), (usePool p28), (usePool p346), (usePool p26), (usePool p69), (usePool p347), (usePool p348), (usePool p40), (usePool p80), (usePool p42), (usePool p299), (usePool p0), (usePool p43), (usePool p25)] #[v11] ((((((((((((((((((((0x24a030c000146539 : Nat) <<< 64) ||| 0x52101809001a0600) <<< 64) ||| 0x1494a14a00c038b) <<< 64) ||| 0x12800200ca0700a1) <<< 64) ||| 0x78ca30040c80ce50) <<< 64) ||| 0x26004a0a90806000) <<< 64) ||| 0x5e00240c4aca000d) <<< 64) ||| 0x20285032940a2280) <<< 64) ||| 0x5014020000532061) >>> (((h / 37 + (((((((((0xd5470ce : Nat) <<< 64) ||| 0xa20a0003a00432) <<< 64) ||| 0x8c14324500000420) <<< 64) ||| 0x704000030710208f) >>> ((h % 37) * 6)) &&& 63)) % 115) * 5)) &&& 31))) (by decide +kernel)
def p349 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (0, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p350 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (1, 0xf0f0f0f00000000, 0xff000000ff000000)] (by decide +kernel)
def p351 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (2, 0xf0f0f0f00000000, 0xff000000ff000000)] (by decide +kernel)
def p352 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (2, 0xaaaaaaaaaaaaaaaa, 0xff000000ff000000)] (by decide +kernel)
def p353 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xff000000ff000000, 0xffffffff00000000)] (by decide +kernel)
def v63 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p37), (usePool p53), (usePool p343), (usePool p349), (usePool p94), (usePool p99), (usePool p55), (usePool p0), (usePool p179), (joinPools p179 p350), (joinPools p179 p351), (usePool p12), (usePool p35), (usePool p180), (usePool p43), (usePool p27), (joinPools p179 p352), (usePool p178), (usePool p42), (usePool p25), (joinPools p179 p353), (usePool p26)] #[v9] ((((((((((((((0x34e542e08 : Nat) <<< 64) ||| 0x919a66950000ce80) <<< 64) ||| 0x800635a710198f0b) <<< 64) ||| 0x511008082957363a) <<< 64) ||| 0xad525034809319dc) <<< 64) ||| 0x56aa8023ce331472) >>> (((h / 23 + (((((0x964398b501c0 : Nat) <<< 64) ||| 0x810101e140009462) >>> ((h % 23) * 5)) &&& 31)) % 71) * 5)) &&& 31))) (by decide +kernel)
def p354 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (1, 0xff000000ff0000, 0xf0f0f0f00000000)] (by decide +kernel)
def p355 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xff000000ff0000, 0xf0f0f0f00000000)] (by decide +kernel)
def p356 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xff000000ff0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p357 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def v64 : Closed T 8 := closeState (raw := R) properPN 8 [w28, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p179), (joinPools p179 p354), (joinPools p179 p355), (usePool p27), (joinPools p179 p356), (usePool p357), (usePool p178), (usePool p42), (usePool p106), (usePool p180), (usePool p109), (usePool p25), (usePool p37), (usePool p104), (usePool p343), (usePool p108), (usePool p320), (usePool p35), (usePool p26), (usePool p43), (usePool p92)] #[] ((((((((((((0x58c0a4b0c90024a0 : Nat) <<< 64) ||| 0x880252802d201a) <<< 64) ||| 0x8c03cc349b8f079a) <<< 64) ||| 0x54886a9481a50b04) <<< 64) ||| 0x4a56a5b8800284b) >>> (((h / 21 + (((((0x35032400e200211 : Nat) <<< 64) ||| 0x5502095247680080) >>> ((h % 21) * 6)) &&& 63)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p358 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p359 : Pool R T := prefixPool s11 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def p360 : Pool R T := prefixPool s1 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000), (3, 0xff00ff00ff00ff00, 0xffffffff00000000)] (by decide +kernel)
def v65 : Closed T 8 := closeState (raw := R) properPN 8 [w22, w9, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p119), (usePool p42), (usePool p320), (usePool p26), (usePool p358), (usePool p150), (usePool p359), (usePool p25), (usePool p360), (usePool p32)] #[v11] ((((((((((((((0x60362060465006 : Nat) <<< 64) ||| 0x7050006966081460) <<< 64) ||| 0x438168a78000340) <<< 64) ||| 0x4600043700096308) <<< 64) ||| 0x6900306006036694) <<< 64) ||| 0x801010061396334) >>> (((h / 31 + (((((((0xe0003840660140 : Nat) <<< 64) ||| 0xf0c200b00214028) <<< 64) ||| 0x10020003c2004001) >>> ((h % 31) * 6)) &&& 63)) % 95) * 4)) &&& 15))) (by decide +kernel)
def p361 : Pool R T := prefixPool s11 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (2, 0xaaaaaaaaaaaaaaaa, 0xff00ff0000000000)] (by decide +kernel)
def p362 : Pool R T := prefixPool s6 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (2, 0xaaaaaaaaaaaaaaaa, 0xff00ff0000000000)] (by decide +kernel)
def p363 : Pool R T := prefixPool s5 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xaa00aaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p364 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff0000000000)] (by decide +kernel)
def p365 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (2, 0xaaaaaaaaaaaaaaaa, 0xff00ff0000000000)] (by decide +kernel)
def p366 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff0000000000)] (by decide +kernel)
def w47 := combineObserved 2 w0 w20
def v66 : Closed T 8 := closeState (raw := R) properPN 8 [w47, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p21), (usePool p151), (usePool p361), (usePool p40), (usePool p42), (usePool p362), (joinPools p28 p363), (usePool p28), (usePool p251), (usePool p364), (usePool p19), (usePool p111), (usePool p0), (usePool p43), (usePool p365), (usePool p158), (usePool p188), (usePool p366), (usePool p186)] #[] ((((((((((((((((((((0x298650 : Nat) <<< 64) ||| 0x1e09b1801ad4f00c) <<< 64) ||| 0x300ccc0006c00c8) <<< 64) ||| 0x394983321cc60180) <<< 64) ||| 0x2a862428034a9865) <<< 64) ||| 0x10352cca60c6a1b) <<< 64) ||| 0x9ea3046c7b463441) <<< 64) ||| 0x6c4300d8b06303c6) <<< 64) ||| 0xa00d8c3006c590a7) >>> (((h / 35 + (((((((((0xa470192a81891 : Nat) <<< 64) ||| 0xe305030048200000) <<< 64) ||| 0xc044800000100) <<< 64) ||| 0x4180800824000) >>> ((h % 35) * 7)) &&& 127)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p367 : Pool R T := prefixPool s11 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000)] (by decide +kernel)
def p368 : Pool R T := prefixPool s1 [(0, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000)] (by decide +kernel)
def v67 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w21, w4, w5]
  (fun h => chooseRoute #[(usePool p367), (usePool p110), (usePool p60), (usePool p12), (usePool p62), (usePool p28), (usePool p19), (usePool p31), (usePool p186), (usePool p368), (usePool p59), (usePool p40), (usePool p299), (usePool p318), (usePool p139), (usePool p346), (usePool p42), (usePool p0), (usePool p37), (usePool p43), (usePool p237), (usePool p219)] #[v12, v10] ((((((((((((((((((((((0x215 : Nat) <<< 64) ||| 0x53029430004912) <<< 64) ||| 0x82a501400a52101c) <<< 64) ||| 0x2f0044221058) <<< 64) ||| 0x55bc202280140140) <<< 64) ||| 0x40205a41015a04) <<< 64) ||| 0x8d40004000804003) <<< 64) ||| 0x6752e0050084004) <<< 64) ||| 0x14008023042a4804) <<< 64) ||| 0x19800e89aa108122) >>> (((h / 38 + (((((((((0x205c4b01a : Nat) <<< 64) ||| 0x50034738d2820402) <<< 64) ||| 0x410c00c424008710) <<< 64) ||| 0x3c00850470443c1) >>> ((h % 38) * 6)) &&& 63)) % 118) * 5)) &&& 31))) (by decide +kernel)
def p369 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000), (2, 0xaaaaaaaaaaaaaaaa, 0xff00ff0000000000)] (by decide +kernel)
def p370 : Pool R T := prefixPool s2 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff0000000000), (3, 0xff00ff0000000000, 0xffff0000ffff0000)] (by decide +kernel)
def v68 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w20, w3, w21, w4, w5]
  (fun h => chooseRoute #[(usePool p60), (usePool p12), (joinPools p32 p369), (usePool p69), (usePool p111), (usePool p32), (usePool p59), (usePool p367), (usePool p113), (usePool p110), (usePool p318), (usePool p368), (usePool p42), (joinPools p32 p370), (usePool p62), (usePool p25), (usePool p115), (usePool p116), (usePool p299)] #[] ((((((((((((((0x38e0 : Nat) <<< 64) ||| 0x4407580293c8e03) <<< 64) ||| 0x1800004d07916b31) <<< 64) ||| 0x9c0001a900e2a124) <<< 64) ||| 0xe74052c381092012) <<< 64) ||| 0x481258240618400) >>> (((h / 21 + (((((0x3435500101800214 : Nat) <<< 64) ||| 0x81c00000000573c9) >>> ((h % 21) * 6)) &&& 63)) % 67) * 5)) &&& 31))) (by decide +kernel)
def p371 : Pool R T := prefixPool s11 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xff00ff00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p372 : Pool R T := prefixPool s6 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xff00ff00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p373 : Pool R T := prefixPool s5 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xaa00aa00aaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p374 : Pool R T := prefixPool s2 [(3, 0xff00ff00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p375 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (3, 0xff00ff00000000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def w48 := combineObserved 3 w22 w0
def v69 : Closed T 8 := closeState (raw := R) properPN 8 [w48, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p158), (usePool p117), (usePool p371), (usePool p40), (usePool p42), (usePool p372), (joinPools p28 p373), (usePool p28), (usePool p19), (usePool p25), (usePool p374), (usePool p0), (usePool p43), (usePool p375), (usePool p21), (usePool p145), (usePool p150)] #[] ((((((((((((((((((((0x82b4a : Nat) <<< 64) ||| 0x56002862100ee18c) <<< 64) ||| 0x401a0c2798435a04) <<< 64) ||| 0x272d230006b1c44c) <<< 64) ||| 0x408425996860c4b2) <<< 64) ||| 0x818da010c001b) <<< 64) ||| 0x8ab10043698091ac) <<< 64) ||| 0x2e1800618000040a) <<< 64) ||| 0x30004600c00100cf) >>> (((h / 36 + (((((((0x8080001e5098 : Nat) <<< 64) ||| 0xe72804200100050e) <<< 64) ||| 0x32f5020202b130c9) >>> ((h % 36) * 5)) &&& 31)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p376 : Pool R T := prefixPool s11 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xff00ff00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p377 : Pool R T := prefixPool s5 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xff00ff00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p378 : Pool R T := prefixPool s1 [(3, 0xff00ff00ff00ff00, 0xffffffff00000000), (1, 0xff00ff00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p379 : Pool R T := prefixPool s2 [(1, 0xff00ff00000000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w49 := combineObserved 1 w22 w2
def v70 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w49, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p376), (usePool p119), (usePool p377), (usePool p28), (usePool p264), (usePool p19), (usePool p35), (usePool p145), (usePool p378), (usePool p379), (usePool p40), (usePool p219), (usePool p80), (usePool p25), (usePool p182), (usePool p0), (usePool p43), (usePool p266), (usePool p322), (usePool p237), (usePool p42), (usePool p299)] #[] ((((((((((((((((((((0x93 : Nat) <<< 64) ||| 0xe69004060a406081) <<< 64) ||| 0xf41c082024000040) <<< 64) ||| 0x1004007040809088) <<< 64) ||| 0x1c0001520000064) <<< 64) ||| 0x1205842048aa828) <<< 64) ||| 0x8c04800112500080) <<< 64) ||| 0x1006a488400282) <<< 64) ||| 0xd140c98880113124) >>> (((h / 35 + (((((((((0x3 : Nat) <<< 64) ||| 0x14004a00000210a0) <<< 64) ||| 0x9700118910302b1c) <<< 64) ||| 0x364a140103105085) >>> ((h % 35) * 6)) &&& 63)) % 104) * 5)) &&& 31))) (by decide +kernel)
def v71 : Closed T 9 := closeState (raw := R) properPN 9 [w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p42), (usePool p19), (usePool p100), (usePool p40), (usePool p28), (usePool p35), (usePool p114), (usePool p0), (usePool p43), (usePool p98), (usePool p25), (usePool p4)] #[v18, v20, v13, v15, v17, v19, v21, v14, v16] ((((((((((((((((((0x29c20101c0011 : Nat) <<< 64) ||| 0x6708000084403084) <<< 64) ||| 0x213d740c4424a842) <<< 64) ||| 0x2912001000209) <<< 64) ||| 0x44b480c21416008) <<< 64) ||| 0x404066a68c42004) <<< 64) ||| 0x10c2010162004c) <<< 64) ||| 0x4422052261446) >>> (((h / 33 + (((((((0x440582281 : Nat) <<< 64) ||| 0x804902208425604a) <<< 64) ||| 0x842220101c03) >>> ((h % 33) * 5)) &&& 31)) % 100) * 5)) &&& 31))) (by decide +kernel)
def v72 : Closed T 9 := closeState (raw := R) properPN 9 [w10, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p19), (usePool p132), (usePool p40), (usePool p42), (usePool p140), (usePool p12), (usePool p0), (usePool p43), (usePool p149), (usePool p78), (usePool p25), (usePool p21), (usePool p137), (usePool p145)] #[v13, v29, v30, v23, v22, v27, v26, v28, v25, v24] ((((((((((((((((((((0x16242008 : Nat) <<< 64) ||| 0x21d8cc008a2108) <<< 64) ||| 0x29600a2050530804) <<< 64) ||| 0xc14882aaae100445) <<< 64) ||| 0xa501010a0000221) <<< 64) ||| 0x242e089833242140) <<< 64) ||| 0x4d394ac28826595) <<< 64) ||| 0x6200cef480410980) <<< 64) ||| 0x60e2011302288406) >>> (((h / 35 + (((((((((0x14702 : Nat) <<< 64) ||| 0x8700c12c0c10080) <<< 64) ||| 0x403400c016a12600) <<< 64) ||| 0x100d0801c0044002) >>> ((h % 35) * 6)) &&& 63)) % 109) * 5)) &&& 31))) (by decide +kernel)
def v73 : Closed T 9 := closeState (raw := R) properPN 9 [w34, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p19), (usePool p198), (usePool p40), (usePool p42), (usePool p183), (usePool p0), (usePool p43), (usePool p197), (usePool p25), (usePool p192)] #[v33, v34, v35, v31, v32] ((((((((((((((((0x910 : Nat) <<< 64) ||| 0x11a025200a64222a) <<< 64) ||| 0x25800f0210002852) <<< 64) ||| 0x3031120107102621) <<< 64) ||| 0x1b0aa72a28508) <<< 64) ||| 0x4210191522215e01) <<< 64) ||| 0x8102c02182da2200) >>> (((h / 33 + (((((((0x1c00010205819001 : Nat) <<< 64) ||| 0x304d0554c01c23c) <<< 64) ||| 0x34c42450012075c0) >>> ((h % 33) * 6)) &&& 63)) % 99) * 4)) &&& 15))) (by decide +kernel)
def p380 : Pool R T := prefixPool s1 [(1, 0xaaaa0000aaaa0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p381 : Pool R T := prefixPool s1 [(1, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p382 : Pool R T := prefixPool s1 [(3, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p383 : Pool R T := prefixPool s1 [(3, 0xaaaa0000aaaa0000, 0xffffffff00000000)] (by decide +kernel)
def v74 : Closed T 9 := closeState (raw := R) properPN 9 [w37, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p43), (usePool p19), (usePool p222), (usePool p40), (usePool p42), (usePool p214), (joinPools p0 p380), (usePool p0), (joinPools p0 p381), (joinPools p0 p382), (usePool p25), (usePool p223), (joinPools p0 p383), (usePool p186)] #[v38, v37, v36] ((((((((((((((((((((0xb11c215800700 : Nat) <<< 64) ||| 0x28005105a510c) <<< 64) ||| 0x400b4201000201c0) <<< 64) ||| 0x140211c8600120) <<< 64) ||| 0x9c420840b5896a0) <<< 64) ||| 0x9d01100403ac4000) <<< 64) ||| 0x401040e24020084) <<< 64) ||| 0x4238842394400056) <<< 64) ||| 0x511ca3605e008142) >>> (((h / 33 + (((((((0x132b545101 : Nat) <<< 64) ||| 0xe1000a0008260084) <<< 64) ||| 0x2088ad1086949002) >>> ((h % 33) * 5)) &&& 31)) % 113) * 5)) &&& 31))) (by decide +kernel)
def v75 : Closed T 9 := closeState (raw := R) properPN 9 [w12, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p25), (usePool p19), (usePool p243), (usePool p40), (usePool p42), (usePool p33), (usePool p32), (usePool p35), (usePool p0), (usePool p43), (usePool p244)] #[v50, v15, v46, v47, v48, v43, v42, v44, v26, v28, v40, v49, v51, v41, v45, v52, v39] ((((((((((((((((((((0x401958 : Nat) <<< 64) ||| 0x8020054128180200) <<< 64) ||| 0x2210622b1b730084) <<< 64) ||| 0x2715212004000438) <<< 64) ||| 0x100c36886152341a) <<< 64) ||| 0x45008290dca810) <<< 64) ||| 0xca018a50082f102) <<< 64) ||| 0xa1000015014229c2) <<< 64) ||| 0x90007000a208002) >>> (((h / 36 + (((((((((0x301381 : Nat) <<< 64) ||| 0x4411110c02730062) <<< 64) ||| 0x1480803c101408) <<< 64) ||| 0x1240114040000484) >>> ((h % 36) * 6)) &&& 63)) % 107) * 5)) &&& 31))) (by decide +kernel)
def v76 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w14, w4, w5]
  (fun h => chooseRoute #[(usePool p211), (usePool p42), (usePool p141), (usePool p35), (usePool p19), (usePool p209), (usePool p219), (usePool p40), (usePool p0), (usePool p43), (usePool p25)] #[v53, v36, v45, v54, v55] ((((((((((((((((0x4730 : Nat) <<< 64) ||| 0x1201015070002041) <<< 64) ||| 0x306e0291b5802330) <<< 64) ||| 0x120c5aa301800022) <<< 64) ||| 0x131030006521060) <<< 64) ||| 0x206163d393050033) <<< 64) ||| 0xf033065110010) >>> (((h / 33 + (((((((0x14819385c4030010 : Nat) <<< 64) ||| 0x401850c018300000) <<< 64) ||| 0x138202020100c0ca) >>> ((h % 33) * 6)) &&& 63)) % 100) * 4)) &&& 15))) (by decide +kernel)
def v77 : Closed T 9 := closeState (raw := R) properPN 9 [w40, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p19), (usePool p76), (usePool p69), (usePool p267), (usePool p40), (usePool p35), (usePool p42), (usePool p0), (usePool p43), (usePool p269), (usePool p264), (usePool p25), (usePool p266), (usePool p186), (usePool p145)] #[v13, v57, v46, v56, v58] ((((((((((((((((((0x28ea33cb2010 : Nat) <<< 64) ||| 0x4d211a021d86110c) <<< 64) ||| 0x73a2202126b68004) <<< 64) ||| 0x252007228452) <<< 64) ||| 0x280c2000021dc005) <<< 64) ||| 0x40008803840b208) <<< 64) ||| 0xe0224013112d51c8) <<< 64) ||| 0x41889001c8721ce7) >>> (((h / 33 + (((((((0x50047310c : Nat) <<< 64) ||| 0x2118509f04061940) <<< 64) ||| 0x3084005ac2105525) >>> ((h % 33) * 5)) &&& 31)) % 99) * 5)) &&& 31))) (by decide +kernel)
def p384 : Pool R T := prefixPool s1 [(3, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p385 : Pool R T := prefixPool s1 [(1, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p386 : Pool R T := prefixPool s1 [(3, 0xf0f00000f0f0000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p387 : Pool R T := prefixPool s1 [(3, 0xf0f00000f0f0000, 0xffffffff00000000)] (by decide +kernel)
def v78 : Closed T 9 := closeState (raw := R) properPN 9 [w33, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p19), (usePool p168), (joinPools p0 p384), (usePool p174), (usePool p40), (usePool p43), (usePool p42), (joinPools p0 p385), (joinPools p0 p386), (usePool p25), (usePool p175), (joinPools p0 p387)] #[v33, v60, v29, v47, v59] ((((((((((((((((((0x11498c7580c4111 : Nat) <<< 64) ||| 0x6b10164210042a96) <<< 64) ||| 0x7100403009039024) <<< 64) ||| 0x21c0231044380002) <<< 64) ||| 0xd3800029c6061) <<< 64) ||| 0xc0402c0b3a004200) <<< 64) ||| 0x473b8c6000c22108) <<< 64) ||| 0x201d4179c0421886) >>> (((h / 34 + (((((((0x4819046500 : Nat) <<< 64) ||| 0x9d01161284200100) <<< 64) ||| 0x21188041c0308002) >>> ((h % 34) * 5)) &&& 31)) % 101) * 5)) &&& 31))) (by decide +kernel)
def v79 : Closed T 9 := closeState (raw := R) properPN 9 [w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p32), (usePool p19), (usePool p27), (usePool p150), (usePool p178), (usePool p40), (usePool p25), (usePool p42), (usePool p35), (usePool p176), (usePool p0), (usePool p43), (usePool p180)] #[v34, v64, v65, v15, v57, v30, v37, v48, v63, v61, v62] ((((((((((((((((((((0x20 : Nat) <<< 64) ||| 0x4463880d39804110) <<< 64) ||| 0xf28118b04ca52448) <<< 64) ||| 0x60080a490c401d80) <<< 64) ||| 0x65ae639083355c90) <<< 64) ||| 0x9c82350ec000e079) <<< 64) ||| 0x8072008211c84418) <<< 64) ||| 0x4439c8b01cc63a8e) <<< 64) ||| 0xc41cc00008022480) >>> (((h / 34 + (((((((0xaf021e3100 : Nat) <<< 64) ||| 0x720021386420040) <<< 64) ||| 0x10cb609823805a0) >>> ((h % 34) * 5)) &&& 31)) % 106) * 5)) &&& 31))) (by decide +kernel)
def p388 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff000000ff000000)] (by decide +kernel)
def p389 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000)] (by decide +kernel)
def p390 : Pool R T := prefixPool s1 [(3, 0xff000000ff000000, 0xffffffff00000000)] (by decide +kernel)
def v80 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w8, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p94), (usePool p55), (usePool p53), (usePool p0), (usePool p19), (joinPools p0 p388), (usePool p12), (usePool p35), (usePool p43), (usePool p99), (usePool p40), (usePool p42), (joinPools p0 p389), (usePool p25), (joinPools p0 p390)] #[v17, v63, v49] ((((((((((((((((((0x48312043189 : Nat) <<< 64) ||| 0xe2039000800d49c6) <<< 64) ||| 0x3081200a22002143) <<< 64) ||| 0x4040040808389261) <<< 64) ||| 0xa500480f00800000) <<< 64) ||| 0x6048180500c8000) <<< 64) ||| 0xb100a040d041002) <<< 64) ||| 0x25a0061052068008) >>> (((h / 33 + (((((((((0x3 : Nat) <<< 64) ||| 0x620470832d10403) <<< 64) ||| 0x7f1460110c098121) <<< 64) ||| 0x24308b00004f) >>> ((h % 33) * 6)) &&& 63)) % 99) * 5)) &&& 31))) (by decide +kernel)
def p391 : Pool R T := prefixPool s1 [(3, 0xff000000ff0000, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p392 : Pool R T := prefixPool s1 [(1, 0xff000000ff0000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p393 : Pool R T := prefixPool s1 [(3, 0xff000000ff0000, 0xffffffff00000000)] (by decide +kernel)
def v81 : Closed T 9 := closeState (raw := R) properPN 9 [w28, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p19), (usePool p104), (joinPools p0 p391), (usePool p108), (usePool p40), (usePool p42), (usePool p106), (joinPools p0 p392), (usePool p43), (usePool p25), (usePool p109), (joinPools p0 p393), (usePool p35)] #[v18, v64, v50] ((((((((((((((((((0x1124010c04b4 : Nat) <<< 64) ||| 0x459049310020008) <<< 64) ||| 0xb011201000911c84) <<< 64) ||| 0x101a9009294a4e02) <<< 64) ||| 0x91802248e1281039) <<< 64) ||| 0xc8722ce05a5a24a5) <<< 64) ||| 0x4088241ad2b6bc8) <<< 64) ||| 0x148d5b40452c00) >>> (((h / 33 + (((((((((0x5 : Nat) <<< 64) ||| 0x34a2890410c91510) <<< 64) ||| 0x70855c842008100) <<< 64) ||| 0x6000000017184005) >>> ((h % 33) * 6)) &&& 63)) % 99) * 5)) &&& 31))) (by decide +kernel)
def v82 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w20, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p113), (usePool p110), (usePool p111), (usePool p12), (usePool p19), (usePool p69), (usePool p35), (usePool p186), (usePool p116), (usePool p25), (usePool p40), (usePool p42), (usePool p0), (usePool p43), (usePool p78)] #[v66, v19, v57, v59, v26, v51, v68, v67] ((((((((((((((((((0x85602409000 : Nat) <<< 64) ||| 0x148002e48c091006) <<< 64) ||| 0x18090a50000061) <<< 64) ||| 0x50009080400ac6a1) <<< 64) ||| 0x31221c4006200b0a) <<< 64) ||| 0x4a00000803446a91) <<< 64) ||| 0x2044ce812400001e) <<< 64) ||| 0x21a4d0800048041) >>> (((h / 33 + (((((((((0x4 : Nat) <<< 64) ||| 0x9c33c02c00060030) <<< 64) ||| 0xcb0c305608000810) <<< 64) ||| 0x4006001000140) >>> ((h % 33) * 6)) &&& 63)) % 100) * 5)) &&& 31))) (by decide +kernel)
def v83 : Closed T 9 := closeState (raw := R) properPN 9 [w22, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p19), (usePool p117), (usePool p120), (usePool p40), (usePool p42), (usePool p119), (usePool p25), (usePool p0), (usePool p43), (usePool p122)] #[v20, v60, v65, v38, v69, v70] ((((((((((((((((((0x1a84218c03040 : Nat) <<< 64) ||| 0x671980039d2f41ce) <<< 64) ||| 0x21988230167100a3) <<< 64) ||| 0x10066180a01a8003) <<< 64) ||| 0x9c6300ce03088802) <<< 64) ||| 0x86001d4639c62008) <<< 64) ||| 0x701c0160c034806) <<< 64) ||| 0x66b80731c2338000) >>> (((h / 34 + (((((((0x2e10414000 : Nat) <<< 64) ||| 0x98200013000100c2) <<< 64) ||| 0xe0a4c102e01f8620) >>> ((h % 34) * 5)) &&& 31)) % 101) * 5)) &&& 31))) (by decide +kernel)
def p394 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff000000000000)] (by decide +kernel)
def p395 : Pool R T := prefixPool s1 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff000000000000)] (by decide +kernel)
def p396 : Pool R T := prefixPool s1 [(1, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def p397 : Pool R T := prefixPool s1 [(2, 0xff00ff00ff00ff00, 0xffff000000000000)] (by decide +kernel)
def v84 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w29, w4, w5]
  (fun h => chooseRoute #[(usePool p126), (usePool p123), (usePool p124), (usePool p145), (usePool p0), (usePool p19), (joinPools p0 p394), (usePool p43), (usePool p25), (usePool p40), (usePool p42), (joinPools p0 p395), (joinPools p0 p396), (joinPools p0 p397)] #[v35, v21, v52, v55] ((((((((((((((((((0x14004280448c : Nat) <<< 64) ||| 0x3808400900214c) <<< 64) ||| 0x10000010e010001) <<< 64) ||| 0x1040778c8011c401) <<< 64) ||| 0xe8000800098152) <<< 64) ||| 0x280802040107002) <<< 64) ||| 0x68102388017200) <<< 64) ||| 0xb420040062840000) >>> (((h / 33 + (((((((0x101766004 : Nat) <<< 64) ||| 0x160245099680044) <<< 64) ||| 0x181000a12310089) >>> ((h % 33) * 5)) &&& 31)) % 99) * 5)) &&& 31))) (by decide +kernel)
def v85 : Closed T 10 := closeState (raw := R) properPN 10 [w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p40), (usePool p42), (usePool p19), (usePool p43), (usePool p25)] #[v73, v81, v83, v71, v77, v78, v79, v72, v74, v75, v80, v82, v76, v84] ((((((((((((((0x9 : Nat) <<< 64) ||| 0x9010052018240) <<< 64) ||| 0x3443208400004500) <<< 64) ||| 0x2006019c20090) <<< 64) ||| 0x110316000c020382) <<< 64) ||| 0x403c030280100101) >>> (((h / 20 + (((((0xa98000d6 : Nat) <<< 64) ||| 0x5114401007418c02) >>> ((h % 20) * 5)) &&& 31)) % 66) * 5)) &&& 31))) (by decide +kernel)
theorem low : Lower true R T 11 :=
  fromClosed v85 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 12, 13), (0xcccccccccccccccc, 12, 14), (0xf0f0f0f0f0f0f0f0, 9, 13), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 6, 22), (0xffffffff00000000, 5, 37)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B72

def fullRoots : List Sig := inputs
def fullWord : Sig := 0xeee8eaa0eac0e000
theorem fullBound : Lower true fullRoots fullWord 11 := by
  intro p bank h hit
  have hlow := B72.low p bank h hit
  omega
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241824 * 2 ^ 32 + 3938508800)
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
  unfold PEqualNP.Outside.L_meta_86957.Model.Repr at out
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

def mono : List Gate := [⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [15, 16]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono, 17⟩ (List.ofFn x) = posted x := by decide +kernel

theorem solve (low : Lower true fullRoots fullWord 11) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3938508800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3938508800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
end PEqualNP.Outside.L_meta_86957

open PEqualNP.Outside.L_meta_86957 in
theorem PEqualNP.Outside.L_meta_86957 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3938508800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3938508800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve fullBound
