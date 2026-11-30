import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83359.Model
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

theorem opposite_lower {raw G L} (h : Lower true raw G L) : Lower true raw (neg G) L := by
  intro p bank hr ha
  rw [obs_neg] at ha
  have both := avail_inv (u := true) rfl ha
  rw [inv_inv'] at both
  exact h p bank hr both

def signedFree (base : List Sig) (w : Sig) := freeWord base w || base.contains (neg w)

theorem signedFree_ok {base w} (h : signedFree base w = true) :
    Available true (base.map observe) (observe w) := by
  simp only [signedFree,Bool.or_eq_true] at h
  rcases h with free | opposite
  · exact freeWord_ok free
  · have hm : neg w ∈ base := by simpa using opposite
    exact Or.inr (Or.inr ⟨rfl, obs_neg w ▸ List.mem_map_of_mem (f := observe) hm⟩)

theorem signedSlice {ms d raw T base G L} (target : movedWord ms T = G)
    (free : raw.all (fun w => signedFree base (movedWord ms w)) = true)
    (domain : movedWord ms d = one) (pr : proper G) (h : Lower true base G L) :
    Slice true raw T d L := by
  have eq : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe ((moved_eq_rename ms T).symm.trans target))
  refine ⟨movedRow ms, base, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [←bit_moved, domain, bit_one]
  · intro w hw
    rw [←observe_rename, ←moved_eq_rename]
    exact signedFree_ok (List.all_eq_true.mp free w hw)
  · rw [eq]
    exact observe_proper pr
  · rw [eq]
    exact h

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
abbrev Pool (raw : List Sig) (T : Sig) := { c : BoundPool // ValidPool true raw T c }

def checkedPool {raw T dom n} (slice : Slice true raw T dom n)
    (cs : List Choice) (c : BoundPool) (ok : materialize true raw cs dom n = some c) : Pool raw T :=
  ⟨c, materialize_sound slice ok⟩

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

end PEqualNP.Outside.L_meta_83359.Model
namespace PEqualNP.Outside.L_meta_83359
open PEqualNP.Outside.L_meta_83359.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace B0
def R : List Sig := vars 15
def T : Sig := 0xa8eaa8eaa8eaa8ea
def P : Nat → Bits
  | 0 => ((0xfdffefffff1fff9d : BitVec 64) ++ (0xfdffefffff1fff9d : BitVec 64))
  | 1 => ((0xb6e7f1ce3fe389ea : BitVec 64) ++ (0xb6e7f1ce3fe389ea : BitVec 64))
  | 2 => ((0xdaf9fe0fc7fc0e72 : BitVec 64) ++ (0xdaf9fe0fc7fc0e72 : BitVec 64))
  | 3 => ((0xe0fe000ff8000f80 : BitVec 64) ++ (0xe0fe000ff8000f80 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x200400200090281 : BitVec 64) ++ (0x200400200090281 : BitVec 64))
  | 1 => ((0x49308b152d42192a : BitVec 64) ++ (0x49308b152d42192a : BitVec 64))
  | 2 => ((0x2545096966902c52 : BitVec 64) ++ (0x2545096966902c52 : BitVec 64))
  | 3 => ((0x1f95ddbfb4db4f83 : BitVec 64) ++ (0x1f95ddbfb4db4f83 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
def v0 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
theorem low : Lower true R T 5 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B0

namespace B1
def R : List Sig := vars 30
def T : Sig := 0xccc0fcccccc0fccc
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 49, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B1

namespace B2
def R : List Sig := vars 31
def T : Sig := 0x8880a8888880a888
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 2, 3)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 2, 3)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B2

namespace B3
def R : List Sig := vars 59
def T : Sig := 0x88aa888888880088
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 67, swapRows 82]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B2.low
end B3

namespace B4
def R : List Sig := vars 15
def T : Sig := 0xa8eaa8eaa8eaa8ea
def P : Nat → Bits
  | 0 => ((0xfdffefffff1fff9d : BitVec 64) ++ (0xfdffefffff1fff9d : BitVec 64))
  | 1 => ((0xb6e7f1ce3fe389ea : BitVec 64) ++ (0xb6e7f1ce3fe389ea : BitVec 64))
  | 2 => ((0xdaf9fe0fc7fc0e72 : BitVec 64) ++ (0xdaf9fe0fc7fc0e72 : BitVec 64))
  | 3 => ((0xe0fe000ff8000f80 : BitVec 64) ++ (0xe0fe000ff8000f80 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x200400200090281 : BitVec 64) ++ (0x200400200090281 : BitVec 64))
  | 1 => ((0x49308b152d42192a : BitVec 64) ++ (0x49308b152d42192a : BitVec 64))
  | 2 => ((0x2545096966902c52 : BitVec 64) ++ (0x2545096966902c52 : BitVec 64))
  | 3 => ((0x1f95ddbfb4db4f83 : BitVec 64) ++ (0x1f95ddbfb4db4f83 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
def w4 := combineObserved 0 w0 w1
def w5 := combineObserved 1 w4 w2
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w5, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w6 := combineObserved 0 w0 w2
def w7 := combineObserved 3 w6 w1
def v1 : Closed T 3 := closeState (raw := R) properPN 3 [w7, w0, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w8 := combineObserved 1 w4 w3
def v2 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w2, w8]
  (fun _ => ([], [])) (by decide +kernel)
def w9 := combineObserved 3 w6 w3
def v3 : Closed T 3 := closeState (raw := R) properPN 3 [w9, w0, w1, w2]
  (fun _ => ([], [])) (by decide +kernel)
def w10 := combineObserved 1 w0 w2
def w11 := combineObserved 0 w10 w1
def v4 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w11, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w12 := combineObserved 1 w0 w1
def w13 := combineObserved 2 w12 w2
def v5 : Closed T 3 := closeState (raw := R) properPN 3 [w13, w0, w1, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w14 := combineObserved 0 w12 w3
def v6 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w14, w2]
  (fun _ => ([], [])) (by decide +kernel)
def w15 := combineObserved 2 w12 w3
def v7 : Closed T 3 := closeState (raw := R) properPN 3 [w15, w0, w1, w2]
  (fun _ => ([], [])) (by decide +kernel)
def w16 := combineObserved 2 w0 w3
def w17 := combineObserved 1 w16 w2
def v8 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w17, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w18 := combineObserved 3 w16 w1
def v9 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w18, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w19 := combineObserved 3 w0 w3
def w20 := combineObserved 1 w19 w2
def v10 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w20, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w21 := combineObserved 3 w19 w1
def v11 : Closed T 3 := closeState (raw := R) properPN 3 [w21, w0, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w22 := combineObserved 0 w1 w2
def w23 := combineObserved 1 w1 w2
def v12 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w22, w23, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w24 := combineObserved 2 w1 w2
def w25 := combineObserved 1 w24 w3
def v13 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w2, w25]
  (fun _ => ([], [])) (by decide +kernel)
def w26 := combineObserved 2 w2 w1
def w27 := combineObserved 3 w26 w3
def v14 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w27, w2]
  (fun _ => ([], [])) (by decide +kernel)
def w28 := combineObserved 0 w1 w3
def w29 := combineObserved 1 w28 w2
def v15 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w29, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w30 := combineObserved 0 w2 w3
def w31 := combineObserved 3 w30 w1
def v16 : Closed T 3 := closeState (raw := R) properPN 3 [w31, w0, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w32 := combineObserved 1 w2 w3
def w33 := combineObserved 0 w1 w32
def v17 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w33, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w34 := combineObserved 1 w1 w3
def w35 := combineObserved 3 w2 w34
def v18 : Closed T 3 := closeState (raw := R) properPN 3 [w35, w0, w1, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w36 := combineObserved 2 w1 w3
def w37 := combineObserved 3 w1 w3
def v19 : Closed T 3 := closeState (raw := R) properPN 3 [w36, w37, w0, w2]
  (fun _ => ([], [])) (by decide +kernel)
def a0 : List Move := [swapRows 33]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 3 :=
  ⟨v1.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v1.property⟩
def r1 : Closed T 3 :=
  ⟨v3.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v3.property⟩
def v20 : Closed T 4 := closeState (raw := R) properPN 4 [w4, w0, w1, w2, w3]
  (fun h => chooseRoute #[] #[r0, r1, v2, v0] ((((0xc48 : Nat) >>> ((h % 13) * 2)) &&& 3))) (by decide +kernel)
def r2 : Closed T 3 :=
  ⟨v4.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v4.property⟩
def v21 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w12, w2, w3]
  (fun h => chooseRoute #[] #[v7, v5, r2, v6] ((((0x20043 : Nat) >>> ((h % 10) * 2)) &&& 3))) (by decide +kernel)
def w38 := combineObserved 2 w0 w2
def v22 : Closed T 4 := closeState (raw := R) properPN 4 [w38, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w39 := combineObserved 3 w0 w1
def v23 : Closed T 4 := closeState (raw := R) properPN 4 [w39, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w40 := combineObserved 0 w0 w3
def v24 : Closed T 4 := closeState (raw := R) properPN 4 [w40, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w41 := combineObserved 1 w0 w3
def v25 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w3, w41]
  (fun _ => ([], [])) (by decide +kernel)
def r3 : Closed T 3 :=
  ⟨v9.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v9.property⟩
def r4 : Closed T 3 :=
  ⟨v8.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v8.property⟩
def v26 : Closed T 4 := closeState (raw := R) properPN 4 [w16, w0, w1, w2, w3]
  (fun h => chooseRoute #[] #[v9, r3, v8, r4] ((((0x8d0 : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def r5 : Closed T 3 :=
  ⟨v11.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v11.property⟩
def r6 : Closed T 3 :=
  ⟨v10.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v10.property⟩
def v27 : Closed T 4 := closeState (raw := R) properPN 4 [w19, w0, w1, w2, w3]
  (fun h => chooseRoute #[] #[v11, r5, v10, r6] ((((0x36 : Nat) >>> ((h % 9) * 2)) &&& 3))) (by decide +kernel)
def v28 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w22, w1, w2, w3]
  (fun _ => ([], [v12])) (by decide +kernel)
def v29 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w23, w3]
  (fun _ => ([], [v12])) (by decide +kernel)
def r7 : Closed T 3 :=
  ⟨v14.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v14.property⟩
def v30 : Closed T 4 := closeState (raw := R) properPN 4 [w24, w0, w1, w2, w3]
  (fun _ => ([], [r7, v13])) (by decide +kernel)
def r8 : Closed T 3 :=
  ⟨v16.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v16.property⟩
def v31 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w28, w1, w2, w3]
  (fun _ => ([], [r8, v15])) (by decide +kernel)
def r9 : Closed T 3 :=
  ⟨v17.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v17.property⟩
def v32 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w3, w34]
  (fun _ => ([], [v18, r9])) (by decide +kernel)
def v33 : Closed T 4 := closeState (raw := R) properPN 4 [w36, w0, w1, w2, w3]
  (fun _ => ([], [v19])) (by decide +kernel)
def w42 := combineObserved 3 w2 w3
def r10 : Closed T 3 :=
  ⟨v19.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v19.property⟩
def v34 : Closed T 4 := closeState (raw := R) properPN 4 [w42, w0, w1, w2, w3]
  (fun _ => ([], [r10])) (by decide +kernel)
def r11 : Closed T 4 :=
  ⟨v33.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v33.property⟩
def r12 : Closed T 4 :=
  ⟨v22.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v22.property⟩
def r13 : Closed T 4 :=
  ⟨v30.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v30.property⟩
def r14 : Closed T 4 :=
  ⟨v34.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v34.property⟩
def r15 : Closed T 4 :=
  ⟨v23.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v23.property⟩
def r16 : Closed T 4 :=
  ⟨v20.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v20.property⟩
def r17 : Closed T 4 :=
  ⟨v31.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v31.property⟩
def r18 : Closed T 4 :=
  ⟨v21.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v21.property⟩
def r19 : Closed T 4 :=
  ⟨v32.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v32.property⟩
def v35 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3]
  (fun h => chooseRoute #[] #[v26, v33, r11, v22, r12, v30, r13, v34, r14, v23, r15, v27, v20, r16, v24, v28, v31, r17, v21, r18, v29, v25, v32, r19] ((((((((0xc : Nat) <<< 64) ||| 0xc70540c55e960422) <<< 64) ||| 0x96a26e2496f08805) >>> (((h / 8 + (((0x2300d101 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 27) * 5)) &&& 31))) (by decide +kernel)
theorem low : Lower true R T 6 :=
  fromClosed v35 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B4

namespace B5
def R : List Sig := vars 30
def T : Sig := 0xccc0fcccccc0fccc
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 67, swapRows 49, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B4.low
end B5

namespace B6
def R : List Sig := vars 31
def T : Sig := 0x8880a8888880a888
theorem low : Lower true R T 7 := by
  have h := lift_ok (u := true) (ms := fixRows 0 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 2, 3)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B5.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 2, 3)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B6

namespace B7
def R : List Sig := vars 59
def T : Sig := 0x88aa888888880088
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 67, swapRows 82]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B6.low
end B7

namespace B8
def R : List Sig := vars 15
def T : Sig := 0xeaa8eaa8eaa8eaa8
def P : Nat → Bits
  | 0 => ((0xf7f7fffe3fffffc7 : BitVec 64) ++ (0xf7f7fffe3fffffc7 : BitVec 64))
  | 1 => ((0xb9f8e73fc7743579 : BitVec 64) ++ (0xb9f8e73fc7743579 : BitVec 64))
  | 2 => ((0xdaff07cff878c9ba : BitVec 64) ++ (0xdaff07cff878c9ba : BitVec 64))
  | 3 => ((0xecfff80fff830e3c : BitVec 64) ++ (0xecfff80fff830e3c : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x810000009100007 : BitVec 64) ++ (0x810000009100007 : BitVec 64))
  | 1 => ((0x46264a4642217558 : BitVec 64) ++ (0x46264a4642217558 : BitVec 64))
  | 2 => ((0x2542d41a9042d9a8 : BitVec 64) ++ (0x2542d41a9042d9a8 : BitVec 64))
  | 3 => ((0x138486ad2403ae30 : BitVec 64) ++ (0x138486ad2403ae30 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
def w4 := combineObserved 0 w0 w1
def w5 := combineObserved 1 w4 w3
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w2, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w6 := combineObserved 0 w0 w3
def w7 := combineObserved 3 w6 w1
def v1 : Closed T 3 := closeState (raw := R) properPN 3 [w7, w0, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w8 := combineObserved 1 w0 w2
def w9 := combineObserved 0 w8 w1
def v2 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w9, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w10 := combineObserved 1 w0 w1
def w11 := combineObserved 2 w10 w3
def v3 : Closed T 3 := closeState (raw := R) properPN 3 [w11, w0, w1, w2]
  (fun _ => ([], [])) (by decide +kernel)
def w12 := combineObserved 0 w1 w2
def w13 := combineObserved 1 w1 w2
def v4 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w12, w13, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w14 := combineObserved 2 w1 w2
def w15 := combineObserved 1 w14 w3
def v5 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w2, w15]
  (fun _ => ([], [])) (by decide +kernel)
def w16 := combineObserved 2 w3 w2
def w17 := combineObserved 3 w16 w1
def v6 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w17, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def a0 : List Move := [swapRows 49]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 3 :=
  ⟨v1.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v1.property⟩
def a1 : List Move := [swapRows 50, swapRows 33]
theorem a1ok : autoOK T a1 = true := by decide +kernel
def r1 : Closed T 3 :=
  ⟨v1.val.map (movedWord a1.reverse), reflectState _ a1 a1ok v1.property⟩
def a2 : List Move := [swapRows 50]
theorem a2ok : autoOK T a2 = true := by decide +kernel
def r2 : Closed T 3 :=
  ⟨v0.val.map (movedWord a2.reverse), reflectState _ a2 a2ok v0.property⟩
def v7 : Closed T 4 := closeState (raw := R) properPN 4 [w4, w0, w1, w2, w3]
  (fun h => chooseRoute #[] #[r0, r1, v0, r2] ((((0xd08 : Nat) >>> ((h % 13) * 2)) &&& 3))) (by decide +kernel)
def r3 : Closed T 3 :=
  ⟨v3.val.map (movedWord a2.reverse), reflectState _ a2 a2ok v3.property⟩
def a3 : List Move := [swapRows 33]
theorem a3ok : autoOK T a3 = true := by decide +kernel
def r4 : Closed T 3 :=
  ⟨v2.val.map (movedWord a3.reverse), reflectState _ a3 a3ok v2.property⟩
def a4 : List Move := [swapRows 50, swapRows 49]
theorem a4ok : autoOK T a4 = true := by decide +kernel
def r5 : Closed T 3 :=
  ⟨v2.val.map (movedWord a4.reverse), reflectState _ a4 a4ok v2.property⟩
def v8 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w10, w2, w3]
  (fun h => chooseRoute #[] #[v3, r3, r4, r5] ((((0x20043 : Nat) >>> ((h % 10) * 2)) &&& 3))) (by decide +kernel)
def w18 := combineObserved 2 w0 w3
def v9 : Closed T 4 := closeState (raw := R) properPN 4 [w18, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w19 := combineObserved 3 w0 w1
def v10 : Closed T 4 := closeState (raw := R) properPN 4 [w19, w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
def v11 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w12, w1, w2, w3]
  (fun _ => ([], [v4])) (by decide +kernel)
def v12 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w13, w3]
  (fun _ => ([], [v4])) (by decide +kernel)
def w20 := combineObserved 2 w1 w3
def r6 : Closed T 3 :=
  ⟨v6.val.map (movedWord a1.reverse), reflectState _ a1 a1ok v6.property⟩
def r7 : Closed T 3 :=
  ⟨v5.val.map (movedWord a2.reverse), reflectState _ a2 a2ok v5.property⟩
def v13 : Closed T 4 := closeState (raw := R) properPN 4 [w20, w0, w1, w2, w3]
  (fun _ => ([], [r6, r7])) (by decide +kernel)
def r8 : Closed T 4 :=
  ⟨v9.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v9.property⟩
def r9 : Closed T 4 :=
  ⟨v9.val.map (movedWord a2.reverse), reflectState _ a2 a2ok v9.property⟩
def r10 : Closed T 4 :=
  ⟨v13.val.map (movedWord a3.reverse), reflectState _ a3 a3ok v13.property⟩
def r11 : Closed T 4 :=
  ⟨v13.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v13.property⟩
def r12 : Closed T 4 :=
  ⟨v13.val.map (movedWord a2.reverse), reflectState _ a2 a2ok v13.property⟩
def r13 : Closed T 4 :=
  ⟨v13.val.map (movedWord a1.reverse), reflectState _ a1 a1ok v13.property⟩
def r14 : Closed T 4 :=
  ⟨v13.val.map (movedWord a4.reverse), reflectState _ a4 a4ok v13.property⟩
def r15 : Closed T 4 :=
  ⟨v10.val.map (movedWord a3.reverse), reflectState _ a3 a3ok v10.property⟩
def r16 : Closed T 4 :=
  ⟨v10.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v10.property⟩
def r17 : Closed T 4 :=
  ⟨v7.val.map (movedWord a3.reverse), reflectState _ a3 a3ok v7.property⟩
def r18 : Closed T 4 :=
  ⟨v7.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v7.property⟩
def r19 : Closed T 4 :=
  ⟨v11.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v11.property⟩
def r20 : Closed T 4 :=
  ⟨v11.val.map (movedWord a2.reverse), reflectState _ a2 a2ok v11.property⟩
def r21 : Closed T 4 :=
  ⟨v8.val.map (movedWord a3.reverse), reflectState _ a3 a3ok v8.property⟩
def r22 : Closed T 4 :=
  ⟨v8.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v8.property⟩
def r23 : Closed T 4 :=
  ⟨v12.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v12.property⟩
def r24 : Closed T 4 :=
  ⟨v12.val.map (movedWord a2.reverse), reflectState _ a2 a2ok v12.property⟩
def v14 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3]
  (fun h => chooseRoute #[] #[v9, r8, r9, v13, r10, r11, r12, r13, r14, v10, r15, r16, v7, r17, r18, v11, r19, r20, v8, r21, r22, v12, r23, r24] ((((((((0x8 : Nat) <<< 64) ||| 0xe80500c55ab70460) <<< 64) ||| 0x96966e0c96f19006) >>> (((h / 8 + (((0x2300d101 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 27) * 5)) &&& 31))) (by decide +kernel)
theorem low : Lower true R T 6 :=
  fromClosed v14 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B8

namespace B9
def R : List Sig := vars 30
def T : Sig := 0xfcccccc0fcccccc0
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 65, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B8.low
end B9

namespace B10
def R : List Sig := vars 31
def T : Sig := 0xa8888880a8888880
theorem low : Lower true R T 7 := by
  have h := lift_ok (u := true) (ms := fixRows 0 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B9.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B10

namespace B11
def R : List Sig := vars 55
def T : Sig := 0xa8a8888888888080
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 83]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B10.low
end B11

namespace B12
def R : List Sig := vars 57
def T : Sig := 0xaaaaaa00aa00aa00
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 33, 49), (0xffffffff00000000, 17, 49)] (by decide +kernel)
end B12

namespace B13
def R : List Sig := vars 7
def T : Sig := 0x8e8e8e8e8e8e8e8e
def P : Nat → Bits
  | 0 => ((0xdf75df75df75df75 : BitVec 64) ++ (0xdf75df75df75df75 : BitVec 64))
  | 1 => ((0xefbaefbaefbaefba : BitVec 64) ++ (0xefbaefbaefbaefba : BitVec 64))
  | 2 => ((0x8830883088308830 : BitVec 64) ++ (0x8830883088308830 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x2211221122112211 : BitVec 64) ++ (0x2211221122112211 : BitVec 64))
  | 1 => ((0x1422142214221422 : BitVec 64) ++ (0x1422142214221422 : BitVec 64))
  | 2 => ((0x7ef37ef37ef37ef3 : BitVec 64) ++ (0x7ef37ef37ef37ef3 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 7 P N 0
def w1 := inputObserved 7 P N 1
def w2 := inputObserved 7 P N 2
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w2]
  (fun _ => ([], [])) (by decide +kernel)
theorem low : Lower true R T 4 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 0, 2), (0xf0f0f0f0f0f0f0f0, 1, 5)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B13

namespace B14
def R : List Sig := vars 28
def T : Sig := 0xf000fff0f000fff0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66, swapRows 33, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B13.low
end B14

namespace B15
def R : List Sig := vars 31
def T : Sig := 0xa888aaa0a888aaa0
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 2 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 4, 5), (0xcccccccccccccccc, 17, 19)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B14.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 4, 5), (0xcccccccccccccccc, 17, 19)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B15

namespace B16
def R : List Sig := vars 61
def T : Sig := 0xaaaaaa0aaa0aa000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83, swapRows 66, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B15.low
end B16

namespace B17
def R : List Sig := vars 6
def T : Sig := 0xc0c0c0c0c0c0c0c
theorem low : Lower true R T 1 := by
  exact lower_count (proper_of _ (by decide)) [(0xcccccccccccccccc, 0, 2), (0xf0f0f0f0f0f0f0f0, 2, 6)] (by decide +kernel)
end B17

namespace B18
def R : List Sig := vars 6
def T : Sig := 0xfcfcfcfcfcfcfcfc
theorem low : Lower true R T 1 := by
  exact lower_count (proper_of _ (by decide)) [(0xcccccccccccccccc, 0, 2), (0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel)
end B18

namespace B19
def R : List Sig := vars 7
def T : Sig := 0xacacacacacacacac
theorem low : Lower true R T 3 := by
  exact lower_cubes_two (u := true) (j := 0) (r := 4) (s := 5) (L := 1)
    (z0 := 1) (o0 := 0) (z1 := 0) (o1 := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B17.low (by decide))
    (lower_weaken B18.low (by decide))
end B19

namespace B20
def R : List Sig := vars 11
def T : Sig := 0xaaccaaccaaccaacc
theorem low : Lower true R T 3 := by
  exact lower_map (ms := [swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B19.low
end B20

namespace B21
def R : List Sig := vars 13
def T : Sig := 0xaaf0aaf0aaf0aaf0
theorem low : Lower true R T 3 := by
  exact lower_map (ms := [swapRows 50, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B19.low
end B21

namespace B22
def R : List Sig := vars 14
def T : Sig := 0xc0fcc0fcc0fcc0fc
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B13.low
end B22

namespace B23
def R : List Sig := vars 3
def T : Sig := 0xeeeeeeeeeeeeeeee
theorem low : Lower true R T 1 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 0, 2)] (by decide +kernel)
end B23

namespace B24
def R : List Sig := vars 5
def T : Sig := 0xfafafafafafafafa
theorem low : Lower true R T 1 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel)
end B24

namespace B25
def R : List Sig := vars 15
def T : Sig := 0xeafceafceafceafc
def P : Nat → Bits
  | 0 => ((0xb0f52fbf99bf1b61 : BitVec 64) ++ (0xea5f7f337e36c3d4 : BitVec 64))
  | 1 => ((0xc7467bcfebcde38e : BitVec 64) ++ (0x8cf79fd79bc71d19 : BitVec 64))
  | 2 => ((0xb98bdf3f5f1fc17 : BitVec 64) ++ (0x317be7ebe3f82e62 : BitVec 64))
  | 3 => ((0x33e131fc01fe0067 : BitVec 64) ++ (0xc263f803fc00cf84 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0xc15108020150018 : BitVec 64) ++ (0x2a2100402a003054 : BitVec 64))
  | 1 => ((0x1140442104804222 : BitVec 64) ++ (0x8088420900844501 : BitVec 64))
  | 2 => ((0x2280820a03009045 : BitVec 64) ++ (0x104140601208a02 : BitVec 64))
  | 3 => ((0x73e0cf2b5fe8d6e7 : BitVec 64) ++ (0xc19e56bfd1adcf83 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
def w4 := combineObserved 3 w0 w3
def w5 := combineObserved 1 w1 w3
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w4, w1, w2, w5]
  (fun _ => ([], [])) (by decide +kernel)
theorem s0 : Slice true R T 0xf0f0f0f0f0f0f0f 3 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B20.low
def p0 : Pool R T := checkedPool s0 [(3, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf000f000f000f00, 0xcccccccccccccccc)]
  (0xf0f0f0f0f0f0f0f, 3, 2, [0xcfcccfcccfcccfcc, 0x5500550055005500, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]) (by decide +kernel)
theorem s1 : Slice true R T 0xf000f000f000f000 1 :=
  slice_correct (ms := fixRows 0 12) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B23.low
def p1 : Pool R T := checkedPool s1 []
  (0xf000f000f000f000, 1, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]) (by decide +kernel)
def w6 := combineObserved 3 w2 w3
def v1 : Closed T 3 := closeState (raw := R) properPN 3 [w6, w4, w1, w2]
  (fun _ => ([(joinPools p0 p1)], [])) (by decide +kernel)
def w7 := combineObserved 3 w0 w5
def v2 : Closed T 3 := closeState (raw := R) properPN 3 [w7, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
theorem s2 : Slice true R T 0x3333333333333333 3 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B21.low
def p2 : Pool R T := checkedPool s2 [(1, 0x3300330033003300, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)]
  (0x3333333333333333, 3, 2, [0x5500550055005500, 0xf3f0f3f0f3f0f3f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]) (by decide +kernel)
theorem s3 : Slice true R T 0xcc00cc00cc00cc00 1 :=
  slice_correct (ms := fixRows 0 10) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B24.low
def p3 : Pool R T := checkedPool s3 []
  (0xcc00cc00cc00cc00, 1, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]) (by decide +kernel)
def w8 := combineObserved 3 w1 w3
def w9 := combineObserved 1 w8 w2
def v3 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w9, w3]
  (fun _ => ([(joinPools p2 p3)], [])) (by decide +kernel)
theorem s4 : Slice true R T 0x5555555555555555 4 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B22.low
def p4 : Pool R T := checkedPool s4 []
  (0x5555555555555555, 4, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]) (by decide +kernel)
def a0 : List Move := [swapRows 33]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 3 :=
  ⟨v1.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v1.property⟩
def r1 : Closed T 3 :=
  ⟨v0.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v0.property⟩
def v4 : Closed T 4 := closeState (raw := R) properPN 4 [w4, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p4)] #[v1, r0, v0, r1] ((((0xc0508 : Nat) >>> ((h % 8) * 3)) &&& 7))) (by decide +kernel)
def p5 : Pool R T := checkedPool s2 []
  (0x3333333333333333, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]) (by decide +kernel)
def w10 := combineObserved 1 w1 w2
def v5 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w10, w3]
  (fun _ => ([(usePool p5)], [])) (by decide +kernel)
def v6 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p4)] #[v0, v2] ((((0x12 : Nat) >>> ((h % 4) * 2)) &&& 3))) (by decide +kernel)
def r2 : Closed T 3 :=
  ⟨v3.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v3.property⟩
def v7 : Closed T 4 := closeState (raw := R) properPN 4 [w6, w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p5)] #[v1, r2] ((((0x6 : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
def p6 : Pool R T := checkedPool s0 []
  (0xf0f0f0f0f0f0f0f, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]) (by decide +kernel)
def r3 : Closed T 4 :=
  ⟨v7.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v7.property⟩
def r4 : Closed T 4 :=
  ⟨v6.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v6.property⟩
def v8 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p4), (usePool p5), (usePool p6)] #[v7, r3, v4, v5, v6, r4] ((((((((0x3008400000020 : Nat) <<< 64) ||| 0x200001000) <<< 64) ||| 0x6020050011100700) >>> ((h % 47) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 6 :=
  fromClosed v8 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xcccccccccccccccc, 0, 2), (0xf0f0f0f0f0f0f0f0, 0, 4), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B25

namespace B26
def R : List Sig := vars 30
def T : Sig := 0xfcccfff0fcccfff0
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 67, swapRows 49, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B25.low
end B26

namespace B27
def R : List Sig := vars 31
def T : Sig := 0xa888aaa0a888aaa0
theorem low : Lower true R T 7 := by
  have h := lift_ok (u := true) (ms := fixRows 0 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 4, 5)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B26.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 4, 5)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B27

namespace B28
def R : List Sig := vars 61
def T : Sig := 0xaaaaaa0aaa0aa000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 83, swapRows 66, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B27.low
end B28

namespace B29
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
end B29

namespace B30
def R : List Sig := vars 14
def T : Sig := 0xfcc0fcc0fcc0fcc0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B29.low
end B30

namespace B31
def R : List Sig := vars 15
def T : Sig := 0xa880a880a880a880
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B30.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B31

namespace B32
def R : List Sig := vars 15
def T : Sig := 0xe080e080e080e080
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B31.low
end B32

namespace B33
def R : List Sig := vars 15
def T : Sig := 0xe888e888e888e888
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B29.low
  have he : (([(0xff00ff00ff00ff00, 5, 13)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B33

namespace B34
def R : List Sig := vars 31
def T : Sig := 0xe888e080e888e080
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 3) (s := 19) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B32.low (by decide))
    (lower_weaken B33.low (by decide))
end B34

namespace B35
def R : List Sig := vars 47
def T : Sig := 0xe888e888e080e080
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B34.low
end B35

namespace B36
def R : List Sig := vars 15
def T : Sig := 0xe8a8e8a8e8a8e8a8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 6, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B29.low
  have he : (([(0xff00ff00ff00ff00, 6, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B36

namespace B37
def R : List Sig := vars 31
def T : Sig := 0xe8a8e888e8a8e888
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 5) (s := 21) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B33.low (by decide))
    (lower_weaken B36.low (by decide))
end B37

namespace B38
def R : List Sig := vars 47
def T : Sig := 0xe8a8e8a8e888e888
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B37.low
end B38

namespace B39
def R : List Sig := vars 23
def T : Sig := 0xe8e8e0e0e8e8e0e0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B36.low
end B39

namespace B40
def R : List Sig := vars 31
def T : Sig := 0xe8e8e8a8e8e8e8a8
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 8 16) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 6, 14), (0xffff0000ffff0000, 6, 22)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B29.low
  have he : (([(0xff00ff00ff00ff00, 6, 14), (0xffff0000ffff0000, 6, 22)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B40

namespace B41
def R : List Sig := vars 55
def T : Sig := 0xe8e8e8e8e8e8e0e0
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B40.low
end B41

namespace B42
def R : List Sig := vars 59
def T : Sig := 0xee88ee88ee88ee00
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B40.low
end B42

namespace B43
def R : List Sig := vars 11
def T : Sig := 0xee88ee88ee88ee88
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B29.low
end B43

namespace B44
def R : List Sig := vars 15
def T : Sig := 0xeae8eae8eae8eae8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 8 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B29.low
  have he : (([(0xff00ff00ff00ff00, 1, 9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B44

namespace B45
def R : List Sig := vars 27
def T : Sig := 0xeeaaee88eeaaee88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B44.low
end B45

namespace B46
def R : List Sig := vars 43
def T : Sig := 0xeeaaeeaaee88ee88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B44.low
end B46

namespace B47
def R : List Sig := vars 31
def T : Sig := 0xe8a8a888e8a8a888
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 24) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 5, 21)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B29.low
  have he : (([(0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 5, 21)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B47

namespace B48
def R : List Sig := vars 61
def T : Sig := 0xfaa0fa00fa00f000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 33, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B47.low
end B48

namespace B49
def R : List Sig := vars 29
def T : Sig := 0xa0a0a000a0a0a000
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 12, 13), (0xf0f0f0f0f0f0f0f0, 9, 13), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 5, 21)] (by decide +kernel)
end B49

namespace B50
def R : List Sig := vars 23
def T : Sig := 0xa8a88888a8a88888
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 17, 21), (0xffff0000ffff0000, 5, 21)] (by decide +kernel)
end B50

namespace B51
def R : List Sig := vars 30
def T : Sig := 0xc0000000c0000000
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xcccccccccccccccc, 28, 30), (0xf0f0f0f0f0f0f0f0, 26, 30), (0xff00ff00ff00ff00, 22, 30), (0xffff0000ffff0000, 14, 30)] (by decide +kernel)
end B51

namespace B52
def R : List Sig := vars 23
def T : Sig := 0xe8e8a8a8e8e8a8a8
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B36.low
end B52

namespace B53
def R : List Sig := vars 15
def T : Sig := 0xeaa8eaa8eaa8eaa8
def P : Nat → Bits
  | 0 => ((0xf7f7fffe3fffffc7 : BitVec 64) ++ (0xf7f7fffe3fffffc7 : BitVec 64))
  | 1 => ((0xb9f8e73fc7743579 : BitVec 64) ++ (0xb9f8e73fc7743579 : BitVec 64))
  | 2 => ((0xdaff07cff878c9ba : BitVec 64) ++ (0xdaff07cff878c9ba : BitVec 64))
  | 3 => ((0xecfff80fff830e3c : BitVec 64) ++ (0xecfff80fff830e3c : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x810000009100007 : BitVec 64) ++ (0x810000009100007 : BitVec 64))
  | 1 => ((0x46264a4642217558 : BitVec 64) ++ (0x46264a4642217558 : BitVec 64))
  | 2 => ((0x2542d41a9042d9a8 : BitVec 64) ++ (0x2542d41a9042d9a8 : BitVec 64))
  | 3 => ((0x138486ad2403ae30 : BitVec 64) ++ (0x138486ad2403ae30 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 15 P N 0
def w1 := inputObserved 15 P N 1
def w2 := inputObserved 15 P N 2
def w3 := inputObserved 15 P N 3
def v0 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w2, w3]
  (fun _ => ([], [])) (by decide +kernel)
theorem low : Lower true R T 5 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B53

namespace B54
def R : List Sig := vars 27
def T : Sig := 0xeeaaaa88eeaaaa88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 66]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B53.low
end B54

namespace B55
def R : List Sig := vars 27
def T : Sig := 0xeeaaaa88eeaaaa88
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 66]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B8.low
end B55

namespace B56
def R : List Sig := vars 29
def T : Sig := 0xfaaaaaaafaaaaaaa
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xf0f0f0f0f0f0f0f0, 24, 28), (0xff00ff00ff00ff00, 20, 28), (0xffff0000ffff0000, 12, 28)] (by decide +kernel)
end B56

namespace B57
def R : List Sig := vars 30
def T : Sig := 0xfcfcfcccfcfcfccc
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xcccccccccccccccc, 0, 2), (0xf0f0f0f0f0f0f0f0, 8, 12), (0xff00ff00ff00ff00, 4, 12), (0xffff0000ffff0000, 4, 20)] (by decide +kernel)
end B57

namespace B58
def R : List Sig := vars 31
def T : Sig := 0xe8a8a888e8a8a888
def P : Nat → Bits
  | 0 => ((0xfffffffeff81ffff : BitVec 64) ++ (0xffffffffffffffc3 : BitVec 64))
  | 1 => ((0xff03fffffffe07fe : BitVec 64) ++ (0x3ff8ffff8139cffc : BitVec 64))
  | 2 => ((0xfffc07f10ffff83f : BitVec 64) ++ (0xc0ff03e07ece733f : BitVec 64))
  | 3 => ((0xfffff8010fffffc0 : BitVec 64) ++ (0xfffc000ef07c3d : BitVec 64))
  | 4 => ((0x10fffffff : BitVec 64) ++ (0xff00000070ff803e : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x212091214200594a : BitVec 64) ++ (0x5129442a25529543 : BitVec 64))
  | 1 => ((0x52192240b5960294 : BitVec 64) ++ (0x2a50ab5512294a9c : BitVec 64))
  | 2 => ((0x9448748239aaa826 : BitVec 64) ++ (0x889a23815b8c632f : BitVec 64))
  | 3 => ((0xe89240e5decd34c0 : BitVec 64) ++ (0x30e4f1066ef07c34 : BitVec 64))
  | 4 => ((0xf0e38709ef71c739 : BitVec 64) ++ (0x3c00c2187cff8038 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
def w5 := combineObserved 0 w0 w1
def w6 := combineObserved 3 w5 w2
def w7 := combineObserved 0 w6 w3
def w8 := combineObserved 0 w6 w4
def v0 : Closed T 3 := closeState (raw := R) properPN 3 [w7, w8, w0, w1]
  (fun _ => ([], [])) (by decide +kernel)
def w9 := combineObserved 1 w0 w1
def w10 := combineObserved 0 w9 w2
def w11 := combineObserved 0 w10 w3
def w12 := combineObserved 0 w10 w4
def v1 : Closed T 3 := closeState (raw := R) properPN 3 [w0, w1, w11, w12]
  (fun _ => ([], [])) (by decide +kernel)
def v2 : Closed T 4 := closeState (raw := R) properPN 4 [w7, w6, w0, w1, w4]
  (fun _ => ([], [v0])) (by decide +kernel)
def w13 := combineObserved 2 w6 w4
def v3 : Closed T 4 := closeState (raw := R) properPN 4 [w13, w6, w0, w1, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w14 := combineObserved 1 w5 w4
def v4 : Closed T 4 := closeState (raw := R) properPN 4 [w6, w0, w1, w3, w14]
  (fun _ => ([], [])) (by decide +kernel)
def w15 := combineObserved 3 w5 w3
def v5 : Closed T 4 := closeState (raw := R) properPN 4 [w6, w15, w0, w1, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v6 : Closed T 4 := closeState (raw := R) properPN 4 [w15, w0, w1, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v7 : Closed T 4 := closeState (raw := R) properPN 4 [w15, w0, w1, w2, w14]
  (fun _ => ([], [])) (by decide +kernel)
def w16 := combineObserved 3 w5 w4
def v8 : Closed T 4 := closeState (raw := R) properPN 4 [w15, w16, w0, w1, w2]
  (fun _ => ([], [])) (by decide +kernel)
def v9 : Closed T 4 := closeState (raw := R) properPN 4 [w5, w0, w10, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w17 := combineObserved 0 w9 w3
def v10 : Closed T 4 := closeState (raw := R) properPN 4 [w5, w0, w17, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v11 : Closed T 4 := closeState (raw := R) properPN 4 [w5, w1, w10, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w18 := combineObserved 3 w1 w4
def w19 := combineObserved 3 w18 w3
def v12 : Closed T 4 := closeState (raw := R) properPN 4 [w5, w0, w19, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w20 := combineObserved 2 w0 w1
def v13 : Closed T 4 := closeState (raw := R) properPN 4 [w20, w0, w10, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v14 : Closed T 4 := closeState (raw := R) properPN 4 [w20, w0, w17, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w21 := combineObserved 3 w0 w1
def v15 : Closed T 4 := closeState (raw := R) properPN 4 [w21, w1, w10, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v16 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w11, w10, w4]
  (fun _ => ([], [v1])) (by decide +kernel)
def w22 := combineObserved 2 w10 w4
def v17 : Closed T 4 := closeState (raw := R) properPN 4 [w22, w0, w1, w10, w3]
  (fun _ => ([], [])) (by decide +kernel)
def v18 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w10, w17, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w23 := combineObserved 2 w9 w4
def v19 : Closed T 4 := closeState (raw := R) properPN 4 [w23, w0, w1, w10, w3]
  (fun _ => ([], [])) (by decide +kernel)
def w24 := combineObserved 0 w9 w4
def v20 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w17, w24, w2]
  (fun _ => ([], [])) (by decide +kernel)
def v21 : Closed T 4 := closeState (raw := R) properPN 4 [w23, w0, w1, w17, w2]
  (fun _ => ([], [])) (by decide +kernel)
def v22 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w17, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v23 : Closed T 4 := closeState (raw := R) properPN 4 [w6, w0, w1, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v24 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w10, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v25 : Closed T 4 := closeState (raw := R) properPN 4 [w20, w0, w19, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w25 := combineObserved 3 w0 w3
def w26 := combineObserved 3 w25 w1
def w27 := combineObserved 3 w26 w2
def v26 : Closed T 4 := closeState (raw := R) properPN 4 [w27, w0, w1, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w28 := combineObserved 3 w0 w4
def w29 := combineObserved 3 w28 w1
def w30 := combineObserved 3 w29 w3
def v27 : Closed T 4 := closeState (raw := R) properPN 4 [w30, w0, w1, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w31 := combineObserved 0 w1 w3
def w32 := combineObserved 1 w0 w31
def w33 := combineObserved 0 w32 w2
def v28 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w33, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w34 := combineObserved 0 w1 w4
def w35 := combineObserved 1 w0 w34
def w36 := combineObserved 0 w35 w3
def v29 : Closed T 4 := closeState (raw := R) properPN 4 [w0, w1, w36, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
theorem s0 : Slice true R T 0xff000000ff000000 4 :=
  slice_correct (ms := fixRows 0 24) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B29.low
def p0 : Pool R T := checkedPool s0 []
  (0xff000000ff000000, 4, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def v30 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w5, w1, w2, w3, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def v31 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v32 : Closed T 5 := closeState (raw := R) properPN 5 [w21, w5, w0, w2, w3, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def v33 : Closed T 5 := closeState (raw := R) properPN 5 [w21, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def a0 : List Move := [swapRows 67]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 4 :=
  ⟨v3.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v3.property⟩
def r1 : Closed T 4 :=
  ⟨v2.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v2.property⟩
def v34 : Closed T 5 := closeState (raw := R) properPN 5 [w6, w0, w1, w3, w4]
  (fun h => chooseRoute #[] #[v3, r0, v2, r1] ((((0x309 : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
theorem s1 : Slice true R T 0xf0f0f0f0f0f0f0f0 5 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B54.low
def p1 : Pool R T := checkedPool s1 []
  (0xf0f0f0f0f0f0f0f0, 5, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r2 : Closed T 4 :=
  ⟨v5.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v5.property⟩
def r3 : Closed T 4 :=
  ⟨v4.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v4.property⟩
def v35 : Closed T 5 := closeState (raw := R) properPN 5 [w6, w5, w0, w1, w3, w4]
  (fun h => chooseRoute #[(usePool p1)] #[v5, r2, v4, r3] ((((0x6a1 : Nat) >>> ((h % 5) * 3)) &&& 7))) (by decide +kernel)
theorem s2 : Slice true R T 0xff00ff00ff00ff 3 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B50.low
def p2 : Pool R T := checkedPool s2 []
  (0xff00ff00ff00ff, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
theorem s3 : Slice true R T 0xff00ff00ff00ff00 5 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B52.low
def p3 : Pool R T := checkedPool s3 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8800880088008800, 0xf0f0f0f0f0f0f0f0)]
  (0xff00ff00ff00ff00, 5, 2, [0x70f070f070f070f0, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def p4 : Pool R T := checkedPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xff000000ff000000, 4, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def w37 := combineObserved 0 w5 w3
def v36 : Closed T 5 := closeState (raw := R) properPN 5 [w37, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (joinPools p2 p3), (usePool p0), (joinPools p2 p4)] #[v6] ((((0x440c0010 : Nat) >>> ((h % 14) * 3)) &&& 7))) (by decide +kernel)
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 6 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B55.low
def p5 : Pool R T := checkedPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xffff0000ffff0000)]
  (0xf0f0f0f0f0f0f0f0, 6, 2, [0xffff8888ffff8888, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r4 : Closed T 4 :=
  ⟨v6.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v6.property⟩
def v37 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w0, w1, w2, w3, w14]
  (fun h => chooseRoute #[(usePool p5), (usePool p0)] #[v4, r4, v7] ((((0x202000604 : Nat) >>> ((h % 14) * 3)) &&& 7))) (by decide +kernel)
def p6 : Pool R T := checkedPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 2, [0x7700770077007700, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def v38 : Closed T 5 := closeState (raw := R) properPN 5 [w15, w0, w1, w2, w4]
  (fun _ => ([(usePool p6)], [])) (by decide +kernel)
def v39 : Closed T 5 := closeState (raw := R) properPN 5 [w15, w5, w0, w1, w2, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p6)] #[v5, v8, v7] ((((0x8702 : Nat) >>> ((h % 11) * 3)) &&& 7))) (by decide +kernel)
def v40 : Closed T 5 := closeState (raw := R) properPN 5 [w15, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
theorem s5 : Slice true R T 0x5555555555555555 3 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B51.low
def p7 : Pool R T := checkedPool s5 []
  (0x5555555555555555, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
theorem s6 : Slice true R T 0xaaaaaaaaaaaaaaaa 3 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B57.low
def p8 : Pool R T := checkedPool s6 []
  (0xaaaaaaaaaaaaaaaa, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r5 : Closed T 4 :=
  ⟨v10.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v10.property⟩
def v41 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w0, w9, w2, w3, w4]
  (fun h => chooseRoute #[(joinPools p7 p8)] #[v9, v10, r5] ((((0x10b : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
theorem s7 : Slice true R T 0x3333333333333333 3 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B49.low
def p9 : Pool R T := checkedPool s7 []
  (0x3333333333333333, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
theorem s8 : Slice true R T 0xcccccccccccccccc 3 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B56.low
def p10 : Pool R T := checkedPool s8 []
  (0xcccccccccccccccc, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def v42 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w1, w9, w2, w3, w4]
  (fun _ => ([(joinPools p9 p10)], [v11])) (by decide +kernel)
def v43 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w0, w31, w2, w3, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def w38 := combineObserved 3 w1 w3
def r6 : Closed T 4 :=
  ⟨v12.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v12.property⟩
def v44 : Closed T 5 := closeState (raw := R) properPN 5 [w38, w5, w0, w2, w3, w4]
  (fun _ => ([(usePool p0)], [r6])) (by decide +kernel)
def r7 : Closed T 4 :=
  ⟨v14.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v14.property⟩
def v45 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w0, w9, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0)] #[v13, v14, r7] ((((0x2d : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
def v46 : Closed T 5 := closeState (raw := R) properPN 5 [w21, w1, w9, w2, w3, w4]
  (fun _ => ([(usePool p0)], [v15])) (by decide +kernel)
def r8 : Closed T 4 :=
  ⟨v17.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v17.property⟩
def r9 : Closed T 4 :=
  ⟨v16.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v16.property⟩
def v47 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w10, w3, w4]
  (fun h => chooseRoute #[] #[v17, r8, v13, v15, v9, v11, v16, r9] ((((0xe10006605200020 : Nat) >>> ((h % 22) * 3)) &&& 7))) (by decide +kernel)
def r10 : Closed T 4 :=
  ⟨v19.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v19.property⟩
def r11 : Closed T 4 :=
  ⟨v18.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v18.property⟩
def v48 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w10, w9, w3, w4]
  (fun h => chooseRoute #[(usePool p1)] #[v19, r10, v13, v15, v18, r11] ((((0x6621000142 : Nat) >>> ((h % 16) * 3)) &&& 7))) (by decide +kernel)
def p11 : Pool R T := checkedPool s4 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xeeeeeeeeeeeeeeee, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 2, [0xee00ee00ee00ee00, 0xeeeeeeeeeeeeeeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def v49 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w17, w2, w4]
  (fun h => chooseRoute #[(usePool p11)] #[v14, v10] ((((0x4008 : Nat) >>> ((h % 10) * 2)) &&& 3))) (by decide +kernel)
def v50 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w17, w9, w2, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p11)] #[v21, v14, v18, v20] ((((0x158002044 : Nat) >>> ((h % 11) * 3)) &&& 7))) (by decide +kernel)
def v51 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w17, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def p12 : Pool R T := checkedPool s4 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xeeeeeeeeeeeeeeee, 0xffff0000ffff0000)]
  (0xf0f0f0f0f0f0f0f0, 6, 2, [0xeeee0000eeee, 0xeeeeeeeeeeeeeeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r12 : Closed T 4 :=
  ⟨v22.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v22.property⟩
def v52 : Closed T 5 := closeState (raw := R) properPN 5 [w23, w0, w1, w9, w2, w3]
  (fun h => chooseRoute #[(usePool p12), (usePool p0)] #[v19, v21, r12] ((((0x203014 : Nat) >>> ((h % 11) * 3)) &&& 7))) (by decide +kernel)
def p13 : Pool R T := checkedPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x1100110011001100, 0xf0f0f0f0f0f0f0f0)]
  (0xff00ff00ff00ff00, 5, 2, [0xe0f0e0f0e0f0e0f0, 0xeeeeeeeeeeeeeeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def p14 : Pool R T := checkedPool s0 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xff000000ff000000, 4, 1, [0xeeeeeeeeeeeeeeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def w39 := combineObserved 3 w9 w3
def v53 : Closed T 5 := closeState (raw := R) properPN 5 [w39, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (joinPools p2 p13), (usePool p0), (joinPools p2 p14)] #[v22] ((((0x818408 : Nat) >>> ((h % 9) * 3)) &&& 7))) (by decide +kernel)
def v54 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (usePool p0)] #[v23, v6, r4] ((((0x200008813 : Nat) >>> ((h % 13) * 3)) &&& 7))) (by decide +kernel)
def v55 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w9, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (usePool p0)] #[v24, v22, r12] ((((0x20b014 : Nat) >>> ((h % 11) * 3)) &&& 7))) (by decide +kernel)
def p15 : Pool R T := checkedPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xff000000ff000000, 4, 1, [0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def w40 := combineObserved 0 w20 w3
def v56 : Closed T 5 := closeState (raw := R) properPN 5 [w40, w0, w1, w2, w3, w4]
  (fun _ => ([(usePool p0), (joinPools p2 p15)], [])) (by decide +kernel)
def w41 := combineObserved 3 w20 w3
def v57 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w41, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v58 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w21, w0, w2, w3, w4]
  (fun _ => ([(joinPools p7 p8)], [])) (by decide +kernel)
def v59 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w21, w1, w2, w3, w4]
  (fun _ => ([(joinPools p9 p10)], [])) (by decide +kernel)
def v60 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w0, w31, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def r13 : Closed T 4 :=
  ⟨v25.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v25.property⟩
def v61 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w38, w0, w2, w3, w4]
  (fun _ => ([(usePool p0)], [r13])) (by decide +kernel)
def w42 := combineObserved 0 w21 w3
def v62 : Closed T 5 := closeState (raw := R) properPN 5 [w42, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def p16 : Pool R T := checkedPool s0 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xff000000ff000000, 4, 1, [0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def w43 := combineObserved 3 w21 w3
def v63 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w43, w1, w2, w3, w4]
  (fun _ => ([(usePool p0), (joinPools p2 p16)], [])) (by decide +kernel)
def w44 := combineObserved 0 w0 w3
def w45 := combineObserved 1 w44 w1
def v64 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w45, w2, w3, w4]
  (fun _ => ([], [v22])) (by decide +kernel)
def w46 := combineObserved 0 w0 w4
def w47 := combineObserved 3 w46 w1
def v65 : Closed T 5 := closeState (raw := R) properPN 5 [w47, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v66 : Closed T 5 := closeState (raw := R) properPN 5 [w25, w44, w0, w1, w2, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def p17 : Pool R T := checkedPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (3, 0xaaaa0000aaaa0000, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 2, [0x5500ff005500ff00, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def w48 := combineObserved 3 w46 w3
def v67 : Closed T 5 := closeState (raw := R) properPN 5 [w48, w0, w1, w2, w4]
  (fun _ => ([(usePool p17), (usePool p0)], [])) (by decide +kernel)
def v68 : Closed T 5 := closeState (raw := R) properPN 5 [w48, w46, w0, w1, w2, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def v69 : Closed T 5 := closeState (raw := R) properPN 5 [w44, w0, w31, w1, w2, w4]
  (fun _ => ([(usePool p0)], [v22])) (by decide +kernel)
def w49 := combineObserved 1 w25 w1
def v70 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w49, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def r14 : Closed T 4 :=
  ⟨v26.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v26.property⟩
def v71 : Closed T 5 := closeState (raw := R) properPN 5 [w29, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (usePool p0)] #[r14, v27, r4] ((((0x19404 : Nat) >>> ((h % 11) * 3)) &&& 7))) (by decide +kernel)
def v72 : Closed T 5 := closeState (raw := R) properPN 5 [w38, w25, w0, w1, w2, w4]
  (fun _ => ([(usePool p0)], [v6])) (by decide +kernel)
def r15 : Closed T 4 :=
  ⟨v29.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v29.property⟩
def v73 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w32, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1)] #[v28, r15, v22] ((((0x8080b : Nat) >>> ((h % 7) * 3)) &&& 7))) (by decide +kernel)
def w50 := combineObserved 2 w0 w34
def v74 : Closed T 5 := closeState (raw := R) properPN 5 [w50, w0, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def v75 : Closed T 5 := closeState (raw := R) properPN 5 [w38, w0, w31, w1, w2, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def w51 := combineObserved 1 w38 w0
def v76 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w51, w1, w2, w3, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def w52 := combineObserved 3 w18 w0
def v77 : Closed T 5 := closeState (raw := R) properPN 5 [w52, w0, w1, w2, w3, w4]
  (fun _ => ([], [r4])) (by decide +kernel)
def p18 : Pool R T := checkedPool s4 [(3, 0xcccccccccccccccc, 0xffff0000ffff0000), (3, 0x3333000033330000, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 2, [0xcc00ff00cc00ff00, 0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def v78 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w19, w1, w2, w4]
  (fun h => chooseRoute #[(usePool p18), (usePool p0)] #[v25, v12] ((((0x2130 : Nat) >>> ((h % 9) * 2)) &&& 3))) (by decide +kernel)
def w53 := combineObserved 3 w38 w4
def v79 : Closed T 5 := closeState (raw := R) properPN 5 [w38, w0, w1, w53, w2, w3]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
def p19 : Pool R T := checkedPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r16 : Closed T 5 :=
  ⟨v44.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v44.property⟩
def r17 : Closed T 5 :=
  ⟨v39.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v39.property⟩
def r18 : Closed T 5 :=
  ⟨v40.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v40.property⟩
def r19 : Closed T 5 :=
  ⟨v38.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v38.property⟩
def r20 : Closed T 5 :=
  ⟨v36.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v36.property⟩
def r21 : Closed T 5 :=
  ⟨v43.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v43.property⟩
def r22 : Closed T 5 :=
  ⟨v37.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v37.property⟩
def v80 : Closed T 6 := closeState (raw := R) properPN 6 [w5, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p19), (usePool p1), (usePool p0)] #[v30, v31, v44, r16, v32, v33, v35, v34, v39, r17, v40, r18, v38, r19, v36, r20, v43, r21, v37, r22, v41, v42] ((((((((((0x24048 : Nat) <<< 64) ||| 0x840b31f868667012) <<< 64) ||| 0xebc40010406a200) <<< 64) ||| 0x54620000a28162) >>> (((h / 14 + (((((0x18 : Nat) <<< 64) ||| 0x10100390000041d6) >>> ((h % 14) * 5)) &&& 31)) % 42) * 5)) &&& 31))) (by decide +kernel)
def p20 : Pool R T := checkedPool s4 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0xeeeeeeeeeeeeeeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r23 : Closed T 5 :=
  ⟨v52.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v52.property⟩
def r24 : Closed T 5 :=
  ⟨v53.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v53.property⟩
def r25 : Closed T 5 :=
  ⟨v50.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v50.property⟩
def r26 : Closed T 5 :=
  ⟨v51.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v51.property⟩
def r27 : Closed T 5 :=
  ⟨v49.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v49.property⟩
def v81 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w9, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p20), (usePool p1), (usePool p0)] #[v52, r23, v53, r24, v31, v45, v33, v46, v41, v42, v48, v47, v50, r25, v51, r26, v49, r27] ((((((((((0x22130 : Nat) <<< 64) ||| 0x1600004000080035) <<< 64) ||| 0xec8024012002150a) <<< 64) ||| 0xba6201d4300920) >>> (((h / 12 + (((0x48992002101000 : Nat) >>> ((h % 12) * 5)) &&& 31)) % 43) * 5)) &&& 31))) (by decide +kernel)
def p21 : Pool R T := checkedPool s4 [(2, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r28 : Closed T 5 :=
  ⟨v56.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v56.property⟩
def r29 : Closed T 5 :=
  ⟨v61.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v61.property⟩
def r30 : Closed T 5 :=
  ⟨v60.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v60.property⟩
def r31 : Closed T 5 :=
  ⟨v57.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v57.property⟩
def v82 : Closed T 6 := closeState (raw := R) properPN 6 [w20, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p21), (usePool p1), (usePool p0)] #[v56, r28, v61, r29, v58, v59, v30, v60, r30, v45, v54, v57, r31, v55] ((((((((((((0x40080 : Nat) <<< 64) ||| 0xc001c000) <<< 64) ||| 0x1980d00040500) <<< 64) ||| 0x2228160001200808) <<< 64) ||| 0x400000f000e0) >>> ((h % 56) * 5)) &&& 31))) (by decide +kernel)
def p22 : Pool R T := checkedPool s4 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r32 : Closed T 5 :=
  ⟨v62.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v62.property⟩
def r33 : Closed T 5 :=
  ⟨v63.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v63.property⟩
def v83 : Closed T 6 := closeState (raw := R) properPN 6 [w21, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p22), (usePool p1), (usePool p0)] #[v58, v59, v62, r32, v32, v46, v54, v63, r33, v55] ((((((0x5693800212 : Nat) <<< 64) ||| 0x204007c0a002b1) >>> (((h / 8 + (((0x200f4030 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 27) * 4)) &&& 15))) (by decide +kernel)
def p23 : Pool R T := checkedPool s4 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r34 : Closed T 5 :=
  ⟨v65.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v65.property⟩
def r35 : Closed T 5 :=
  ⟨v68.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v68.property⟩
def r36 : Closed T 5 :=
  ⟨v67.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v67.property⟩
def v84 : Closed T 6 := closeState (raw := R) properPN 6 [w44, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p23), (usePool p1)] #[v56, r34, v66, r35, r36, v36, v69, v64] ((((((0xa00106000010000 : Nat) <<< 64) ||| 0x1800172030094005) >>> (((h / 10 + (((0xb040a38200 : Nat) >>> ((h % 10) * 4)) &&& 15)) % 31) * 4)) &&& 15))) (by decide +kernel)
def p24 : Pool R T := checkedPool s4 [(3, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0x5500550055005500, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r37 : Closed T 5 :=
  ⟨v71.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v71.property⟩
def v85 : Closed T 6 := closeState (raw := R) properPN 6 [w25, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p24), (usePool p1)] #[v53, v72, v62, v66, r37, v70] ((((((0x7010020801 : Nat) <<< 64) ||| 0x140000036000105) >>> (((h / 9 + (((0x12305e512 : Nat) >>> ((h % 9) * 4)) &&& 15)) % 26) * 4)) &&& 15))) (by decide +kernel)
def p25 : Pool R T := checkedPool s4 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0xcc00cc00cc00cc00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r38 : Closed T 5 :=
  ⟨v74.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v74.property⟩
def v86 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w31, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p25), (usePool p1)] #[v60, r38, v75, v62, v36, v43, v69, v73] ((((((0x50040a210010 : Nat) <<< 64) ||| 0x79020001006803) >>> (((h / 10 + (((0x20940011 : Nat) >>> ((h % 10) * 3)) &&& 7)) % 30) * 4)) &&& 15))) (by decide +kernel)
def p26 : Pool R T := checkedPool s4 [(3, 0xcccccccccccccccc, 0xff00ff00ff00ff00)]
  (0xf0f0f0f0f0f0f0f0, 6, 1, [0x3300330033003300, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r39 : Closed T 5 :=
  ⟨v77.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v77.property⟩
def r40 : Closed T 5 :=
  ⟨v78.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v78.property⟩
def v87 : Closed T 6 := closeState (raw := R) properPN 6 [w38, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p26), (usePool p1)] #[v53, v56, v61, v72, v44, v75, v79, r39, v76, r40] ((((((0x10b820c0a : Nat) <<< 64) ||| 0x2170930010004561) >>> (((h / 11 + (((0x4b39e088 : Nat) >>> ((h % 11) * 3)) &&& 7)) % 37) * 4)) &&& 15))) (by decide +kernel)
def p27 : Pool R T := checkedPool s4 []
  (0xf0f0f0f0f0f0f0f0, 6, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]) (by decide +kernel)
def r41 : Closed T 6 :=
  ⟨v87.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v87.property⟩
def r42 : Closed T 6 :=
  ⟨v85.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v85.property⟩
def r43 : Closed T 6 :=
  ⟨v84.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v84.property⟩
def r44 : Closed T 6 :=
  ⟨v86.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v86.property⟩
def v88 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p27), (usePool p1), (usePool p0)] #[v82, v87, r41, v83, v85, r42, v80, v84, r43, v86, r44, v81] ((((((((0x18305c212000000d : Nat) <<< 64) ||| 0x242212a0b0001022) <<< 64) ||| 0x7200202e90060221) >>> (((h / 15 + (((((0x2a : Nat) <<< 64) ||| 0xb114010844018881) >>> ((h % 15) * 5)) &&& 31)) % 48) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 8 :=
  fromClosed v88 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 9, 13), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 5, 21)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B58

namespace B59
def R : List Sig := vars 61
def T : Sig := 0xfaa0fa00fa00f000
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 33, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B58.low
end B59

namespace B60
def R : List Sig := vars 11
def T : Sig := 0xaa88aa88aa88aa88
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xff00ff00ff00ff00, 1, 9)] (by decide +kernel)
end B60

namespace B61
def R : List Sig := vars 11
def T : Sig := 0xeecceecceecceecc
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xcccccccccccccccc, 0, 2), (0xff00ff00ff00ff00, 1, 9)] (by decide +kernel)
end B61

namespace B62
def R : List Sig := vars 15
def T : Sig := 0xeac8eac8eac8eac8
theorem low : Lower true R T 4 := by
  exact lower_cubes_two (u := true) (j := 2) (r := 2) (s := 6) (L := 2)
    (z0 := 4) (o0 := 0) (z1 := 0) (o1 := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B60.low (by decide))
    (lower_weaken B61.low (by decide))
end B62

namespace B63
def R : List Sig := vars 29
def T : Sig := 0xfaaaf0a0faaaf0a0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66, swapRows 33, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B62.low
end B63

namespace B64
def R : List Sig := vars 45
def T : Sig := 0xfaaafaaaf0a0f0a0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 82, swapRows 33, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B62.low
end B64

namespace B65
def R : List Sig := vars 27
def T : Sig := 0xaaaaaa88aaaaaa88
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 1, 17)] (by decide +kernel)
end B65

namespace B66
def R : List Sig := vars 27
def T : Sig := 0xeeeeeecceeeeeecc
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xcccccccccccccccc, 0, 2), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 1, 17)] (by decide +kernel)
end B66

namespace B67
def R : List Sig := vars 31
def T : Sig := 0xeaeaeac8eaeaeac8
theorem low : Lower true R T 5 := by
  exact lower_cubes_two (u := true) (j := 2) (r := 2) (s := 6) (L := 3)
    (z0 := 4) (o0 := 0) (z1 := 0) (o1 := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B65.low (by decide))
    (lower_weaken B66.low (by decide))
end B67

namespace B68
def R : List Sig := vars 61
def T : Sig := 0xfaaafaaafaaaf0a0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B67.low
end B68

namespace B69
def R : List Sig := vars 53
def T : Sig := 0xfafafafafafaf0f0
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 16, 17), (0xf0f0f0f0f0f0f0f0, 0, 4), (0xffff0000ffff0000, 1, 17), (0xffffffff00000000, 1, 33)] (by decide +kernel)
end B69

namespace B70
def R : List Sig := vars 30
def T : Sig := 0xfcccf0c0fcccf0c0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B62.low
end B70

namespace B71
def R : List Sig := vars 54
def T : Sig := 0xfcfcccccccccc0c0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 81, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B53.low
end B71

namespace B72
def R : List Sig := vars 54
def T : Sig := 0xfcfcccccccccc0c0
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 67, swapRows 81, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B8.low
end B72

namespace B73
def R : List Sig := vars 63
def T : Sig := 0xe8a8e888e888e080
def P : Nat → Bits
  | 0 => ((0xfffffffff803fff : BitVec 64) ++ (0xfbf1ff1ffc7ff8ff : BitVec 64))
  | 1 => ((0xf00fffffffffc07c : BitVec 64) ++ (0x7c7e73e3ff8fff1c : BitVec 64))
  | 2 => ((0xfff00fe01fffffff : BitVec 64) ++ (0x87ff9cfc63f18fff : BitVec 64))
  | 3 => ((0xfffff0001fffff80 : BitVec 64) ++ (0x78fe0ff83fe0fe0 : BitVec 64))
  | 4 => ((0xffffffffe0000003 : BitVec 64) ++ (0x980fff0003fff003 : BitVec 64))
  | 5 => ((0x3 : BitVec 64) ++ (0xe00ffffffc000003 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x4b4b16a25801485 : BitVec 64) ++ (0x7ff0a50dac36b86f : BitVec 64))
  | 1 => ((0xb0095ab54ab64068 : BitVec 64) ++ (0xac965262d58b5b14 : BitVec 64))
  | 2 => ((0x59500cc1135aa972 : BitVec 64) ++ (0xd36b18b462d185bb : BitVec 64))
  | 3 => ((0x6e6e60061c6d3e03 : BitVec 64) ++ (0x2c9de0db836e0ec0 : BitVec 64))
  | 4 => ((0x8f8f8f1f800e0c23 : BitVec 64) ++ (0x912fff0003fde001 : BitVec 64))
  | 5 => ((0xc0c081800703043 : BitVec 64) ++ (0xc24fffff78000002 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 63 P N 0
def w1 := inputObserved 63 P N 1
def w2 := inputObserved 63 P N 2
def w3 := inputObserved 63 P N 3
def w4 := inputObserved 63 P N 4
def w5 := inputObserved 63 P N 5
def w6 := combineObserved 2 w2 w3
def w7 := combineObserved 0 w0 w1
def w8 := combineObserved 1 w6 w7
def w9 := combineObserved 0 w0 w2
def w10 := combineObserved 0 w1 w2
def v0 : Closed T 4 := closeState (raw := R) properPN 4 [w8, w9, w10, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w11 := combineObserved 2 w0 w10
def w12 := combineObserved 1 w7 w3
def v1 : Closed T 5 := closeState (raw := R) properPN 5 [w11, w1, w2, w12, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w13 := combineObserved 3 w9 w1
def v2 : Closed T 5 := closeState (raw := R) properPN 5 [w13, w0, w2, w12, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w14 := combineObserved 0 w7 w2
def w15 := combineObserved 1 w7 w2
def w16 := combineObserved 3 w14 w15
def v3 : Closed T 5 := closeState (raw := R) properPN 5 [w16, w0, w1, w3, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
theorem s0 : Slice true R T 0x3030303030303030 3 :=
  slice_correct (ms := fixRows 2 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B12.low
def p0 : Pool R T := checkedPool s0 []
  (0x3030303030303030, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s1 : Slice true R T 0xcc00cc00cc00cc00 3 :=
  slice_correct (ms := fixRows 0 10) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B69.low
def p1 : Pool R T := checkedPool s1 []
  (0xcc00cc00cc00cc00, 3, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w17 := combineObserved 1 w1 w2
def w18 := combineObserved 0 w0 w17
def v4 : Closed T 5 := closeState (raw := R) properPN 5 [w18, w1, w2, w12, w4, w5]
  (fun _ => ([(joinPools p0 p1)], [])) (by decide +kernel)
theorem s2 : Slice true R T 0xff0000000000 4 :=
  slice_correct (ms := fixRows 16 40) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B29.low
def p2 : Pool R T := checkedPool s2 []
  (0xff0000000000, 4, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s3 : Slice true R T 0xff00ff00 5 :=
  slice_correct (ms := fixRows 32 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B39.low
def p3 : Pool R T := checkedPool s3 []
  (0xff00ff00, 5, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w19 := combineObserved 0 w2 w12
def v5 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w19, w15, w4, w5]
  (fun h => chooseRoute #[(joinPools p0 p1), (usePool p2), (usePool p3)] #[] ((((0x180 : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
def w20 := combineObserved 3 w7 w2
def v6 : Closed T 5 := closeState (raw := R) properPN 5 [w20, w0, w1, w19, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v7 : Closed T 5 := closeState (raw := R) properPN 5 [w8, w0, w1, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v8 : Closed T 5 := closeState (raw := R) properPN 5 [w7, w9, w10, w12, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v9 : Closed T 5 := closeState (raw := R) properPN 5 [w7, w9, w1, w19, w4, w5]
  (fun _ => ([(joinPools p0 p1)], [])) (by decide +kernel)
def w21 := combineObserved 3 w1 w2
def w22 := combineObserved 1 w21 w7
def v10 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w22, w2, w12, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v11 : Closed T 5 := closeState (raw := R) properPN 5 [w21, w7, w0, w19, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v12 : Closed T 5 := closeState (raw := R) properPN 5 [w6, w7, w9, w10, w4, w5]
  (fun _ => ([], [v0])) (by decide +kernel)
def v13 : Closed T 5 := closeState (raw := R) properPN 5 [w8, w9, w1, w2, w4, w5]
  (fun _ => ([], [v0])) (by decide +kernel)
def v14 : Closed T 5 := closeState (raw := R) properPN 5 [w8, w0, w10, w2, w4, w5]
  (fun _ => ([], [v0])) (by decide +kernel)
def v15 : Closed T 5 := closeState (raw := R) properPN 5 [w21, w8, w0, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w23 := combineObserved 0 w8 w4
def v16 : Closed T 5 := closeState (raw := R) properPN 5 [w23, w8, w0, w1, w2, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w24 := combineObserved 2 w8 w5
def v17 : Closed T 5 := closeState (raw := R) properPN 5 [w24, w8, w0, w1, w2, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w25 := combineObserved 1 w9 w1
def w26 := combineObserved 3 w14 w25
def v18 : Closed T 5 := closeState (raw := R) properPN 5 [w26, w0, w2, w3, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w27 := combineObserved 0 w11 w5
def w28 := combineObserved 3 w27 w0
def v19 : Closed T 5 := closeState (raw := R) properPN 5 [w11, w28, w1, w2, w3, w4]
  (fun _ => ([], [])) (by decide +kernel)
def w29 := combineObserved 2 w11 w4
def w30 := combineObserved 3 w29 w0
def v20 : Closed T 5 := closeState (raw := R) properPN 5 [w11, w30, w1, w2, w3, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w31 := combineObserved 3 w21 w0
def v21 : Closed T 5 := closeState (raw := R) properPN 5 [w31, w0, w1, w19, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v22 : Closed T 5 := closeState (raw := R) properPN 5 [w21, w0, w1, w19, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w32 := combineObserved 3 w6 w1
def w33 := combineObserved 3 w6 w0
def w34 := combineObserved 1 w33 w1
def v23 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w32, w34, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w35 := combineObserved 0 w34 w2
def v24 : Closed T 5 := closeState (raw := R) properPN 5 [w6, w0, w1, w35, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
theorem s4 : Slice true R T 0xcccccccccccccccc 5 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B68.low
def p4 : Pool R T := checkedPool s4 []
  (0xcccccccccccccccc, 5, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w36 := combineObserved 2 w0 w1
def w37 := combineObserved 3 w36 w2
def v25 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w1, w37, w2, w3, w4, w5]
  (fun _ => ([(usePool p4)], [])) (by decide +kernel)
def v26 : Closed T 6 := closeState (raw := R) properPN 6 [w36, w7, w1, w2, w12, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def v27 : Closed T 6 := closeState (raw := R) properPN 6 [w36, w7, w10, w2, w3, w4, w5]
  (fun _ => ([(usePool p4)], [])) (by decide +kernel)
def v28 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w36, w7, w1, w2, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def v29 : Closed T 6 := closeState (raw := R) properPN 6 [w11, w7, w1, w2, w3, w4, w5]
  (fun _ => ([(usePool p2)], [v1])) (by decide +kernel)
def v30 : Closed T 6 := closeState (raw := R) properPN 6 [w13, w7, w0, w2, w3, w4, w5]
  (fun _ => ([(usePool p2)], [v2])) (by decide +kernel)
theorem s5 : Slice true R T 0xf0f00000f0f00000 5 :=
  slice_correct (ms := fixRows 0 20) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B46.low
def p5 : Pool R T := checkedPool s5 []
  (0xf0f00000f0f00000, 5, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s6 : Slice true R T 0xf0f0f0f000000000 5 :=
  slice_correct (ms := fixRows 0 36) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B45.low
def p6 : Pool R T := checkedPool s6 []
  (0xf0f0f0f000000000, 5, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v31 : Closed T 6 := closeState (raw := R) properPN 6 [w14, w0, w1, w15, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p5), (usePool p6)] #[v3] ((((0x408 : Nat) >>> ((h % 9) * 2)) &&& 3))) (by decide +kernel)
theorem s7 : Slice true R T 0xff00ff00ff00ff0 6 :=
  signedSlice (ms := (fixRows 0 0 ++ [(0xf000f000f000f, 0xf000f000f000f000, 4)])) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B3.low
def p7 : Pool R T := checkedPool s7 []
  (0xff00ff00ff00ff0, 6, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s8 : Slice true R T 0xffff0000ffff0000 7 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B38.low
def p8 : Pool R T := checkedPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)]
  (0xffff0000ffff0000, 7, 2, [0xff88ff88ff88ff88, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v32 : Closed T 6 := closeState (raw := R) properPN 6 [w14, w0, w1, w2, w12, w4, w5]
  (fun h => chooseRoute #[(usePool p7), (usePool p8), (usePool p2), (usePool p3)] #[v1, v2] ((((0x10ac600080 : Nat) >>> ((h % 14) * 3)) &&& 7))) (by decide +kernel)
theorem s9 : Slice true R T 0xaa00aa00aa00aa 5 :=
  slice_correct (ms := fixRows 8 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B71.low
def p9 : Pool R T := checkedPool s9 []
  (0xaa00aa00aa00aa, 5, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v33 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w15, w12, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p2), (usePool p8), (usePool p3)] #[v4, v5] ((((0xa8600008000244 : Nat) >>> ((h % 23) * 3)) &&& 7))) (by decide +kernel)
def v34 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w9, w1, w15, w3, w4, w5]
  (fun _ => ([(usePool p9)], [])) (by decide +kernel)
theorem s10 : Slice true R T 0xaa00aa00aa00aa 6 :=
  slice_correct (ms := fixRows 8 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B72.low
def p10 : Pool R T := checkedPool s10 [(1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0xf8f8f8f8f8f8f8f8, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s11 : Slice true R T 0x3c3c3c3c3c3c3c3c 6 :=
  signedSlice (ms := (fixRows 0 0 ++ [(0x303030303030303, 0xc0c0c0c0c0c0c0c0, 2)])) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B16.low
def p11 : Pool R T := checkedPool s11 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0x3c3c3c3c3c3c3c3c, 6, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v35 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w18, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p10), (usePool p11)] #[v4] ((((0x81 : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
def v36 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w0, w10, w15, w3, w4, w5]
  (fun _ => ([(usePool p11)], [])) (by decide +kernel)
def v37 : Closed T 6 := closeState (raw := R) properPN 6 [w21, w7, w0, w2, w3, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w38 := combineObserved 2 w15 w3
def v38 : Closed T 6 := closeState (raw := R) properPN 6 [w38, w7, w0, w1, w2, w4, w5]
  (fun _ => ([(usePool p10), (usePool p2)], [])) (by decide +kernel)
def w39 := combineObserved 2 w1 w2
def w40 := combineObserved 3 w39 w0
def v39 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w40, w1, w2, w3, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def w41 := combineObserved 2 w0 w2
def w42 := combineObserved 3 w41 w1
def v40 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w0, w42, w2, w3, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def w43 := combineObserved 2 w7 w2
def v41 : Closed T 6 := closeState (raw := R) properPN 6 [w43, w20, w0, w1, w3, w4, w5]
  (fun _ => ([], [v3])) (by decide +kernel)
theorem s12 : Slice true R T 0xf00ff00ff00ff00f 6 :=
  signedSlice (ms := (fixRows 0 0 ++ [(0xf000f000f000f00, 0xf000f000f000f0, 4)])) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B42.low
def p12 : Pool R T := checkedPool s12 []
  (0xf00ff00ff00ff00f, 6, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v42 : Closed T 6 := closeState (raw := R) properPN 6 [w43, w0, w1, w2, w12, w4, w5]
  (fun _ => ([(usePool p12)], [])) (by decide +kernel)
def w44 := combineObserved 2 w20 w3
def v43 : Closed T 6 := closeState (raw := R) properPN 6 [w44, w20, w0, w1, w2, w4, w5]
  (fun _ => ([(usePool p9)], [v6])) (by decide +kernel)
def v44 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w20, w0, w1, w2, w4, w5]
  (fun _ => ([(usePool p2), (usePool p9)], [])) (by decide +kernel)
def v45 : Closed T 6 := closeState (raw := R) properPN 6 [w44, w7, w0, w1, w2, w4, w5]
  (fun _ => ([], [v7])) (by decide +kernel)
def v46 : Closed T 6 := closeState (raw := R) properPN 6 [w20, w0, w1, w2, w12, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p2)] #[v6] ((((0x42 : Nat) >>> ((h % 4) * 2)) &&& 3))) (by decide +kernel)
def v47 : Closed T 6 := closeState (raw := R) properPN 6 [w20, w7, w9, w1, w3, w4, w5]
  (fun _ => ([(usePool p9)], [])) (by decide +kernel)
def v48 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w9, w1, w2, w12, w4, w5]
  (fun h => chooseRoute #[] #[v8, v9, v4] ((((0x1200 : Nat) >>> ((h % 7) * 2)) &&& 3))) (by decide +kernel)
def v49 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w0, w10, w2, w12, w4, w5]
  (fun _ => ([(usePool p9)], [v8])) (by decide +kernel)
def v50 : Closed T 6 := closeState (raw := R) properPN 6 [w21, w7, w0, w2, w12, w4, w5]
  (fun _ => ([], [v11, v10])) (by decide +kernel)
def v51 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w0, w1, w19, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p9)] #[v11, v6, v9, v5] ((((0x203802 : Nat) >>> ((h % 8) * 3)) &&& 7))) (by decide +kernel)
def p13 : Pool R T := checkedPool s10 [(1, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0xecececececececec, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v52 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w9, w25, w2, w3, w4, w5]
  (fun _ => ([(usePool p9), (usePool p13)], [])) (by decide +kernel)
def p14 : Pool R T := checkedPool s10 [(3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0x4c4c4c4c4c4c4c4c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v53 : Closed T 6 := closeState (raw := R) properPN 6 [w13, w7, w9, w2, w3, w4, w5]
  (fun _ => ([(usePool p9), (usePool p14)], [])) (by decide +kernel)
theorem s13 : Slice true R T 0xf0f0 4 :=
  slice_correct (ms := fixRows 48 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B43.low
def p15 : Pool R T := checkedPool s13 []
  (0xf0f0, 4, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p16 : Pool R T := checkedPool s10 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0xc0c0c0c0c0c0c0c0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s14 : Slice true R T 0x3c3c3c3c3c3c3c3c 7 :=
  signedSlice (ms := (fixRows 0 0 ++ [(0x303030303030303, 0xc0c0c0c0c0c0c0c0, 2)])) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B28.low
def p17 : Pool R T := checkedPool s14 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)]
  (0x3c3c3c3c3c3c3c3c, 7, 2, [0xa0a0a0a0a0a0a0a0, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v54 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w9, w10, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p11), (usePool p15), (usePool p4), (usePool p9), (usePool p16), (usePool p17)] #[v8] ((((((0x2 : Nat) <<< 64) ||| 0x9159c5ba2c0c20c4) >>> (((h / 6 + (((0x13 : Nat) >>> ((h % 6) * 1)) &&& 1)) % 22) * 3)) &&& 7))) (by decide +kernel)
def v55 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w9, w10, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p4)] #[] ((((0x2480 : Nat) >>> ((h % 8) * 2)) &&& 3))) (by decide +kernel)
def v56 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w9, w10, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p16)] #[v12] ((((0x2130 : Nat) >>> ((h % 8) * 2)) &&& 3))) (by decide +kernel)
def v57 : Closed T 6 := closeState (raw := R) properPN 6 [w39, w7, w9, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p17), (usePool p9), (usePool p15)] #[] ((((0x6 : Nat) >>> ((h % 4) * 2)) &&& 3))) (by decide +kernel)
def p18 : Pool R T := checkedPool s10 [(3, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v58 : Closed T 6 := closeState (raw := R) properPN 6 [w21, w7, w9, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p17), (usePool p15), (usePool p18)] #[] ((((0x21 : Nat) >>> ((h % 3) * 2)) &&& 3))) (by decide +kernel)
def v59 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w7, w9, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p15)] #[v12, v13] ((((0x2d : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def v60 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w7, w0, w10, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p9)] #[v12, v14] ((((0x18 : Nat) >>> ((h % 3) * 2)) &&& 3))) (by decide +kernel)
def w45 := combineObserved 3 w7 w17
def v61 : Closed T 6 := closeState (raw := R) properPN 6 [w45, w0, w1, w2, w3, w4, w5]
  (fun _ => ([(usePool p9), (usePool p2)], [])) (by decide +kernel)
def p19 : Pool R T := checkedPool s10 [(1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0xfcfcfcfcfcfcfcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w46 := combineObserved 2 w17 w3
def v62 : Closed T 6 := closeState (raw := R) properPN 6 [w46, w7, w0, w1, w2, w4, w5]
  (fun _ => ([(usePool p19), (usePool p2)], [])) (by decide +kernel)
def v63 : Closed T 6 := closeState (raw := R) properPN 6 [w21, w0, w22, w2, w3, w4, w5]
  (fun _ => ([(usePool p15)], [])) (by decide +kernel)
def v64 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w0, w22, w2, w3, w4, w5]
  (fun _ => ([], [v10])) (by decide +kernel)
def v65 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w21, w7, w0, w2, w4, w5]
  (fun _ => ([], [v15])) (by decide +kernel)
theorem s15 : Slice true R T 0xffff000000000000 5 :=
  slice_correct (ms := fixRows 0 48) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B36.low
def p20 : Pool R T := checkedPool s15 []
  (0xffff000000000000, 5, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v66 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w22, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p2), (usePool p20)] #[] ((((0x52 : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def p21 : Pool R T := checkedPool s10 [(1, 0xf000f000f000f0, 0x8888888888888888)]
  (0xaa00aa00aa00aa, 6, 1, [0x88f888f888f888f8, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def a0 : List Move := [swapRows 84]
theorem a0ok : autoOK T a0 = true := by decide +kernel
def r0 : Closed T 5 :=
  ⟨v17.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v17.property⟩
def r1 : Closed T 5 :=
  ⟨v16.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v16.property⟩
def v67 : Closed T 6 := closeState (raw := R) properPN 6 [w8, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p21)] #[v17, r0, v15, v16, r1, v13, v14] ((((((((0x10 : Nat) <<< 64) ||| 0x300001400000100) <<< 64) ||| 0x101802560070) >>> ((h % 34) * 4)) &&& 15))) (by decide +kernel)
def v68 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w8, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p5), (usePool p15)] #[] ((((0x21 : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def v69 : Closed T 6 := closeState (raw := R) properPN 6 [w7, w8, w0, w1, w2, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def w47 := combineObserved 3 w6 w7
def v70 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w47, w0, w1, w2, w4, w5]
  (fun _ => ([], [v7])) (by decide +kernel)
def w48 := combineObserved 1 w6 w1
def v71 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w7, w0, w48, w2, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def v72 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w7, w0, w32, w2, w4, w5]
  (fun _ => ([(usePool p2), (usePool p9)], [])) (by decide +kernel)
def v73 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w37, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p20), (usePool p2), (usePool p15)] #[] ((((0x481 : Nat) >>> ((h % 7) * 2)) &&& 3))) (by decide +kernel)
def w49 := combineObserved 0 w36 w2
def v74 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w49, w0, w1, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w50 := combineObserved 1 w36 w2
def w51 := combineObserved 2 w50 w3
def v75 : Closed T 6 := closeState (raw := R) properPN 6 [w51, w36, w0, w1, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w52 := combineObserved 1 w37 w5
def v76 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w37, w2, w3, w4, w52]
  (fun h => chooseRoute #[(usePool p20), (usePool p2), (usePool p15)] #[] ((((0x48 : Nat) >>> ((h % 4) * 2)) &&& 3))) (by decide +kernel)
def w53 := combineObserved 3 w37 w4
def v77 : Closed T 6 := closeState (raw := R) properPN 6 [w53, w0, w1, w37, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p20), (usePool p2), (usePool p15)] #[] ((((0x21 : Nat) >>> ((h % 3) * 2)) &&& 3))) (by decide +kernel)
def v78 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w0, w1, w37, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p5), (usePool p2), (usePool p15)] #[] ((((0x1204 : Nat) >>> ((h % 7) * 2)) &&& 3))) (by decide +kernel)
def w54 := combineObserved 1 w36 w10
def v79 : Closed T 6 := closeState (raw := R) properPN 6 [w36, w0, w54, w2, w3, w4, w5]
  (fun _ => ([(usePool p9)], [])) (by decide +kernel)
def v80 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w36, w0, w10, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v81 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w54, w2, w3, w4, w5]
  (fun _ => ([(usePool p9), (usePool p2)], [])) (by decide +kernel)
def w55 := combineObserved 1 w39 w36
def v82 : Closed T 6 := closeState (raw := R) properPN 6 [w55, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p2), (usePool p20), (usePool p15)] #[] ((((0x309 : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
def v83 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w36, w21, w0, w2, w4, w5]
  (fun _ => ([(usePool p9)], [])) (by decide +kernel)
def w56 := combineObserved 1 w6 w36
def v84 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w56, w0, w1, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w57 := combineObserved 3 w6 w36
def v85 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w57, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p5), (usePool p2), (usePool p15)] #[] ((((0x64 : Nat) >>> ((h % 4) * 2)) &&& 3))) (by decide +kernel)
def v86 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w36, w0, w48, w2, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def v87 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w36, w0, w32, w2, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def p22 : Pool R T := checkedPool s10 [(0, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0x8080808080808080, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v88 : Closed T 6 := closeState (raw := R) properPN 6 [w11, w9, w1, w2, w3, w4, w5]
  (fun _ => ([(usePool p2), (usePool p22)], [])) (by decide +kernel)
def v89 : Closed T 6 := closeState (raw := R) properPN 6 [w20, w9, w0, w1, w3, w4, w5]
  (fun _ => ([(usePool p2), (usePool p9)], [])) (by decide +kernel)
theorem s16 : Slice true R T 0xcc33cc33cc33cc33 8 :=
  signedSlice (ms := (fixRows 0 0 ++ [(0x3300330033003300, 0xcc00cc00cc00cc, 2)])) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B59.low
def p23 : Pool R T := checkedPool s16 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)]
  (0xcc33cc33cc33cc33, 8, 2, [0xecececececececec, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v90 : Closed T 6 := closeState (raw := R) properPN 6 [w14, w0, w25, w2, w3, w4, w5]
  (fun _ => ([(usePool p23)], [v18])) (by decide +kernel)
def v91 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w10, w25, w2, w3, w4, w5]
  (fun _ => ([(usePool p15)], [])) (by decide +kernel)
theorem s17 : Slice true R T 0xcc33cc33cc33cc33 6 :=
  signedSlice (ms := (fixRows 0 0 ++ [(0x3300330033003300, 0xcc00cc00cc00cc, 2)])) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B48.low
def p24 : Pool R T := checkedPool s17 []
  (0xcc33cc33cc33cc33, 6, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v92 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w0, w1, w25, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p24), (usePool p15), (usePool p9), (usePool p5)] #[] ((((0x2004218000000 : Nat) >>> ((h % 17) * 3)) &&& 7))) (by decide +kernel)
def v93 : Closed T 6 := closeState (raw := R) properPN 6 [w9, w0, w10, w25, w3, w4, w5]
  (fun _ => ([(usePool p15)], [])) (by decide +kernel)
def w58 := combineObserved 2 w25 w3
def v94 : Closed T 6 := closeState (raw := R) properPN 6 [w58, w9, w0, w1, w2, w4, w5]
  (fun _ => ([(usePool p9)], [])) (by decide +kernel)
def p25 : Pool R T := checkedPool s10 [(2, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0x2020202020202020, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v95 : Closed T 6 := closeState (raw := R) properPN 6 [w31, w9, w1, w2, w3, w4, w5]
  (fun _ => ([(usePool p2), (usePool p25)], [])) (by decide +kernel)
def v96 : Closed T 6 := closeState (raw := R) properPN 6 [w9, w0, w1, w37, w3, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def v97 : Closed T 6 := closeState (raw := R) properPN 6 [w49, w13, w0, w2, w3, w4, w5]
  (fun _ => ([], [v18])) (by decide +kernel)
def v98 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w13, w0, w1, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v99 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w9, w0, w10, w1, w4, w5]
  (fun _ => ([(usePool p9)], [v12])) (by decide +kernel)
def w59 := combineObserved 1 w39 w9
def v100 : Closed T 6 := closeState (raw := R) properPN 6 [w9, w0, w59, w1, w3, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v101 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w9, w33, w1, w2, w4, w5]
  (fun _ => ([(usePool p9), (usePool p2)], [])) (by decide +kernel)
def p26 : Pool R T := checkedPool s10 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xaaaa0000aaaa0000, 0xc0c0c0c0c0c0c0c0)]
  (0xaa00aa00aa00aa, 6, 2, [0xeaeac0c0eaeac0c0, 0xc0c0c0c0c0c0c0c0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s18 : Slice true R T 0xcccc0000cccc 4 :=
  slice_correct (ms := fixRows 16 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B64.low
def p27 : Pool R T := checkedPool s18 []
  (0xcccc0000cccc, 4, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w60 := combineObserved 0 w0 w4
def w61 := combineObserved 1 w60 w10
def v102 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w61, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p26), (usePool p20), (usePool p15), (usePool p27)] #[] ((((0x3022200000052 : Nat) >>> ((h % 26) * 2)) &&& 3))) (by decide +kernel)
theorem s19 : Slice true R T 0xaaaaaaaa 4 :=
  slice_correct (ms := fixRows 32 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B70.low
def p28 : Pool R T := checkedPool s19 []
  (0xaaaaaaaa, 4, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w62 := combineObserved 2 w0 w5
def w63 := combineObserved 1 w62 w10
def v103 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w63, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p15), (usePool p28), (usePool p6)] #[] ((((0x12a141 : Nat) >>> ((h % 15) * 2)) &&& 3))) (by decide +kernel)
def w64 := combineObserved 0 w11 w4
def r2 : Closed T 5 :=
  ⟨v19.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v19.property⟩
def v104 : Closed T 6 := closeState (raw := R) properPN 6 [w64, w11, w0, w1, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p20), (usePool p15), (usePool p2)] #[r2] ((((0x21c0 : Nat) >>> ((h % 7) * 2)) &&& 3))) (by decide +kernel)
def w65 := combineObserved 2 w11 w5
def r3 : Closed T 5 :=
  ⟨v20.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v20.property⟩
def v105 : Closed T 6 := closeState (raw := R) properPN 6 [w65, w11, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p15), (usePool p2), (usePool p20)] #[r3] ((((0x1308 : Nat) >>> ((h % 7) * 2)) &&& 3))) (by decide +kernel)
def v106 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w11, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p5), (usePool p15)] #[] ((((0x204 : Nat) >>> ((h % 7) * 2)) &&& 3))) (by decide +kernel)
def v107 : Closed T 6 := closeState (raw := R) properPN 6 [w31, w0, w1, w2, w3, w4, w5]
  (fun _ => ([(usePool p2), (usePool p9)], [])) (by decide +kernel)
def v108 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w0, w10, w48, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w66 := combineObserved 1 w18 w3
def v109 : Closed T 6 := closeState (raw := R) properPN 6 [w18, w1, w2, w3, w66, w4, w5]
  (fun h => chooseRoute #[(usePool p19), (usePool p4), (usePool p15), (usePool p5), (usePool p6)] #[] ((((0x620050012000 : Nat) >>> ((h % 16) * 3)) &&& 7))) (by decide +kernel)
def w67 := combineObserved 2 w18 w3
def v110 : Closed T 6 := closeState (raw := R) properPN 6 [w67, w18, w1, w2, w3, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v111 : Closed T 6 := closeState (raw := R) properPN 6 [w39, w31, w0, w1, w3, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def w68 := combineObserved 1 w31 w3
def v112 : Closed T 6 := closeState (raw := R) properPN 6 [w31, w0, w1, w2, w68, w4, w5]
  (fun _ => ([(usePool p9)], [v21])) (by decide +kernel)
def v113 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w31, w0, w1, w2, w4, w5]
  (fun _ => ([(usePool p9), (usePool p2)], [])) (by decide +kernel)
def v114 : Closed T 6 := closeState (raw := R) properPN 6 [w21, w0, w1, w2, w68, w4, w5]
  (fun _ => ([], [v22])) (by decide +kernel)
def v115 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w21, w0, w48, w2, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def v116 : Closed T 6 := closeState (raw := R) properPN 6 [w33, w0, w32, w1, w2, w4, w5]
  (fun _ => ([(usePool p9)], [v23])) (by decide +kernel)
def v117 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w0, w1, w34, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p9)] #[v24, v23] ((((0x420 : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def w69 := combineObserved 3 w33 w1
def v118 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w69, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p5), (usePool p2), (usePool p15)] #[] ((((0x42 : Nat) >>> ((h % 5) * 2)) &&& 3))) (by decide +kernel)
def v119 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w32, w1, w48, w2, w4, w5]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def w70 := combineObserved 0 w0 w48
def v120 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w70, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p5), (usePool p15)] #[v7] ((((0x231 : Nat) >>> ((h % 10) * 2)) &&& 3))) (by decide +kernel)
def v121 : Closed T 6 := closeState (raw := R) properPN 6 [w62, w6, w0, w1, w48, w2, w4]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def w71 := combineObserved 2 w48 w5
def v122 : Closed T 6 := closeState (raw := R) properPN 6 [w71, w6, w0, w1, w48, w2, w4]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def w72 := combineObserved 2 w0 w32
def v123 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w72, w0, w1, w2, w4, w5]
  (fun _ => ([], [])) (by decide +kernel)
def v124 : Closed T 6 := closeState (raw := R) properPN 6 [w62, w6, w0, w32, w1, w2, w4]
  (fun _ => ([(usePool p2)], [])) (by decide +kernel)
def p29 : Pool R T := checkedPool s10 []
  (0xaa00aa00aa00aa, 6, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v125 : Closed T 7 := closeState (raw := R) properPN 7 [w36, w7, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p4), (usePool p29)] #[v28, v27, v26, v25] ((((((0x620041 : Nat) <<< 64) ||| 0x63048638a08040) >>> ((h % 29) * 3)) &&& 7))) (by decide +kernel)
def p30 : Pool R T := checkedPool s16 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xcc33cc33cc33cc33, 8, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p31 : Pool R T := checkedPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xffff0000ffff0000, 7, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s20 : Slice true R T 0xffff0000ffff 7 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B35.low
def p32 : Pool R T := checkedPool s20 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xffff0000ffff, 7, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s21 : Slice true R T 0xffffffff00000000 7 :=
  slice_correct (ms := fixRows 0 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B37.low
def p33 : Pool R T := checkedPool s21 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xffffffff00000000, 7, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s22 : Slice true R T 0xffffffff 7 :=
  slice_correct (ms := fixRows 32 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B34.low
def p34 : Pool R T := checkedPool s22 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xffffffff, 7, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p35 : Pool R T := checkedPool s11 []
  (0x3c3c3c3c3c3c3c3c, 6, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p36 : Pool R T := checkedPool s10 [(0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0x8080808080808080, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v126 : Closed T 7 := closeState (raw := R) properPN 7 [w14, w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p30), (usePool p9), (usePool p31), (usePool p32), (usePool p33), (usePool p34), (usePool p35), (usePool p36)] #[v29, v30, v32, v31] ((((0x756480c3b12a009 : Nat) >>> (((h / 5 + (((0x320b0 : Nat) >>> ((h % 5) * 4)) &&& 15)) % 17) * 4)) &&& 15))) (by decide +kernel)
def p37 : Pool R T := checkedPool s14 []
  (0x3c3c3c3c3c3c3c3c, 7, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v127 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w0, w1, w2, w15, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p37), (usePool p10), (usePool p9), (usePool p32), (usePool p31), (usePool p34), (usePool p33)] #[v38, v37, v31, v34, v35, v36, v33] ((((((0x138042 : Nat) <<< 64) ||| 0xdbe0303ca567009) >>> (((h / 6 + (((0x11208 : Nat) >>> ((h % 6) * 4)) &&& 15)) % 22) * 4)) &&& 15))) (by decide +kernel)
def p38 : Pool R T := checkedPool s10 [(2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0x808080808080808, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v128 : Closed T 7 := closeState (raw := R) properPN 7 [w43, w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p30), (usePool p9), (usePool p15), (usePool p38)] #[v41, v42, v39, v40] ((((((0x3006 : Nat) <<< 64) ||| 0x8004000705020100) >>> ((h % 21) * 4)) &&& 15))) (by decide +kernel)
def p39 : Pool R T := checkedPool s10 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0x7070707070707070, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p40 : Pool R T := checkedPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)]
  (0xffff0000ffff0000, 7, 2, [0x7070707070707070, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p41 : Pool R T := checkedPool s21 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)]
  (0xffffffff00000000, 7, 2, [0x7070707070707070, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v129 : Closed T 7 := closeState (raw := R) properPN 7 [w20, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p9), (usePool p39), (usePool p15), (usePool p35), (usePool p2), (usePool p20), (usePool p37), (usePool p40), (usePool p41)] #[v43, v44] ((((((((0x253252a1 : Nat) <<< 64) ||| 0x4891005505214105) <<< 64) ||| 0x9712333b64261220) >>> (((h / 14 + (((0x5b22b22c007110 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 40) * 4)) &&& 15))) (by decide +kernel)
def p42 : Pool R T := checkedPool s14 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v130 : Closed T 7 := closeState (raw := R) properPN 7 [w20, w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p4), (usePool p9), (usePool p35), (usePool p39), (usePool p42)] #[v45, v41, v37, v47, v46] ((((0x9200560a8071340 : Nat) >>> (((h / 5 + (((0x583 : Nat) >>> ((h % 5) * 3)) &&& 7)) % 15) * 4)) &&& 15))) (by decide +kernel)
def v131 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w0, w1, w2, w12, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p9), (usePool p2), (usePool p8), (usePool p3)] #[v45, v42, v26, v50, v46, v32, v48, v49, v51, v33] ((((((((0x72c10a : Nat) <<< 64) ||| 0x4102165d003e00) <<< 64) ||| 0x40b2980211000000) >>> (((h / 11 + (((0x23008884508001 : Nat) >>> ((h % 11) * 5)) &&& 31)) % 38) * 4)) &&& 15))) (by decide +kernel)
def v132 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w9, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p4), (usePool p9), (usePool p29)] #[v59, v57, v58, v53, v47, v55, v56, v54, v48, v34, v52, v35] ((((((((0x20100f : Nat) <<< 64) ||| 0x4b2000a8030e2070) <<< 64) ||| 0x122c503009203d26) >>> (((h / 10 + (((0xd403071000 : Nat) >>> ((h % 10) * 4)) &&& 15)) % 38) * 4)) &&& 15))) (by decide +kernel)
def v133 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w0, w10, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p16), (usePool p9), (usePool p15), (usePool p42)] #[v60, v27, v37, v56, v54, v49, v36] ((((((((0x620 : Nat) <<< 64) ||| 0x10347003198003a0) <<< 64) ||| 0x5011030300221000) >>> (((h / 12 + (((0x360121b5500 : Nat) >>> ((h % 12) * 4)) &&& 15)) % 35) * 4)) &&& 15))) (by decide +kernel)
def p43 : Pool R T := checkedPool s16 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xcc33cc33cc33cc33, 8, 1, [0xc0c0c0c0c0c0c0c0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v134 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w0, w10, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p9), (usePool p15), (usePool p43), (usePool p16), (usePool p31), (usePool p32), (usePool p33), (usePool p34), (usePool p11), (usePool p42)] #[v27, v29, v55] ((((((0xa7610003d004c : Nat) <<< 64) ||| 0x42b0020050100189) >>> (((h / 7 + (((0x40301836 : Nat) >>> ((h % 7) * 5)) &&& 31)) % 29) * 4)) &&& 15))) (by decide +kernel)
def p44 : Pool R T := checkedPool s16 [(1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xcc33cc33cc33cc33, 8, 1, [0xfcfcfcfcfcfcfcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v135 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w0, w1, w2, w17, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p44), (usePool p19), (usePool p9), (usePool p11), (usePool p32), (usePool p31), (usePool p34), (usePool p33)] #[v62, v37, v61, v35] ((((0x56023b0897400a1 : Nat) >>> (((h / 5 + (((0x81a : Nat) >>> ((h % 5) * 3)) &&& 7)) % 15) * 4)) &&& 15))) (by decide +kernel)
def p45 : Pool R T := checkedPool s16 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xcc33cc33cc33cc33, 8, 1, [0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p46 : Pool R T := checkedPool s10 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v136 : Closed T 7 := closeState (raw := R) properPN 7 [w39, w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p35), (usePool p42), (usePool p30), (usePool p37), (usePool p45), (usePool p46)] #[v57, v39] ((((0x51701364109280 : Nat) >>> (((h / 5 + (((0x3e08 : Nat) >>> ((h % 5) * 3)) &&& 7)) % 15) * 4)) &&& 15))) (by decide +kernel)
def v137 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w7, w0, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p9), (usePool p42), (usePool p15), (usePool p18)] #[v65, v58, v50, v63, v64] ((((((0x21454420 : Nat) <<< 64) ||| 0x9810017404406013) >>> (((h / 8 + (((0x800390001 : Nat) >>> ((h % 8) * 5)) &&& 31)) % 24) * 4)) &&& 15))) (by decide +kernel)
def p47 : Pool R T := checkedPool s16 [(3, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xcc33cc33cc33cc33, 8, 1, [0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v138 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p9), (usePool p47), (usePool p18), (usePool p42)] #[v66] ((((0x8000a00400604 : Nat) >>> ((h % 19) * 3)) &&& 7))) (by decide +kernel)
def p48 : Pool R T := checkedPool s14 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v139 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w7, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p29), (usePool p48), (usePool p15), (usePool p5)] #[v45, v28, v65, v44, v70, v59, v60, v72, v71, v68, v69, v67] ((((((((((0x10600 : Nat) <<< 64) ||| 0x5402000200164208) <<< 64) ||| 0x11042261ca973da) <<< 64) ||| 0x14041804284440) >>> (((h / 13 + (((0xc24c023c6201800 : Nat) >>> ((h % 13) * 5)) &&& 31)) % 42) * 5)) &&& 31))) (by decide +kernel)
def p49 : Pool R T := checkedPool s10 [(0, 0x2222222222222222, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0x2020202020202020, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s23 : Slice true R T 0xcccccccc 4 :=
  slice_correct (ms := fixRows 32 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B63.low
def p50 : Pool R T := checkedPool s23 []
  (0xcccccccc, 4, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v140 : Closed T 7 := closeState (raw := R) properPN 7 [w49, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p49), (usePool p9), (usePool p2), (usePool p20), (usePool p15), (usePool p27), (usePool p50)] #[v74, v73] ((((((0x85740642310125 : Nat) <<< 64) ||| 0x313030393000100) >>> (((h / 10 + (((0x1209a02210009 : Nat) >>> ((h % 10) * 5)) &&& 31)) % 30) * 4)) &&& 15))) (by decide +kernel)
def p51 : Pool R T := checkedPool s14 [(2, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v141 : Closed T 7 := closeState (raw := R) properPN 7 [w36, w0, w1, w2, w50, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p15), (usePool p51), (usePool p9)] #[v75, v73] ((((0xa58010803 : Nat) >>> ((h % 16) * 3)) &&& 7))) (by decide +kernel)
def p52 : Pool R T := checkedPool s10 [(3, 0x2222222222222222, 0xf0f0f0f0f0f0f0f0)]
  (0xaa00aa00aa00aa, 6, 1, [0xd0d0d0d0d0d0d0d0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def r4 : Closed T 6 :=
  ⟨v77.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v77.property⟩
def r5 : Closed T 6 :=
  ⟨v76.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v76.property⟩
def v142 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w37, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p52), (usePool p35), (usePool p9), (usePool p37), (usePool p15), (usePool p4), (usePool p2), (usePool p20)] #[v78, v77, r4, v25, v76, r5] ((((((((0x4544000628360205 : Nat) <<< 64) ||| 0x6079c401d60020a) <<< 64) ||| 0x5b0607267520024) >>> (((h / 14 + (((((0x6 : Nat) <<< 64) ||| 0xa0011f0108700241) >>> ((h % 14) * 5)) &&& 31)) % 48) * 4)) &&& 15))) (by decide +kernel)
def p53 : Pool R T := checkedPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xffff0000ffff0000, 7, 1, [0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p54 : Pool R T := checkedPool s21 [(2, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xffffffff00000000, 7, 1, [0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v143 : Closed T 7 := closeState (raw := R) properPN 7 [w36, w0, w1, w37, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p4), (usePool p52), (usePool p9), (usePool p53), (usePool p27), (usePool p54), (usePool p50)] #[v25] ((((0x182510006743 : Nat) >>> (((h / 4 + (((0xb0b : Nat) >>> ((h % 4) * 4)) &&& 15)) % 12) * 4)) &&& 15))) (by decide +kernel)
def v144 : Closed T 7 := closeState (raw := R) properPN 7 [w36, w0, w10, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p16), (usePool p51), (usePool p4), (usePool p15), (usePool p9)] #[v80, v27, v79] ((((((0x432a : Nat) <<< 64) ||| 0x2c2e8212838c800) >>> (((h / 9 + (((0x920c0106421 : Nat) >>> ((h % 9) * 5)) &&& 31)) % 27) * 3)) &&& 7))) (by decide +kernel)
def v145 : Closed T 7 := closeState (raw := R) properPN 7 [w36, w0, w10, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p15), (usePool p53), (usePool p27), (usePool p54), (usePool p50)] #[v27, v81] ((((0x8000023d020606 : Nat) >>> ((h % 19) * 3)) &&& 7))) (by decide +kernel)
def p55 : Pool R T := checkedPool s16 [(2, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)]
  (0xcc33cc33cc33cc33, 8, 1, [0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v146 : Closed T 7 := closeState (raw := R) properPN 7 [w39, w36, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p51), (usePool p55), (usePool p9), (usePool p4), (usePool p15)] #[v82] ((((0x500a00608 : Nat) >>> ((h % 15) * 3)) &&& 7))) (by decide +kernel)
def v147 : Closed T 7 := closeState (raw := R) properPN 7 [w36, w21, w0, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p15), (usePool p4), (usePool p51), (usePool p27), (usePool p18), (usePool p50)] #[v83, v37] ((((((0x15800022100 : Nat) <<< 64) ||| 0x100040202302756) >>> (((h / 8 + (((0x20728406 : Nat) >>> ((h % 8) * 5)) &&& 31)) % 27) * 4)) &&& 15))) (by decide +kernel)
def v148 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w36, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p29), (usePool p15), (usePool p5)] #[v74, v85, v83, v28, v80, v87, v86, v84, v78] ((((((((0x132020 : Nat) <<< 64) ||| 0x3012100009123320) <<< 64) ||| 0x40040216bcd0857a) >>> (((h / 11 + (((0x80264004260 : Nat) >>> ((h % 11) * 4)) &&& 15)) % 39) * 4)) &&& 15))) (by decide +kernel)
def p56 : Pool R T := checkedPool s16 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)]
  (0xcc33cc33cc33cc33, 8, 1, [0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v149 : Closed T 7 := closeState (raw := R) properPN 7 [w14, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p56), (usePool p9), (usePool p5), (usePool p15), (usePool p6), (usePool p35), (usePool p22)] #[v88, v89, v90] ((((((0x85040 : Nat) <<< 64) ||| 0xa04926017030000) >>> (((h / 4 + (((0x2 : Nat) >>> ((h % 4) * 2)) &&& 3)) % 21) * 4)) &&& 15))) (by decide +kernel)
def v150 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w25, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p4), (usePool p15), (usePool p9), (usePool p27), (usePool p50), (usePool p2), (usePool p20)] #[v92, v91] ((((((((((0x736284 : Nat) <<< 64) ||| 0x2163761090000331) <<< 64) ||| 0x2123117000002212) <<< 64) ||| 0x1161216101563301) >>> (((h / 18 + (((((0x20200 : Nat) <<< 64) ||| 0xd2800148004109e) >>> ((h % 18) * 5)) &&& 31)) % 54) * 4)) &&& 15))) (by decide +kernel)
def v151 : Closed T 7 := closeState (raw := R) properPN 7 [w9, w0, w1, w25, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p37), (usePool p15), (usePool p9), (usePool p5), (usePool p6), (usePool p13)] #[v94, v90, v52, v93] ((((((0x2622 : Nat) <<< 64) ||| 0x8230004a03931570) >>> (((h / 6 + (((0x20100 : Nat) >>> ((h % 6) * 3)) &&& 7)) % 20) * 4)) &&& 15))) (by decide +kernel)
def v152 : Closed T 7 := closeState (raw := R) properPN 7 [w49, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p4), (usePool p25)] #[v97, v95, v96] ((((0x8100c1005 : Nat) >>> ((h % 12) * 3)) &&& 7))) (by decide +kernel)
def v153 : Closed T 7 := closeState (raw := R) properPN 7 [w13, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p35), (usePool p2), (usePool p20), (usePool p14), (usePool p37)] #[v98, v30] ((((((((0x304 : Nat) <<< 64) ||| 0x4052203107000) <<< 64) ||| 0x6521150305105308) >>> (((h / 12 + (((0x954708230200 : Nat) >>> ((h % 12) * 4)) &&& 15)) % 35) * 4)) &&& 15))) (by decide +kernel)
def p57 : Pool R T := checkedPool s14 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v154 : Closed T 7 := closeState (raw := R) properPN 7 [w13, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p15), (usePool p9), (usePool p35), (usePool p57), (usePool p14)] #[v97, v53] ((((0x38419141806 : Nat) >>> ((h % 14) * 3)) &&& 7))) (by decide +kernel)
def v155 : Closed T 7 := closeState (raw := R) properPN 7 [w9, w0, w10, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p16), (usePool p4), (usePool p57)] #[v55, v54, v93] ((((((0x42240064 : Nat) <<< 64) ||| 0xc2a2a7c406020063) >>> (((h / 10 + (((0x1f80000200 : Nat) >>> ((h % 10) * 4)) &&& 15)) % 32) * 3)) &&& 7))) (by decide +kernel)
def v156 : Closed T 7 := closeState (raw := R) properPN 7 [w9, w0, w10, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p9), (usePool p4), (usePool p15), (usePool p5), (usePool p6), (usePool p16)] #[v99, v88, v56, v91] ((((((0x38a033 : Nat) <<< 64) ||| 0x6901030053721014) >>> (((h / 7 + (((0x40090000 : Nat) >>> ((h % 7) * 5)) &&& 31)) % 22) * 4)) &&& 15))) (by decide +kernel)
def v157 : Closed T 7 := closeState (raw := R) properPN 7 [w39, w9, w0, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p57), (usePool p4), (usePool p46), (usePool p5), (usePool p6)] #[v57, v100] ((((((0x37158 : Nat) <<< 64) ||| 0x60132000000401) >>> (((h / 8 + (((0x540010 : Nat) >>> ((h % 8) * 3)) &&& 7)) % 23) * 4)) &&& 15))) (by decide +kernel)
def v158 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p9), (usePool p35), (usePool p57), (usePool p37), (usePool p18)] #[v58, v95] ((((0x20003d0418c6010 : Nat) >>> (((h / 4 + (((0x28 : Nat) >>> ((h % 4) * 2)) &&& 3)) % 20) * 3)) &&& 7))) (by decide +kernel)
def v159 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w9, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p29), (usePool p9), (usePool p15), (usePool p48), (usePool p5), (usePool p6)] #[v74, v98, v59, v101, v99, v92] ((((((((0x3c8330 : Nat) <<< 64) ||| 0x321007b062133410) <<< 64) ||| 0xa32025000220903) >>> (((h / 12 + (((0x280e91130 : Nat) >>> ((h % 12) * 4)) &&& 15)) % 41) * 4)) &&& 15))) (by decide +kernel)
def p58 : Pool R T := checkedPool s10 [(1, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0xcececececececece, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w73 := combineObserved 1 w41 w1
def v160 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w73, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p58), (usePool p4), (usePool p9), (usePool p15), (usePool p5), (usePool p6), (usePool p35), (usePool p2)] #[] ((((((0x1c341b0196d82d : Nat) <<< 64) ||| 0x3def0a00fa61001a) >>> (((h / 12 + (((0x282911000008006 : Nat) >>> ((h % 12) * 5)) &&& 31)) % 39) * 3)) &&& 7))) (by decide +kernel)
def p59 : Pool R T := checkedPool s10 [(3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0xc4c4c4c4c4c4c4c4, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v161 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w42, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p9), (usePool p37), (usePool p59), (usePool p15), (usePool p5), (usePool p6), (usePool p2), (usePool p20)] #[v40] ((((((((0x60147244494070 : Nat) <<< 64) ||| 0x7540770044404184) <<< 64) ||| 0x1344740417501460) >>> (((h / 14 + (((0x11540040e08 : Nat) >>> ((h % 14) * 3)) &&& 7)) % 46) * 4)) &&& 15))) (by decide +kernel)
def w74 := combineObserved 1 w41 w3
def v162 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w74, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p9), (usePool p15), (usePool p2), (usePool p5)] #[] ((((((((((0x613 : Nat) <<< 64) ||| 0x6036186030d36d90) <<< 64) ||| 0x1b48b6180c86190d) <<< 64) ||| 0x31006086da6db6da) >>> (((h / 23 + (((((0x2000c : Nat) <<< 64) ||| 0x2121111100031001) >>> ((h % 23) * 4)) &&& 15)) % 68) * 3)) &&& 7))) (by decide +kernel)
def p60 : Pool R T := checkedPool s14 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v163 : Closed T 7 := closeState (raw := R) properPN 7 [w41, w0, w10, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p16), (usePool p60), (usePool p35), (usePool p9), (usePool p5), (usePool p6)] #[] ((((((0x1b300000 : Nat) <<< 64) ||| 0x400012802a000061) >>> (((h / 9 + (((0x920804007 : Nat) >>> ((h % 9) * 4)) &&& 15)) % 31) * 3)) &&& 7))) (by decide +kernel)
def p61 : Pool R T := checkedPool s14 [(0, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v164 : Closed T 7 := closeState (raw := R) properPN 7 [w60, w0, w10, w1, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p5), (usePool p2), (usePool p61), (usePool p16), (usePool p9), (usePool p27)] #[v102] ((((((0xa6a0800058a342 : Nat) <<< 64) ||| 0x800001088093013b) >>> (((h / 14 + (((0x220322e1254231 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 40) * 3)) &&& 7))) (by decide +kernel)
def v165 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w60, w0, w1, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p15), (usePool p27), (usePool p9), (usePool p18), (usePool p5)] #[] ((((((0x8100040 : Nat) <<< 64) ||| 0x82ca161708301240) >>> (((h / 11 + (((0x242240 : Nat) >>> ((h % 11) * 2)) &&& 3)) % 32) * 3)) &&& 7))) (by decide +kernel)
def v166 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w60, w0, w1, w2, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p5), (usePool p29), (usePool p15)] #[] ((((((((0x831000080000001 : Nat) <<< 64) ||| 0x20000001880) <<< 64) ||| 0x800048004101) >>> (((h / 20 + (((0x40d00211 : Nat) >>> ((h % 20) * 2)) &&& 3)) % 64) * 3)) &&& 7))) (by decide +kernel)
def p62 : Pool R T := checkedPool s14 [(2, 0xaaaaaaaaaaaaaaaa, 0xffffffff00000000)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0xaaaaaaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v167 : Closed T 7 := closeState (raw := R) properPN 7 [w62, w0, w10, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p15), (usePool p2), (usePool p6), (usePool p62), (usePool p16), (usePool p9), (usePool p20)] #[v103] ((((((0x482b8c140b119c : Nat) <<< 64) ||| 0x240473331000d188) >>> (((h / 14 + (((0xfc31036a633100 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 40) * 3)) &&& 7))) (by decide +kernel)
def v168 : Closed T 7 := closeState (raw := R) properPN 7 [w62, w21, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p2), (usePool p6), (usePool p15), (usePool p18), (usePool p9), (usePool p62), (usePool p20)] #[] ((((((0x1d48000 : Nat) <<< 64) ||| 0x498e0a068b64060b) >>> (((h / 10 + (((0x1981061 : Nat) >>> ((h % 10) * 3)) &&& 7)) % 30) * 3)) &&& 7))) (by decide +kernel)
def v169 : Closed T 7 := closeState (raw := R) properPN 7 [w62, w6, w0, w1, w2, w4]
  (fun h => chooseRoute #[(usePool p2), (usePool p15), (usePool p9), (usePool p29), (usePool p6)] #[] ((((((((0x4020001000 : Nat) <<< 64) ||| 0x1000068060804000) <<< 64) ||| 0xe1000210004000) >>> (((h / 20 + (((0x8c59800d21 : Nat) >>> ((h % 20) * 2)) &&& 3)) % 61) * 3)) &&& 7))) (by decide +kernel)
def r6 : Closed T 6 :=
  ⟨v105.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v105.property⟩
def r7 : Closed T 6 :=
  ⟨v104.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v104.property⟩
def v170 : Closed T 7 := closeState (raw := R) properPN 7 [w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p15), (usePool p9), (usePool p4), (usePool p2), (usePool p20), (usePool p16)] #[v105, r6, v106, v104, r7, v29, v88, v73] ((((((((0x1e7461b62540 : Nat) <<< 64) ||| 0xc046051230844269) <<< 64) ||| 0x506060001262ad00) >>> (((h / 14 + (((((0x6 : Nat) <<< 64) ||| 0x4f8d43000e411800) >>> ((h % 14) * 5)) &&& 31)) % 45) * 4)) &&& 15))) (by decide +kernel)
def v171 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p9), (usePool p15), (usePool p35), (usePool p2), (usePool p5), (usePool p6)] #[v37, v107] ((((((0x21222120085224 : Nat) <<< 64) ||| 0x4200673200044411) >>> (((h / 10 + (((0x2e028 : Nat) >>> ((h % 10) * 2)) &&& 3)) % 30) * 4)) &&& 15))) (by decide +kernel)
theorem s24 : Slice true R T 0xff00ff00ff00ff0 7 :=
  signedSlice (ms := (fixRows 0 0 ++ [(0xf000f000f000f, 0xf000f000f000f000, 4)])) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B7.low
def p63 : Pool R T := checkedPool s24 []
  (0xff00ff00ff00ff0, 7, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p64 : Pool R T := checkedPool s8 [(1, 0xcccccccccccccccc, 0xff00ff00ff00ff00)]
  (0xffff0000ffff0000, 7, 1, [0xffccffccffccffcc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w75 := combineObserved 1 w1 w3
def v172 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w10, w1, w2, w3, w75, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p2), (usePool p63), (usePool p64), (usePool p3)] #[] ((((0xb800000202 : Nat) >>> ((h % 14) * 3)) &&& 7))) (by decide +kernel)
def p65 : Pool R T := checkedPool s14 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0xf000f000f000f000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w76 := combineObserved 0 w2 w3
def v173 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w10, w1, w76, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p16), (usePool p9), (usePool p15), (usePool p5), (usePool p6), (usePool p2), (usePool p65)] #[] ((((((((0x125084 : Nat) <<< 64) ||| 0x5026ab59269509) <<< 64) ||| 0x4008084045080a03) >>> (((h / 17 + (((((0x3 : Nat) <<< 64) ||| 0x10b03383150139) >>> ((h % 17) * 4)) &&& 15)) % 50) * 3)) &&& 7))) (by decide +kernel)
def v174 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w0, w10, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p29), (usePool p9), (usePool p48), (usePool p16), (usePool p15), (usePool p5), (usePool p6)] #[v80, v106, v60, v99, v108] ((((((((0x50400696b855 : Nat) <<< 64) ||| 0x13050055552005) <<< 64) ||| 0xa255c7623375000) >>> (((h / 14 + (((((0x1 : Nat) <<< 64) ||| 0x8400009304108062) >>> ((h % 14) * 5)) &&& 31)) % 44) * 4)) &&& 15))) (by decide +kernel)
theorem s25 : Slice true R T 0xff00ff00ff00ff 7 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B11.low
def p66 : Pool R T := checkedPool s25 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xf000f000f000f0, 0xcccccccccccccccc)]
  (0xff00ff00ff00ff, 7, 2, [0xccfcccfcccfcccfc, 0xc0c0c0c0c0c0c0c0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
theorem s26 : Slice true R T 0xff00ff00ff00ff00 6 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B41.low
def p67 : Pool R T := checkedPool s26 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xff00ff00ff00ff00, 6, 1, [0xc0c0c0c0c0c0c0c0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v175 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w0, w10, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (joinPools p66 p67), (usePool p35), (usePool p5), (usePool p15), (usePool p16)] #[] ((((((0x80160 : Nat) <<< 64) ||| 0x200042000c00a08) >>> ((h % 31) * 3)) &&& 7))) (by decide +kernel)
def p68 : Pool R T := checkedPool s16 [(1, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (0, 0xaaaaaaaaaaaaaaaa, 0xfcfcfcfcfcfcfcfc)]
  (0xcc33cc33cc33cc33, 8, 2, [0xa8a8a8a8a8a8a8a8, 0xfcfcfcfcfcfcfcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v176 : Closed T 7 := closeState (raw := R) properPN 7 [w18, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p19), (usePool p15), (usePool p5), (usePool p6), (usePool p35), (usePool p68)] #[v110, v35, v109] ((((((((((((0x22222922 : Nat) <<< 64) ||| 0x8221422002200) <<< 64) ||| 0x2002002020062222) <<< 64) ||| 0x2022020212500200) <<< 64) ||| 0x2101200022027032) >>> (((h / 24 + (((0x1080000881008002 : Nat) >>> ((h % 24) * 3)) &&& 7)) % 72) * 4)) &&& 15))) (by decide +kernel)
def v177 : Closed T 7 := closeState (raw := R) properPN 7 [w18, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p4), (usePool p2), (usePool p20), (usePool p5), (usePool p6), (usePool p19), (usePool p35)] #[v35] ((((((((((0x2389000020370070 : Nat) <<< 64) ||| 0x5015201703100003) <<< 64) ||| 0x3030061057730000) <<< 64) ||| 0x1021604030000000) >>> (((h / 22 + (((((0x23a0000389e : Nat) <<< 64) ||| 0x200210080400001) >>> ((h % 22) * 5)) &&& 31)) % 64) * 4)) &&& 15))) (by decide +kernel)
def v178 : Closed T 7 := closeState (raw := R) properPN 7 [w46, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p4), (usePool p19), (usePool p15), (usePool p5)] #[v62] ((((((((0x20001021000001 : Nat) <<< 64) ||| 0x808000a0080000) <<< 64) ||| 0xc0800800006800) >>> (((h / 22 + (((0x800055d0104 : Nat) >>> ((h % 22) * 2)) &&& 3)) % 66) * 3)) &&& 7))) (by decide +kernel)
def v179 : Closed T 7 := closeState (raw := R) properPN 7 [w40, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p35), (usePool p9), (usePool p37), (usePool p2), (usePool p46), (usePool p5), (usePool p6)] #[v39] ((((((((0x4201004 : Nat) <<< 64) ||| 0x5000004020807060) <<< 64) ||| 0x2000000240300024) >>> (((h / 12 + (((0x300f234011 : Nat) >>> ((h % 12) * 4)) &&& 15)) % 39) * 4)) &&& 15))) (by decide +kernel)
def v180 : Closed T 7 := closeState (raw := R) properPN 7 [w39, w21, w0, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p15), (usePool p4), (usePool p5), (usePool p6)] #[v111] ((((((0x822824004100 : Nat) <<< 64) ||| 0x101600280040) >>> ((h % 38) * 3)) &&& 7))) (by decide +kernel)
def p69 : Pool R T := checkedPool s25 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c, 0xffccffccffccffcc)]
  (0xff00ff00ff00ff, 7, 2, [0xf3c0f3c0f3c0f3c0, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p70 : Pool R T := checkedPool s26 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)]
  (0xff00ff00ff00ff00, 6, 1, [0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v181 : Closed T 7 := closeState (raw := R) properPN 7 [w39, w0, w1, w2, w3, w75, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (joinPools p69 p70), (usePool p46)] #[] ((((0x4e : Nat) >>> ((h % 6) * 2)) &&& 3))) (by decide +kernel)
def p71 : Pool R T := checkedPool s14 [(3, 0x3030303030303030, 0xaaaaaaaaaaaaaaaa)]
  (0x3c3c3c3c3c3c3c3c, 7, 1, [0x8a8a8a8a8a8a8a8a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v182 : Closed T 7 := closeState (raw := R) properPN 7 [w31, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p9), (usePool p15), (usePool p35), (usePool p37), (usePool p2), (usePool p18), (usePool p20), (usePool p71)] #[v113, v111, v95, v112] ((((((((0x671c52213 : Nat) <<< 64) ||| 0x4120057065a05089) <<< 64) ||| 0x506052066511b01) >>> (((h / 13 + (((0xb52b0051abc : Nat) >>> ((h % 13) * 4)) &&& 15)) % 41) * 4)) &&& 15))) (by decide +kernel)
def v183 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w31, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p4), (usePool p71), (usePool p15), (usePool p18)] #[v37, v114] ((((0x3068004011181000 : Nat) >>> ((h % 23) * 3)) &&& 7))) (by decide +kernel)
def w77 := combineObserved 1 w21 w3
def v184 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w0, w1, w2, w3, w77, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p2), (usePool p9)] #[] ((((0x60 : Nat) >>> ((h % 4) * 2)) &&& 3))) (by decide +kernel)
def v185 : Closed T 7 := closeState (raw := R) properPN 7 [w21, w0, w1, w76, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p9), (usePool p15), (usePool p2), (usePool p65), (usePool p5), (usePool p6)] #[] ((((((((0x320 : Nat) <<< 64) ||| 0xe840aa0045003200) <<< 64) ||| 0x4d210241908a018) >>> (((h / 14 + (((0x206110c7105003 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 46) * 3)) &&& 7))) (by decide +kernel)
def p72 : Pool R T := checkedPool s16 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)]
  (0xcc33cc33cc33cc33, 8, 1, [0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v186 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w21, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p29), (usePool p9), (usePool p72), (usePool p18), (usePool p15), (usePool p48), (usePool p5), (usePool p6)] #[v74, v83, v65, v115, v113] ((((((((0x7 : Nat) <<< 64) ||| 0xc54005503500620) <<< 64) ||| 0x895515db2a020) >>> (((h / 11 + (((0x14b21413b00 : Nat) >>> ((h % 11) * 4)) &&& 15)) % 34) * 4)) &&& 15))) (by decide +kernel)
def v187 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w21, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p4), (usePool p37), (usePool p18)] #[] ((((0x4040000058201010 : Nat) >>> ((h % 23) * 3)) &&& 7))) (by decide +kernel)
def v188 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p29), (usePool p15), (usePool p5)] #[] ((((((((0x10020 : Nat) <<< 64) ||| 0x190080c000000160) <<< 64) ||| 0xc20030040180c8) >>> (((h / 21 + (((0x3600d10011102000 : Nat) >>> ((h % 21) * 4)) &&& 15)) % 63) * 3)) &&& 7))) (by decide +kernel)
def v189 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w33, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p15), (usePool p29), (usePool p3)] #[v85, v118, v70, v101, v117, v116] ((((((((0x30 : Nat) <<< 64) ||| 0x10008040005163) <<< 64) ||| 0x31100012070a0009) >>> (((h / 11 + (((0x198a82880 : Nat) >>> ((h % 11) * 3)) &&& 7)) % 34) * 4)) &&& 15))) (by decide +kernel)
def p73 : Pool R T := checkedPool s10 [(1, 0xf000f000f000f0, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0xccfcccfcccfcccfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def r8 : Closed T 6 :=
  ⟨v121.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v121.property⟩
def r9 : Closed T 6 :=
  ⟨v122.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v122.property⟩
def v190 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w0, w1, w48, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p73), (usePool p2), (usePool p9), (usePool p3), (usePool p29), (usePool p15), (usePool p5)] #[v121, r8, v122, r9, v85, v86, v115, v71, v120, v108, v119] ((((((((((0x24000000108 : Nat) <<< 64) ||| 0x141838a218421000) <<< 64) ||| 0xf00446084220042) <<< 64) ||| 0xd090e5002281818b) >>> (((h / 14 + (((0x300c9518344 : Nat) >>> ((h % 14) * 3)) &&& 7)) % 47) * 5)) &&& 31))) (by decide +kernel)
def p74 : Pool R T := checkedPool s10 [(3, 0xf000f000f000f0, 0xcccccccccccccccc)]
  (0xaa00aa00aa00aa, 6, 1, [0xcc0ccc0ccc0ccc0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def r10 : Closed T 6 :=
  ⟨v124.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v124.property⟩
def v191 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w0, w32, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p74), (usePool p9), (usePool p3), (usePool p15), (usePool p29), (usePool p48), (usePool p47)] #[v124, r10, v87, v123, v70, v72, v116, v119] ((((((((0xe600 : Nat) <<< 64) ||| 0x3208ac9df000b420) <<< 64) ||| 0x7000020015000) >>> (((h / 12 + (((0xf240000200804 : Nat) >>> ((h % 12) * 5)) &&& 31)) % 39) * 4)) &&& 15))) (by decide +kernel)
def p75 : Pool R T := checkedPool s16 []
  (0xcc33cc33cc33cc33, 8, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v192 : Closed T 8 := closeState (raw := R) properPN 8 [w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p9), (usePool p37), (usePool p15), (usePool p75), (usePool p2), (usePool p32), (usePool p20), (usePool p31), (usePool p34), (usePool p33)] #[v139, v128, v136, v125, v138, v137, v130, v129, v126, v132, v134, v133, v127, v135, v131] ((((((((((((((((((((((0x690 : Nat) <<< 64) ||| 0x800d58000024c128) <<< 64) ||| 0x281840140022c28) <<< 64) ||| 0xb0000270a41940c2) <<< 64) ||| 0x4a1b9420a8121) <<< 64) ||| 0x15c04c4000840a0) <<< 64) ||| 0x114414200a80608) <<< 64) ||| 0x40001a6a604811a5) <<< 64) ||| 0x2678106000000295) <<< 64) ||| 0x63002808012004e0) >>> (((h / 38 + (((((((((((0x45 : Nat) <<< 64) ||| 0xb1600283060c00a0) <<< 64) ||| 0x2010f0400081020) <<< 64) ||| 0x90400005040c0) <<< 64) ||| 0x100006871600000) >>> ((h % 38) * 7)) &&& 127)) % 118) * 5)) &&& 31))) (by decide +kernel)
def v193 : Closed T 8 := closeState (raw := R) properPN 8 [w36, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p9), (usePool p4), (usePool p15), (usePool p2), (usePool p20), (usePool p27), (usePool p50), (usePool p53), (usePool p54)] #[v148, v146, v140, v147, v125, v145, v144, v143, v141, v142] ((((((((((((((((((((0xd1104c00c : Nat) <<< 64) ||| 0xd6011022305c0601) <<< 64) ||| 0xa200807384c40040) <<< 64) ||| 0x70402018420180e0) <<< 64) ||| 0x304073183250c441) <<< 64) ||| 0x21210c010ce038) <<< 64) ||| 0x40f0042100000104) <<< 64) ||| 0x414a400004480900) <<< 64) ||| 0x380e13150000125) >>> (((h / 36 + (((((((((0x30000a : Nat) <<< 64) ||| 0x4d160000704001d0) <<< 64) ||| 0x10400401d70070f) <<< 64) ||| 0x71c311544b083) >>> ((h % 36) * 6)) &&& 63)) % 110) * 5)) &&& 31))) (by decide +kernel)
def v194 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p37), (usePool p9), (usePool p2), (usePool p29), (usePool p20), (usePool p5), (usePool p6)] #[v159, v157, v152, v140, v158, v154, v153, v149, v132, v156, v155, v151, v150] ((((((((((((((((((((0x8401096000c0000 : Nat) <<< 64) ||| 0x8000100410846382) <<< 64) ||| 0x620100201441200c) <<< 64) ||| 0x7210840186202800) <<< 64) ||| 0x200490084239c111) <<< 64) ||| 0x2040191c01800018) <<< 64) ||| 0x1e03080031040000) <<< 64) ||| 0x800200461480) <<< 64) ||| 0x41c09400982280ed) >>> (((h / 37 + (((((((0x3400001840e496 : Nat) <<< 64) ||| 0xf6584e3101201342) <<< 64) ||| 0x33c8b2140128822) >>> ((h % 37) * 5)) &&& 31)) % 116) * 5)) &&& 31))) (by decide +kernel)
def v195 : Closed T 8 := closeState (raw := R) properPN 8 [w41, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p29), (usePool p9), (usePool p2), (usePool p5), (usePool p6)] #[v163, v161, v160, v162] ((((((((((((((((((0x2 : Nat) <<< 64) ||| 0x2000003000900) <<< 64) ||| 0x20100002000200) <<< 64) ||| 0x7082021220030102) <<< 64) ||| 0x50003102002) <<< 64) ||| 0x1000002200020010) <<< 64) ||| 0x202003020010030) <<< 64) ||| 0x2320000000020046) >>> (((h / 38 + (((((((0x81836110080008 : Nat) <<< 64) ||| 0x22100460b0420842) <<< 64) ||| 0x40059820) >>> ((h % 38) * 5)) &&& 31)) % 114) * 4)) &&& 15))) (by decide +kernel)
def p76 : Pool R T := checkedPool s8 []
  (0xffff0000ffff0000, 7, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p77 : Pool R T := checkedPool s20 []
  (0xffff0000ffff, 7, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v196 : Closed T 8 := closeState (raw := R) properPN 8 [w60, w0, w1, w2, w3, w5]
  (fun h => chooseRoute #[(usePool p76), (usePool p2), (usePool p77), (usePool p15), (usePool p29), (usePool p9)] #[v166, v165, v164] ((((((((((((0x1 : Nat) <<< 64) ||| 0x2516353154141341) <<< 64) ||| 0x3155418540105330) <<< 64) ||| 0x10130555111001) <<< 64) ||| 0x5074231010311301) >>> (((h / 21 + (((((0x100fb54242 : Nat) <<< 64) ||| 0xc4300840080a1) >>> ((h % 21) * 5)) &&& 31)) % 65) * 4)) &&& 15))) (by decide +kernel)
def p78 : Pool R T := checkedPool s21 []
  (0xffffffff00000000, 7, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p79 : Pool R T := checkedPool s22 []
  (0xffffffff, 7, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v197 : Closed T 8 := closeState (raw := R) properPN 8 [w62, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p78), (usePool p79), (usePool p2), (usePool p6), (usePool p29), (usePool p9), (usePool p20)] #[v169, v168, v167] ((((((((((0x252253032253246 : Nat) <<< 64) ||| 0x2720230065289006) <<< 64) ||| 0x2050462405004102) <<< 64) ||| 0x2020365552242022) >>> (((h / 21 + (((((0x10490000010403 : Nat) <<< 64) ||| 0x814900b341001080) >>> ((h % 21) * 6)) &&& 63)) % 63) * 4)) &&& 15))) (by decide +kernel)
def r11 : Closed T 7 :=
  ⟨v167.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v167.property⟩
def r12 : Closed T 7 :=
  ⟨v164.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v164.property⟩
def v198 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w10, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p37), (usePool p35), (usePool p9), (usePool p16), (usePool p15), (usePool p5), (usePool p6), (usePool p2), (usePool p76), (usePool p20), (usePool p77), (usePool p78), (usePool p79), (usePool p43)] #[v167, r11, v175, v174, v163, v145, v144, v170, v171, v134, v133, v156, v155, v164, r12, v173, v172] ((((((((((((((((((((0x14940906081c0031 : Nat) <<< 64) ||| 0x49908420326188) <<< 64) ||| 0xc42390f210c320c1) <<< 64) ||| 0xc0108018c8420087) <<< 64) ||| 0xc852914511c44d) <<< 64) ||| 0x4890882c014c024) <<< 64) ||| 0x6412180000015298) <<< 64) ||| 0x19c0938083c588) <<< 64) ||| 0x4b93a5d8080f2da4) >>> (((h / 39 + (((((((((((0x17821 : Nat) <<< 64) ||| 0x10600a020438e820) <<< 64) ||| 0x280000618481002) <<< 64) ||| 0x8f870008000000c9) <<< 64) ||| 0x108080080614207) >>> ((h % 39) * 7)) &&& 127)) % 115) * 5)) &&& 31))) (by decide +kernel)
def v199 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w17, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p19), (usePool p15), (usePool p9), (usePool p29), (usePool p5), (usePool p6), (usePool p35), (usePool p44), (usePool p2), (usePool p77), (usePool p76), (usePool p79), (usePool p78)] #[v178, v171, v135, v177, v176] ((((((((((((((((((((((0x42018411 : Nat) <<< 64) ||| 0x8845008021100218) <<< 64) ||| 0x80908c4f80948009) <<< 64) ||| 0x221086210882101c) <<< 64) ||| 0x2000020080c10040) <<< 64) ||| 0x1240208802024021) <<< 64) ||| 0x3402100421004010) <<< 64) ||| 0x23892210962108) <<< 64) ||| 0x4010042000001480) <<< 64) ||| 0x10082000a2000002) >>> (((h / 40 + (((((((((0xc0044241132 : Nat) <<< 64) ||| 0x400830400021c60) <<< 64) ||| 0x104104700000) <<< 64) ||| 0x3000043000000000) >>> ((h % 40) * 6)) &&& 63)) % 122) * 5)) &&& 31))) (by decide +kernel)
def v200 : Closed T 8 := closeState (raw := R) properPN 8 [w39, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p9), (usePool p37), (usePool p75), (usePool p2), (usePool p29), (usePool p46), (usePool p5), (usePool p6), (usePool p45)] #[v146, v180, v136, v157, v181, v179] ((((((((((((((((0x4300000100009 : Nat) <<< 64) ||| 0x600000000001) <<< 64) ||| 0xa2f00860e0000) <<< 64) ||| 0x6060046010000000) <<< 64) ||| 0x6000c04000700160) <<< 64) ||| 0x6000004d00000000) <<< 64) ||| 0xb400000000050) >>> (((h / 37 + (((((((0x3514 : Nat) <<< 64) ||| 0x200615031005000) <<< 64) ||| 0xe00009000080003) >>> ((h % 37) * 4)) &&& 15)) % 109) * 4)) &&& 15))) (by decide +kernel)
def r13 : Closed T 7 :=
  ⟨v168.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v168.property⟩
def r14 : Closed T 7 :=
  ⟨v165.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v165.property⟩
def v201 : Closed T 8 := closeState (raw := R) properPN 8 [w21, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p9), (usePool p18), (usePool p15), (usePool p37), (usePool p2), (usePool p20), (usePool p5), (usePool p6), (usePool p47)] #[v168, r13, v187, v186, v180, v140, v147, v138, v137, v183, v158, v165, r14, v185, v184, v182] ((((((((((((((((((((0x7b0 : Nat) <<< 64) ||| 0x1f8014603844018c) <<< 64) ||| 0x30d02010e53800) <<< 64) ||| 0x34001938ca008cc3) <<< 64) ||| 0x680401890508c039) <<< 64) ||| 0xe231a16100c6303) <<< 64) ||| 0x2021d08350862196) <<< 64) ||| 0xe218060722a01a04) <<< 64) ||| 0x241d0318cf349003) >>> (((h / 35 + (((((((((0x1b180 : Nat) <<< 64) ||| 0x4919305d00003d0) <<< 64) ||| 0x14c00012c52c400) <<< 64) ||| 0x2180006080141000) >>> ((h % 35) * 6)) &&& 63)) % 106) * 5)) &&& 31))) (by decide +kernel)
def p80 : Pool R T := checkedPool s25 [(0, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc)]
  (0xff00ff00ff00ff, 7, 1, [0xf0c0f0c0f0c0f0c0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def p81 : Pool R T := checkedPool s26 []
  (0xff00ff00ff00ff00, 6, 0, [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v202 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w75, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p9), (usePool p4), (usePool p2), (usePool p3), (joinPools p80 p81), (usePool p15)] #[v181, v172] ((((((((((((((((0x303300333 : Nat) <<< 64) ||| 0x3303303333303003) <<< 64) ||| 0x2313330000003130) <<< 64) ||| 0x3333533300203333) <<< 64) ||| 0x3073030338313230) <<< 64) ||| 0x4133033630003303) <<< 64) ||| 0x3303330330030313) >>> (((h / 35 + (((((((0x121 : Nat) <<< 64) ||| 0x1e000003002000) <<< 64) ||| 0x101012000500000) >>> ((h % 35) * 4)) &&& 15)) % 105) * 4)) &&& 15))) (by decide +kernel)
def v203 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w76, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p9), (usePool p15), (usePool p5), (usePool p6)] #[v188, v185, v173] ((((((((((0x14c4 : Nat) <<< 64) ||| 0x488aa02100424830) <<< 64) ||| 0x94c849041908809) <<< 64) ||| 0x2c0120c311002e40) >>> (((h / 23 + (((((0x2203020 : Nat) <<< 64) ||| 0x490320000150b00) >>> ((h % 23) * 4)) &&& 15)) % 69) * 3)) &&& 7))) (by decide +kernel)
def p82 : Pool R T := checkedPool s25 [(3, 0xcccccccccccccccc, 0xfff0fff0fff0fff0)]
  (0xff00ff00ff00ff, 7, 1, [0x3330333033303330, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def w78 := combineObserved 1 w2 w3
def v204 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w78, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p9), (usePool p15), (usePool p2), (usePool p5), (usePool p75), (joinPools p82 p81)] #[v188] ((((((((((((0x6db4dbee309 : Nat) <<< 64) ||| 0xb01b6436c32c00db) <<< 64) ||| 0x61b6184db6186c26) <<< 64) ||| 0x9b6c00136c06d) <<< 64) ||| 0x807206b6c06db059) >>> (((h / 34 + (((((0x1800800000 : Nat) <<< 64) ||| 0xd003201428040000) >>> ((h % 34) * 3)) &&& 7)) % 102) * 3)) &&& 7))) (by decide +kernel)
def r15 : Closed T 7 :=
  ⟨v169.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v169.property⟩
def r16 : Closed T 7 :=
  ⟨v166.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v166.property⟩
def v205 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p29), (usePool p15), (usePool p5)] #[v169, r15, v148, v186, v139, v159, v189, v166, r16, v174, v191, v190] ((((((((((0x3000000020002010 : Nat) <<< 64) ||| 0x8005a230100200fb) <<< 64) ||| 0x7020c6020000022) <<< 64) ||| 0x1109de4010020013) >>> (((h / 21 + (((((0x701b4 : Nat) <<< 64) ||| 0x75c601018a501000) >>> ((h % 21) * 4)) &&& 15)) % 64) * 4)) &&& 15))) (by decide +kernel)
def p83 : Pool R T := checkedPool s25 [(1, 0xf000f000f000f0, 0xcccccccccccccccc)]
  (0xff00ff00ff00ff, 7, 1, [0xccfcccfcccfcccfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]) (by decide +kernel)
def v206 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p2), (usePool p9), (usePool p29), (joinPools p83 p81), (usePool p75), (usePool p15), (usePool p3)] #[v187, v175] ((((((((((((((((((0x502000020 : Nat) <<< 64) ||| 0x20000100100) <<< 64) ||| 0x10000057020000) <<< 64) ||| 0x30004000) <<< 64) ||| 0x20000201052800) <<< 64) ||| 0x100000000) <<< 64) ||| 0x2000000025000) <<< 64) ||| 0x1020000002006) >>> (((h / 40 + (((((((0x801110 : Nat) <<< 64) ||| 0x13000010010110) <<< 64) ||| 0x1300000100200010) >>> ((h % 40) * 4)) &&& 15)) % 121) * 4)) &&& 15))) (by decide +kernel)
def r17 : Closed T 8 :=
  ⟨v197.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v197.property⟩
def r18 : Closed T 8 :=
  ⟨v196.val.map (movedWord a0.reverse), reflectState _ a0 a0ok v196.property⟩
def v207 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p77), (usePool p76), (usePool p79), (usePool p78), (usePool p75)] #[v197, r17, v206, v205, v195, v200, v193, v201, v192, v194, v196, r18, v198, v203, v199, v202, v204] ((((((((((((((0x900203c60 : Nat) <<< 64) ||| 0x1808010020002000) <<< 64) ||| 0x222c30c44428) <<< 64) ||| 0x10a472506b080) <<< 64) ||| 0x33024236a9c2a880) <<< 64) ||| 0x3208c31818018001) >>> (((h / 22 + (((((((0x1 : Nat) <<< 64) ||| 0x430ce00e5830800c) <<< 64) ||| 0x4106109000080023) >>> ((h % 22) * 6)) &&& 63)) % 72) * 5)) &&& 31))) (by decide +kernel)
theorem low : Lower true R T 10 :=
  fromClosed v207 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 3, 19), (0xffffffff00000000, 3, 35)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B73

def fullRoots : List Sig := inputs
def fullWord : Sig := 0xe8a8e888e888e080
theorem fullBound : Lower true fullRoots fullWord 10 := by
  intro p bank h hit
  have hlow := B73.low p bank h hit
  omega
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (3903383688 * 2 ^ 32 + 3901284480)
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
theorem binaryLower (low : Lower true fullRoots fullWord 10)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 10 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_83359.Model.Repr at out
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

def mono : List Gate := [⟨.and, [2, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [11, 15]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono, 16⟩ (List.ofFn x) = posted x := by decide +kernel

theorem solve (low : Lower true fullRoots fullWord 10) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383688 * 2 ^ 32 + 3901284480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383688 * 2 ^ 32 + 3901284480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
    refine ⟨⟨mono, 16⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 11 := rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.L_meta_83359

open PEqualNP.Outside.L_meta_83359 in
theorem PEqualNP.Outside.L_meta_83359 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383688 * 2 ^ 32 + 3901284480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383688 * 2 ^ 32 + 3901284480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve fullBound
