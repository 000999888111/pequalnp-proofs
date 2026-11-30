import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86993.Model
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

end PEqualNP.Outside.L_meta_86993.Model
namespace PEqualNP.Outside.L_meta_86993
open PEqualNP.Outside.L_meta_86993.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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
def T : Sig := 0xccc0c000c0c0c000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 84, swapRows 66, swapRows 33, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B7.low
end B8

namespace B9
def R : List Sig := vars 11
def T : Sig := 0x8800880088008800
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 10, 11), (0xcccccccccccccccc, 9, 11), (0xff00ff00ff00ff00, 3, 11)] (by decide +kernel)
end B9

namespace B10
def R : List Sig := vars 11
def T : Sig := 0xee88ee88ee88ee88
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B10

namespace B11
def R : List Sig := vars 13
def T : Sig := 0xfaa0faa0faa0faa0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B11

namespace B12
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
    (by decide +kernel) (proper_of _ (by decide)) B11.low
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
    (by decide +kernel) (proper_of _ (by decide)) B9.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 4 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B10.low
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
end B12

namespace B13
def R : List Sig := vars 31
def T : Sig := 0xe888e880e888e880
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 16 0) (raw := R)
    (T := T) (xs := [(0xffff0000ffff0000, 3, 19)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B12.low
  have he : (([(0xffff0000ffff0000, 3, 19)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B13

namespace B14
def R : List Sig := vars 55
def T : Sig := 0xe8e8a0a0e8e88080
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 84, swapRows 67, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B13.low
end B14

namespace B15
def R : List Sig := vars 11
def T : Sig := 0xaa88aa88aa88aa88
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xff00ff00ff00ff00, 1, 9)] (by decide +kernel)
end B15

namespace B16
def R : List Sig := vars 11
def T : Sig := 0xeecceecceecceecc
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 8, 9), (0xcccccccccccccccc, 0, 2), (0xff00ff00ff00ff00, 1, 9)] (by decide +kernel)
end B16

namespace B17
def R : List Sig := vars 15
def T : Sig := 0xeac8eac8eac8eac8
theorem low : Lower true R T 4 := by
  exact lower_cubes_two (u := true) (j := 2) (r := 2) (s := 6) (L := 2)
    (z0 := 4) (o0 := 0) (z1 := 0) (o1 := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B15.low (by decide))
    (lower_weaken B16.low (by decide))
end B17

namespace B18
def R : List Sig := vars 27
def T : Sig := 0xeeaacc88eeaacc88
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B17.low
end B18

namespace B19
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
    (by decide +kernel) (proper_of _ (by decide)) B11.low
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
    (by decide +kernel) (proper_of _ (by decide)) B18.low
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
end B19

namespace B20
def R : List Sig := vars 47
def T : Sig := 0xeaa0eaa0e080e080
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 84, swapRows 50, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B19.low
end B20

namespace B21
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
    (by decide +kernel) (proper_of _ (by decide)) B11.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def v0 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[] ((((0x1442120181102 : Nat) >>> (((h / 8 + (((0xc189 : Nat) >>> ((h % 8) * 2)) &&& 3)) % 25) * 2)) &&& 3))) (by decide +kernel)
theorem low : Lower true R T 6 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 3, 11)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B21

namespace B22
def R : List Sig := vars 15
def T : Sig := 0xeae8eae8eae8eae8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 8 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 1, 9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B22

namespace B23
def R : List Sig := vars 23
def T : Sig := 0xeaeae8e8eaeae8e8
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B22.low
end B23

namespace B24
def R : List Sig := vars 27
def T : Sig := 0xeeccee88eeccee88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 50, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B22.low
end B24

namespace B25
def R : List Sig := vars 21
def T : Sig := 0xfafaa0a0fafaa0a0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B25

namespace B26
def R : List Sig := vars 26
def T : Sig := 0xffcccc00ffcccc00
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B26

namespace B27
def R : List Sig := vars 31
def T : Sig := 0xeac8e880eac8e880
def P : Nat → Bits
  | 0 => ((0x83ffff67f03ffffe : BitVec 64) ++ (0x3fe3ffc679f99f5f : BitVec 64))
  | 1 => ((0xfc1ffef9ffc0fc7f : BitVec 64) ++ (0xfffc7e3f9e4fe6ef : BitVec 64))
  | 2 => ((0xffe07e9effff007f : BitVec 64) ++ (0xc7ff8e39ef8e7ab3 : BitVec 64))
  | 3 => ((0xffff811f7fffff80 : BitVec 64) ++ (0x7fff1c1f7f07d3c : BitVec 64))
  | 4 => ((0x1e07fffffff : BitVec 64) ++ (0xf80001fe07ff81c0 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x888511da900b2c96 : BitVec 64) ++ (0x960924a28988b5d : BitVec 64))
  | 1 => ((0x104825af22c0542a : BitVec 64) ++ (0x52a42494924324e7 : BitVec 64))
  | 2 => ((0x290348255555004c : BitVec 64) ++ (0x84c9096b6d8c5aa2 : BitVec 64))
  | 3 => ((0x42520c50e9a69900 : BitVec 64) ++ (0x71241b5d7607518 : BitVec 64))
  | 4 => ((0x739c70007e38e271 : BitVec 64) ++ (0x200001ffffff8000 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
def a0 : List Move := []
theorem a0ok : autoOK T a0 = true := by decide +kernel
def w5 := combineObserved 0 w1 w3
def w6 := combineObserved 0 w0 w2
def w7 := combineObserved 1 w6 w4
def w8 := combineObserved 3 w5 w7
def w9 := combineObserved 1 w1 w3
def w10 := combineObserved 0 w0 w9
def w11 := combineObserved 1 w0 w2
def w12 := combineObserved 1 w5 w4
def w13 := combineObserved 0 w11 w12
def w14 := combineObserved 0 w1 w7
def w15 := combineObserved 1 w14 w3
def w16 := combineObserved 3 w14 w3
def w17 := combineObserved 0 w10 w2
def w18 := combineObserved 1 w17 w4
def w19 := combineObserved 1 w10 w2
def w20 := combineObserved 2 w19 w4
theorem s0 : Slice true R T 0xcc00cc00cc00cc 4 :=
  slice_correct (ms := fixRows 8 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B25.low
def p0 := cutPrefix s0 []
theorem s1 : Slice true R T 0xff000000ff00 4 :=
  slice_correct (ms := fixRows 16 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p1 := cutPrefix s1 []
theorem s2 : Slice true R T 0xffff0000ffff0000 4 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B17.low
def p2 := cutPrefix s2 []
def w21 := combineObserved 0 w0 w1
def w22 := combineObserved 1 w2 w3
def w23 := combineObserved 0 w21 w22
def w24 := combineObserved 3 w21 w22
theorem s3 : Slice true R T 0xa0a0a0a0a0a0a0a 4 :=
  slice_correct (ms := fixRows 4 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B26.low
def g0 : Choice := (0,0xcccccccccccccccc,0xff00ff00ff00ff00)
def p3 := cutPrefix s3 [g0]
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 5 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B24.low
def g1 : Choice := (3,0xcc00cc00cc00cc00,0xaaaaaaaaaaaaaaaa)
def p4 := cutPrefix s4 [g0, g1]
def w25 := combineObserved 3 w5 w0
def p5 := cutPrefix s3 []
def w26 := combineObserved 2 w1 w3
def w27 := combineObserved 3 w6 w1
def w28 := combineObserved 2 w0 w3
def a1 : List Move := [swapRows 50, swapRows 16]
theorem a1ok : autoOK T a1 = true := by decide +kernel
theorem s5 : Slice true R T 0xf0f00000f0f0 4 :=
  slice_correct (ms := fixRows 16 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B10.low
def p6 := cutPrefix s5 []
def w29 := combineObserved 3 w1 w3
def w30 := combineObserved 0 w0 w12
theorem s6 : Slice true R T 0xaaaa0000aaaa 4 :=
  slice_correct (ms := fixRows 16 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p7 := cutPrefix s6 []
def w31 := combineObserved 3 w1 w7
def w32 := combineObserved 0 w2 w12
def w33 := combineObserved 3 w3 w7
def w34 := combineObserved 1 w6 w5
def w35 := combineObserved 3 w5 w11
def g2 : Choice := (0,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0)
def p8 := cutPrefix s0 [g2]
theorem s7 : Slice true R T 0xff00ff00ff00ff00 5 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B23.low
def g3 : Choice := (3,0xa0a0a0a0a0a0a0a0,0xcccccccccccccccc)
def p9 := cutPrefix s7 [g2, g3]
def w36 := combineObserved 2 w11 w4
def w37 := combineObserved 1 w29 w6
def g4 : Choice := (1,0xaa88aa88aa88aa88,0xf0f0f0f0f0f0f0f0)
def p10 := cutPrefix s0 [g4]
def g5 : Choice := (0,0xcccccccccccccccc,0xfaf8faf8faf8faf8)
def p11 := cutPrefix s7 [g4, g5]
def w38 := combineObserved 0 w1 w11
def w39 := combineObserved 2 w38 w3
def w40 := combineObserved 3 w38 w3
def g6 : Choice := (1,0xcccccccccccccccc,0xff00ff00ff00ff00)
def p12 := cutPrefix s3 [g6]
def g7 : Choice := (0,0xaaaaaaaaaaaaaaaa,0xffccffccffccffcc)
def p13 := cutPrefix s4 [g6, g7]
def w41 := combineObserved 0 w11 w9
def w42 := combineObserved 3 w0 w2
def w43 := combineObserved 3 w42 w9
def w44 := combineObserved 1 w29 w42
def w45 := combineObserved 2 w1 w2
def w46 := combineObserved 1 w28 w45
def w47 := combineObserved 0 w1 w22
def w48 := combineObserved 3 w47 w0
def w49 := combineObserved 1 w21 w2
def g8 : Choice := (0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa)
def p14 := cutPrefix s7 [g8]
def w50 := combineObserved 2 w21 w3
def g9 : Choice := (0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc)
def p15 := cutPrefix s4 [g9]
def p16 := cutPrefix s7 [g9]
def w51 := combineObserved 1 w0 w1
def w52 := combineObserved 0 w51 w2
def w53 := combineObserved 2 w51 w3
def w54 := combineObserved 2 w51 w4
def w55 := combineObserved 3 w1 w11
def w56 := combineObserved 0 w9 w2
def w57 := combineObserved 2 w11 w3
def w58 := combineObserved 2 w0 w2
theorem s8 : Slice true R T 0xcccc0000cccc 4 :=
  slice_correct (ms := fixRows 16 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B11.low
def p17 := cutPrefix s8 []
def w59 := combineObserved 3 w29 w0
def w60 := combineObserved 1 w1 w2
def w61 := combineObserved 0 w0 w60
def w62 := combineObserved 3 w45 w0
def w63 := combineObserved 3 w1 w2
def w64 := combineObserved 1 w63 w4
def w65 := combineObserved 0 w2 w3
def w66 := combineObserved 1 w65 w4
def w67 := combineObserved 0 w0 w22
def w68 := combineObserved 2 w3 w2
def w69 := combineObserved 3 w68 w0
theorem s9 : Slice true R T 0xffff0000ffff 7 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B12.low
def p18 := cutPrefix s9 [g9]
theorem s10 : Slice true R T 0xffff0000ffff 6 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B21.low
def p19 := cutPrefix s10 []
def w70 := combineObserved 2 w0 w1
def p20 := cutPrefix s9 [g2]
def g10 : Choice := (0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00)
def p21 := cutPrefix s9 [g10]
def w71 := combineObserved 0 w0 w3
def g11 : Choice := (0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00)
def p22 := cutPrefix s9 [g11]
def w72 := combineObserved 2 w2 w3
def p23 := cutPrefix s9 []
def data0 : Array Nat := #[fourWords 0x3741442a91ed0b 0x7280000d5335dc74 0xb9000022a2a0ea8d 0x405473785080c101, fourWords 0x21c28406080c70a 0x101b404042840608 0x96a280251ca4c66 0xa74c7b51d8ab5b00, fourWords 0x202742847a0c1010 0xa101820320284060 0x809e0a10182026c2 0x84180c1010a10182, fourWords 0x78406234a171804 0xa10182032429708 0xc1010a101c20404 0x28406080c00a1018, fourWords 0x2064f0048f684042 0x8081285a4018b120 0x405234202002f004 0xc4780c1810ad0988, fourWords 0xeaeac2ef4cc680e7 0xb496166ed9892585 0x92fa3cd8c0e28d87 0x1a0d67f95f1f7800, fourWords 0x1a42d11a0a859 0xe70624427f2001a 0x51d95a4bc87a4120 0xa6c007bac0d0db, fourWords 0x5adbc1ab3600 0x1ab03240b180003 0x11086968993c80f8 0x1700000087800139, fourWords 0xc284640c1012c000 0x33c45200000092 0x19c961797a000 0xac025024000cc00, fourWords 0x5b80001418202d8 0xa11a820214b8 0x406080960a101820 0x258e85080c1012cc, fourWords 0x41808700141820c0 0x4e80002020304040 0x5080c1013400284 0x608096000020304, fourWords 0x80c101160000508 0xc10b0a10182021c 0xf05080c1010e6c28 0xa080c1010e142030, fourWords 0x1423904042841 0x80c1013c1420c060 0x809b0a2820c06080 0x80001420302e0005, fourWords 0x9e00142030405e05 0x80c101566c28406 0x80bb36000040608 0xa500002830405d0, fourWords 0x1820200041080c10 0x10a1018202b8e800 0xa1018202fc005080 0xc1017c1420304055, fourWords 0x8511020304042040 0x6231652002a080a4 0x1420304063000a 0x1018203100008610, fourWords 0x3e016020401200a4 0xac05091a1010042 0xb48101884080a400 0x4012840431404088, fourWords 0x40f940d240819146 0xc01e3f4191453ff6 0xbf923f41bedd3f19 0xbedf3e65be29be29, fourWords 0xc33d421242eec28a 0x42394212c1ad9145 0x914541853f193f19 0xc1499146c01dbede, fourWords 0xf0002e728e0e8089 0xb022a85551988000 0x70a358c4ed69c 0xd2ab180640824379, fourWords 0x1940a508800259 0x444000488c565200 0x1aa0000002058c36 0x414e571ecbab616b, fourWords 0x26428406080986f 0x200119a707eacecf 0x60001c8ed4fd2dc0 0x2c83906a58a3e4, fourWords 0x2026c684180c1011 0xa10182021c00d060 0x809d0a10181386c2 0x84180c11a0a10182, fourWords 0xa3040440406080a2 0x1a101a1040440406 0x80a01a10182027c 0x404060809e101018, fourWords 0xa03042c284060859 0x20a101824c042030 0x4180a50a10182161 0xc28406080a40a101, fourWords 0x15030404284069c0 0x9e0a101a7026c284 0x180c10b0a101a702 0xa4284069c0a80a10, fourWords 0x1018202bc2840608 0xad080c1013c9428 0x40609601080c1013 0x69450406080a50a1, fourWords 0x526288822052808 0x10101c20308e0090 0x41104410082020c0 0x200428406080b10a, fourWords 0x3dc3bdbc2db70da0 0x9dad28308da0a7c0 0xda0bdaf9dad2da8 0x1da5ada08da0bd99, fourWords 0x8da08da08da09dfd 0xda0ddf0bde90da0 0x9da5cddf0da08da0 0xbdd7bdd00da0adcb, fourWords 0x1104018202107030 0x4044040608584060 0x808900d1362aa300 0x41008a55b9c80da0, fourWords 0x0 0x0 0x101821654 0x9840608588060809]
def wordAt (i : Nat) : Nat := data0[i % 32]?.getD 0
def countAt : Nat → Nat
  | 4 => 7
  | 5 => 33
  | 6 => 35
  | 7 => 14
  | 8 => 1
  | _ => 0
def rowAt : Nat → Nat → Nat
  | 4, i => packedEntry wordAt (7792+i*35) 35
  | 5, i => packedEntry wordAt (5576+i*42) 42
  | 6, i => packedEntry wordAt (2253+i*49) 49
  | 7, i => packedEntry wordAt (372+i*42) 42
  | 8, i => packedEntry wordAt (0+i*35) 35
  | _, _ => 0
def indexAt : Nat → Nat → Nat
  | 4, tag => let j := (tag / 3 + packedEntry wordAt (7695 + (tag % 3)*3) 3) % 11; packedEntry wordAt (7704 + j*8) 8
  | 5, tag => let j := (tag / 14 + packedEntry wordAt (4898 + (tag % 14)*6) 6) % 54; packedEntry wordAt (4982 + j*11) 11
  | 6, tag => let j := (tag / 15 + packedEntry wordAt (1481 + (tag % 15)*6) 6) % 62; packedEntry wordAt (1571 + j*11) 11
  | 7, tag => let j := (tag / 8 + packedEntry wordAt (53 + (tag % 8)*5) 5) % 31; packedEntry wordAt (93 + j*9) 9
  | _, _ => 0
def candidatesAt : Nat → Nat → Nat → List Nat
  | 5,i,_ => let r := packedEntry wordAt (7167+i*16) 16; readField wordAt (r % 8192) (r / 8192) 5
  | 6,i,_ => let r := packedEntry wordAt (4338+i*16) 16; readField wordAt (r % 8192) (r / 8192) 5
  | 7,i,_ => let r := packedEntry wordAt (1285+i*14) 14; readField wordAt (r % 2048) (r / 2048) 5
  | 8,i,_ => let r := packedEntry wordAt (45+i*8) 8; readField wordAt (r % 64) (r / 64) 5
  | _,_,_ => []
def book : Archive R T (asRow P) (asRow N) := ⟨#[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72], #[(usePool p0), (usePool p1), (usePool p2), (joinPools p3 p4), (usePool p5), (usePool p6), (usePool p7), (joinPools p8 p9), (joinPools p10 p11), (joinPools p12 p13), (joinPools p0 p14), (joinPools p5 p15), (joinPools p0 p16), (usePool p17), (usePool p18), (usePool p19), (usePool p20), (usePool p21), (usePool p22), (usePool p23)], #[⟨a0,a0ok⟩, ⟨a1,a1ok⟩], 7, countAt, rowAt, indexAt, candidatesAt⟩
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
  exact fromClosed c (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 3, 11), (0xffff0000ffff0000, 3, 19)] (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B27

namespace B28
def R : List Sig := vars 31
def T : Sig := 0xeae8e080eae8e080
theorem low : Lower true R T 9 := by
  exact lower_map (ms := [swapRows 67, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B27.low
end B28

namespace B29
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
    (by decide +kernel) (proper_of _ (by decide)) B25.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xf0f00000f0f00000 4 :=
  slice_correct (ms := fixRows 0 20) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B10.low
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
end B29

namespace B30
def R : List Sig := vars 59
def T : Sig := 0xee88aa00aa880000
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B29.low
end B30

namespace B31
def R : List Sig := vars 15
def T : Sig := 0xe8a8e8a8e8a8e8a8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 6, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 6, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B31

namespace B32
def R : List Sig := vars 43
def T : Sig := 0xee88ee88aa88aa88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B31.low
end B32

namespace B33
def R : List Sig := vars 43
def T : Sig := 0xeeaaeeaaee88ee88
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B22.low
end B33

namespace B34
def R : List Sig := vars 11
def T : Sig := 0xffeeffeeffeeffee
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 0, 2), (0xff00ff00ff00ff00, 0, 8)] (by decide +kernel)
end B34

namespace B35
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
    (by decide +kernel) (proper_of _ (by decide)) B11.low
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
    (by decide +kernel) (proper_of _ (by decide)) B10.low
def p3 : Pool R T := prefixPool s3 [(1, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xfefefefefefefefe, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 2 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B34.low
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
end B35

namespace B36
def R : List Sig := vars 29
def T : Sig := 0xfffafaa0fffafaa0
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B35.low
end B36

namespace B37
def R : List Sig := vars 31
def T : Sig := 0xeee8eaa0eee8eaa0
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 0 2) (raw := R)
    (T := T) (xs := [(0xcccccccccccccccc, 12, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B36.low
  have he : (([(0xcccccccccccccccc, 12, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B37

namespace B38
def R : List Sig := vars 15
def T : Sig := 0xeee8eee8eee8eee8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 8 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 1, 9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B38

namespace B39
def R : List Sig := vars 31
def T : Sig := 0xeee8eae8eee8eae8
theorem low : Lower true R T 7 := by
  exact lower_cubes_two (u := true) (j := 4) (r := 10) (s := 26) (L := 5)
    (z0 := 16) (o0 := 0) (z1 := 0) (o1 := 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (proper_of _ (by decide)) (proper_of _ (by decide)) (proper_of _ (by decide))
    (lower_weaken B22.low (by decide))
    (lower_weaken B38.low (by decide))
end B39

namespace B40
def R : List Sig := vars 47
def T : Sig := 0xeee8eee8eae8eae8
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 84]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B39.low
end B40

namespace B41
def R : List Sig := vars 51
def T : Sig := 0xeeeeaaaaaaaa0000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B31.low
end B41

namespace B42
def R : List Sig := vars 51
def T : Sig := 0xeeeeaaaaeeee8888
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 66]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B22.low
end B42

namespace B43
def R : List Sig := vars 15
def T : Sig := 0xeae0eae0eae0eae0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B17.low
end B43

namespace B44
def R : List Sig := vars 23
def T : Sig := 0xeaeae0e0eaeae0e0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 67, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B17.low
end B44

namespace B45
def R : List Sig := vars 15
def T : Sig := 0xeeeaeeeaeeeaeeea
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xff00ff00ff00ff00, 2, 10)] (by decide +kernel)
end B45

namespace B46
def R : List Sig := vars 23
def T : Sig := 0xeeeeeaeaeeeeeaea
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 4, 6), (0xf0f0f0f0f0f0f0f0, 2, 6), (0xffff0000ffff0000, 2, 18)] (by decide +kernel)
end B46

namespace B47
def R : List Sig := vars 25
def T : Sig := 0xffaaaa00ffaaaa00
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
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
    (by decide +kernel) (proper_of _ (by decide)) B47.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
def w5 := combineObserved 3 w0 w1
def v0 : Closed T 5 := closeState (raw := R) properPN 5 [w5, w0, w2, w3, w4]
  (fun _ => ([(usePool p0)], [])) (by decide +kernel)
theorem s1 : Slice true R T 0xffff0000ffff 4 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B43.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xff00ff00ff00ff 4 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B44.low
def p2 : Pool R T := prefixPool s2 [(2, 0xffaaffaaffaaffaa, 0xffff0000ffff0000)] (by decide +kernel)
theorem s3 : Slice true R T 0xff00ff00ff00ff00 3 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B46.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
def w6 := combineObserved 1 w0 w3
def v1 : Closed T 5 := closeState (raw := R) properPN 5 [w0, w1, w2, w3, w6, w4]
  (fun _ => ([(usePool p1), (joinPools p2 p3)], [])) (by decide +kernel)
def p4 : Pool R T := prefixPool s1 [(3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
theorem s4 : Slice true R T 0xffff0000ffff0000 3 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B45.low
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
def R : List Sig := vars 31
def T : Sig := 0xeeeaeee8eeeaeee8
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 24 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 1, 17)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 1, 17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B50

namespace B51
def R : List Sig := vars 59
def T : Sig := 0xeeeeeeaaeeeeee88
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 84, swapRows 66]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B50.low
end B51

namespace B52
def R : List Sig := vars 15
def T : Sig := 0xe888e888e888e888
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 5, 13)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B52

namespace B53
def R : List Sig := vars 57
def T : Sig := 0xffaaaa00aaaa0000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 82, swapRows 65]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B52.low
end B53

namespace B54
def R : List Sig := vars 60
def T : Sig := 0xfff0f000f0f0f000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 65, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B31.low
end B54

namespace B55
def R : List Sig := vars 44
def T : Sig := 0xfff0fff0f000f000
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49, swapRows 80]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B55

namespace B56
def R : List Sig := vars 60
def T : Sig := 0xfff0fff0fff0f000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 33, swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B38.low
end B56

namespace B57
def R : List Sig := vars 31
def T : Sig := 0xfee8eae8fee8eae8
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 0 16) (raw := R)
    (T := T) (xs := [(0xffff0000ffff0000, 10, 26)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B35.low
  have he : (([(0xffff0000ffff0000, 10, 26)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B57

namespace B58
def R : List Sig := vars 61
def T : Sig := 0xfffafaa0fafaf0a0
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 84, swapRows 65, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B57.low
end B58

namespace B59
def R : List Sig := vars 19
def T : Sig := 0xeeee8888eeee8888
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B59

namespace B60
def R : List Sig := vars 31
def T : Sig := 0xfeeefae8feeefae8
def P : Nat → Bits
  | 0 => ((0x3f3f8f3fcfc0c63c : BitVec 64) ++ (0x7ec77f631985233f : BitVec 64))
  | 1 => ((0xcfc7f031f1ef07c7 : BitVec 64) ++ (0x8f7877bc069ad2d1 : BitVec 64))
  | 2 => ((0xf007ffc1fe1ff807 : BitVec 64) ++ (0xf07f87c0e7631ce2 : BitVec 64))
  | 3 => ((0x7fffe0017fff8 : BitVec 64) ++ (0x7ff800f87c1f04 : BitVec 64))
  | 4 => ((0xfff800000027ffff : BitVec 64) ++ (0xff80001f007fe008 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x800000380008 : BitVec 64) ++ (0x120111000000000f : BitVec 64))
  | 1 => ((0x8209024282010240 : BitVec 64) ++ (0x844822042a885250 : BitVec 64))
  | 2 => ((0x452240500424805 : BitVec 64) ++ (0x20120409452304a0 : BitVec 64))
  | 3 => ((0xaaa44a2094859690 : BitVec 64) ++ (0x644016badc1b00 : BitVec 64))
  | 4 => ((0x2c006ca92906e526 : BitVec 64) ++ (0x4800001bd577a000 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0x333300003333 4 :=
  slice_correct (ms := fixRows 18 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B11.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xf000f000f000f 4 :=
  slice_correct (ms := fixRows 12 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B59.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xff000000ff 4 :=
  slice_correct (ms := fixRows 24 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
def v0 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2)] #[] ((((((0x20642a : Nat) <<< 64) ||| 0x22222a21006a2289) >>> (((h / 15 + (((0x14002890a2 : Nat) >>> ((h % 15) * 3)) &&& 7)) % 45) * 2)) &&& 3))) (by decide +kernel)
theorem low : Lower true R T 7 :=
  fromClosed v0 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 1, 9), (0xffff0000ffff0000, 1, 17)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B60

namespace B61
def R : List Sig := vars 62
def T : Sig := 0xfffcfff0fffcf0c0
theorem low : Lower true R T 7 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 65, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B60.low
end B61

namespace B62
def R : List Sig := vars 49
def T : Sig := 0xffffaaaaaaaa0000
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66, swapRows 81]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B62

namespace B63
def R : List Sig := vars 63
def T : Sig := 0xeee8eaa0eae8e080
def P : Nat → Bits
  | 0 => ((0xffc1fff83fdff8fc : BitVec 64) ++ (0x3d63e3ff9f8fc78f : BitVec 64))
  | 1 => ((0xffe0fffc1e0077f : BitVec 64) ++ (0xde9cfdc66c73f9f1 : BitVec 64))
  | 2 => ((0xffff1ffffc1c783 : BitVec 64) ++ (0xff1f1e07f07c7f8f : BitVec 64))
  | 3 => ((0xf00001fffe3e3803 : BitVec 64) ++ (0xe3e01ff87f807e72 : BitVec 64))
  | 4 => ((0xfffffe0000203ffc : BitVec 64) ++ (0x3ffe0007fff8074 : BitVec 64))
  | 5 => ((0x3fc000 : BitVec 64) ++ (0x3ffffff80000078 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x12c01258025768b4 : BitVec 64) ++ (0x6c2160da8585c28f : BitVec 64))
  | 1 => ((0x54204a8408edf5f : BitVec 64) ++ (0xfc0cadc62c32d9f0 : BitVec 64))
  | 2 => ((0x89b5a136b5208201 : BitVec 64) ++ (0x1316160550582d0f : BitVec 64))
  | 3 => ((0xa01081c7382a190e : BitVec 64) ++ (0xe7c01b687e807630 : BitVec 64))
  | 4 => ((0xce39c802103135e8 : BitVec 64) ++ (0x83fbc0007b6f0050 : BitVec 64))
  | 5 => ((0x210004203de6f3 : BitVec 64) ++ (0x1bffffb780000060 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 63 P N 0
def w1 := inputObserved 63 P N 1
def w2 := inputObserved 63 P N 2
def w3 := inputObserved 63 P N 3
def w4 := inputObserved 63 P N 4
def w5 := inputObserved 63 P N 5
theorem s0 : Slice true R T 0xcccccccccccccccc 8 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B58.low
def p0 : Pool R T := prefixPool s0 [(1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s1 : Slice true R T 0x5555555555555555 6 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B8.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xf0f0f0f0f0f0f0f 7 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B30.low
def p2 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p3 : Pool R T := prefixPool s0 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s3 : Slice true R T 0xf0f0f0f0f0f0f0f0 6 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B51.low
def p4 : Pool R T := prefixPool s3 [] (by decide +kernel)
theorem s4 : Slice true R T 0xaaaaaaaaaaaaaaaa 7 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B61.low
def p5 : Pool R T := prefixPool s4 [(1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p6 : Pool R T := prefixPool s0 [] (by decide +kernel)
def p7 : Pool R T := prefixPool s4 [] (by decide +kernel)
theorem s5 : Slice true R T 0xff00ff00ff00ff 8 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B14.low
def p8 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s6 : Slice true R T 0xffff0000ffff 8 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B20.low
def p9 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s7 : Slice true R T 0xffffffff 9 :=
  slice_correct (ms := fixRows 32 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B28.low
def p10 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s8 : Slice true R T 0xf0f00000f0f0 5 :=
  slice_correct (ms := fixRows 16 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B33.low
def p11 : Pool R T := prefixPool s8 [] (by decide +kernel)
def p12 : Pool R T := prefixPool s5 [] (by decide +kernel)
theorem s9 : Slice true R T 0xff00ff00ff00ff00 7 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B49.low
def p13 : Pool R T := prefixPool s9 [] (by decide +kernel)
def p14 : Pool R T := prefixPool s6 [] (by decide +kernel)
theorem s10 : Slice true R T 0xffff0000ffff0000 7 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B40.low
def p15 : Pool R T := prefixPool s10 [] (by decide +kernel)
def p16 : Pool R T := prefixPool s7 [] (by decide +kernel)
theorem s11 : Slice true R T 0xf000f000f000f0 5 :=
  slice_correct (ms := fixRows 8 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B42.low
def p17 : Pool R T := prefixPool s11 [] (by decide +kernel)
def w6 := combineObserved 0 w0 w1
def w7 := combineObserved 1 w6 w2
def v0 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w7, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2), (usePool p3), (usePool p4), (usePool p5), (usePool p6), (usePool p7), (usePool p8), (usePool p9), (usePool p10), (usePool p11), (usePool p12), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((((((((((((((0x92360a89 : Nat) <<< 64) ||| 0x42c0051000001) <<< 64) ||| 0x4c401090294e0294) <<< 64) ||| 0xd2bc0050046001e0) <<< 64) ||| 0x5006523144700c00) <<< 64) ||| 0x14a020000012050) <<< 64) ||| 0x202844000a0226) <<< 64) ||| 0x8009418002212) <<< 64) ||| 0xa41c8152800504ca) >>> (((h / 35 + (((((((0x49584a1008 : Nat) <<< 64) ||| 0x281106e0088000c6) <<< 64) ||| 0x1a5ac6000300038) >>> ((h % 35) * 5)) &&& 31)) % 109) * 5)) &&& 31))) (by decide +kernel)
def p18 : Pool R T := prefixPool s2 [] (by decide +kernel)
theorem s12 : Slice true R T 0x3333333333333333 6 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B6.low
def p19 : Pool R T := prefixPool s12 [] (by decide +kernel)
def p20 : Pool R T := prefixPool s0 [(1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p21 : Pool R T := prefixPool s0 [(1, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (1, 0x8888888888888888, 0xffff0000ffff0000)] (by decide +kernel)
theorem s13 : Slice true R T 0x333300003333 5 :=
  slice_correct (ms := fixRows 18 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B3.low
def p22 : Pool R T := prefixPool s13 [] (by decide +kernel)
def p23 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p24 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p25 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p26 : Pool R T := prefixPool s10 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p27 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def v1 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w7, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p5), (usePool p1), (usePool p2), (usePool p4), (usePool p18), (usePool p8), (joinPools p19 p20), (usePool p9), (joinPools p19 p21), (usePool p10), (usePool p6), (usePool p7), (usePool p22), (usePool p23), (usePool p24), (usePool p25), (usePool p26), (usePool p27)] #[] ((((((((((((0x286a0 : Nat) <<< 64) ||| 0x44003b16040c4233) <<< 64) ||| 0x5200004250e4a902) <<< 64) ||| 0x604440129e103d6) <<< 64) ||| 0x6a9047000028164) >>> (((h / 18 + (((((0x287b000c018 : Nat) <<< 64) ||| 0x4040a81181308006) >>> ((h % 18) * 6)) &&& 63)) % 55) * 5)) &&& 31))) (by decide +kernel)
def p28 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (3, 0x808080808080808, 0xcccccccccccccccc)] (by decide +kernel)
theorem s14 : Slice true R T 0xcccccccc00000000 7 :=
  slice_correct (ms := fixRows 0 34) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B36.low
def p29 : Pool R T := prefixPool s14 [(2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p30 : Pool R T := prefixPool s0 [(2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p31 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p32 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p33 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p34 : Pool R T := prefixPool s4 [(2, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p35 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w8 := combineObserved 2 w6 w2
def v2 : Closed T 8 := closeState (raw := R) properPN 8 [w8, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p1), (joinPools p28 p29), (usePool p30), (usePool p12), (usePool p31), (usePool p13), (usePool p14), (usePool p32), (usePool p15), (usePool p16), (usePool p33), (usePool p2), (usePool p34), (usePool p35), (usePool p17)] #[] ((((((((((((((((0x3 : Nat) <<< 64) ||| 0xbc2b10355eb806b) <<< 64) ||| 0xb53d6b0b0553133b) <<< 64) ||| 0x88589cbb00b0a53b) <<< 64) ||| 0xbba80b1030300b9) <<< 64) ||| 0x3db70380bf00b33) <<< 64) ||| 0xc0bdbd331084b35) >>> (((h / 31 + (((((((0x7000290 : Nat) <<< 64) ||| 0x80a5304610bc1) <<< 64) ||| 0xc30c270808509002) >>> ((h % 31) * 5)) &&& 31)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p36 : Pool R T := prefixPool s0 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p37 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p38 : Pool R T := prefixPool s4 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p39 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p40 : Pool R T := prefixPool s0 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p41 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p42 : Pool R T := prefixPool s0 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (1, 0x8888888888888888, 0xffff0000ffff0000)] (by decide +kernel)
def w9 := combineObserved 3 w6 w2
def v3 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p2), (usePool p0), (usePool p6), (usePool p7), (usePool p36), (usePool p23), (usePool p24), (usePool p25), (usePool p26), (usePool p27), (usePool p37), (usePool p38), (usePool p18), (usePool p1), (usePool p39), (joinPools p19 p40), (usePool p41), (joinPools p19 p42), (usePool p22)] #[] ((((((((((((0x435bc817 : Nat) <<< 64) ||| 0x18ab2b401014ae00) <<< 64) ||| 0x4280ca632b9607a8) <<< 64) ||| 0x1129540038503a12) <<< 64) ||| 0xc0240d038a61ae2b) >>> (((h / 18 + (((((0x5870c0 : Nat) <<< 64) ||| 0x74c800000100020) >>> ((h % 18) * 5)) &&& 31)) % 59) * 5)) &&& 31))) (by decide +kernel)
def p43 : Pool R T := prefixPool s0 [(1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p44 : Pool R T := prefixPool s4 [(1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p45 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p46 : Pool R T := prefixPool s0 [(1, 0x8888888888888888, 0xff00ff00ff00ff00), (1, 0x8888888888888888, 0xffff0000ffff0000)] (by decide +kernel)
def p47 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p48 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf0f0f0f0f0f0f0f0, 0xff88ff88ff88ff88)] (by decide +kernel)
def w10 := combineObserved 1 w6 w3
def v4 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w3, w10, w4, w5]
  (fun h => chooseRoute #[(usePool p43), (usePool p44), (usePool p1), (joinPools p19 p20), (joinPools p19 p40), (usePool p23), (usePool p13), (usePool p24), (usePool p12), (usePool p45), (joinPools p19 p46), (usePool p47), (usePool p6), (usePool p2), (joinPools p48 p24), (usePool p25), (usePool p26), (usePool p27)] #[] ((((((((((((0x5b005100e91 : Nat) <<< 64) ||| 0x4e530cac380ab7a) <<< 64) ||| 0x1672360000160635) <<< 64) ||| 0xc0000b1104a5014e) <<< 64) ||| 0xf8152c5800502d40) >>> (((h / 20 + (((((0xf16a0014403c : Nat) <<< 64) ||| 0x200640528008f010) >>> ((h % 20) * 6)) &&& 63)) % 60) * 5)) &&& 31))) (by decide +kernel)
def p49 : Pool R T := prefixPool s0 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p50 : Pool R T := prefixPool s4 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p51 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p52 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p53 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p54 : Pool R T := prefixPool s10 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p55 : Pool R T := prefixPool s7 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p56 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p57 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p58 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p59 : Pool R T := prefixPool s14 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s15 : Slice true R T 0xffffffff00000000 8 :=
  slice_correct (ms := fixRows 0 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B37.low
def p60 : Pool R T := prefixPool s15 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def w11 := combineObserved 1 w2 w3
def v5 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w3, w11, w4, w5]
  (fun h => chooseRoute #[(usePool p49), (usePool p50), (usePool p18), (usePool p4), (usePool p12), (usePool p13), (usePool p24), (usePool p23), (joinPools p51 p24), (joinPools p52 p24), (usePool p53), (usePool p54), (usePool p55), (usePool p56), (joinPools p57 p24), (usePool p7), (joinPools p58 p59), (usePool p6), (usePool p2), (usePool p25), (usePool p26), (usePool p27), (usePool p60), (usePool p59)] #[] ((((((((((((((0xe002dc0024cf : Nat) <<< 64) ||| 0x445e05022ea80208) <<< 64) ||| 0x2ad38ad419eef01) <<< 64) ||| 0x4a7054e501a47291) <<< 64) ||| 0x2340f4694665a88) <<< 64) ||| 0x690c63b13304c0c) >>> (((h / 25 + (((((((0xc010 : Nat) <<< 64) ||| 0xc083504118418030) <<< 64) ||| 0x160204a0c00451c0) >>> ((h % 25) * 6)) &&& 63)) % 74) * 5)) &&& 31))) (by decide +kernel)
def p61 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf000f000f000f0, 0x8888888888888888)] (by decide +kernel)
def p62 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf000f000f000f0, 0x8888888888888888)] (by decide +kernel)
def p63 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p64 : Pool R T := prefixPool s0 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p65 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p66 : Pool R T := prefixPool s4 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p67 : Pool R T := prefixPool s6 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p68 : Pool R T := prefixPool s10 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p69 : Pool R T := prefixPool s7 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w12 := combineObserved 2 w2 w3
def v6 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p2), (joinPools p61 p24), (joinPools p62 p24), (usePool p7), (joinPools p63 p24), (usePool p64), (usePool p6), (usePool p23), (usePool p25), (usePool p26), (usePool p27), (usePool p65), (usePool p66), (usePool p12), (usePool p67), (usePool p68), (usePool p69)] #[] ((((((((((((0x720610 : Nat) <<< 64) ||| 0xa00c41188145eb40) <<< 64) ||| 0x5ea0254131811018) <<< 64) ||| 0xcc015a10a0013818) <<< 64) ||| 0x90000622c0384047) >>> (((h / 19 + (((((0x840942 : Nat) <<< 64) ||| 0x919baa2040800646) >>> ((h % 19) * 5)) &&& 31)) % 56) * 5)) &&& 31))) (by decide +kernel)
def p70 : Pool R T := prefixPool s0 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p71 : Pool R T := prefixPool s4 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p72 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p73 : Pool R T := prefixPool s9 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p74 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p75 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p76 : Pool R T := prefixPool s7 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p77 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p78 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p79 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p80 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p81 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0)] (by decide +kernel)
def w13 := combineObserved 1 w2 w4
def v7 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w3, w4, w13, w5]
  (fun h => chooseRoute #[(usePool p70), (usePool p71), (usePool p18), (usePool p4), (usePool p22), (usePool p72), (usePool p73), (usePool p14), (usePool p15), (usePool p26), (usePool p25), (joinPools p74 p26), (joinPools p75 p26), (usePool p76), (usePool p77), (joinPools p78 p26), (joinPools p79 p26), (joinPools p80 p26), (usePool p6), (usePool p23), (joinPools p81 p26), (usePool p27)] #[] ((((((((((((((0x8382a24252004067 : Nat) <<< 64) ||| 0x5254c08d2a502537) <<< 64) ||| 0x487000a1b5d552) <<< 64) ||| 0x9326900038149000) <<< 64) ||| 0xa8619f45812b5080) <<< 64) ||| 0x6700000448001408) >>> (((h / 24 + (((((0x64c21275c008d6 : Nat) <<< 64) ||| 0x410820004c210000) >>> ((h % 24) * 5)) &&& 31)) % 77) * 5)) &&& 31))) (by decide +kernel)
def p82 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f00000f0f0, 0x8888888888888888)] (by decide +kernel)
def p83 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf0f00000f0f0, 0x8888888888888888)] (by decide +kernel)
def p84 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p85 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p86 : Pool R T := prefixPool s0 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p87 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f00000f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p88 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p89 : Pool R T := prefixPool s4 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p90 : Pool R T := prefixPool s5 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p91 : Pool R T := prefixPool s9 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p92 : Pool R T := prefixPool s7 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def w14 := combineObserved 2 w2 w4
def v8 : Closed T 8 := closeState (raw := R) properPN 8 [w14, w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p26), (joinPools p82 p26), (joinPools p83 p26), (joinPools p84 p26), (joinPools p85 p26), (usePool p86), (usePool p6), (usePool p25), (usePool p23), (joinPools p87 p26), (usePool p27), (usePool p88), (usePool p89), (usePool p18), (usePool p11), (usePool p22), (usePool p2), (usePool p90), (usePool p91), (usePool p14), (usePool p92)] #[] ((((((((((((0x824c0021836 : Nat) <<< 64) ||| 0x812aa2299869543) <<< 64) ||| 0x808305f40802120d) <<< 64) ||| 0xca018d22cc060c56) <<< 64) ||| 0x7588c0435c6004ec) >>> (((h / 20 + (((((0xe652d2a4e : Nat) <<< 64) ||| 0xe00184a010600408) >>> ((h % 20) * 5)) &&& 31)) % 61) * 5)) &&& 31))) (by decide +kernel)
def p93 : Pool R T := prefixPool s0 [(1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p94 : Pool R T := prefixPool s4 [(1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p95 : Pool R T := prefixPool s2 [(1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p96 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xffffff00ffffff00)] (by decide +kernel)
def p97 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xffffff00ffffff00)] (by decide +kernel)
def p98 : Pool R T := prefixPool s7 [(1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p99 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p100 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p101 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p102 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xffffff00ffffff00)] (by decide +kernel)
def p103 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def p104 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def w15 := combineObserved 1 w3 w4
def v9 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w2, w3, w4, w15, w5]
  (fun h => chooseRoute #[(usePool p93), (usePool p94), (usePool p95), (usePool p17), (usePool p12), (usePool p13), (usePool p24), (usePool p23), (usePool p14), (usePool p25), (joinPools p96 p26), (usePool p26), (usePool p15), (joinPools p97 p26), (usePool p98), (usePool p99), (joinPools p100 p26), (joinPools p101 p26), (joinPools p102 p26), (usePool p6), (joinPools p103 p26), (joinPools p104 p26), (usePool p27)] #[] ((((((((((((((0xb5cc07 : Nat) <<< 64) ||| 0x7000f03d605c9208) <<< 64) ||| 0xadab01ec34366738) <<< 64) ||| 0x82099c6722e85019) <<< 64) ||| 0x8060129211153ad4) <<< 64) ||| 0xa4b000380027c1cc) >>> (((h / 23 + (((((((0x2a0 : Nat) <<< 64) ||| 0x8031208178904200) <<< 64) ||| 0xc13022440c30c6) >>> ((h % 23) * 6)) &&& 63)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p105 : Pool R T := prefixPool s0 [(1, 0x4444444444444444, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p106 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x4444444444444444, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p107 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x4444444444444444, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p108 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x4444444444444444, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p109 : Pool R T := prefixPool s2 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def w16 := combineObserved 3 w0 w1
def w17 := combineObserved 1 w16 w2
def v10 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w17, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p105), (usePool p7), (usePool p35), (usePool p6), (usePool p106), (usePool p107), (usePool p108), (usePool p30), (usePool p4), (usePool p0), (usePool p109), (usePool p12), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((((((((((((((0x1 : Nat) <<< 64) ||| 0x8c02000910160018) <<< 64) ||| 0x8305c0404c6314c) <<< 64) ||| 0x10148a2186001001) <<< 64) ||| 0x78460340640a1404) <<< 64) ||| 0x19a1018c13196720) <<< 64) ||| 0x4cc30000000c5019) <<< 64) ||| 0x83000c0405c4280a) <<< 64) ||| 0x8310cd28021020af) >>> (((h / 35 + (((((((((0x7216 : Nat) <<< 64) ||| 0x1d6a7863c41800) <<< 64) ||| 0x4048104118108510) <<< 64) ||| 0x60000410c0257200) >>> ((h % 35) * 6)) &&& 63)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p110 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p111 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x4444444444444444, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p112 : Pool R T := prefixPool s9 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p113 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p114 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p115 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p116 : Pool R T := prefixPool s10 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p117 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p118 : Pool R T := prefixPool s15 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def v11 : Closed T 8 := closeState (raw := R) properPN 8 [w16, w0, w1, w2, w3, w11, w4, w5]
  (fun h => chooseRoute #[(usePool p49), (usePool p50), (usePool p23), (usePool p4), (usePool p18), (usePool p12), (usePool p110), (usePool p7), (usePool p13), (joinPools p111 p112), (usePool p112), (usePool p53), (usePool p54), (usePool p55), (usePool p113), (joinPools p114 p112), (usePool p6), (usePool p109), (usePool p64), (usePool p115), (usePool p116), (usePool p117), (usePool p118), (usePool p59)] #[] ((((((((((((((0x2e109c20 : Nat) <<< 64) ||| 0x2baa0945b009a670) <<< 64) ||| 0x50e1688a7518c174) <<< 64) ||| 0x8e0d40658027004) <<< 64) ||| 0xd478c093980b0014) <<< 64) ||| 0xa03113b55c061cc8) >>> (((h / 23 + (((((0x1fd4135442048 : Nat) <<< 64) ||| 0xc9841c0810d000eb) >>> ((h % 23) * 5)) &&& 31)) % 70) * 5)) &&& 31))) (by decide +kernel)
def p119 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf000f000f000f0, 0x4444444444444444)] (by decide +kernel)
def p120 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v12 : Closed T 8 := closeState (raw := R) properPN 8 [w12, w16, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p7), (usePool p66), (joinPools p119 p112), (usePool p109), (usePool p18), (usePool p64), (usePool p6), (usePool p110), (usePool p49), (usePool p115), (usePool p116), (usePool p117), (usePool p120), (usePool p23), (usePool p12), (usePool p67), (usePool p68), (usePool p69)] #[] ((((((((((((0x1cc280b13ac013 : Nat) <<< 64) ||| 0x118081c01500c760) <<< 64) ||| 0xa049ca108c64296) <<< 64) ||| 0x10844773da80800) <<< 64) ||| 0x10280302c8c39d2f) >>> (((h / 20 + (((((0x1040d0800 : Nat) <<< 64) ||| 0x1d80ab0204221806) >>> ((h % 20) * 5)) &&& 31)) % 62) * 5)) &&& 31))) (by decide +kernel)
def p121 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x4444444444444444, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p122 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x4444444444444444, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p123 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p124 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p125 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p126 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p127 : Pool R T := prefixPool s14 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p128 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p129 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0)] (by decide +kernel)
def v13 : Closed T 8 := closeState (raw := R) properPN 8 [w16, w0, w1, w2, w3, w4, w13, w5]
  (fun h => chooseRoute #[(usePool p70), (usePool p71), (usePool p25), (usePool p4), (usePool p18), (usePool p72), (usePool p73), (usePool p14), (usePool p115), (joinPools p121 p116), (usePool p116), (usePool p15), (joinPools p122 p116), (usePool p76), (usePool p123), (joinPools p124 p116), (joinPools p125 p116), (joinPools p126 p127), (joinPools p128 p116), (usePool p6), (usePool p110), (joinPools p129 p116), (usePool p86), (usePool p117)] #[] ((((((((((((((0x64d0aa80e1 : Nat) <<< 64) ||| 0x5a6d4a802838002) <<< 64) ||| 0x1d230031bdd6b0b) <<< 64) ||| 0xa8a52d0a2b68b40d) <<< 64) ||| 0xa9a02003c070390) <<< 64) ||| 0xa014080000c0254a) >>> (((h / 22 + (((((((0x5 : Nat) <<< 64) ||| 0x1e0017c414575416) <<< 64) ||| 0xb08204e282700000) >>> ((h % 22) * 6)) &&& 63)) % 73) * 5)) &&& 31))) (by decide +kernel)
def p130 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f00000f0f0, 0x4444444444444444)] (by decide +kernel)
def p131 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf0f00000f0f0, 0x4444444444444444)] (by decide +kernel)
def p132 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p133 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p134 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf0f00000f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p135 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p136 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p137 : Pool R T := prefixPool s14 [(2, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def v14 : Closed T 8 := closeState (raw := R) properPN 8 [w14, w16, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p116), (joinPools p130 p116), (joinPools p131 p116), (joinPools p132 p116), (joinPools p133 p116), (usePool p86), (usePool p6), (usePool p115), (usePool p110), (joinPools p134 p116), (usePool p70), (usePool p117), (usePool p135), (usePool p89), (usePool p25), (usePool p109), (usePool p18), (usePool p90), (usePool p91), (usePool p14), (usePool p92), (joinPools p136 p137)] #[] ((((((((((((((0x3561 : Nat) <<< 64) ||| 0x44000020c2086c69) <<< 64) ||| 0x3aa0680ad7a0c004) <<< 64) ||| 0x583484144040034c) <<< 64) ||| 0x320552e000000a8c) <<< 64) ||| 0xea100743062000e1) >>> (((h / 20 + (((((0x490c03504 : Nat) <<< 64) ||| 0x980e100c23388a1) >>> ((h % 20) * 5)) &&& 31)) % 67) * 5)) &&& 31))) (by decide +kernel)
def p138 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x4444444444444444, 0xffffff00ffffff00)] (by decide +kernel)
def p139 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x4444444444444444, 0xffffff00ffffff00)] (by decide +kernel)
def p140 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p141 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p142 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p143 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def p144 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def v15 : Closed T 8 := closeState (raw := R) properPN 8 [w16, w0, w1, w2, w3, w4, w15, w5]
  (fun h => chooseRoute #[(usePool p93), (usePool p94), (usePool p17), (usePool p95), (usePool p12), (usePool p110), (usePool p14), (usePool p115), (joinPools p138 p116), (usePool p116), (usePool p15), (joinPools p139 p116), (usePool p98), (usePool p140), (joinPools p141 p116), (joinPools p142 p116), (usePool p6), (usePool p112), (joinPools p143 p116), (joinPools p144 p116), (usePool p117)] #[] ((((((((((((0xa483001206c0944 : Nat) <<< 64) ||| 0x30aa298004c8054a) <<< 64) ||| 0x8e00001401660034) <<< 64) ||| 0xe9039a059d416352) <<< 64) ||| 0x879526894a24aca1) >>> (((h / 21 + (((((0x2d961803d220000 : Nat) <<< 64) ||| 0x1306001600184208) >>> ((h % 21) * 6)) &&& 63)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p145 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p146 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p147 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p148 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
theorem s16 : Slice true R T 0x4444444444444444 5 :=
  slice_correct (ms := fixRows 1 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B54.low
def p149 : Pool R T := prefixPool s16 [] (by decide +kernel)
theorem s17 : Slice true R T 0xf000f000f000f00 5 :=
  slice_correct (ms := fixRows 4 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B41.low
def p150 : Pool R T := prefixPool s17 [] (by decide +kernel)
def w18 := combineObserved 2 w0 w2
def v16 : Closed T 8 := closeState (raw := R) properPN 8 [w18, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p7), (usePool p4), (usePool p35), (usePool p6), (usePool p145), (usePool p30), (usePool p0), (usePool p12), (usePool p146), (usePool p13), (usePool p14), (usePool p147), (usePool p15), (usePool p16), (usePool p148), (usePool p149), (usePool p150)] #[] ((((((((((((((((((0x2c201010c024 : Nat) <<< 64) ||| 0xa00b00f084af7bd2) <<< 64) ||| 0x22b9ee0bca363ca6) <<< 64) ||| 0x12f13421004101) <<< 64) ||| 0x1caf4a5257a5ef78) <<< 64) ||| 0xc6bd0a791e5004) <<< 64) ||| 0x9811e0005ec8800) <<< 64) ||| 0x784a1108005a8ac) >>> (((h / 33 + (((((((((0x4 : Nat) <<< 64) ||| 0x48002314018000d0) <<< 64) ||| 0x420410450591403c) <<< 64) ||| 0x1042024013c0003) >>> ((h % 33) * 6)) &&& 63)) % 100) * 5)) &&& 31))) (by decide +kernel)
def p151 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p152 : Pool R T := prefixPool s4 [(3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p153 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p154 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p155 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p156 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p157 : Pool R T := prefixPool s14 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p158 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p159 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc), (2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def w19 := combineObserved 0 w0 w2
def w20 := combineObserved 3 w19 w1
def v17 : Closed T 8 := closeState (raw := R) properPN 8 [w20, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p1), (usePool p6), (usePool p151), (usePool p18), (usePool p7), (usePool p152), (usePool p12), (usePool p153), (usePool p13), (usePool p19), (usePool p14), (usePool p154), (usePool p15), (usePool p16), (usePool p155), (joinPools p156 p157), (joinPools p158 p157), (joinPools p159 p157), (usePool p150)] #[] ((((((((((((((((((((0x26000601a : Nat) <<< 64) ||| 0x80c7b803009e02bc) <<< 64) ||| 0x236a06a1818f78c8) <<< 64) ||| 0xf001e81984c1a46f) <<< 64) ||| 0x83c0023106190604) <<< 64) ||| 0x1ef6a9e810d8863) <<< 64) ||| 0x1e820c731ac0e13c) <<< 64) ||| 0x71311e37bd0a2196) <<< 64) ||| 0xf19c2900c27911e3) >>> (((h / 37 + (((((((0x330019915050bc : Nat) <<< 64) ||| 0x484c3394e01290) <<< 64) ||| 0x1751201c001000) >>> ((h % 37) * 5)) &&& 31)) % 110) * 5)) &&& 31))) (by decide +kernel)
theorem s18 : Slice true R T 0x2222222222222222 5 :=
  slice_correct (ms := fixRows 2 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B56.low
def p160 : Pool R T := prefixPool s18 [] (by decide +kernel)
def p161 : Pool R T := prefixPool s4 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p162 : Pool R T := prefixPool s0 [(3, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p163 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p164 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p165 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p166 : Pool R T := prefixPool s1 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w21 := combineObserved 2 w1 w2
def v18 : Closed T 8 := closeState (raw := R) properPN 8 [w21, w19, w0, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p160), (usePool p18), (usePool p4), (usePool p7), (usePool p161), (usePool p162), (usePool p151), (usePool p163), (usePool p164), (usePool p165), (usePool p6), (usePool p166), (usePool p150)] #[] ((((((((((((((0x16616909 : Nat) <<< 64) ||| 0x41997670099227a) <<< 64) ||| 0x19699869b1469160) <<< 64) ||| 0x880000697a200088) <<< 64) ||| 0x67919c3469867) <<< 64) ||| 0x99507069428996b3) >>> (((h / 29 + (((((((0x4308 : Nat) <<< 64) ||| 0xc230421100a72846) <<< 64) ||| 0x902e63914a300420) >>> ((h % 29) * 5)) &&& 31)) % 88) * 4)) &&& 15))) (by decide +kernel)
def p167 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xfafafafafafafafa)] (by decide +kernel)
def p168 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xfafafafafafafafa)] (by decide +kernel)
def p169 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xfafafafafafafafa)] (by decide +kernel)
def p170 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xfafafafafafafafa), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p171 : Pool R T := prefixPool s14 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p172 : Pool R T := prefixPool s2 [(0, 0xcccccccccccccccc, 0xfafafafafafafafa)] (by decide +kernel)
def w22 := combineObserved 1 w0 w2
def w23 := combineObserved 0 w1 w22
def v19 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w23, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p0), (usePool p3), (usePool p7), (usePool p167), (usePool p168), (usePool p169), (usePool p4), (usePool p12), (usePool p13), (usePool p19), (usePool p14), (usePool p15), (usePool p16), (joinPools p170 p171), (usePool p172), (usePool p22)] #[] ((((((((((((((((((((0xd280c42882010 : Nat) <<< 64) ||| 0x206004a0008c6380) <<< 64) ||| 0x6250cc67a4c3488c) <<< 64) ||| 0x7108a01888650806) <<< 64) ||| 0x308c210000001805) <<< 64) ||| 0x19c432cc81980008) <<< 64) ||| 0xa61204521042388) <<< 64) ||| 0xe61186021863008a) <<< 64) ||| 0x2334c46106518de7) >>> (((h / 37 + (((((((0x3a84013c604d1 : Nat) <<< 64) ||| 0x4008100b0000100b) <<< 64) ||| 0x30ac952e0041802b) >>> ((h % 37) * 5)) &&& 31)) % 114) * 5)) &&& 31))) (by decide +kernel)
def p173 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p174 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p175 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p176 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xffffff00ffffff00)] (by decide +kernel)
def p177 : Pool R T := prefixPool s9 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p178 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p179 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p180 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def p181 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def p182 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xfafafafafafafafa, 0xffffff00ffffff00)] (by decide +kernel)
def p183 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xfafafafafafafafa, 0xffffff00ffffff00)] (by decide +kernel)
def p184 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p185 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v20 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w22, w3, w4, w15, w5]
  (fun h => chooseRoute #[(usePool p94), (usePool p95), (joinPools p173 p174), (usePool p174), (joinPools p175 p174), (usePool p22), (usePool p93), (joinPools p176 p174), (usePool p3), (usePool p150), (usePool p177), (usePool p178), (usePool p179), (joinPools p180 p174), (joinPools p181 p174), (usePool p12), (usePool p14), (joinPools p182 p174), (usePool p15), (joinPools p183 p174), (usePool p98), (usePool p184), (usePool p185)] #[] ((((((((((((((0x480c18240 : Nat) <<< 64) ||| 0xb56601811a822ca) <<< 64) ||| 0xc20303c15590a372) <<< 64) ||| 0x6437c8001a96814c) <<< 64) ||| 0x9d40b5818858c6) <<< 64) ||| 0x7b0294b006360000) >>> (((h / 20 + (((((0x1f8414004 : Nat) <<< 64) ||| 0x10002b0000348980) >>> ((h % 20) * 5)) &&& 31)) % 71) * 5)) &&& 31))) (by decide +kernel)
def p186 : Pool R T := prefixPool s2 [(3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)] (by decide +kernel)
def p187 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p188 : Pool R T := prefixPool s14 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p189 : Pool R T := prefixPool s4 [(3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)] (by decide +kernel)
def p190 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)] (by decide +kernel)
def p191 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)] (by decide +kernel)
def p192 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)] (by decide +kernel)
def p193 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p194 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def w24 := combineObserved 3 w18 w1
def v21 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w24, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p151), (usePool p186), (usePool p6), (usePool p35), (joinPools p187 p188), (usePool p189), (usePool p4), (usePool p190), (usePool p1), (usePool p191), (usePool p192), (joinPools p28 p29), (usePool p30), (usePool p105), (usePool p0), (usePool p12), (usePool p13), (usePool p19), (usePool p14), (usePool p15), (usePool p16), (joinPools p193 p188), (joinPools p194 p188), (usePool p22)] #[] ((((((((((((((((((((((0x350e01 : Nat) <<< 64) ||| 0x80a0500e3428a318) <<< 64) ||| 0x9528430294a380) <<< 64) ||| 0x29481a8005002) <<< 64) ||| 0x23d471d4a790acf) <<< 64) ||| 0x9c6a00d269b5501) <<< 64) ||| 0x8e121c56a08d4304) <<< 64) ||| 0x540ba94e501201a4) <<< 64) ||| 0xc01a5830952050c0) <<< 64) ||| 0x328ceaa1d4298a20) >>> (((h / 36 + (((((((((0x943042 : Nat) <<< 64) ||| 0x40110c1430002420) <<< 64) ||| 0x8118000204064124) <<< 64) ||| 0x82002145294146) >>> ((h % 36) * 6)) &&& 63)) % 120) * 5)) &&& 31))) (by decide +kernel)
def p195 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p196 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p197 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p198 : Pool R T := prefixPool s4 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p199 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p200 : Pool R T := prefixPool s1 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w25 := combineObserved 0 w1 w2
def v22 : Closed T 8 := closeState (raw := R) properPN 8 [w18, w0, w25, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p151), (usePool p149), (usePool p35), (usePool p6), (usePool p195), (usePool p4), (usePool p196), (usePool p197), (usePool p7), (usePool p198), (usePool p199), (usePool p200), (usePool p150)] #[] ((((((((((((((0x380075083 : Nat) <<< 64) ||| 0x3754020803758808) <<< 64) ||| 0xa500558aa4876633) <<< 64) ||| 0x81375a2b88808893) <<< 64) ||| 0x372533000c880830) <<< 64) ||| 0x93086800cd88) >>> (((h / 30 + (((((((0x1e213a : Nat) <<< 64) ||| 0xa059dc3018002802) <<< 64) ||| 0x780800802f20880) >>> ((h % 30) * 5)) &&& 31)) % 89) * 4)) &&& 15))) (by decide +kernel)
def p201 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)] (by decide +kernel)
def p202 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p203 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p204 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v23 : Closed T 8 := closeState (raw := R) properPN 8 [w18, w21, w0, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p35), (usePool p6), (usePool p7), (usePool p161), (usePool p18), (joinPools p201 p188), (usePool p202), (usePool p4), (usePool p203), (usePool p204), (usePool p166), (usePool p17)] #[] ((((((((((((((0x400377990 : Nat) <<< 64) ||| 0x974090007000040a) <<< 64) ||| 0x9940096000207909) <<< 64) ||| 0x15a0100939809060) <<< 64) ||| 0xb80727108999063) <<< 64) ||| 0x68963169804087) >>> (((h / 30 + (((((((0xb2680 : Nat) <<< 64) ||| 0x3300221090040e8) <<< 64) ||| 0x1088003002210460) >>> ((h % 30) * 5)) &&& 31)) % 89) * 4)) &&& 15))) (by decide +kernel)
def p205 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p206 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xcc00cc00cc00cc, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p207 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xcc00cc00cc00cc, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p208 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p209 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p210 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p211 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p212 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p213 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p214 : Pool R T := prefixPool s15 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p215 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p216 : Pool R T := prefixPool s2 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p217 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc)] (by decide +kernel)
def p218 : Pool R T := prefixPool s4 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p219 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p220 : Pool R T := prefixPool s10 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p221 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def w26 := combineObserved 2 w1 w3
def v24 : Closed T 8 := closeState (raw := R) properPN 8 [w26, w18, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p205), (joinPools p206 p205), (joinPools p207 p205), (usePool p7), (joinPools p208 p205), (usePool p209), (usePool p146), (usePool p18), (joinPools p210 p205), (usePool p35), (usePool p145), (usePool p211), (usePool p212), (usePool p213), (usePool p214), (usePool p188), (usePool p215), (usePool p216), (usePool p30), (usePool p6), (joinPools p194 p188), (joinPools p217 p188), (usePool p218), (usePool p12), (usePool p219), (usePool p220), (usePool p221)] #[] ((((((((((((((((0xbb80018024336a3 : Nat) <<< 64) ||| 0x8080213180022a53) <<< 64) ||| 0xd1eef5454c48951b) <<< 64) ||| 0x101b11a8ea825788) <<< 64) ||| 0x1450022003b60601) <<< 64) ||| 0xb875c194000a0000) <<< 64) ||| 0x8020c8db4a0100) >>> (((h / 24 + (((((((0x20 : Nat) <<< 64) ||| 0x133e800004300600) <<< 64) ||| 0x10430c2017240001) >>> ((h % 24) * 6)) &&& 63)) % 90) * 5)) &&& 31))) (by decide +kernel)
def p222 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xcccc0000cccc, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p223 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xcccc0000cccc, 0xa0a0a0a0a0a0a0a)] (by decide +kernel)
def p224 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p225 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p226 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p227 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p228 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xcccc0000cccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p229 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def p230 : Pool R T := prefixPool s2 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def p231 : Pool R T := prefixPool s4 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def p232 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def p233 : Pool R T := prefixPool s9 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def p234 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def w27 := combineObserved 2 w1 w4
def v25 : Closed T 8 := closeState (raw := R) properPN 8 [w27, w18, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p212), (joinPools p222 p212), (joinPools p223 p212), (joinPools p224 p212), (joinPools p225 p212), (usePool p211), (usePool p147), (joinPools p226 p212), (joinPools p227 p212), (usePool p209), (joinPools p228 p212), (usePool p35), (usePool p145), (usePool p213), (usePool p229), (usePool p230), (usePool p30), (usePool p6), (usePool p231), (usePool p232), (usePool p233), (usePool p14), (usePool p234)] #[] ((((((((((((((0xc : Nat) <<< 64) ||| 0x9b0121002c099450) <<< 64) ||| 0xb80d9ceb1ba00131) <<< 64) ||| 0xa01ac181b3c6f7d2) <<< 64) ||| 0xc10000fa4a0b2052) <<< 64) ||| 0x20b8c003d43382e1) >>> (((h / 21 + (((((0x32f6c561c000908 : Nat) <<< 64) ||| 0x70112d014009d002) >>> ((h % 21) * 6)) &&& 63)) % 65) * 5)) &&& 31))) (by decide +kernel)
def p235 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a, 0xffffff00ffffff00)] (by decide +kernel)
def p236 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a, 0xffffff00ffffff00)] (by decide +kernel)
def p237 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xff00ff00ff00ff00, 0xffff0000ffff0000)] (by decide +kernel)
def p238 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p239 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p240 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xffffff00ffffff00)] (by decide +kernel)
def p241 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def p242 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def v26 : Closed T 8 := closeState (raw := R) properPN 8 [w18, w0, w1, w2, w3, w4, w15, w5]
  (fun h => chooseRoute #[(usePool p95), (usePool p17), (usePool p93), (usePool p22), (usePool p94), (usePool p12), (usePool p209), (usePool p14), (usePool p211), (joinPools p235 p212), (usePool p212), (usePool p15), (joinPools p236 p212), (usePool p98), (usePool p237), (joinPools p238 p212), (joinPools p239 p212), (usePool p150), (joinPools p240 p212), (usePool p35), (usePool p205), (joinPools p241 p212), (joinPools p242 p212), (usePool p147), (usePool p146), (usePool p213)] #[] ((((((((((((((0x5948515c9100b5 : Nat) <<< 64) ||| 0x54a049ac004980d0) <<< 64) ||| 0x2c0278d007594a00) <<< 64) ||| 0x1ca0a819a1d13332) <<< 64) ||| 0x240e6a7328ca2398) <<< 64) ||| 0xd019773016002158) >>> (((h / 22 + (((((((0x9 : Nat) <<< 64) ||| 0x9200018080904304) <<< 64) ||| 0x1005001142100486) >>> ((h % 22) * 6)) &&& 63)) % 75) * 5)) &&& 31))) (by decide +kernel)
def p243 : Pool R T := prefixPool s0 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p244 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0x5050505050505050, 0xcccccccccccccccc)] (by decide +kernel)
def p245 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0x5050505050505050, 0xcccccccccccccccc)] (by decide +kernel)
def p246 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0x5050505050505050, 0xcccccccccccccccc)] (by decide +kernel)
def w28 := combineObserved 3 w0 w2
def w29 := combineObserved 3 w28 w1
def v27 : Closed T 8 := closeState (raw := R) properPN 8 [w29, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p36), (usePool p243), (usePool p0), (usePool p7), (usePool p151), (usePool p18), (usePool p12), (usePool p244), (usePool p13), (usePool p19), (usePool p14), (usePool p245), (usePool p15), (usePool p16), (usePool p246), (usePool p150)] #[] ((((((((((((((((((((0x1248263 : Nat) <<< 64) ||| 0xd061108f7998c108) <<< 64) ||| 0x4c50882008867800) <<< 64) ||| 0x2791c068000721ec) <<< 64) ||| 0x10805799ec7a8e02) <<< 64) ||| 0xa7a0ef109eb80) <<< 64) ||| 0x1e0009af32d0f200) <<< 64) ||| 0x4900c0f201e00a1e) <<< 64) ||| 0x430108120040094f) >>> (((h / 35 + (((((((0x1860299a010c : Nat) <<< 64) ||| 0xaf80c192894298e) <<< 64) ||| 0x5101e71182300560) >>> ((h % 35) * 5)) &&& 31)) % 108) * 5)) &&& 31))) (by decide +kernel)
def p247 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p248 : Pool R T := prefixPool s10 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p249 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p250 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xffaaffaaffaaffaa)] (by decide +kernel)
def p251 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p252 : Pool R T := prefixPool s0 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p253 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa)] (by decide +kernel)
def p254 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p255 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xffaaffaaffaaffaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p256 : Pool R T := prefixPool s6 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xffaaffaaffaaffaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p257 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p258 : Pool R T := prefixPool s15 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p259 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def w30 := combineObserved 1 w0 w3
def v28 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w30, w4, w13, w5]
  (fun h => chooseRoute #[(usePool p72), (usePool p71), (joinPools p247 p248), (usePool p248), (joinPools p249 p248), (joinPools p250 p73), (usePool p70), (joinPools p251 p248), (usePool p252), (usePool p18), (joinPools p253 p73), (usePool p254), (usePool p12), (usePool p14), (joinPools p255 p248), (usePool p15), (joinPools p256 p248), (usePool p76), (usePool p257), (usePool p258), (usePool p259)] #[] ((((((((((((((0xd1 : Nat) <<< 64) ||| 0x480e0049137324b0) <<< 64) ||| 0x4868a44ca185e800) <<< 64) ||| 0xd6302c419006b704) <<< 64) ||| 0x57917063471050e) <<< 64) ||| 0x10b463581e378c10) >>> (((h / 22 + (((((((0xb : Nat) <<< 64) ||| 0x8070c30004c34210) <<< 64) ||| 0x4014833f314004c) >>> ((h % 22) * 6)) &&& 63)) % 67) * 5)) &&& 31))) (by decide +kernel)
def p260 : Pool R T := prefixPool s10 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p261 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xcccc0000cccc, 0xaa00aa00aa00aa)] (by decide +kernel)
def p262 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xcccc0000cccc, 0xaa00aa00aa00aa)] (by decide +kernel)
def p263 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p264 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p265 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p266 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p267 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p268 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p269 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p270 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def p271 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000), (1, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w31 := combineObserved 2 w0 w3
def v29 : Closed T 8 := closeState (raw := R) properPN 8 [w27, w31, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (usePool p260), (joinPools p261 p260), (joinPools p262 p260), (joinPools p263 p260), (joinPools p264 p260), (usePool p265), (usePool p266), (joinPools p267 p260), (joinPools p268 p260), (usePool p12), (usePool p232), (usePool p269), (usePool p270), (usePool p6), (usePool p230), (joinPools p271 p233), (usePool p233), (usePool p231), (usePool p14), (usePool p234)] #[] ((((((((((((((0x7a00c7 : Nat) <<< 64) ||| 0x63c600c4e0424056) <<< 64) ||| 0xa8061802d6296702) <<< 64) ||| 0xc120002b00280141) <<< 64) ||| 0xad000ce39c006845) <<< 64) ||| 0x3584e69aced7adc4) >>> (((h / 21 + (((((0x2f4040031cc40000 : Nat) <<< 64) ||| 0x25550c8180000003) >>> ((h % 21) * 6)) &&& 63)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p272 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def p273 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p274 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaa00aa00aa00aa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p275 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p276 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p277 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p278 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p279 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p280 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0)] (by decide +kernel)
def v30 : Closed T 8 := closeState (raw := R) properPN 8 [w31, w0, w1, w2, w3, w4, w13, w5]
  (fun h => chooseRoute #[(usePool p72), (usePool p73), (usePool p70), (joinPools p272 p73), (usePool p18), (joinPools p273 p73), (usePool p71), (usePool p14), (usePool p265), (joinPools p274 p260), (usePool p260), (usePool p15), (joinPools p275 p260), (usePool p76), (usePool p276), (joinPools p277 p260), (joinPools p278 p260), (joinPools p279 p260), (usePool p266), (usePool p12), (joinPools p280 p260), (usePool p269)] #[] ((((((((((((((0xc035a0 : Nat) <<< 64) ||| 0x505070ca201d1640) <<< 64) ||| 0x3c0c42a400014048) <<< 64) ||| 0xa4000a400eb055) <<< 64) ||| 0x2e519c2528a074dc) <<< 64) ||| 0x88cd530a2b25c040) >>> (((h / 23 + (((((0x3009000060944 : Nat) <<< 64) ||| 0x103511110401200b) >>> ((h % 23) * 5)) &&& 31)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p281 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p282 : Pool R T := prefixPool s9 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p283 : Pool R T := prefixPool s0 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p284 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p285 : Pool R T := prefixPool s5 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p286 : Pool R T := prefixPool s2 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p287 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p288 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p289 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (0, 0xfff0fff0fff0fff0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p290 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xfff0fff0fff0fff0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p291 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p292 : Pool R T := prefixPool s7 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p293 : Pool R T := prefixPool s15 [(1, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p294 : Pool R T := prefixPool s15 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w32 := combineObserved 1 w0 w4
def v31 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w11, w4, w32, w5]
  (fun h => chooseRoute #[(usePool p50), (usePool p7), (usePool p53), (usePool p54), (joinPools p281 p282), (usePool p283), (usePool p282), (joinPools p284 p54), (usePool p49), (usePool p285), (usePool p286), (joinPools p287 p54), (joinPools p288 p54), (usePool p12), (usePool p14), (joinPools p289 p54), (usePool p15), (joinPools p290 p54), (usePool p291), (usePool p292), (usePool p293), (usePool p55), (usePool p294)] #[] ((((((((((((((0xe40060 : Nat) <<< 64) ||| 0xb168248909481230) <<< 64) ||| 0x2413128690342781) <<< 64) ||| 0xa1273051990331ca) <<< 64) ||| 0x5000262014604b52) <<< 64) ||| 0x39c2227aeaf182b5) >>> (((h / 22 + (((((((0x6 : Nat) <<< 64) ||| 0xc304500018300098) <<< 64) ||| 0x40101800010814c1) >>> ((h % 22) * 6)) &&& 63)) % 70) * 5)) &&& 31))) (by decide +kernel)
def p295 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p296 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p297 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p298 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p299 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xaaaa0000aaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p300 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xaaaa0000aaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p301 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p302 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p303 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p304 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000), (0, 0xcccccccccccccccc, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p305 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p306 : Pool R T := prefixPool s2 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p307 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def p308 : Pool R T := prefixPool s15 [(2, 0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000)] (by decide +kernel)
def w33 := combineObserved 2 w0 w4
def v32 : Closed T 8 := closeState (raw := R) properPN 8 [w33, w0, w1, w2, w3, w11, w4, w5]
  (fun h => chooseRoute #[(usePool p53), (usePool p54), (usePool p49), (joinPools p295 p54), (joinPools p296 p54), (joinPools p297 p54), (usePool p12), (usePool p298), (usePool p15), (joinPools p299 p54), (joinPools p300 p54), (usePool p55), (usePool p301), (joinPools p302 p303), (usePool p7), (usePool p303), (joinPools p304 p303), (usePool p305), (usePool p306), (usePool p14), (usePool p307), (usePool p308)] #[] ((((((((((((((0x521f308187 : Nat) <<< 64) ||| 0x70000c2b0618) <<< 64) ||| 0x1000a12fa04d301) <<< 64) ||| 0xe6b64402080000a0) <<< 64) ||| 0x90b94088640abe8) <<< 64) ||| 0x73b4473990b7508c) >>> (((h / 23 + (((((0x54201ca2100e : Nat) <<< 64) ||| 0x400c2910492000e0) >>> ((h % 23) * 5)) &&& 31)) % 72) * 5)) &&& 31))) (by decide +kernel)
def p309 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p310 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p311 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def w34 := combineObserved 2 w0 w25
def v33 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p151), (usePool p4), (usePool p199), (usePool p6), (usePool p30), (usePool p35), (usePool p0), (usePool p198), (usePool p105), (usePool p12), (usePool p309), (usePool p13), (usePool p1), (usePool p14), (usePool p310), (usePool p15), (usePool p16), (usePool p311), (usePool p160), (usePool p150)] #[] ((((((((((((((((((((0x39040f58e4891 : Nat) <<< 64) ||| 0x6e04900300721c4) <<< 64) ||| 0x836c9637a06c9000) <<< 64) ||| 0x180eb03dad90263) <<< 64) ||| 0x50d721b5f2002327) <<< 64) ||| 0x8c6d92c129107218) <<< 64) ||| 0x12a20059480b980) <<< 64) ||| 0x58d6d000091a80) <<< 64) ||| 0x83c7290d8203a0d) >>> (((h / 36 + (((((((((0x45 : Nat) <<< 64) ||| 0x24c2081c00985c09) <<< 64) ||| 0xc03cf2000ce20) <<< 64) ||| 0x20ca011040482040) >>> ((h % 36) * 6)) &&& 63)) % 113) * 5)) &&& 31))) (by decide +kernel)
def p312 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p313 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p314 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p315 : Pool R T := prefixPool s2 [(3, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
theorem s19 : Slice true R T 0x222200002222 4 :=
  slice_correct (ms := fixRows 18 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B55.low
def p316 : Pool R T := prefixPool s19 [] (by decide +kernel)
def w35 := combineObserved 3 w21 w0
def v34 : Closed T 8 := closeState (raw := R) properPN 8 [w35, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p151), (usePool p162), (usePool p6), (usePool p7), (usePool p161), (usePool p12), (usePool p312), (usePool p13), (usePool p1), (usePool p14), (usePool p313), (usePool p15), (usePool p16), (usePool p314), (usePool p315), (usePool p316)] #[] ((((((((((((((((((((0xdc010 : Nat) <<< 64) ||| 0x691081000dc41b8) <<< 64) ||| 0x4b1004e3b84e129a) <<< 64) ||| 0x61d2e688eb70920) <<< 64) ||| 0x240a009ce081062) <<< 64) ||| 0xac023b80b239c62b) <<< 64) ||| 0x840788e201c0e11d) <<< 64) ||| 0xc5008a70040272dc) <<< 64) ||| 0xb43000001ce1256f) >>> (((h / 35 + (((((((((0xe299 : Nat) <<< 64) ||| 0x48100f0840040840) <<< 64) ||| 0x80c000304f12160) <<< 64) ||| 0x20400040857c10c1) >>> ((h % 35) * 6)) &&& 63)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p317 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p318 : Pool R T := prefixPool s5 [(1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000), (1, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p319 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xcc00cc00cc00cc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p320 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p321 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (1, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000)] (by decide +kernel)
def p322 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p323 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p324 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def v35 : Closed T 8 := closeState (raw := R) properPN 8 [w26, w0, w1, w2, w3, w4, w13, w5]
  (fun h => chooseRoute #[(usePool p73), (usePool p71), (joinPools p317 p73), (usePool p72), (usePool p70), (usePool p18), (joinPools p318 p73), (usePool p14), (usePool p219), (joinPools p319 p220), (usePool p220), (usePool p15), (joinPools p320 p220), (usePool p76), (usePool p258), (usePool p127), (usePool p321), (joinPools p126 p127), (joinPools p322 p220), (joinPools p323 p220), (joinPools p324 p220), (usePool p6), (usePool p12), (usePool p221)] #[] ((((((((((((((0x78d554387751008 : Nat) <<< 64) ||| 0x848dd60015214) <<< 64) ||| 0x98000000a91d7019) <<< 64) ||| 0x1646cd081c1420a0) <<< 64) ||| 0x8a2b06080076b1ea) <<< 64) ||| 0xb8110da300aa810d) >>> (((h / 24 + (((((0x7192104cc409c5 : Nat) <<< 64) ||| 0x1100a57802360c00) >>> ((h % 24) * 5)) &&& 31)) % 76) * 5)) &&& 31))) (by decide +kernel)
def p325 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p326 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p327 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p328 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p329 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xcccc0000cccc, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p330 : Pool R T := prefixPool s6 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xcccc0000cccc, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p331 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000), (1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p332 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000), (0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p333 : Pool R T := prefixPool s15 [(2, 0xcccccccccccccccc, 0xffff0000ffff0000)] (by decide +kernel)
def v36 : Closed T 8 := closeState (raw := R) properPN 8 [w27, w0, w1, w2, w3, w11, w4, w5]
  (fun h => chooseRoute #[(usePool p54), (joinPools p325 p54), (joinPools p326 p54), (usePool p53), (usePool p49), (joinPools p327 p54), (joinPools p328 p54), (usePool p12), (usePool p232), (usePool p15), (joinPools p329 p54), (joinPools p330 p54), (usePool p55), (usePool p331), (joinPools p332 p233), (usePool p231), (usePool p233), (usePool p6), (usePool p230), (usePool p14), (usePool p234), (usePool p333), (usePool p59)] #[] ((((((((((((((0x93a2224 : Nat) <<< 64) ||| 0x51c8303660681600) <<< 64) ||| 0xde043c096a00cb1) <<< 64) ||| 0x26e1911108ca4421) <<< 64) ||| 0x406412d10cc95d00) <<< 64) ||| 0x3d10d481b245400) >>> (((h / 24 + (((((((0x4c10 : Nat) <<< 64) ||| 0x88ba508351118) <<< 64) ||| 0xe980007146407002) >>> ((h % 24) * 6)) &&& 63)) % 71) * 5)) &&& 31))) (by decide +kernel)
def v37 : Closed T 9 := closeState (raw := R) properPN 9 [w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p7), (usePool p18), (usePool p1), (usePool p12), (usePool p23), (usePool p13), (usePool p14), (usePool p25), (usePool p15), (usePool p22), (usePool p16), (usePool p27)] #[v8, v6, v2, v3, v1, v4, v5, v7, v9, v0] ((((((((((((((((((0x1543185001 : Nat) <<< 64) ||| 0x81290605b0023940) <<< 64) ||| 0x8030e10486c639e0) <<< 64) ||| 0x300002813181a26) <<< 64) ||| 0x30ac4800040ccc42) <<< 64) ||| 0x4a06022658000400) <<< 64) ||| 0xa018c004002310) <<< 64) ||| 0x2d82c180051c0a0) >>> (((h / 33 + (((((((0x4121315 : Nat) <<< 64) ||| 0x2010022088224a80) <<< 64) ||| 0x6088404006521140) >>> ((h % 33) * 5)) &&& 31)) % 98) * 5)) &&& 31))) (by decide +kernel)
def p334 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p335 : Pool R T := prefixPool s14 [] (by decide +kernel)
def v38 : Closed T 9 := closeState (raw := R) properPN 9 [w16, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p7), (usePool p18), (usePool p12), (usePool p110), (usePool p13), (usePool p14), (usePool p115), (usePool p15), (usePool p16), (usePool p117), (joinPools p334 p335)] #[v14, v12, v11, v13, v15, v10] ((((((((((((((((((((0x3 : Nat) <<< 64) ||| 0xc27080005018b0a1) <<< 64) ||| 0x408002a510015294) <<< 64) ||| 0x12240431c0000004) <<< 64) ||| 0x2914a50000181440) <<< 64) ||| 0xa00a004000a80189) <<< 64) ||| 0xc290a866001c0028) <<< 64) ||| 0x50007000800114) <<< 64) ||| 0xd3a84139c0a02800) >>> (((h / 33 + (((((((0x80924e000 : Nat) <<< 64) ||| 0x20084088125988) <<< 64) ||| 0x1244a00806000420) >>> ((h % 33) * 5)) &&& 31)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p336 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p337 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p338 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s20 : Slice true R T 0xf0f00000f0f0000 5 :=
  slice_correct (ms := fixRows 4 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B32.low
def p339 : Pool R T := prefixPool s20 [] (by decide +kernel)
def v39 : Closed T 9 := closeState (raw := R) properPN 9 [w19, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p6), (usePool p151), (usePool p7), (usePool p12), (usePool p336), (usePool p13), (usePool p14), (usePool p337), (usePool p15), (usePool p16), (usePool p338), (usePool p1), (usePool p150), (usePool p339)] #[v16, v18, v17] ((((((((((((((((((((0xb58 : Nat) <<< 64) ||| 0x6a5810159d6002c) <<< 64) ||| 0xad8816560d020000) <<< 64) ||| 0x85a0635308f00065) <<< 64) ||| 0x2aca028907289704) <<< 64) ||| 0xa04032c40580a300) <<< 64) ||| 0x160108005b562025) <<< 64) ||| 0x680016b58040011c) <<< 64) ||| 0x36016b0016008800) >>> (((h / 33 + (((((((0x811f1400831242 : Nat) <<< 64) ||| 0xc000078b24d08124) <<< 64) ||| 0x30000000c008118a) >>> ((h % 33) * 6)) &&& 63)) % 107) * 5)) &&& 31))) (by decide +kernel)
def v40 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w22, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p7), (usePool p3), (usePool p18), (usePool p178), (usePool p179), (usePool p185), (usePool p4), (usePool p6), (usePool p160), (usePool p12), (usePool p13), (usePool p14), (usePool p15), (usePool p16)] #[v16, v19, v20] ((((((((((((((((((0x20040284a028c : Nat) <<< 64) ||| 0x4230a3684ab2942) <<< 64) ||| 0x2000ea2806000080) <<< 64) ||| 0x140d18c05000041) <<< 64) ||| 0x150529c001bc0300) <<< 64) ||| 0x18e4140621820000) <<< 64) ||| 0x6000c20000040040) <<< 64) ||| 0x4800a9298002802b) >>> (((h / 33 + (((((((0x2 : Nat) <<< 64) ||| 0x86bf160576314a2) <<< 64) ||| 0xb003253001003a00) >>> ((h % 33) * 4)) &&& 15)) % 100) * 5)) &&& 31))) (by decide +kernel)
def v41 : Closed T 9 := closeState (raw := R) properPN 9 [w18, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p4), (usePool p6), (usePool p35), (usePool p149), (usePool p7), (usePool p12), (usePool p209), (usePool p13), (usePool p17), (usePool p14), (usePool p211), (usePool p15), (usePool p11), (usePool p16), (usePool p213), (usePool p1)] #[v25, v24, v2, v23, v22, v26, v21] ((((((((((((((((((0x2a8ad01ccb09c : Nat) <<< 64) ||| 0x6082c0f2806f7bce) <<< 64) ||| 0x41b9ee13c611bc17) <<< 64) ||| 0xef9b0a592dea0) <<< 64) ||| 0xa1ef39ce379def78) <<< 64) ||| 0xb63cc078803014) <<< 64) ||| 0xa7881e0095ebb0c1) <<< 64) ||| 0x47c0700a4350206b) >>> (((h / 33 + (((((((((0x3524000350 : Nat) <<< 64) ||| 0xa00b800084090020) <<< 64) ||| 0x4085023028080002) <<< 64) ||| 0x410088012400003) >>> ((h % 33) * 7)) &&& 127)) % 100) * 5)) &&& 31))) (by decide +kernel)
def p340 : Pool R T := prefixPool s5 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p341 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p342 : Pool R T := prefixPool s7 [(3, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p343 : Pool R T := prefixPool s15 [] (by decide +kernel)
def v42 : Closed T 9 := closeState (raw := R) properPN 9 [w28, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p7), (usePool p6), (usePool p243), (usePool p18), (usePool p12), (usePool p340), (usePool p13), (usePool p14), (usePool p341), (usePool p15), (usePool p16), (usePool p342), (usePool p343), (usePool p160), (usePool p150)] #[v27] ((((((((((((((((0x5a3 : Nat) <<< 64) ||| 0x30b02050d1b335) <<< 64) ||| 0x5800b50b0a2088df) <<< 64) ||| 0xe40b20535840b00) <<< 64) ||| 0x5b0b2500b039787b) <<< 64) ||| 0xb2b6022bbb380c00) <<< 64) ||| 0x80020001b8bb3b9b) >>> (((h / 34 + (((((((((0x40 : Nat) <<< 64) ||| 0x8305a01852a1550) <<< 64) ||| 0x5f04a3401460c004) <<< 64) ||| 0x5241007185100004) >>> ((h % 34) * 6)) &&& 63)) % 101) * 4)) &&& 15))) (by decide +kernel)
def p344 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xffaaffaaffaaffaa)] (by decide +kernel)
def p345 : Pool R T := prefixPool s5 [(3, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa)] (by decide +kernel)
def v43 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w30, w4, w5]
  (fun h => chooseRoute #[(usePool p7), (usePool p252), (usePool p12), (usePool p254), (usePool p259), (usePool p160), (joinPools p344 p13), (usePool p6), (usePool p18), (joinPools p345 p13), (usePool p150), (usePool p14), (usePool p15), (usePool p16), (usePool p343)] #[v28] ((((((((((((((((0x2f0403c : Nat) <<< 64) ||| 0x2149221d04020004) <<< 64) ||| 0x40201045445043) <<< 64) ||| 0x108440d1123420a) <<< 64) ||| 0xc3144b231002210) <<< 64) ||| 0x5470200b400220d1) <<< 64) ||| 0x4624700420003e00) >>> (((h / 34 + (((((((0xa02ace70b0 : Nat) <<< 64) ||| 0x934d6402c8495812) <<< 64) ||| 0x358d250084208802) >>> ((h % 34) * 5)) &&& 31)) % 103) * 4)) &&& 15))) (by decide +kernel)
def p346 : Pool R T := prefixPool s5 [(3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def p347 : Pool R T := prefixPool s5 [(1, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s21 : Slice true R T 0xc000c000c000c00 4 :=
  slice_correct (ms := fixRows 4 10) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B62.low
def p348 : Pool R T := prefixPool s21 [] (by decide +kernel)
def v44 : Closed T 9 := closeState (raw := R) properPN 9 [w31, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p12), (usePool p13), (usePool p6), (usePool p266), (joinPools p346 p13), (usePool p18), (joinPools p347 p13), (usePool p7), (usePool p14), (usePool p265), (usePool p15), (usePool p16), (usePool p269), (usePool p1), (usePool p150), (usePool p348)] #[v29, v30] ((((((((((((((((((0x35c0630 : Nat) <<< 64) ||| 0x65000600b0610300) <<< 64) ||| 0xb00180034081000c) <<< 64) ||| 0xb1224842c028006) <<< 64) ||| 0x1210018c480e823) <<< 64) ||| 0x22338429814e76b1) <<< 64) ||| 0xc0604691b0c01858) <<< 64) ||| 0x708d8953c6002d8c) >>> (((h / 33 + (((((((0x800bd0007408c61 : Nat) <<< 64) ||| 0x860431493c01834c) <<< 64) ||| 0x2003047048141180) >>> ((h % 33) * 6)) &&& 63)) % 99) * 5)) &&& 31))) (by decide +kernel)
def p349 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p350 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p351 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa)] (by decide +kernel)
def p352 : Pool R T := prefixPool s6 [(3, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa)] (by decide +kernel)
def v45 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w32, w5]
  (fun h => chooseRoute #[(usePool p7), (usePool p283), (usePool p285), (usePool p14), (usePool p15), (usePool p291), (usePool p160), (joinPools p349 p15), (usePool p6), (usePool p339), (joinPools p350 p15), (joinPools p351 p15), (usePool p12), (joinPools p352 p15), (usePool p16), (usePool p343)] #[v31] ((((((((((((((((((0x518c452a8a2208 : Nat) <<< 64) ||| 0x220c6513ca) <<< 64) ||| 0x30b8a35b4a529203) <<< 64) ||| 0x7100519025014640) <<< 64) ||| 0x8229c852900300) <<< 64) ||| 0xae30023400c5000) <<< 64) ||| 0x8612005284632880) <<< 64) ||| 0x1180056000060521) >>> (((h / 34 + (((((((((0x38902140140 : Nat) <<< 64) ||| 0x21c78d08084430a0) <<< 64) ||| 0x8180240000006184) <<< 64) ||| 0x40090018008) >>> ((h % 34) * 7)) &&& 127)) % 101) * 5)) &&& 31))) (by decide +kernel)
def p353 : Pool R T := prefixPool s6 [(3, 0xaaaa0000aaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p354 : Pool R T := prefixPool s6 [(1, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p355 : Pool R T := prefixPool s6 [(3, 0xaaaa0000aaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p356 : Pool R T := prefixPool s6 [(1, 0xaaaa0000aaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def v46 : Closed T 9 := closeState (raw := R) properPN 9 [w33, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p14), (usePool p15), (usePool p6), (usePool p305), (joinPools p353 p15), (joinPools p354 p15), (joinPools p355 p15), (usePool p12), (usePool p298), (joinPools p356 p15), (usePool p16), (usePool p307), (usePool p1), (usePool p7), (usePool p339), (usePool p316)] #[v32] ((((((((((((((((((0x1001810f008 : Nat) <<< 64) ||| 0xeb6982b5818a0846) <<< 64) ||| 0x1082080342318000) <<< 64) ||| 0x8d4b000645800c0) <<< 64) ||| 0x5635856838c0b00) <<< 64) ||| 0x40e5896b42c03784) <<< 64) ||| 0xb421a002d6b4046) <<< 64) ||| 0x42d890380500161) >>> (((h / 33 + (((((((((0xf : Nat) <<< 64) ||| 0x6818c30c20070020) <<< 64) ||| 0xc110400700120744) <<< 64) ||| 0x404160d1c000000a) >>> ((h % 33) * 6)) &&& 63)) % 100) * 5)) &&& 31))) (by decide +kernel)
def p357 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p358 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p359 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v47 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w25, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p7), (usePool p6), (usePool p357), (usePool p160), (usePool p150), (usePool p358), (usePool p339), (usePool p359), (usePool p12), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p343)] #[v22, v33] ((((((((((((((((((((0x4190040 : Nat) <<< 64) ||| 0x4858d0800802108) <<< 64) ||| 0x8191000400) <<< 64) ||| 0x50900124c040108) <<< 64) ||| 0x39a812c02400804) <<< 64) ||| 0x84003d0c3344300) <<< 64) ||| 0x5021986840002289) <<< 64) ||| 0x8298ed40180100c) <<< 64) ||| 0x8308081040918863) >>> (((h / 35 + (((((((0x840aa8e3007 : Nat) <<< 64) ||| 0x80301c103c17a800) <<< 64) ||| 0x3080202944b00c0c) >>> ((h % 35) * 5)) &&& 31)) % 109) * 5)) &&& 31))) (by decide +kernel)
def p360 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s22 : Slice true R T 0xc0c0c0c0c0c0c0c 5 :=
  slice_correct (ms := fixRows 4 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B53.low
def p361 : Pool R T := prefixPool s22 [] (by decide +kernel)
def p362 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p363 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v48 : Closed T 9 := closeState (raw := R) properPN 9 [w21, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p4), (usePool p7), (usePool p160), (usePool p18), (usePool p6), (usePool p12), (usePool p360), (usePool p13), (usePool p361), (usePool p14), (usePool p362), (usePool p15), (usePool p16), (usePool p363), (usePool p348), (usePool p316)] #[v2, v23, v18, v34] ((((((((((((((((((0x219a0201a4022 : Nat) <<< 64) ||| 0x2522c80029661100) <<< 64) ||| 0x538400352472260) <<< 64) ||| 0x5346d811801b4805) <<< 64) ||| 0x34e62008d035a919) <<< 64) ||| 0x18003406089a17aa) <<< 64) ||| 0x4d335ad01144690a) <<< 64) ||| 0x68804018c768004) >>> (((h / 33 + (((((((((0x8 : Nat) <<< 64) ||| 0x2c10401c00000001) <<< 64) ||| 0xc974502a04720000) <<< 64) ||| 0xc4100000102004) >>> ((h % 33) * 6)) &&& 63)) % 100) * 5)) &&& 31))) (by decide +kernel)
def p364 : Pool R T := prefixPool s5 [(3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p365 : Pool R T := prefixPool s5 [(1, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v49 : Closed T 9 := closeState (raw := R) properPN 9 [w26, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p7), (joinPools p364 p13), (usePool p12), (usePool p6), (usePool p18), (joinPools p365 p13), (usePool p14), (usePool p219), (usePool p15), (usePool p16), (usePool p221), (usePool p343), (usePool p335), (joinPools p334 p335), (usePool p150), (usePool p160), (usePool p316)] #[v24, v35] ((((((((((((((((((((0xa459 : Nat) <<< 64) ||| 0x4009eb2010000c) <<< 64) ||| 0x300e4590842000) <<< 64) ||| 0x34ad640006b83461) <<< 64) ||| 0x218b02c802) <<< 64) ||| 0x1c7152c040010b02) <<< 64) ||| 0xe0392d4300073001) <<< 64) ||| 0x2b20caa22c0b7ac2) <<< 64) ||| 0x34386820c8058170) >>> (((h / 35 + (((((((0x2c2308551000 : Nat) <<< 64) ||| 0xc51cd600244511c0) <<< 64) ||| 0x38420081e731400) >>> ((h % 35) * 5)) &&& 31)) % 106) * 5)) &&& 31))) (by decide +kernel)
def p366 : Pool R T := prefixPool s6 [(1, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p367 : Pool R T := prefixPool s6 [(3, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p368 : Pool R T := prefixPool s6 [(1, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p369 : Pool R T := prefixPool s6 [(3, 0xcccc0000cccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p370 : Pool R T := prefixPool s6 [(1, 0xcccc0000cccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v50 : Closed T 9 := closeState (raw := R) properPN 9 [w27, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (joinPools p366 p15), (joinPools p367 p15), (usePool p14), (usePool p6), (joinPools p368 p15), (joinPools p369 p15), (usePool p12), (usePool p232), (joinPools p370 p15), (usePool p16), (usePool p234), (usePool p339), (usePool p160)] #[v29, v25, v36] ((((((((((((((((((((0x6022 : Nat) <<< 64) ||| 0x80006000c0022c) <<< 64) ||| 0x359c007a00b5ac0) <<< 64) ||| 0x468c8b000c300c0b) <<< 64) ||| 0x191005a000030803) <<< 64) ||| 0xad65210005816b5b) <<< 64) ||| 0x40058000000041c0) <<< 64) ||| 0x300c201b5247296) <<< 64) ||| 0x80110462d6a10168) >>> (((h / 34 + (((((((((0x302383010 : Nat) <<< 64) ||| 0xa000018240787060) <<< 64) ||| 0x414101000c2) <<< 64) ||| 0x8202100010200287) >>> ((h % 34) * 7)) &&& 127)) % 106) * 5)) &&& 31))) (by decide +kernel)
def p371 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xfff0fff0fff0fff0)] (by decide +kernel)
def p372 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xfff0fff0fff0fff0)] (by decide +kernel)
def v51 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w11, w4, w5]
  (fun h => chooseRoute #[(usePool p49), (usePool p18), (usePool p4), (usePool p12), (joinPools p371 p13), (usePool p13), (usePool p7), (usePool p53), (usePool p55), (joinPools p372 p13), (usePool p6), (usePool p14), (usePool p15), (usePool p16), (usePool p343)] #[v32, v36, v11, v5, v31] ((((((((((((((((((((0x480540 : Nat) <<< 64) ||| 0xc0006518068021) <<< 64) ||| 0x51802300065400a) <<< 64) ||| 0x880c80295e101528) <<< 64) ||| 0x40100104c8309051) <<< 64) ||| 0x8d08438b1280a300) <<< 64) ||| 0x10368d4a0a26019c) <<< 64) ||| 0x6042da812000004e) <<< 64) ||| 0x839c0c6816340107) >>> (((h / 35 + (((((((0x286800085140 : Nat) <<< 64) ||| 0x6018440028021806) <<< 64) ||| 0x3180a408cee380e9) >>> ((h % 35) * 5)) &&& 31)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p373 : Pool R T := prefixPool s5 [(3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p374 : Pool R T := prefixPool s5 [(3, 0xf000f000f000f0, 0xcccccccccccccccc)] (by decide +kernel)
def v52 : Closed T 9 := closeState (raw := R) properPN 9 [w12, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p7), (joinPools p373 p13), (usePool p6), (usePool p64), (joinPools p374 p13), (usePool p12), (usePool p14), (usePool p67), (usePool p15), (usePool p16), (usePool p69), (usePool p339)] #[v12, v6] ((((((((((((((((0xb4 : Nat) <<< 64) ||| 0x6bcb60256b6b6a89) <<< 64) ||| 0x6b641b04900e4060) <<< 64) ||| 0x8bb6400b007b0083) <<< 64) ||| 0xb46700668b6db060) <<< 64) ||| 0xbbab6b400860c4b0) <<< 64) ||| 0xc308b4100b8040b) >>> (((h / 33 + (((((((0x3184e12e4 : Nat) <<< 64) ||| 0x2100120008e02044) <<< 64) ||| 0x200370840300800) >>> ((h % 33) * 5)) &&& 31)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p375 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p376 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p377 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xfffff0f0fffff0f0)] (by decide +kernel)
def p378 : Pool R T := prefixPool s6 [(3, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0)] (by decide +kernel)
def v53 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w13, w5]
  (fun h => chooseRoute #[(usePool p70), (usePool p18), (usePool p4), (usePool p72), (usePool p14), (joinPools p375 p15), (usePool p15), (joinPools p376 p15), (usePool p76), (joinPools p377 p15), (usePool p6), (usePool p12), (joinPools p378 p15), (usePool p16)] #[v30, v35, v13, v7, v28] ((((((((((((((((((((0x2 : Nat) <<< 64) ||| 0x44824410884a1) <<< 64) ||| 0x323ccb020002194) <<< 64) ||| 0x8521a140000418c2) <<< 64) ||| 0x20000300c800c850) <<< 64) ||| 0x80758004418c941) <<< 64) ||| 0x681848a1010d30c) <<< 64) ||| 0xc143a2041104180c) <<< 64) ||| 0x6401841800300070) >>> (((h / 35 + (((((((((0x13 : Nat) <<< 64) ||| 0x860d23c58002) <<< 64) ||| 0xb0824020013d808) <<< 64) ||| 0x1043100100002001) >>> ((h % 35) * 6)) &&& 63)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p379 : Pool R T := prefixPool s6 [(1, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p380 : Pool R T := prefixPool s6 [(3, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p381 : Pool R T := prefixPool s6 [(3, 0xf0f00000f0f0, 0xcccccccccccccccc)] (by decide +kernel)
def p382 : Pool R T := prefixPool s6 [(1, 0xf0f00000f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v54 : Closed T 9 := closeState (raw := R) properPN 9 [w14, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p15), (joinPools p379 p15), (joinPools p380 p15), (usePool p6), (usePool p86), (joinPools p381 p15), (usePool p14), (usePool p12), (usePool p90), (joinPools p382 p15), (usePool p16), (usePool p92), (usePool p18), (usePool p150)] #[v14, v8] ((((((((((((((((0xb0b4b0 : Nat) <<< 64) ||| 0xb6b066b00b0700) <<< 64) ||| 0x2000b4dc4d604880) <<< 64) ||| 0x880b6b4a8bb30cb5) <<< 64) ||| 0xc00e3cbb40b0b0) <<< 64) ||| 0x406abc8bf9166b7d) <<< 64) ||| 0xc6000c0600006040) >>> (((h / 33 + (((((((0xc005cb024 : Nat) <<< 64) ||| 0x41d8804031023108) <<< 64) ||| 0x6581e504020009e1) >>> ((h % 33) * 5)) &&& 31)) % 102) * 4)) &&& 15))) (by decide +kernel)
def p383 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p384 : Pool R T := prefixPool s6 [(3, 0xaaaaaaaaaaaaaaaa, 0xffffff00ffffff00)] (by decide +kernel)
def p385 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xffffff00ffffff00)] (by decide +kernel)
def p386 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def p387 : Pool R T := prefixPool s6 [(3, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00)] (by decide +kernel)
def v55 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w2, w3, w4, w15, w5]
  (fun h => chooseRoute #[(usePool p93), (usePool p150), (usePool p12), (usePool p14), (joinPools p383 p15), (usePool p15), (joinPools p384 p15), (usePool p98), (usePool p348), (joinPools p385 p15), (usePool p6), (usePool p13), (joinPools p386 p15), (joinPools p387 p15), (usePool p16)] #[v26, v15, v9, v20] ((((((((((((((((((((0x6000 : Nat) <<< 64) ||| 0xa1964231c4711c) <<< 64) ||| 0xa739c27394472886) <<< 64) ||| 0x481ca311407101e7) <<< 64) ||| 0x58045038a219cea7) <<< 64) ||| 0x900280001000719) <<< 64) ||| 0x5811140511c03025) <<< 64) ||| 0xa700803380003c40) <<< 64) ||| 0x700403180a5108e3) >>> (((h / 34 + (((((((((0xc : Nat) <<< 64) ||| 0xa045830cf0401c20) <<< 64) ||| 0xd708104f10000150) <<< 64) ||| 0x10c004600100a247) >>> ((h % 34) * 6)) &&& 63)) % 106) * 5)) &&& 31))) (by decide +kernel)
def v56 : Closed T 10 := closeState (raw := R) properPN 10 [w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p6), (usePool p12), (usePool p14), (usePool p16)] #[v46, v50, v54, v44, v49, v52, v41, v48, v38, v42, v37, v39, v47, v40, v43, v51, v45, v53, v55] ((((((((((((0xa706a060ac01 : Nat) <<< 64) ||| 0x1e0190634ac0300) <<< 64) ||| 0xc521866d00c01084) <<< 64) ||| 0x610ce518c000006) <<< 64) ||| 0x100c024500380e23) >>> (((h / 20 + (((((0x15ee00090 : Nat) <<< 64) ||| 0x7c04601372928403) >>> ((h % 20) * 5)) &&& 31)) % 61) * 5)) &&& 31))) (by decide +kernel)
theorem low : Lower true R T 11 :=
  fromClosed v56 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 3, 19), (0xffffffff00000000, 5, 37)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B63

def fullRoots : List Sig := inputs
def fullWord : Sig := 0xeee8eaa0eae8e080
theorem fullBound : Lower true fullRoots fullWord 11 := by
  intro p bank h hit
  have hlow := B63.low p bank h hit
  omega
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241824 * 2 ^ 32 + 3941130368)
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
  unfold PEqualNP.Outside.L_meta_86993.Model.Repr at out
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

def mono : List Gate := [⟨.or, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono, 17⟩ (List.ofFn x) = posted x := by decide +kernel

theorem solve (low : Lower true fullRoots fullWord 11) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3941130368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3941130368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
end PEqualNP.Outside.L_meta_86993

open PEqualNP.Outside.L_meta_86993 in
theorem PEqualNP.Outside.L_meta_86993 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3941130368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3941130368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve fullBound
