import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89473.Model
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

end PEqualNP.Outside.L_meta_89473.Model
namespace PEqualNP.Outside.L_meta_89473
open PEqualNP.Outside.L_meta_89473.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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
def R : List Sig := vars 28
def T : Sig := 0xfff0f000fff0f000
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49, swapRows 64]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B1

namespace B2
def R : List Sig := vars 31
def T : Sig := 0x8880800088808000
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 3) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 14, 15), (0xcccccccccccccccc, 13, 15)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B1.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 14, 15), (0xcccccccccccccccc, 13, 15)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B2

namespace B3
def R : List Sig := vars 61
def T : Sig := 0xa0a0a000a0000000
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 82, swapRows 33]) (by decide +kernel) (proper_of _ (by decide))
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
def T : Sig := 0xa8808080a8808080
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 0 9) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xff00ff00ff00ff00, 19, 27)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B4.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7), (0xff00ff00ff00ff00, 19, 27)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B5

namespace B6
def R : List Sig := vars 55
def T : Sig := 0xa8a8808080808080
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B5.low
end B6

namespace B7
def R : List Sig := vars 14
def T : Sig := 0xfcc0fcc0fcc0fcc0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 48]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B7

namespace B8
def R : List Sig := vars 15
def T : Sig := 0xa880a880a880a880
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 1) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 6, 7)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B7.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 6, 7)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B8

namespace B9
def R : List Sig := vars 57
def T : Sig := 0xaaaaaa00aa000000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 66, swapRows 81]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B8.low
end B9

namespace B10
def R : List Sig := vars 11
def T : Sig := 0x8800880088008800
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 10, 11), (0xcccccccccccccccc, 9, 11), (0xff00ff00ff00ff00, 3, 11)] (by decide +kernel)
end B10

namespace B11
def R : List Sig := vars 11
def T : Sig := 0xee88ee88ee88ee88
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B11

namespace B12
def R : List Sig := vars 13
def T : Sig := 0xfaa0faa0faa0faa0
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B12

namespace B13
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
    (by decide +kernel) (proper_of _ (by decide)) B12.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xaaaaaaaaaaaaaaaa 4 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B7.low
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
    (by decide +kernel) (proper_of _ (by decide)) B10.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
theorem s4 : Slice true R T 0xf0f0f0f0f0f0f0f0 4 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B11.low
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
end B13

namespace B14
def R : List Sig := vars 31
def T : Sig := 0xe8808880e8808880
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 0 16) (raw := R)
    (T := T) (xs := [(0xffff0000ffff0000, 13, 29)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B13.low
  have he : (([(0xffff0000ffff0000, 13, 29)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B14

namespace B15
def R : List Sig := vars 47
def T : Sig := 0xe880e88088808880
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 84]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B14.low
end B15

namespace B16
def R : List Sig := vars 31
def T : Sig := 0xe8a8e880e8a8e880
theorem low : Lower true R T 8 := by
  have h := lift_ok (u := true) (ms := fixRows 16 0) (raw := R)
    (T := T) (xs := [(0xffff0000ffff0000, 3, 19)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B13.low
  have he : (([(0xffff0000ffff0000, 3, 19)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B16

namespace B17
def R : List Sig := vars 47
def T : Sig := 0xe8a8e8a8e880e880
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 84]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B16.low
end B17

namespace B18
def R : List Sig := vars 31
def T : Sig := 0xe8e8e888e8e8e888
theorem low : Lower true R T 6 := by
  have h := lift_ok (u := true) (ms := fixRows 8 16) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 5, 21)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 5, 21)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by decide
  rw [he] at h
  exact h
end B18

namespace B19
def R : List Sig := vars 55
def T : Sig := 0xe8e8e8e8e8e88888
theorem low : Lower true R T 6 := by
  exact lower_map (ms := [swapRows 83]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B18.low
end B19

namespace B20
def R : List Sig := vars 15
def T : Sig := 0xeae8eae8eae8eae8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 8 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 1, 9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B20

namespace B21
def R : List Sig := vars 23
def T : Sig := 0xeaeae8e8eaeae8e8
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B20.low
end B21

namespace B22
def R : List Sig := vars 19
def T : Sig := 0xeeee8888eeee8888
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 66]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B22

namespace B23
def R : List Sig := vars 31
def T : Sig := 0xeae8e888eae8e888
def P : Nat → Bits
  | 0 => ((0xfffffccf81ffffc7 : BitVec 64) ++ (0xff8fffe4f9ce7fdb : BitVec 64))
  | 1 => ((0xffffb33fe07c7f8 : BitVec 64) ++ (0xfff1ff9b7eb7bf24 : BitVec 64))
  | 2 => ((0xf01fc3fdfff807ff : BitVec 64) ++ (0xffe1c1f8739cc3f : BitVec 64))
  | 3 => ((0xffe0043dfffff800 : BitVec 64) ++ (0xfffe06387c1f0c7 : BitVec 64))
  | 4 => ((0x7c1ffffffff : BitVec 64) ++ (0xf000007c07fe00f8 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x24487b800594941 : BitVec 64) ++ (0x12822400680215db : BitVec 64))
  | 1 => ((0x2489004696028288 : BitVec 64) ++ (0xa5114b291294aa24 : BitVec 64))
  | 2 => ((0x41d20d552aa804d2 : BitVec 64) ++ (0x9a410569d294c2d : BitVec 64))
  | 3 => ((0xa90390a3cd34d000 : BitVec 64) ++ (0x8e49817fa7c1f042 : BitVec 64))
  | 4 => ((0xce1c220bf1c72724 : BitVec 64) ++ (0xc001027fc7fe0090 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0xf000f000f000f0 4 :=
  slice_correct (ms := fixRows 8 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B22.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0x2222222222222222 4 :=
  slice_correct (ms := fixRows 2 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xff000000ff0000 4 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
theorem s3 : Slice true R T 0xf0f00000f0f0 4 :=
  slice_correct (ms := fixRows 16 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B11.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
def w5 := combineObserved 0 w0 w2
def v0 : Closed T 6 := closeState (raw := R) properPN 6 [w5, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2), (usePool p3)] #[] ((((0x145460607c6 : Nat) >>> (((h / 7 + (((0x70a0200 : Nat) >>> ((h % 7) * 4)) &&& 15)) % 21) * 2)) &&& 3))) (by decide +kernel)
def w6 := combineObserved 3 w1 w2
def v1 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (usePool p0), (usePool p2), (usePool p3)] #[] ((((0xa00b0800d50 : Nat) >>> (((h / 8 + (((0x100d0040 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 24) * 2)) &&& 3))) (by decide +kernel)
theorem s4 : Slice true R T 0xff00ff00ff00ff00 5 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B21.low
def p4 : Pool R T := prefixPool s4 [] (by decide +kernel)
def v2 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p1), (usePool p0), (usePool p2), (usePool p4), (usePool p3)] #[v1, v0] ((((((0x40420341498520 : Nat) <<< 64) ||| 0x2020c2011202480) >>> (((h / 14 + (((0xc0806107710003 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 41) * 3)) &&& 7))) (by decide +kernel)
theorem low : Lower true R T 8 :=
  fromClosed v2 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 9, 13), (0xff00ff00ff00ff00, 5, 13), (0xffff0000ffff0000, 5, 21)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B23

namespace B24
def R : List Sig := vars 59
def T : Sig := 0xeeaaee88ee888888
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 83, swapRows 50]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B23.low
end B24

namespace B25
def R : List Sig := vars 15
def T : Sig := 0xeee8eee8eee8eee8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 8 0) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 1, 9)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 1, 9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B25

namespace B26
def R : List Sig := vars 51
def T : Sig := 0xeeeeeeeeeeee8888
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B25.low
end B26

namespace B27
def R : List Sig := vars 60
def T : Sig := 0xf0f0f000f0000000
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 66, swapRows 81, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B8.low
end B27

namespace B28
def R : List Sig := vars 25
def T : Sig := 0xaa000000aa000000
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 24, 25), (0xff00ff00ff00ff00, 17, 25), (0xffff0000ffff0000, 9, 25)] (by decide +kernel)
end B28

namespace B29
def R : List Sig := vars 27
def T : Sig := 0xaa888888aa888888
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xff00ff00ff00ff00, 17, 25), (0xffff0000ffff0000, 9, 25)] (by decide +kernel)
end B29

namespace B30
def R : List Sig := vars 29
def T : Sig := 0xaaa0a0a0aaa0a0a0
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 4, 5), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 17, 25), (0xffff0000ffff0000, 9, 25)] (by decide +kernel)
end B30

namespace B31
def R : List Sig := vars 30
def T : Sig := 0xc0c0c000c0c0c000
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xcccccccccccccccc, 12, 14), (0xf0f0f0f0f0f0f0f0, 10, 14), (0xff00ff00ff00ff00, 6, 14), (0xffff0000ffff0000, 6, 22)] (by decide +kernel)
end B31

namespace B32
def R : List Sig := vars 15
def T : Sig := 0xe8a8e8a8e8a8e8a8
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 6, 14)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 6, 14)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B32

namespace B33
def R : List Sig := vars 27
def T : Sig := 0xeeeeeeaaeeeeeeaa
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xcccccccccccccccc, 8, 10), (0xff00ff00ff00ff00, 2, 10), (0xffff0000ffff0000, 2, 18)] (by decide +kernel)
end B33

namespace B34
def R : List Sig := vars 29
def T : Sig := 0xfafafaaafafafaaa
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xf0f0f0f0f0f0f0f0, 8, 12), (0xff00ff00ff00ff00, 4, 12), (0xffff0000ffff0000, 4, 20)] (by decide +kernel)
end B34

namespace B35
def R : List Sig := vars 30
def T : Sig := 0xfffcfcfcfffcfcfc
theorem low : Lower true R T 3 := by
  exact lower_count (proper_of _ (by decide)) [(0xcccccccccccccccc, 0, 2), (0xf0f0f0f0f0f0f0f0, 0, 4), (0xff00ff00ff00ff00, 16, 24), (0xffff0000ffff0000, 8, 24)] (by decide +kernel)
end B35

namespace B36
def R : List Sig := vars 25
def T : Sig := 0xffffffaaffffffaa
theorem low : Lower true R T 2 := by
  exact lower_count (proper_of _ (by decide)) [(0xaaaaaaaaaaaaaaaa, 0, 1), (0xff00ff00ff00ff00, 0, 8), (0xffff0000ffff0000, 0, 16)] (by decide +kernel)
end B36

namespace B37
def R : List Sig := vars 31
def T : Sig := 0xeae8e8a8eae8e8a8
def P : Nat → Bits
  | 0 => ((0x7fffffcf03fffe3f : BitVec 64) ++ (0xfc7ffff0fce79ffc : BitVec 64))
  | 1 => ((0x81fff1f7fc1f1fc3 : BitVec 64) ++ (0xff87f1cf1f59e733 : BitVec 64))
  | 2 => ((0xfe07fe3bffe01ffc : BitVec 64) ++ (0x3ff87e0fe39e79c3 : BitVec 64))
  | 3 => ((0xfff80013ffffe000 : BitVec 64) ++ (0x3fff803303e07e0d : BitVec 64))
  | 4 => ((0x23ffffffff : BitVec 64) ++ (0xc000003c03ff800e : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x1041203000a52404 : BitVec 64) ++ (0x48089000d8028a5c : BitVec 64))
  | 1 => ((0xc9242052c0a0a42 : BitVec 64) ++ (0x9485219525492523 : BitVec 64))
  | 2 => ((0x2434804a554012a8 : BitVec 64) ++ (0x25504c2a26945183 : BitVec 64))
  | 3 => ((0x4920e49f9a734022 : BitVec 64) ++ (0x3a6604bf4be07e04 : BitVec 64))
  | 4 => ((0x71c7092fe39c9d33 : BitVec 64) ++ (0x44093f93ff8008 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
def a0 : List Move := []
theorem a0ok : autoOK T a0 = true := by decide +kernel
def w5 := combineObserved 3 w0 w1
def w6 := combineObserved 0 w0 w1
def w7 := combineObserved 1 w6 w2
def w8 := combineObserved 0 w0 w2
def w9 := combineObserved 3 w8 w1
theorem s0 : Slice true R T 0x303030303030303 2 :=
  slice_correct (ms := fixRows 6 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B28.low
def p0 := cutPrefix s0 []
theorem s1 : Slice true R T 0xc0c0c0c0c0c0c0c0 2 :=
  slice_correct (ms := fixRows 0 6) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B36.low
def p1 := cutPrefix s1 []
def w10 := combineObserved 1 w8 w1
def w11 := combineObserved 1 w0 w2
def w12 := combineObserved 0 w11 w1
def w13 := combineObserved 2 w1 w2
def w14 := combineObserved 1 w6 w4
def w15 := combineObserved 3 w8 w3
def w16 := combineObserved 0 w1 w2
def w17 := combineObserved 1 w8 w4
def w18 := combineObserved 1 w6 w3
def w19 := combineObserved 3 w8 w4
def w20 := combineObserved 1 w0 w1
def w21 := combineObserved 0 w20 w2
def w22 := combineObserved 1 w13 w8
def w23 := combineObserved 2 w0 w2
def w24 := combineObserved 1 w1 w2
def w25 := combineObserved 2 w2 w1
def w26 := combineObserved 3 w25 w11
def w27 := combineObserved 2 w20 w2
def w28 := combineObserved 0 w11 w3
def w29 := combineObserved 2 w20 w4
def w30 := combineObserved 0 w20 w3
def w31 := combineObserved 0 w20 w4
def w32 := combineObserved 2 w20 w3
def w33 := combineObserved 2 w23 w1
def w34 := combineObserved 0 w5 w2
def w35 := combineObserved 1 w0 w16
def w36 := combineObserved 0 w0 w24
def w37 := combineObserved 3 w16 w24
def w38 := combineObserved 1 w13 w3
def w39 := combineObserved 1 w13 w4
def w40 := combineObserved 3 w25 w3
def w41 := combineObserved 3 w25 w4
theorem s2 : Slice true R T 0xff000000ff0000 4 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p2 := cutPrefix s2 []
theorem s3 : Slice true R T 0xff00ff00ff00ff00 5 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B21.low
def p3 := cutPrefix s3 []
theorem s4 : Slice true R T 0xffff0000ffff 5 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B32.low
def p4 := cutPrefix s4 []
def w42 := combineObserved 0 w6 w2
def a1 : List Move := [swapRows 33]
theorem a1ok : autoOK T a1 = true := by decide +kernel
def a2 : List Move := [swapRows 67, swapRows 33]
theorem a2ok : autoOK T a2 = true := by decide +kernel
def a3 : List Move := [swapRows 67]
theorem a3ok : autoOK T a3 = true := by decide +kernel
def w43 := combineObserved 2 w6 w2
theorem s5 : Slice true R T 0x5555555555555555 3 :=
  slice_correct (ms := fixRows 1 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B31.low
def p5 := cutPrefix s5 []
theorem s6 : Slice true R T 0xaaaaaaaaaaaaaaaa 3 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B35.low
def p6 := cutPrefix s6 []
theorem s7 : Slice true R T 0x3333333333333333 3 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B30.low
def p7 := cutPrefix s7 []
theorem s8 : Slice true R T 0xcccccccccccccccc 3 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B34.low
def p8 := cutPrefix s8 []
def w44 := combineObserved 1 w20 w2
def w45 := combineObserved 3 w11 w1
def w46 := combineObserved 1 w23 w1
def w47 := combineObserved 3 w23 w1
def w48 := combineObserved 3 w0 w2
theorem s9 : Slice true R T 0xf0f0f0f0f0f0f0f 3 :=
  slice_correct (ms := fixRows 4 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B29.low
def p9 := cutPrefix s9 []
theorem s10 : Slice true R T 0xf0f0f0f0f0f0f0f0 3 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B33.low
def p10 := cutPrefix s10 []
def w49 := combineObserved 1 w48 w1
def w50 := combineObserved 3 w48 w1
def w51 := combineObserved 2 w0 w16
def w52 := combineObserved 3 w0 w24
def w53 := combineObserved 1 w13 w0
def w54 := combineObserved 3 w25 w0
def w55 := combineObserved 3 w13 w3
def data0 : Array Nat := #[fourWords 0x440c204713001ad1 0xb000012e1472e54b 0x468aa80356a50000 0xeb43f3445103081, fourWords 0x7efdfbf7e1440c20 0x4e1446430811440c 0x24411440c2046144 0xc20581440d50811, fourWords 0x4d34246dc625c70 0x7b94a1355e6c78d2 0x35643c62bcc14d18 0xe8c86ac0d0d05fbf, fourWords 0x9c1523981e0d5800 0xcea5a29657cbf6a 0xe950005ea52991a0 0xc290002a39ea62, fourWords 0x712dd2b150d68568 0x98559362aa2f40e5 0xb2ec000419000814 0x8d101045b000c, fourWords 0xf1a000000261000 0xd9af53375c1a764b 0x2a094000118c5519 0x4ae2e25492a5b000, fourWords 0x7daa00034099c7d 0xa00051031795c000 0x9d5928000211b 0x5502900000065900, fourWords 0xb98000d1c6940000 0x793c6bed0cd3a1 0xc06580c4693d1bd1 0x4a90009ab758826f, fourWords 0x1144202047005108 0x811440c206b1440 0xc20461440c11c614 0x40c20581440c2258, fourWords 0x471430812503c40c 0x20471440c204a144 0xc124a00510304a1 0x440c206c1440cb08, fourWords 0x4e14464c0811440 0xd508614430205814 0x408124e1440d1047 0x1440d50871440d50, fourWords 0x205c14454205c005 0x10205c144b430811 0x440c234114430334 0x10051033411440d5, fourWords 0xc2c011440c206214 0x40ef0811440c2047 0x10354205e14355f0 0x811440c206e1440c, fourWords 0xf20811440c20631 0x4408139814409105 0x81440c2c58144081 0xc581440d50811440, fourWords 0x40c204e1440d104e 0x1440c20741440e40 0x811440c118e14464 0x30461440c2073144, fourWords 0x440c20771440c2d8 0x114464204e1440c2 0x751440c20651446 0x4244100511944114, fourWords 0x6c2e085db0b8d622 0xc914408168e1780c 0x204ea040c204e144 0x6430811440c24411, fourWords 0xb6170c2e085d90bb 0x6194c31e860d0bb2 0x17642ec85de01e21 0x7642ec85de01e217, fourWords 0x3e01e217642ef00f 0x601ea177430700f1 0xbb217642ef00f10 0xbb217642ec85d90b, fourWords 0xe085de01e619442e 0xf00f30b821778078 0x85d90bbc03c42ec8 0x5d90bb2176c33586, fourWords 0xf2920f193a3a283 0x38567888986d139e 0x2c0186550c1a1764 0x2ec85d90bb2176c2, fourWords 0x81491694c2d38cc4 0x446d816271c71344 0xf85e7000088a05c1 0x84000948b6596400, fourWords 0x70f5449d8500000 0x2144ead610d5816 0x156d918355a50b08 0x49d6465c855b492, fourWords 0x79ca92388 0x554000000680001f 0x5800116800099800 0x126c62c000e41769, fourWords 0x2c13851083411443 0xb04510304a14420 0x1187515a1649450a 0x602986cc0016d400, fourWords 0x3d30c20450c140a 0x4840c12851080811 0x440cd04510b44114 0x32c140f108081144, fourWords 0x4334114408170511 0x604e14409b045119 0x3411443416051025 0xc11445811c308151, fourWords 0x451199011446418 0xc51110620c206178 0x381f08110205c785 0x7c205c1160817857, fourWords 0x5da17685df95c85d 0xa17603aa9081a270 0xc204511906614444 0x1985111065144651, fourWords 0x85da17685da17685 0xda17685da17685df 0x95c85da17685da17 0x685da17685da1768, fourWords 0x0 0x85da17685d 0xa177e572177e5721 0x7685da17685da176]
def wordAt (i : Nat) : Nat := data0[i % 32]?.getD 0
def countAt : Nat → Nat
  | 4 => 36
  | 5 => 62
  | 6 => 7
  | 7 => 1
  | _ => 0
def rowAt : Nat → Nat → Nat
  | 4, i => packedEntry wordAt (6262+i*30) 30
  | 5, i => packedEntry wordAt (2048+i*36) 36
  | 6, i => packedEntry wordAt (224+i*36) 36
  | 7, i => packedEntry wordAt (0+i*30) 30
  | _, _ => 0
def indexAt : Nat → Nat → Nat
  | 4, tag => let j := (tag / 20 + packedEntry wordAt (5234 + (tag % 20)*7) 7) % 74; packedEntry wordAt (5374 + j*12) 12
  | 5, tag => let j := (tag / 29 + packedEntry wordAt (525 + (tag % 29)*7) 7) % 110; packedEntry wordAt (728 + j*12) 12
  | 6, tag => let j := (tag / 4 + packedEntry wordAt (46 + (tag % 4)*4) 4) % 18; packedEntry wordAt (62 + j*9) 9
  | _, _ => 0
def candidatesAt : Nat → Nat → Nat → List Nat
  | 4,i,_ => let r := packedEntry wordAt (7345+i*14) 14; readField wordAt (r % 8192) (r / 8192) 3
  | 5,i,_ => let r := packedEntry wordAt (4304+i*15) 15; readField wordAt (r % 8192) (r / 8192) 3
  | 6,i,_ => let r := packedEntry wordAt (476+i*7) 7; readField wordAt (r % 32) (r / 32) 3
  | 7,i,_ => let r := packedEntry wordAt (39+i*7) 7; readField wordAt (r % 32) (r / 32) 3
  | _,_,_ => []
def book : Archive R T (asRow P) (asRow N) := ⟨#[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55], #[(joinPools p0 p1), (usePool p2), (usePool p3), (usePool p4), (joinPools p5 p6), (joinPools p7 p8), (joinPools p9 p10)], #[⟨a0,a0ok⟩, ⟨a1,a1ok⟩, ⟨a2,a2ok⟩, ⟨a3,a3ok⟩], 6, countAt, rowAt, indexAt, candidatesAt⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h4_0 : Span (book.check 4) 0 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h4_8 : Span (book.check 4) 8 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h4_16 : Span (book.check 4) 16 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h4_24 : Span (book.check 4) 24 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h4_32 : Span (book.check 4) 32 4 := scan_ok (by decide +kernel)
theorem done4 : Span (book.check 4) 0 36 := (adjacent (adjacent (adjacent h4_0 h4_8) (adjacent h4_16 h4_24)) h4_32)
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
theorem h5_32 : Span (book.check 5) 32 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_40 : Span (book.check 5) 40 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_48 : Span (book.check 5) 48 8 := scan_ok (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h5_56 : Span (book.check 5) 56 6 := scan_ok (by decide +kernel)
theorem done5 : Span (book.check 5) 0 62 := (adjacent (adjacent (adjacent h5_0 h5_8) (adjacent h5_16 h5_24)) (adjacent (adjacent h5_32 h5_40) (adjacent h5_48 h5_56)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h6_0 : Span (book.check 6) 0 7 := scan_ok (by decide +kernel)
theorem done6 : Span (book.check 6) 0 7 := h6_0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h7_0 : Span (book.check 7) 0 1 := scan_ok (by decide +kernel)
theorem done7 : Span (book.check 7) 0 1 := h7_0
theorem allRows : ∀ k ≤ 7, ∀ i < book.count k, book.check k i = true := by
  intro k hk i hi
  have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.not_lt_zero _ hi).elim
  · exact (Nat.not_lt_zero _ hi).elim
  · exact (Nat.not_lt_zero _ hi).elim
  · exact (Nat.not_lt_zero _ hi).elim
  · exact done4 i (Nat.zero_le _) hi
  · exact done5 i (Nat.zero_le _) hi
  · exact done6 i (Nat.zero_le _) hi
  · exact done7 i (Nat.zero_le _) hi
theorem low : Lower true R T 8 := by
  let c : Closed T 7 := ⟨book.vals 7 0,book.sound properPN 7 allRows 0 (by decide)⟩
  exact fromClosed c (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 6, 14), (0xffff0000ffff0000, 6, 22)] (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B37

namespace B38
def R : List Sig := vars 61
def T : Sig := 0xfaaafaa0faa0aaa0
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 83, swapRows 49]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B37.low
end B38

namespace B39
def R : List Sig := vars 15
def T : Sig := 0xe888e888e888e888
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 0 8) (raw := R)
    (T := T) (xs := [(0xff00ff00ff00ff00, 5, 13)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B0.low
  have he : (([(0xff00ff00ff00ff00, 5, 13)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B39

namespace B40
def R : List Sig := vars 54
def T : Sig := 0xfcfcc0c0c0c0c0c0
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 67, swapRows 82, swapRows 32]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B39.low
end B40

namespace B41
def R : List Sig := vars 31
def T : Sig := 0xeee8e8a8eee8e8a8
def P : Nat → Bits
  | 0 => ((0xfffff8c303ff1fc7 : BitVec 64) ++ (0xff1fffa7fabdff30 : BitVec 64))
  | 1 => ((0x3ffe3f3dfc1fe3f8 : BitVec 64) ++ (0x7fe1f8d8fd4e73cf : BitVec 64))
  | 2 => ((0xc0ffc03fffe003ff : BitVec 64) ++ (0x8ffe3f1f06739c0f : BitVec 64))
  | 3 => ((0xff0007cdfffffc00 : BitVec 64) ++ (0xfffc0680783e0f3 : BitVec 64))
  | 4 => ((0x7f1ffffffff : BitVec 64) ++ (0xf000007007fc00fc : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x824062400a50480 : BitVec 64) ++ (0x920248065014a530 : BitVec 64))
  | 1 => ((0x924841d82c0a2148 : BitVec 64) ++ (0x25209001a80852cf : BitVec 64))
  | 2 => ((0x8690090355400255 : BitVec 64) ++ (0x95426790e631805 : BitVec 64))
  | 3 => ((0x241c92579a734804 : BitVec 64) ++ (0xe99027a3783e052 : BitVec 64))
  | 4 => ((0x38e124abe39c93a6 : BitVec 64) ++ (0x4010047cc7fc00a8 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 31 P N 0
def w1 := inputObserved 31 P N 1
def w2 := inputObserved 31 P N 2
def w3 := inputObserved 31 P N 3
def w4 := inputObserved 31 P N 4
theorem s0 : Slice true R T 0x4444444444444444 4 :=
  slice_correct (ms := fixRows 1 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B1.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
theorem s1 : Slice true R T 0xf000f000f000f00 4 :=
  slice_correct (ms := fixRows 4 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B22.low
def p1 : Pool R T := prefixPool s1 [] (by decide +kernel)
theorem s2 : Slice true R T 0xff000000ff0000 4 :=
  slice_correct (ms := fixRows 8 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B0.low
def p2 : Pool R T := prefixPool s2 [] (by decide +kernel)
theorem s3 : Slice true R T 0xf0f00000f0f0000 4 :=
  slice_correct (ms := fixRows 4 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B11.low
def p3 : Pool R T := prefixPool s3 [] (by decide +kernel)
def w5 := combineObserved 1 w0 w2
def v0 : Closed T 6 := closeState (raw := R) properPN 6 [w0, w1, w2, w5, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2), (usePool p3)] #[] ((((0x6c2a0c1000 : Nat) >>> (((h / 7 + (((0x320c4 : Nat) >>> ((h % 7) * 3)) &&& 7)) % 21) * 2)) &&& 3))) (by decide +kernel)
def w6 := combineObserved 2 w1 w2
def v1 : Closed T 6 := closeState (raw := R) properPN 6 [w6, w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2), (usePool p3)] #[] ((((0xce120049002 : Nat) >>> (((h / 8 + (((0x16f10204 : Nat) >>> ((h % 8) * 4)) &&& 15)) % 23) * 2)) &&& 3))) (by decide +kernel)
theorem s4 : Slice true R T 0xffff0000ffff 5 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B32.low
def p4 : Pool R T := prefixPool s4 [] (by decide +kernel)
def v2 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w2, w3, w4]
  (fun h => chooseRoute #[(usePool p0), (usePool p1), (usePool p2), (usePool p4), (usePool p3)] #[v1, v0] ((((((0x5414a149840800 : Nat) <<< 64) ||| 0x2002020b1418480) >>> (((h / 14 + (((0x80e04033210101 : Nat) >>> ((h % 14) * 4)) &&& 15)) % 41) * 3)) &&& 7))) (by decide +kernel)
theorem low : Lower true R T 8 :=
  fromClosed v2 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 2, 3), (0xcccccccccccccccc, 1, 3), (0xf0f0f0f0f0f0f0f0, 1, 5), (0xff00ff00ff00ff00, 6, 14), (0xffff0000ffff0000, 6, 22)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B41

namespace B42
def R : List Sig := vars 62
def T : Sig := 0xfcfcfcc0fcc0ccc0
theorem low : Lower true R T 8 := by
  exact lower_map (ms := [swapRows 83, swapRows 50, swapRows 33, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B41.low
end B42

namespace B43
def R : List Sig := vars 56
def T : Sig := 0xffffff00ff000000
theorem low : Lower true R T 4 := by
  exact lower_map (ms := [swapRows 50, swapRows 65, swapRows 80]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B0.low
end B43

namespace B44
def R : List Sig := vars 15
def T : Sig := 0xfeeafeeafeeafeea
theorem low : Lower true R T 5 := by
  have h := lift_ok (u := true) (ms := fixRows 1 0) (raw := R)
    (T := T) (xs := [(0xaaaaaaaaaaaaaaaa, 0, 1)]) (by decide +kernel) (proper_of _ (by decide))
    (proper_of _ (by decide)) B7.low
  have he : (([(0xaaaaaaaaaaaaaaaa, 0, 1)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide
  rw [he] at h
  exact h
end B44

namespace B45
def R : List Sig := vars 58
def T : Sig := 0xffffffccffcccccc
theorem low : Lower true R T 5 := by
  exact lower_map (ms := [swapRows 66, swapRows 81, swapRows 16]) (by decide +kernel) (proper_of _ (by decide))
    (by decide) (by decide) (proper_of _ (by decide)) B44.low
end B45

namespace B46
def R : List Sig := vars 63
def T : Sig := 0xe8a8e880e8808880
def P : Nat → Bits
  | 0 => ((0xf81fffffffffff18 : BitVec 64) ++ (0xfff1ff1fe3ffffdb : BitVec 64))
  | 1 => ((0xffe07fffffffc7e7 : BitVec 64) ++ (0x3ffe73e7fcfffce4 : BitVec 64))
  | 2 => ((0xffff807ffc07f8ff : BitVec 64) ++ (0xc3ff9cf8ff1f1f3f : BitVec 64))
  | 3 => ((0xffffff80fff800ff : BitVec 64) ++ (0xfc0fe0ff1fe3e03f : BitVec 64))
  | 4 => ((0xffffffff00003f07 : BitVec 64) ++ (0xc00fff001ffc03c7 : BitVec 64))
  | 5 => ((0x3ff8 : BitVec 64) ++ (0xfffffe00003f8 : BitVec 64))
  | _ => 0
def N : Nat → Bits
  | 0 => ((0x6805a58b2d485208 : BitVec 64) ++ (0x77d0a50b616d6fdb : BitVec 64))
  | 1 => ((0xb1604ad556968d63 : BitVec 64) ++ (0x39665265acb6b4e4 : BitVec 64))
  | 2 => ((0xdaaa8066980729b5 : BitVec 64) ++ (0x8ebb18b0d61b1b3f : BitVec 64))
  | 3 => ((0x1cd37300e3e036de : BitVec 64) ++ (0xcc3de0de1bc3c02d : BitVec 64))
  | 4 => ((0xe71c7c7800c23fff : BitVec 64) ++ (0xd0cfff001ffc0142 : BitVec 64))
  | 5 => ((0x604003043fff : BitVec 64) ++ (0xe30fffffe0000290 : BitVec 64))
  | _ => 0
theorem properPN : properPairs T (asRow P) (asRow N) := by unfold properPairs; decide +kernel
def w0 := inputObserved 63 P N 0
def w1 := inputObserved 63 P N 1
def w2 := inputObserved 63 P N 2
def w3 := inputObserved 63 P N 3
def w4 := inputObserved 63 P N 4
def w5 := inputObserved 63 P N 5
theorem s0 : Slice true R T 0x3333333333333333 6 :=
  slice_correct (ms := fixRows 2 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B3.low
def p0 : Pool R T := prefixPool s0 [] (by decide +kernel)
def p1 : Pool R T := prefixPool s0 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s1 : Slice true R T 0xcccccccccccccccc 8 :=
  slice_correct (ms := fixRows 0 2) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B38.low
def p2 : Pool R T := prefixPool s1 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xf000f000f000f0, 0x7070707070707070)] (by decide +kernel)
theorem s2 : Slice true R T 0xff00ff00ff00ff 6 :=
  slice_correct (ms := fixRows 8 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B6.low
def p3 : Pool R T := prefixPool s2 [] (by decide +kernel)
theorem s3 : Slice true R T 0xaaaaaaaaaaaaaaaa 8 :=
  slice_correct (ms := fixRows 0 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B42.low
def p4 : Pool R T := prefixPool s3 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p5 : Pool R T := prefixPool s1 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s4 : Slice true R T 0x3030303030303030 5 :=
  slice_correct (ms := fixRows 2 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B9.low
def p6 : Pool R T := prefixPool s4 [] (by decide +kernel)
theorem s5 : Slice true R T 0xf0f0f0f0f0f0f0f0 8 :=
  slice_correct (ms := fixRows 0 4) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B24.low
def p7 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def w6 := combineObserved 2 w2 w3
def w7 := combineObserved 0 w0 w1
def w8 := combineObserved 3 w7 w2
def v0 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w8, w0, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (joinPools p1 p2), (usePool p3), (usePool p4), (usePool p5), (usePool p6), (usePool p7)] #[] ((((((0x3 : Nat) <<< 64) ||| 0x44003406e4a206a6) >>> (((h / 7 + (((0xa011614 : Nat) >>> ((h % 7) * 4)) &&& 15)) % 22) * 3)) &&& 7))) (by decide +kernel)
def p8 : Pool R T := prefixPool s3 [(3, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x7700770077007700, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p9 : Pool R T := prefixPool s3 [] (by decide +kernel)
def p10 : Pool R T := prefixPool s1 [(3, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x7700770077007700, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p11 : Pool R T := prefixPool s1 [] (by decide +kernel)
def p12 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p13 : Pool R T := prefixPool s5 [] (by decide +kernel)
theorem s6 : Slice true R T 0xffff0000ffff 8 :=
  slice_correct (ms := fixRows 16 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B15.low
def p14 : Pool R T := prefixPool s6 [] (by decide +kernel)
theorem s7 : Slice true R T 0xffff0000ffff0000 8 :=
  slice_correct (ms := fixRows 0 16) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B17.low
def p15 : Pool R T := prefixPool s7 [] (by decide +kernel)
theorem s8 : Slice true R T 0xffffffff 8 :=
  slice_correct (ms := fixRows 32 0) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B14.low
def p16 : Pool R T := prefixPool s8 [] (by decide +kernel)
theorem s9 : Slice true R T 0xffffffff00000000 8 :=
  slice_correct (ms := fixRows 0 32) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B16.low
def p17 : Pool R T := prefixPool s9 [] (by decide +kernel)
def w9 := combineObserved 3 w7 w3
def w10 := combineObserved 3 w9 w2
def v1 : Closed T 7 := closeState (raw := R) properPN 7 [w10, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p8), (usePool p9), (usePool p10), (usePool p11), (usePool p3), (usePool p12), (usePool p0), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((0xa003 : Nat) <<< 64) ||| 0x2b42580790097205) <<< 64) ||| 0x650350258b4105) >>> (((h / 11 + (((0x32470710940 : Nat) >>> ((h % 11) * 4)) &&& 15)) % 36) * 4)) &&& 15))) (by decide +kernel)
def p18 : Pool R T := prefixPool s3 [(0, 0x8888888888888888, 0xa0a0a0a0a0a0a0a0)] (by decide +kernel)
def p19 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p20 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p21 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p22 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p23 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p24 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p25 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
theorem s10 : Slice true R T 0x2020202020202020 4 :=
  slice_correct (ms := fixRows 2 5) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B43.low
def p26 : Pool R T := prefixPool s10 [] (by decide +kernel)
theorem s11 : Slice true R T 0xa0a0a0a0a0a0a0a0 5 :=
  slice_correct (ms := fixRows 0 5) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B45.low
def p27 : Pool R T := prefixPool s11 [] (by decide +kernel)
theorem s12 : Slice true R T 0xaa00aa00aa00aa 5 :=
  slice_correct (ms := fixRows 8 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B40.low
def p28 : Pool R T := prefixPool s12 [] (by decide +kernel)
def w11 := combineObserved 0 w0 w2
def w12 := combineObserved 0 w1 w2
def v2 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w11, w12, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p18), (usePool p7), (usePool p13), (usePool p11), (usePool p19), (usePool p9), (usePool p20), (usePool p21), (usePool p22), (usePool p23), (usePool p24), (usePool p25), (usePool p26), (usePool p27), (usePool p28)] #[] ((((((((((((0x7a : Nat) <<< 64) ||| 0xa819db75556b9c8a) <<< 64) ||| 0x698038698bbdc82b) <<< 64) ||| 0xa80a97a70167ae9) <<< 64) ||| 0x8b2764bab79b0790) >>> (((h / 22 + (((((((0x3 : Nat) <<< 64) ||| 0x412882406e500d2c) <<< 64) ||| 0x70430080c5000) >>> ((h % 22) * 6)) &&& 63)) % 66) * 4)) &&& 15))) (by decide +kernel)
def p29 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p30 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p31 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p32 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w13 := combineObserved 0 w2 w3
def v3 : Closed T 7 := closeState (raw := R) properPN 7 [w7, w11, w1, w13, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p29), (usePool p6), (usePool p28), (usePool p30), (usePool p31), (usePool p27), (usePool p9), (usePool p21), (usePool p32), (usePool p7)] #[] ((((((0x73431081604250 : Nat) <<< 64) ||| 0x39a509500075a035) >>> (((h / 10 + (((0x3d3c900070 : Nat) >>> ((h % 10) * 4)) &&& 15)) % 30) * 4)) &&& 15))) (by decide +kernel)
def p33 : Pool R T := prefixPool s3 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xf000f000f000f0, 0x8888888888888888)] (by decide +kernel)
def p34 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0xf000f000f000f0, 0x8888888888888888)] (by decide +kernel)
def p35 : Pool R T := prefixPool s1 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xf000f000f000f0, 0x8888888888888888)] (by decide +kernel)
def w14 := combineObserved 1 w6 w7
def v4 : Closed T 7 := closeState (raw := R) properPN 7 [w14, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p33), (usePool p9), (usePool p11), (usePool p34), (usePool p13), (usePool p12), (usePool p1), (usePool p0), (usePool p14), (usePool p15), (usePool p16), (usePool p17), (usePool p35)] #[] ((((((((0x440400300030 : Nat) <<< 64) ||| 0xa190a830235000c7) <<< 64) ||| 0x4c380234b160b901) >>> (((h / 13 + (((0x50149a00c0700000 : Nat) >>> ((h % 13) * 5)) &&& 31)) % 44) * 4)) &&& 15))) (by decide +kernel)
def v5 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w14, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p34), (usePool p13), (usePool p3), (usePool p1)] #[] ((((0x18100002040 : Nat) >>> ((h % 14) * 3)) &&& 7))) (by decide +kernel)
def p36 : Pool R T := prefixPool s3 [(0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00), (3, 0xa000a000a000a000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p37 : Pool R T := prefixPool s5 [(0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p38 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00), (3, 0xa000a000a000a000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w15 := combineObserved 0 w0 w3
def w16 := combineObserved 3 w15 w2
def v6 : Closed T 7 := closeState (raw := R) properPN 7 [w16, w11, w0, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p36), (usePool p37), (usePool p21), (usePool p38), (usePool p27), (usePool p28), (usePool p3), (usePool p26)] #[] ((((((((0x30640000006 : Nat) <<< 64) ||| 0x850710000002001) <<< 64) ||| 0x1002400801203) >>> ((h % 50) * 4)) &&& 15))) (by decide +kernel)
def p39 : Pool R T := prefixPool s3 [(2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
theorem s13 : Slice true R T 0xf000f000f000f000 5 :=
  slice_correct (ms := fixRows 0 12) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B26.low
def p40 : Pool R T := prefixPool s13 [] (by decide +kernel)
theorem s14 : Slice true R T 0xff00ff00ff00ff00 6 :=
  slice_correct (ms := fixRows 0 8) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B19.low
def p41 : Pool R T := prefixPool s14 [] (by decide +kernel)
def p42 : Pool R T := prefixPool s5 [(2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00), (3, 0xa000a000a000a0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def w17 := combineObserved 3 w6 w0
def v7 : Closed T 7 := closeState (raw := R) properPN 7 [w11, w17, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p39), (usePool p40), (usePool p41), (usePool p27), (usePool p21), (usePool p37), (usePool p26), (usePool p42), (usePool p28)] #[] ((((((0x491 : Nat) <<< 64) ||| 0x3751052087168020) >>> (((h / 7 + (((0xa2218000 : Nat) >>> ((h % 7) * 5)) &&& 31)) % 21) * 4)) &&& 15))) (by decide +kernel)
def p43 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xaa00aa00aa00aa00, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p44 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa00, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p45 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xaa00aa00aa00aa00, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p46 : Pool R T := prefixPool s0 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def w18 := combineObserved 1 w15 w12
def v8 : Closed T 7 := closeState (raw := R) properPN 7 [w0, w1, w18, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p43), (usePool p9), (usePool p13), (usePool p44), (usePool p11), (usePool p45), (usePool p46), (usePool p41), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((0x5a50300 : Nat) <<< 64) ||| 0x5324b01030100889) <<< 64) ||| 0x7320011300160900) >>> (((h / 13 + (((0x1042d0328500120 : Nat) >>> ((h % 13) * 5)) &&& 31)) % 39) * 4)) &&& 15))) (by decide +kernel)
def v9 : Closed T 7 := closeState (raw := R) properPN 7 [w15, w0, w1, w18, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p43), (usePool p9), (usePool p41)] #[] ((((0x8013 : Nat) >>> ((h % 10) * 2)) &&& 3))) (by decide +kernel)
def p47 : Pool R T := prefixPool s3 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (1, 0xcc00cc00cc00cc, 0xaa00aa00aa00aa00)] (by decide +kernel)
def p48 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p49 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (1, 0xcc00cc00cc00cc, 0xaa00aa00aa00aa00)] (by decide +kernel)
def p50 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (1, 0xcc00cc00cc00cc, 0xaa00aa00aa00aa00)] (by decide +kernel)
def w19 := combineObserved 2 w1 w3
def w20 := combineObserved 1 w19 w15
def v10 : Closed T 7 := closeState (raw := R) properPN 7 [w15, w0, w20, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p47), (usePool p48), (usePool p49), (usePool p50), (usePool p9), (usePool p26)] #[] ((((((0x3512b00202 : Nat) <<< 64) ||| 0x8100005c00218018) >>> ((h % 34) * 3)) &&& 7))) (by decide +kernel)
def p51 : Pool R T := prefixPool s1 [(1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffc0ffc0ffc0ffc0)] (by decide +kernel)
def p52 : Pool R T := prefixPool s5 [(1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffc0ffc0ffc0ffc0)] (by decide +kernel)
def p53 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p54 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffc0ffc0ffc0ffc0)] (by decide +kernel)
def p55 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (0, 0xaaaaaaaaaaaaaaaa, 0xffc0ffc0ffc0ffc0)] (by decide +kernel)
def w21 := combineObserved 1 w12 w3
def w22 := combineObserved 0 w0 w21
def v11 : Closed T 7 := closeState (raw := R) properPN 7 [w22, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p43), (usePool p51), (usePool p44), (usePool p11), (usePool p52), (usePool p13), (usePool p9), (usePool p53), (usePool p14), (usePool p15), (usePool p16), (usePool p17), (usePool p54), (usePool p55)] #[] ((((((((0xb058030ab6e : Nat) <<< 64) ||| 0x7178a68882dcc92) <<< 64) ||| 0x809522408000005) >>> (((h / 12 + (((0x100792310b37 : Nat) >>> ((h % 12) * 4)) &&& 15)) % 43) * 4)) &&& 15))) (by decide +kernel)
def p56 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xf000f000f000f0, 0xcc00cc00cc00cc00)] (by decide +kernel)
def p57 : Pool R T := prefixPool s1 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (1, 0xf000f000f000f0, 0xcc00cc00cc00cc00)] (by decide +kernel)
def p58 : Pool R T := prefixPool s1 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p59 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (1, 0xf000f000f000f0, 0xcc00cc00cc00cc00)] (by decide +kernel)
def w23 := combineObserved 0 w1 w3
def w24 := combineObserved 1 w6 w23
def v12 : Closed T 7 := closeState (raw := R) properPN 7 [w6, w0, w1, w24, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p56), (usePool p57), (usePool p58), (usePool p3), (usePool p41), (usePool p59), (usePool p6), (usePool p26), (usePool p13)] #[] ((((((((0x1 : Nat) <<< 64) ||| 0x7362000800010) <<< 64) ||| 0x8500401800800710) >>> ((h % 34) * 4)) &&& 15))) (by decide +kernel)
def p60 : Pool R T := prefixPool s3 [(0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p61 : Pool R T := prefixPool s1 [(0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p62 : Pool R T := prefixPool s1 [(0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (1, 0x8080808080808080, 0xff00ff00ff00ff00)] (by decide +kernel)
def p63 : Pool R T := prefixPool s1 [(0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0), (3, 0x8080808080808080, 0xff00ff00ff00ff00)] (by decide +kernel)
def p64 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p65 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p66 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p67 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w25 := combineObserved 0 w7 w2
def v13 : Closed T 8 := closeState (raw := R) properPN 8 [w25, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p60), (usePool p61), (usePool p7), (joinPools p0 p62), (usePool p41), (joinPools p0 p63), (usePool p14), (usePool p64), (usePool p15), (usePool p65), (usePool p16), (usePool p66), (usePool p17), (usePool p67), (usePool p20)] #[] ((((((((((((((((0x3c09a3101028 : Nat) <<< 64) ||| 0xc000a93ac2e10ef) <<< 64) ||| 0x106931d5410c23cc) <<< 64) ||| 0xdc0003e018000031) <<< 64) ||| 0x3bc771d213e12a8) <<< 64) ||| 0xe132b301e6101b83) <<< 64) ||| 0x310a503e00880700) >>> (((h / 35 + (((((((((0x281 : Nat) <<< 64) ||| 0x13c1a81411479c00) <<< 64) ||| 0x405010136c054001) <<< 64) ||| 0x608a194102041088) >>> ((h % 35) * 6)) &&& 63)) % 108) * 4)) &&& 15))) (by decide +kernel)
def p68 : Pool R T := prefixPool s3 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p69 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p70 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p71 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p72 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p73 : Pool R T := prefixPool s1 [(3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v14 : Closed T 8 := closeState (raw := R) properPN 8 [w8, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p68), (usePool p9), (usePool p13), (usePool p7), (usePool p0), (usePool p3), (usePool p6), (usePool p41), (usePool p14), (usePool p69), (usePool p15), (usePool p70), (usePool p16), (usePool p71), (usePool p17), (usePool p72), (usePool p73)] #[v0] ((((((((((((((((((((0x200619 : Nat) <<< 64) ||| 0x80d1b5ef1c123600) <<< 64) ||| 0xb02da00006d0000) <<< 64) ||| 0xc0300c0000103) <<< 64) ||| 0x684010412b1b4c50) <<< 64) ||| 0x700001179c6400) <<< 64) ||| 0x2302403004001bd) <<< 64) ||| 0x667bdca6b8031ad3) <<< 64) ||| 0x289af5c000530e9) >>> (((h / 35 + (((((((((0x8 : Nat) <<< 64) ||| 0x2808782841c72880) <<< 64) ||| 0x8208030b14100298) <<< 64) ||| 0x142022547201005) >>> ((h % 35) * 6)) &&& 63)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p74 : Pool R T := prefixPool s3 [(0, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p75 : Pool R T := prefixPool s1 [(0, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p76 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p77 : Pool R T := prefixPool s1 [(0, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x8800880088008800, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p78 : Pool R T := prefixPool s1 [(0, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x8800880088008800, 0xff00ff00ff00ff00)] (by decide +kernel)
def p79 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p80 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p81 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p82 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p83 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def w26 := combineObserved 0 w7 w3
def v15 : Closed T 8 := closeState (raw := R) properPN 8 [w26, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p74), (usePool p75), (usePool p13), (usePool p76), (joinPools p0 p77), (joinPools p0 p78), (usePool p14), (usePool p79), (usePool p15), (usePool p80), (usePool p16), (usePool p81), (usePool p17), (usePool p82), (usePool p83), (usePool p3), (usePool p6)] #[] ((((((((((((((((((((0x505d050 : Nat) <<< 64) ||| 0x168615c238820004) <<< 64) ||| 0x414014c185a95080) <<< 64) ||| 0x80918a284240b8d0) <<< 64) ||| 0x580823b904604090) <<< 64) ||| 0x18d005d13846120) <<< 64) ||| 0xe025017848c000) <<< 64) ||| 0x1000825040c4308) <<< 64) ||| 0x280008238605b40e) >>> (((h / 36 + (((((((((0x1c4001 : Nat) <<< 64) ||| 0x1f3040c922460020) <<< 64) ||| 0xc124014024000136) <<< 64) ||| 0x71402040010930c0) >>> ((h % 36) * 6)) &&& 63)) % 108) * 5)) &&& 31))) (by decide +kernel)
def p84 : Pool R T := prefixPool s3 [(1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p85 : Pool R T := prefixPool s1 [(1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p86 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p87 : Pool R T := prefixPool s3 [(1, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p88 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p89 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p90 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p91 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (1, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def w27 := combineObserved 1 w7 w3
def v16 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w27, w4, w5]
  (fun h => chooseRoute #[(usePool p84), (usePool p9), (usePool p85), (usePool p86), (usePool p41), (usePool p87), (usePool p11), (usePool p88), (usePool p89), (usePool p90), (usePool p91), (usePool p40), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((((((((((((((0x80254048 : Nat) <<< 64) ||| 0x835016400000028) <<< 64) ||| 0x8200d09000020080) <<< 64) ||| 0x38d04000000806f) <<< 64) ||| 0x6292352600494000) <<< 64) ||| 0x3c6e3a00712) <<< 64) ||| 0x86420c4120403489) <<< 64) ||| 0xcc42009380c0500e) <<< 64) ||| 0x23c0246a40a18803) >>> (((h / 37 + (((((((((0x6271c : Nat) <<< 64) ||| 0x2533855800060cd1) <<< 64) ||| 0x90414050820240c) <<< 64) ||| 0x731c040000000046) >>> ((h % 37) * 6)) &&& 63)) % 109) * 5)) &&& 31))) (by decide +kernel)
def p92 : Pool R T := prefixPool s1 [(1, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p93 : Pool R T := prefixPool s1 [(1, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p94 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p95 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p96 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def p97 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def v17 : Closed T 8 := closeState (raw := R) properPN 8 [w7, w0, w1, w2, w3, w27, w4, w5]
  (fun h => chooseRoute #[(usePool p85), (usePool p84), (usePool p0), (usePool p86), (joinPools p0 p92), (usePool p41), (joinPools p0 p93), (joinPools p0 p78), (usePool p88), (usePool p89), (usePool p90), (usePool p91), (usePool p6), (usePool p9), (usePool p11), (usePool p7), (usePool p94), (usePool p95), (usePool p96), (usePool p97)] #[] ((((((((((((((0x304b : Nat) <<< 64) ||| 0x1c98a69441080200) <<< 64) ||| 0x812060c029084273) <<< 64) ||| 0xc2d0850700000846) <<< 64) ||| 0x125ab981a40bc6) <<< 64) ||| 0x3119cd08a680aa25) >>> (((h / 22 + (((((0x1a388105186 : Nat) <<< 64) ||| 0x4650a6e0c2c08) >>> ((h % 22) * 5)) &&& 31)) % 68) * 5)) &&& 31))) (by decide +kernel)
def p98 : Pool R T := prefixPool s3 [(2, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p99 : Pool R T := prefixPool s1 [(2, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p100 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p101 : Pool R T := prefixPool s1 [(2, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x88008800880088, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p102 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p103 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p104 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p105 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (2, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p106 : Pool R T := prefixPool s3 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def w28 := combineObserved 2 w7 w3
def v18 : Closed T 8 := closeState (raw := R) properPN 8 [w28, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p98), (usePool p99), (usePool p13), (usePool p100), (joinPools p0 p101), (usePool p14), (usePool p102), (usePool p15), (usePool p103), (usePool p16), (usePool p104), (usePool p17), (usePool p105), (usePool p0), (usePool p106), (usePool p40)] #[] ((((((((((((((((((0x204461009081 : Nat) <<< 64) ||| 0x607b84050000000e) <<< 64) ||| 0x5005205b0e10b427) <<< 64) ||| 0x11a12088302c010) <<< 64) ||| 0x348b0a5000b44958) <<< 64) ||| 0xe03984048161090) <<< 64) ||| 0x2d0916124142005a) <<< 64) ||| 0x26ac864a46011da0) >>> (((h / 33 + (((((((0xc424040b00518a0 : Nat) <<< 64) ||| 0x40181a4f00510540) <<< 64) ||| 0xb0400c0081050104) >>> ((h % 33) * 6)) &&& 63)) % 99) * 5)) &&& 31))) (by decide +kernel)
def p107 : Pool R T := prefixPool s3 [(3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p108 : Pool R T := prefixPool s1 [(3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p109 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p110 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p111 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def p112 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (3, 0x8888888888888888, 0xff00ff00ff00ff00)] (by decide +kernel)
def v19 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p107), (usePool p9), (usePool p84), (usePool p108), (usePool p11), (usePool p3), (usePool p13), (usePool p12), (usePool p0), (usePool p14), (usePool p109), (usePool p15), (usePool p110), (usePool p16), (usePool p111), (usePool p17), (usePool p112)] #[v1] ((((((((((((((((((((0x300 : Nat) <<< 64) ||| 0xdc001d413140c580) <<< 64) ||| 0x504ec3bdc300c0) <<< 64) ||| 0x441a78000868210) <<< 64) ||| 0x3b8070201073a000) <<< 64) ||| 0x8d80196070380720) <<< 64) ||| 0x2203a14b38181299) <<< 64) ||| 0x80001ee480e05000) <<< 64) ||| 0x2c0091314e03007) >>> (((h / 35 + (((((((0xf7300aa091 : Nat) <<< 64) ||| 0xe000c6148003c280) <<< 64) ||| 0x300641496438107) >>> ((h % 35) * 5)) &&& 31)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p113 : Pool R T := prefixPool s1 [(3, 0x8888888888888888, 0xff00ff00ff00ff00), (3, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v20 : Closed T 8 := closeState (raw := R) properPN 8 [w9, w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (joinPools p0 p93), (usePool p84), (usePool p107), (usePool p9), (usePool p11), (usePool p28), (usePool p7), (usePool p6), (usePool p0), (usePool p74), (usePool p94), (usePool p95), (usePool p96), (usePool p97), (usePool p108), (usePool p12), (joinPools p0 p113), (usePool p109), (usePool p110), (usePool p111), (usePool p112)] #[] ((((((((((((((0x120 : Nat) <<< 64) ||| 0x72c2000e647a8699) <<< 64) ||| 0xc8506a4831c59018) <<< 64) ||| 0xcce1b512a8000194) <<< 64) ||| 0x8382a9224076016) <<< 64) ||| 0x2d0641252f05070) >>> (((h / 22 + (((((((0xb : Nat) <<< 64) ||| 0xd711211c84d10570) <<< 64) ||| 0x404000d00030f) >>> ((h % 22) * 6)) &&& 63)) % 66) * 5)) &&& 31))) (by decide +kernel)
def p114 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p115 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p116 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p117 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v21 : Closed T 8 := closeState (raw := R) properPN 8 [w7, w11, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p7), (usePool p13), (usePool p11), (usePool p19), (usePool p9), (usePool p6), (usePool p21), (usePool p114), (usePool p115), (usePool p116), (usePool p117), (usePool p27), (usePool p26)] #[v2, v3] ((((((((((((((((0xa8 : Nat) <<< 64) ||| 0x405a456b3598e7) <<< 64) ||| 0x200798c603348090) <<< 64) ||| 0xab70908000008000) <<< 64) ||| 0x2c357091b3017490) <<< 64) ||| 0x330a109a07097a74) <<< 64) ||| 0xa4d009300aa03100) >>> (((h / 33 + (((((((((0x1a : Nat) <<< 64) ||| 0xd08386a001495431) <<< 64) ||| 0xa910108327150000) <<< 64) ||| 0x1c8002340) >>> ((h % 33) * 6)) &&& 63)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p118 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p119 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p120 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p121 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v22 : Closed T 8 := closeState (raw := R) properPN 8 [w7, w0, w12, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p11), (usePool p20), (usePool p9), (usePool p13), (usePool p7), (usePool p0), (usePool p118), (usePool p119), (usePool p120), (usePool p121), (usePool p28)] #[v2] ((((((((((((((((0x9 : Nat) <<< 64) ||| 0x7917004100964115) <<< 64) ||| 0x5849410214840915) <<< 64) ||| 0x2a66980061517108) <<< 64) ||| 0x200001314b474210) <<< 64) ||| 0x5176800090485415) <<< 64) ||| 0x4519710855401311) >>> (((h / 32 + (((((((0xb006110207b470 : Nat) <<< 64) ||| 0x4000500024) <<< 64) ||| 0xc0072400060c300a) >>> ((h % 32) * 6)) &&& 63)) % 97) * 4)) &&& 15))) (by decide +kernel)
def p122 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p123 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p124 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p125 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p126 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p127 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)] (by decide +kernel)
def v23 : Closed T 8 := closeState (raw := R) properPN 8 [w7, w0, w23, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p11), (usePool p83), (usePool p9), (usePool p41), (usePool p0), (usePool p122), (usePool p123), (usePool p124), (usePool p125), (usePool p126), (usePool p6), (usePool p28), (usePool p127)] #[] ((((((((((((((((0x13 : Nat) <<< 64) ||| 0x816a1a158676455) <<< 64) ||| 0x1815100704890171) <<< 64) ||| 0x980611026641091a) <<< 64) ||| 0x1c52508915421412) <<< 64) ||| 0x1164bb0851209400) <<< 64) ||| 0x5418757199739914) >>> (((h / 33 + (((((((((0x7 : Nat) <<< 64) ||| 0x90030f2c11820841) <<< 64) ||| 0x8404300200800000) <<< 64) ||| 0x20435000c509104c) >>> ((h % 33) * 6)) &&& 63)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p128 : Pool R T := prefixPool s1 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p129 : Pool R T := prefixPool s0 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p130 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p131 : Pool R T := prefixPool s7 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p132 : Pool R T := prefixPool s8 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p133 : Pool R T := prefixPool s9 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v24 : Closed T 8 := closeState (raw := R) properPN 8 [w7, w0, w1, w13, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p128), (usePool p29), (usePool p0), (usePool p3), (usePool p40), (usePool p6), (usePool p28), (usePool p7), (usePool p13), (usePool p129), (usePool p41), (usePool p130), (usePool p131), (usePool p132), (usePool p133), (usePool p9), (usePool p127), (usePool p11), (usePool p94), (usePool p95), (usePool p96), (usePool p97)] #[v3] ((((((((((((((((0x513 : Nat) <<< 64) ||| 0x1150f338001a9e01) <<< 64) ||| 0x9883039c3210c898) <<< 64) ||| 0xcaa133da059cc242) <<< 64) ||| 0x82e0002b1986c79d) <<< 64) ||| 0x4101427338216000) <<< 64) ||| 0x130051b21a400c03) >>> (((h / 26 + (((((((0x109c471 : Nat) <<< 64) ||| 0x5010018478ce031c) <<< 64) ||| 0x41001421c0102241) >>> ((h % 26) * 6)) &&& 63)) % 79) * 5)) &&& 31))) (by decide +kernel)
def p134 : Pool R T := prefixPool s3 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p135 : Pool R T := prefixPool s6 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p136 : Pool R T := prefixPool s7 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p137 : Pool R T := prefixPool s8 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p138 : Pool R T := prefixPool s9 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v25 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p0), (usePool p6), (usePool p134), (usePool p9), (usePool p58), (usePool p11), (usePool p28), (usePool p7), (usePool p94), (usePool p95), (usePool p96), (usePool p97), (usePool p13), (usePool p1), (usePool p3), (usePool p135), (usePool p136), (usePool p137), (usePool p138)] #[v0, v5, v4] ((((((((((((((((0x85009c55d5e : Nat) <<< 64) ||| 0x3001409d00500042) <<< 64) ||| 0x28cac18069181050) <<< 64) ||| 0x136888684404d7a) <<< 64) ||| 0x4808a640241398) <<< 64) ||| 0x2b6c901380680442) <<< 64) ||| 0xd60e603206840dca) >>> (((h / 27 + (((((((0xa8706f2189840 : Nat) <<< 64) ||| 0x95044c20908001) <<< 64) ||| 0x5300c0002204500) >>> ((h % 27) * 7)) &&& 127)) % 86) * 5)) &&& 31))) (by decide +kernel)
def p139 : Pool R T := prefixPool s3 [(3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p140 : Pool R T := prefixPool s5 [(3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p141 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0x4c4c4c4c4c4c4c4c, 0xff00ff00ff00ff00)] (by decide +kernel)
def p142 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p143 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p144 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def p145 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc)] (by decide +kernel)
def w29 := combineObserved 3 w11 w1
def v26 : Closed T 8 := closeState (raw := R) properPN 8 [w29, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p139), (usePool p9), (usePool p0), (usePool p7), (usePool p61), (usePool p13), (usePool p140), (usePool p41), (joinPools p0 p141), (usePool p14), (usePool p142), (usePool p15), (usePool p143), (usePool p16), (usePool p144), (usePool p17), (usePool p145), (usePool p19)] #[] ((((((((((((((((((((0x4650 : Nat) <<< 64) ||| 0x300200b081c611c) <<< 64) ||| 0xe02800000066000) <<< 64) ||| 0xe03e0088004600e6) <<< 64) ||| 0x800000000a100068) <<< 64) ||| 0x17a4107414358) <<< 64) ||| 0x2067180033800888) <<< 64) ||| 0x264b41100200129c) <<< 64) ||| 0xe330cc6822c2b000) >>> (((h / 35 + (((((((0x526108a9329 : Nat) <<< 64) ||| 0x6000060194e27826) <<< 64) ||| 0x13842200084200a1) >>> ((h % 35) * 5)) &&& 31)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p146 : Pool R T := prefixPool s3 [(0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p147 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p148 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p149 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p150 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p151 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w30 := combineObserved 0 w11 w3
def v27 : Closed T 8 := closeState (raw := R) properPN 8 [w30, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p146), (usePool p0), (usePool p11), (usePool p147), (usePool p37), (usePool p14), (usePool p148), (usePool p15), (usePool p149), (usePool p16), (usePool p150), (usePool p17), (usePool p151), (usePool p29), (usePool p26)] #[] ((((((((((((((0x579b0041d01050b : Nat) <<< 64) ||| 0x52ca105a11511510) <<< 64) ||| 0x20d9005c6036f101) <<< 64) ||| 0x3bd0b715b555b19) <<< 64) ||| 0xdb11b079974940de) <<< 64) ||| 0xd0d87e5005418515) >>> (((h / 32 + (((((((0x2800800401470060 : Nat) <<< 64) ||| 0x819140830004c204) <<< 64) ||| 0xf10008b00d147201) >>> ((h % 32) * 6)) &&& 63)) % 95) * 4)) &&& 15))) (by decide +kernel)
theorem s15 : Slice true R T 0x2222222222222222 5 :=
  slice_correct (ms := fixRows 2 1) (by decide +kernel)
    (by decide +kernel) (proper_of _ (by decide)) B27.low
def p152 : Pool R T := prefixPool s15 [] (by decide +kernel)
def p153 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p154 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p155 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p156 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v28 : Closed T 8 := closeState (raw := R) properPN 8 [w30, w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p28), (usePool p40), (usePool p146), (usePool p19), (usePool p152), (usePool p37), (usePool p153), (usePool p154), (usePool p155), (usePool p156), (usePool p26), (usePool p147), (usePool p27), (usePool p3), (usePool p148), (usePool p149), (usePool p150), (usePool p151), (usePool p29)] #[v6] ((((((((((((0x1206b0104 : Nat) <<< 64) ||| 0x2867305cf3100ba0) <<< 64) ||| 0x1344a3148c31b1) <<< 64) ||| 0x607060d192330a02) <<< 64) ||| 0x49daa7800058462) >>> (((h / 18 + (((((0x360b200 : Nat) <<< 64) ||| 0xa394112804528820) >>> ((h % 18) * 5)) &&& 31)) % 58) * 5)) &&& 31))) (by decide +kernel)
def p157 : Pool R T := prefixPool s3 [(1, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p158 : Pool R T := prefixPool s5 [(1, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p159 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p160 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p161 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p162 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p163 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (1, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p164 : Pool R T := prefixPool s3 [(1, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w31 := combineObserved 1 w11 w3
def v29 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w31, w4, w5]
  (fun h => chooseRoute #[(usePool p157), (usePool p9), (usePool p158), (usePool p41), (usePool p159), (usePool p0), (usePool p11), (usePool p160), (usePool p161), (usePool p162), (usePool p163), (usePool p164), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((((((((((((((0x1280b4010000900 : Nat) <<< 64) ||| 0x2b1000001d42024) <<< 64) ||| 0x40109c00a0802200) <<< 64) ||| 0x37020a4240001008) <<< 64) ||| 0x1180a80146215430) <<< 64) ||| 0x3d2448c474898203) <<< 64) ||| 0x54a3880310000000) <<< 64) ||| 0x38c030000a0080) <<< 64) ||| 0x11804f00062124e7) >>> (((h / 37 + (((((((0xb08414080e0590 : Nat) <<< 64) ||| 0xa012eaf800a20044) <<< 64) ||| 0x8014071000000000) >>> ((h % 37) * 5)) &&& 31)) % 114) * 5)) &&& 31))) (by decide +kernel)
def p165 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p166 : Pool R T := prefixPool s5 [(2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p167 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p168 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p169 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p170 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (2, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w32 := combineObserved 2 w11 w3
def v30 : Closed T 8 := closeState (raw := R) properPN 8 [w32, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p39), (usePool p11), (usePool p165), (usePool p0), (usePool p166), (usePool p14), (usePool p167), (usePool p15), (usePool p168), (usePool p16), (usePool p169), (usePool p17), (usePool p170), (usePool p134), (usePool p40), (usePool p26)] #[] ((((((((((((((((((0x488a06aca91b4 : Nat) <<< 64) ||| 0x128105004a16044) <<< 64) ||| 0x102ca661da072c00) <<< 64) ||| 0xa001430000034) <<< 64) ||| 0x9561025ab3802838) <<< 64) ||| 0x4a009425004e502c) <<< 64) ||| 0xa12a4246b40a1b80) <<< 64) ||| 0x708cc1280af52421) >>> (((h / 33 + (((((((((0x14 : Nat) <<< 64) ||| 0x1c60020e39800490) <<< 64) ||| 0x4030206334004d04) <<< 64) ||| 0xf1000da04d10208a) >>> ((h % 33) * 6)) &&& 63)) % 100) * 5)) &&& 31))) (by decide +kernel)
def v31 : Closed T 8 := closeState (raw := R) properPN 8 [w32, w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p28), (usePool p146), (usePool p40), (usePool p39), (usePool p19), (usePool p152), (usePool p166), (usePool p157), (usePool p153), (usePool p154), (usePool p155), (usePool p156), (usePool p26), (usePool p165), (usePool p27), (usePool p41), (usePool p167), (usePool p168), (usePool p169), (usePool p170)] #[v7] ((((((((((((0x1f29 : Nat) <<< 64) ||| 0x4087531211902073) <<< 64) ||| 0x4e380a2028e6ba10) <<< 64) ||| 0x87a19b1611f5534a) <<< 64) ||| 0xf4916e204203cd00) >>> (((h / 18 + (((((0x170138 : Nat) <<< 64) ||| 0x7164e90080c2ec2a) >>> ((h % 18) * 5)) &&& 31)) % 54) * 5)) &&& 31))) (by decide +kernel)
def p171 : Pool R T := prefixPool s3 [(3, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p172 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p173 : Pool R T := prefixPool s5 [(3, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p174 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p175 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p176 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p177 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (3, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w33 := combineObserved 3 w11 w3
def v32 : Closed T 8 := closeState (raw := R) properPN 8 [w33, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p171), (usePool p9), (usePool p0), (usePool p3), (usePool p11), (usePool p172), (usePool p157), (usePool p173), (usePool p13), (usePool p14), (usePool p174), (usePool p15), (usePool p175), (usePool p16), (usePool p176), (usePool p17), (usePool p177), (usePool p28)] #[] ((((((((((((((((((((0x1c0ef10 : Nat) <<< 64) ||| 0x40009c0c50c60680) <<< 64) ||| 0xb01005030e53c01) <<< 64) ||| 0x738ea000100400a) <<< 64) ||| 0x94004440e70ce06) <<< 64) ||| 0x1d2938c108400201) <<< 64) ||| 0xd87000057308f638) <<< 64) ||| 0xae73407000c00296) <<< 64) ||| 0x800000005) >>> (((h / 35 + (((((((((0x84 : Nat) <<< 64) ||| 0xc1000010070030) <<< 64) ||| 0x83341241002080bc) <<< 64) ||| 0x71000420003432c0) >>> ((h % 35) * 6)) &&& 63)) % 108) * 5)) &&& 31))) (by decide +kernel)
def p178 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p179 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p180 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p181 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v33 : Closed T 8 := closeState (raw := R) properPN 8 [w11, w0, w12, w1, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p20), (usePool p9), (usePool p11), (usePool p19), (usePool p152), (usePool p26), (usePool p27), (usePool p178), (usePool p179), (usePool p180), (usePool p181), (usePool p28), (usePool p21)] #[v2] ((((((((((((((((0xc0 : Nat) <<< 64) ||| 0xb011ab5000b780b1) <<< 64) ||| 0x299a02d0618410b8) <<< 64) ||| 0xd3044052b00a0100) <<< 64) ||| 0x34a7a4591816b125) <<< 64) ||| 0xa11000418c494e11) <<< 64) ||| 0x949ba08a1001b911) >>> (((h / 32 + (((((((0x407007 : Nat) <<< 64) ||| 0x430850d228020001) <<< 64) ||| 0x4140000090212c40) >>> ((h % 32) * 5)) &&& 31)) % 98) * 4)) &&& 15))) (by decide +kernel)
def p182 : Pool R T := prefixPool s2 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p183 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p184 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p185 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p186 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v34 : Closed T 8 := closeState (raw := R) properPN 8 [w11, w0, w1, w13, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p29), (usePool p26), (usePool p31), (usePool p27), (usePool p9), (usePool p41), (usePool p28), (usePool p182), (usePool p183), (usePool p184), (usePool p185), (usePool p186), (usePool p152)] #[v3] ((((((((((((((((0x3c68830 : Nat) <<< 64) ||| 0xa095ab41171913c0) <<< 64) ||| 0x713c1a61ebb5c091) <<< 64) ||| 0x79273b2149a11bc0) <<< 64) ||| 0xba71890b0c0175b7) <<< 64) ||| 0xc150000100191110) <<< 64) ||| 0xc00d791ab1a10c) >>> (((h / 33 + (((((((((0x10 : Nat) <<< 64) ||| 0x301d02b4010c0c50) <<< 64) ||| 0x4410004000004) <<< 64) ||| 0x1031810c1000146) >>> ((h % 33) * 6)) &&& 63)) % 104) * 4)) &&& 15))) (by decide +kernel)
def p187 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p188 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p189 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p190 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p191 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p192 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def w34 := combineObserved 2 w0 w3
def v35 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w15, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p41), (usePool p187), (usePool p188), (usePool p189), (usePool p190), (usePool p191), (usePool p192), (usePool p3), (usePool p40)] #[] ((((((((((((((0x3067411 : Nat) <<< 64) ||| 0x183447305226740) <<< 64) ||| 0x1305010355190780) <<< 64) ||| 0x6471362662720065) <<< 64) ||| 0x4416808000508334) <<< 64) ||| 0x6700732007005513) >>> (((h / 29 + (((((((0x1062c : Nat) <<< 64) ||| 0x8a10804081c03100) <<< 64) ||| 0x30082120c0041ca0) >>> ((h % 29) * 5)) &&& 31)) % 87) * 4)) &&& 15))) (by decide +kernel)
def p193 : Pool R T := prefixPool s3 [(3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p194 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p195 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0x44cc44cc44cc44cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p196 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p197 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p198 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def p199 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xcccccccccccccccc)] (by decide +kernel)
def w35 := combineObserved 3 w15 w1
def v36 : Closed T 8 := closeState (raw := R) properPN 8 [w35, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p193), (usePool p9), (usePool p98), (usePool p0), (usePool p75), (usePool p13), (usePool p194), (joinPools p0 p195), (usePool p84), (usePool p48), (usePool p14), (usePool p196), (usePool p15), (usePool p197), (usePool p16), (usePool p198), (usePool p17), (usePool p199), (usePool p6), (usePool p3)] #[] ((((((((((((((((((((0x2 : Nat) <<< 64) ||| 0xa407402103804006) <<< 64) ||| 0x403a18f32cf03b42) <<< 64) ||| 0x504f20303221c21) <<< 64) ||| 0x9882a829c10a8302) <<< 64) ||| 0x1c2c0866c1868c72) <<< 64) ||| 0xdc13c58a0b24671c) <<< 64) ||| 0x103864723e242804) <<< 64) ||| 0x198a448400968452) >>> (((h / 35 + (((((((((0xaec0 : Nat) <<< 64) ||| 0x2f38b0870000432) <<< 64) ||| 0x4111d1029c028405) <<< 64) ||| 0x10108013000140) >>> ((h % 35) * 6)) &&& 63)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p200 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p201 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p202 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p203 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p204 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def v37 : Closed T 8 := closeState (raw := R) properPN 8 [w35, w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p11), (usePool p48), (usePool p98), (usePool p9), (usePool p193), (usePool p3), (usePool p74), (usePool p152), (usePool p200), (usePool p26), (usePool p201), (usePool p202), (usePool p203), (usePool p204), (usePool p0), (usePool p75), (usePool p194), (usePool p196), (usePool p197), (usePool p198), (usePool p199)] #[] ((((((((((((((0x1204c0c : Nat) <<< 64) ||| 0x490211c863080a0a) <<< 64) ||| 0x100adae0908a20) <<< 64) ||| 0x9180023c0016a0) <<< 64) ||| 0x850aa342202502e6) <<< 64) ||| 0x23d24194d128184) >>> (((h / 20 + (((((0x548d010110128 : Nat) <<< 64) ||| 0x104b0410040ca00a) >>> ((h % 20) * 6)) &&& 63)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p205 : Pool R T := prefixPool s3 [(3, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p206 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p207 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p208 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p209 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p210 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v38 : Closed T 8 := closeState (raw := R) properPN 8 [w16, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p205), (usePool p9), (usePool p39), (usePool p0), (usePool p26), (usePool p11), (usePool p206), (usePool p3), (usePool p37), (usePool p157), (usePool p200), (usePool p14), (usePool p207), (usePool p15), (usePool p208), (usePool p16), (usePool p209), (usePool p17), (usePool p210), (usePool p40)] #[v6] ((((((((((((((((((((0x82d7c : Nat) <<< 64) ||| 0xd6868022144e6014) <<< 64) ||| 0x290ae2199c2b9d1a) <<< 64) ||| 0x44424b009c5001c1) <<< 64) ||| 0x800f0002169d6a0) <<< 64) ||| 0xbc003a16f0062b84) <<< 64) ||| 0x6ab4ae6129c311ce) <<< 64) ||| 0x210ade10c6619a17) <<< 64) ||| 0x20ad843302d0000f) >>> (((h / 36 + (((((((((0x886990004f852 : Nat) <<< 64) ||| 0xf82074c286082) <<< 64) ||| 0x526000010c804) <<< 64) ||| 0x30e2800f0804284) >>> ((h % 36) * 7)) &&& 127)) % 107) * 5)) &&& 31))) (by decide +kernel)
def v39 : Closed T 8 := closeState (raw := R) properPN 8 [w16, w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p200), (usePool p39), (usePool p9), (usePool p205), (usePool p152), (usePool p48), (usePool p3), (usePool p146), (usePool p201), (usePool p202), (usePool p203), (usePool p204), (usePool p206), (usePool p26), (usePool p37), (usePool p207), (usePool p208), (usePool p209), (usePool p210)] #[] ((((((((((((((0x128a021 : Nat) <<< 64) ||| 0x5c06021cad70c077) <<< 64) ||| 0x842071ca70b48120) <<< 64) ||| 0x991191243ae614c8) <<< 64) ||| 0x1181000d031c8) <<< 64) ||| 0xd201401cc8700023) >>> (((h / 21 + (((((0x1c140 : Nat) <<< 64) ||| 0x49206003b6061002) >>> ((h % 21) * 4)) &&& 15)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p211 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p212 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p213 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p214 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v40 : Closed T 8 := closeState (raw := R) properPN 8 [w15, w0, w12, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p40), (usePool p20), (usePool p0), (usePool p3), (usePool p152), (usePool p75), (usePool p11), (usePool p48), (usePool p37), (usePool p13), (usePool p200), (usePool p211), (usePool p212), (usePool p213), (usePool p214), (usePool p60), (usePool p9), (usePool p46), (usePool p41), (usePool p201), (usePool p202), (usePool p203), (usePool p204)] #[v9, v8] ((((((((((((((0x608c0a : Nat) <<< 64) ||| 0x8a86024d4c0d8156) <<< 64) ||| 0xa0080431503034) <<< 64) ||| 0xac98aa4750c8705d) <<< 64) ||| 0x55591245066fc083) <<< 64) ||| 0x47060d38403401a2) >>> (((h / 23 + (((((0x53e058800c801 : Nat) <<< 64) ||| 0x4a47d3088b04481) >>> ((h % 23) * 5)) &&& 31)) % 69) * 5)) &&& 31))) (by decide +kernel)
def p215 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p216 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p217 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p218 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p219 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v41 : Closed T 8 := closeState (raw := R) properPN 8 [w15, w0, w23, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p83), (usePool p9), (usePool p11), (usePool p48), (usePool p215), (usePool p26), (usePool p216), (usePool p217), (usePool p218), (usePool p219), (usePool p193), (usePool p46)] #[] ((((((((((((((0x105414a017ba904 : Nat) <<< 64) ||| 0x5512a450110111) <<< 64) ||| 0xa918060108354520) <<< 64) ||| 0x70a3120446081187) <<< 64) ||| 0x991580079c019117) <<< 64) ||| 0x570a12a051a18851) >>> (((h / 32 + (((((((0x1900918c : Nat) <<< 64) ||| 0x1a708d3305015200) <<< 64) ||| 0x10100539c0100124) >>> ((h % 32) * 5)) &&& 31)) % 96) * 4)) &&& 15))) (by decide +kernel)
def p220 : Pool R T := prefixPool s5 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p221 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p222 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p223 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p224 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v42 : Closed T 8 := closeState (raw := R) properPN 8 [w19, w15, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p152), (usePool p106), (usePool p9), (usePool p3), (usePool p48), (usePool p41), (usePool p220), (usePool p26), (usePool p40), (usePool p221), (usePool p222), (usePool p223), (usePool p224), (usePool p11), (usePool p193)] #[v10] ((((((((((((((0xc14166465 : Nat) <<< 64) ||| 0xd61366a7190bb106) <<< 64) ||| 0x1611c041000bacfa) <<< 64) ||| 0x97b40ca207c10006) <<< 64) ||| 0xc1ba5101c9a00400) <<< 64) ||| 0x3421998b716e1b4d) >>> (((h / 30 + (((((((0x211e7 : Nat) <<< 64) ||| 0x6130083095e30009) <<< 64) ||| 0x110440680a000021) >>> ((h % 30) * 5)) &&& 31)) % 89) * 4)) &&& 15))) (by decide +kernel)
def p225 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p226 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p227 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p228 : Pool R T := prefixPool s8 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p229 : Pool R T := prefixPool s9 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v43 : Closed T 8 := closeState (raw := R) properPN 8 [w19, w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(joinPools p3 p41), (usePool p41), (usePool p3), (usePool p98), (usePool p9), (usePool p193), (usePool p48), (usePool p200), (usePool p40), (usePool p201), (usePool p202), (usePool p203), (usePool p204), (usePool p106), (usePool p75), (usePool p11), (usePool p225), (usePool p226), (usePool p227), (usePool p228), (usePool p229), (usePool p220), (usePool p221), (usePool p222), (usePool p223), (usePool p224)] #[] ((((((((((((((0xf0a0a0 : Nat) <<< 64) ||| 0x301d40800c05af10) <<< 64) ||| 0x2e08234e108274c8) <<< 64) ||| 0x8c2399724deb5684) <<< 64) ||| 0xad6858a8826f3494) <<< 64) ||| 0x914319c59a068cc4) >>> (((h / 21 + (((((0x380100010106118 : Nat) <<< 64) ||| 0x100e0021d2150100) >>> ((h % 21) * 6)) &&& 63)) % 72) * 5)) &&& 31))) (by decide +kernel)
def p230 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p231 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p232 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p233 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p234 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v44 : Closed T 8 := closeState (raw := R) properPN 8 [w15, w0, w1, w13, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p29), (usePool p230), (usePool p6), (usePool p9), (usePool p13), (usePool p200), (usePool p231), (usePool p232), (usePool p233), (usePool p234), (usePool p152), (usePool p205)] #[] ((((((((((((((0x119000401a4a761 : Nat) <<< 64) ||| 0x616326018671) <<< 64) ||| 0x19c0195587160678) <<< 64) ||| 0x416698aba8011a21) <<< 64) ||| 0x6a02101410907601) <<< 64) ||| 0x9669701200100189) >>> (((h / 32 + (((((((0x5e0000a0 : Nat) <<< 64) ||| 0x7d67091721c46) <<< 64) ||| 0x8006200a00001040) >>> ((h % 32) * 5)) &&& 31)) % 95) * 4)) &&& 15))) (by decide +kernel)
def p235 : Pool R T := prefixPool s1 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p236 : Pool R T := prefixPool s6 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p237 : Pool R T := prefixPool s7 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p238 : Pool R T := prefixPool s8 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p239 : Pool R T := prefixPool s9 [(0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v45 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w15, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p27), (usePool p134), (usePool p9), (usePool p152), (usePool p41), (usePool p235), (usePool p26), (usePool p3), (usePool p200), (usePool p236), (usePool p237), (usePool p238), (usePool p239), (usePool p6), (usePool p13), (usePool p205)] #[] ((((((((((((((0x711aeb718 : Nat) <<< 64) ||| 0x891180bc1e05ba81) <<< 64) ||| 0xdf330c080cc0ab02) <<< 64) ||| 0x101901c8a00895) <<< 64) ||| 0x8109920a4116b8d9) <<< 64) ||| 0xa5161801488b818c) >>> (((h / 30 + (((((((0x41180 : Nat) <<< 64) ||| 0x279c0838470002c) <<< 64) ||| 0x18624080219001) >>> ((h % 30) * 5)) &&& 31)) % 89) * 4)) &&& 15))) (by decide +kernel)
def v46 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(joinPools p3 p41), (usePool p41), (usePool p3), (usePool p39), (usePool p9), (usePool p205), (usePool p48), (usePool p152), (usePool p200), (usePool p201), (usePool p202), (usePool p203), (usePool p204), (usePool p134), (usePool p58), (usePool p6), (usePool p37), (usePool p13), (usePool p135), (usePool p136), (usePool p137), (usePool p138), (usePool p235), (usePool p236), (usePool p237), (usePool p238), (usePool p239)] #[] ((((((((((((((0x228d9e9cb6852c : Nat) <<< 64) ||| 0x6d40451620c03026) <<< 64) ||| 0xb82869579ac88c89) <<< 64) ||| 0x91201c40021a0042) <<< 64) ||| 0x83d22c1000161010) <<< 64) ||| 0x9a6102937cdc4f) >>> (((h / 21 + (((((0x8180000804 : Nat) <<< 64) ||| 0x289c2c0045538010) >>> ((h % 21) * 5)) &&& 31)) % 75) * 5)) &&& 31))) (by decide +kernel)
def p240 : Pool R T := prefixPool s3 [(3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def p241 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def p242 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xcc44cc44cc44cc44, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p243 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p244 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def p245 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def p246 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def p247 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xcccccccccccccccc)] (by decide +kernel)
def w36 := combineObserved 3 w34 w1
def v47 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w36, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p240), (usePool p9), (usePool p74), (usePool p41), (usePool p99), (usePool p13), (usePool p241), (joinPools p0 p242), (usePool p11), (usePool p243), (usePool p14), (usePool p244), (usePool p15), (usePool p245), (usePool p16), (usePool p246), (usePool p17), (usePool p247), (usePool p28), (usePool p6)] #[] ((((((((((((((((((((0x120 : Nat) <<< 64) ||| 0x42a62d9382a0061c) <<< 64) ||| 0x2a584040bd8741e4) <<< 64) ||| 0xa05000002443cc12) <<< 64) ||| 0x80001040219382e1) <<< 64) ||| 0x4000305f2044f16c) <<< 64) ||| 0xf260d4e61921800) <<< 64) ||| 0xe010821004270c82) <<< 64) ||| 0x2c02170090135ce) >>> (((h / 35 + (((((((0x5838806004b : Nat) <<< 64) ||| 0x22099ca089870012) <<< 64) ||| 0x106d41014a338001) >>> ((h % 35) * 5)) &&& 31)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p248 : Pool R T := prefixPool s3 [(3, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p249 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p250 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p251 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p252 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p253 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p254 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (3, 0xaa00aa00aa00aa, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w37 := combineObserved 3 w34 w2
def v48 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w37, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p248), (usePool p3), (usePool p9), (usePool p146), (usePool p28), (usePool p166), (usePool p0), (usePool p11), (usePool p249), (usePool p250), (usePool p40), (usePool p41), (usePool p251), (usePool p252), (usePool p253), (usePool p254), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((((((((((((((0x500 : Nat) <<< 64) ||| 0x4c9c04a40c6cc) <<< 64) ||| 0x273d2483809025e) <<< 64) ||| 0xc181cb5bc0789a8f) <<< 64) ||| 0x7b40a98002438804) <<< 64) ||| 0x816f01000018098b) <<< 64) ||| 0x8094918d3800c025) <<< 64) ||| 0xc915008001604800) <<< 64) ||| 0x2c820001e073588) >>> (((h / 35 + (((((((((0x140 : Nat) <<< 64) ||| 0x16208404402108b5) <<< 64) ||| 0x104808468411210) <<< 64) ||| 0x1c22c004104000d) >>> ((h % 35) * 6)) &&& 63)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p255 : Pool R T := prefixPool s0 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p256 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p257 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p258 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def p259 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00)] (by decide +kernel)
def v49 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w0, w12, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p40), (usePool p20), (usePool p41), (usePool p0), (usePool p28), (usePool p152), (usePool p99), (usePool p11), (usePool p243), (usePool p166), (usePool p13), (usePool p250), (usePool p211), (usePool p212), (usePool p213), (usePool p214), (usePool p60), (usePool p9), (usePool p255), (usePool p3), (usePool p256), (usePool p257), (usePool p258), (usePool p259)] #[] ((((((((((((((0xf1241ac98001 : Nat) <<< 64) ||| 0x28d80101483aec17) <<< 64) ||| 0x88805c94e4817710) <<< 64) ||| 0x4e08401985e1681) <<< 64) ||| 0x6458c96a1840ade2) <<< 64) ||| 0x42c610d16092ea8) >>> (((h / 23 + (((((((0x1b0 : Nat) <<< 64) ||| 0x890240420041c008) <<< 64) ||| 0x7180000004010186) >>> ((h % 23) * 6)) &&& 63)) % 74) * 5)) &&& 31))) (by decide +kernel)
def p260 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p261 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p262 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p263 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p264 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v50 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w0, w23, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p48), (usePool p83), (usePool p28), (usePool p41), (usePool p243), (usePool p11), (usePool p240), (usePool p26), (usePool p260), (usePool p261), (usePool p262), (usePool p263), (usePool p264), (usePool p9), (usePool p106), (usePool p255)] #[] ((((((((((((((((((0x4150c024 : Nat) <<< 64) ||| 0x2108475a4436814) <<< 64) ||| 0xc115844a92b101ac) <<< 64) ||| 0x28949139a9689a21) <<< 64) ||| 0x405a86b0344263) <<< 64) ||| 0x16360d90305291a5) <<< 64) ||| 0x622094d73044134a) <<< 64) ||| 0x62a9457a4031b400) >>> (((h / 31 + (((((((0x204d2b0 : Nat) <<< 64) ||| 0x29080a1b21e50158) <<< 64) ||| 0x9080000080009801) >>> ((h % 31) * 5)) &&& 31)) % 97) * 5)) &&& 31))) (by decide +kernel)
def p265 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p266 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p267 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p268 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p269 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v51 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w19, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p106), (usePool p9), (usePool p11), (usePool p243), (usePool p41), (usePool p193), (usePool p265), (usePool p40), (usePool p266), (usePool p267), (usePool p268), (usePool p269), (usePool p83)] #[] ((((((((((((((((0xa : Nat) <<< 64) ||| 0xa479a195006aa90b) <<< 64) ||| 0x8b1b03300206a086) <<< 64) ||| 0xb4000460a00703) <<< 64) ||| 0x48c4690606003094) <<< 64) ||| 0xa800303b908141b) <<< 64) ||| 0x6b0000a34000b029) >>> (((h / 31 + (((((((0x128601428200b0 : Nat) <<< 64) ||| 0x404116c04928210) <<< 64) ||| 0x12030800058c7) >>> ((h % 31) * 6)) &&& 63)) % 97) * 4)) &&& 15))) (by decide +kernel)
def p270 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p271 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p272 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p273 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p274 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v52 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w0, w1, w13, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p200), (usePool p29), (usePool p40), (usePool p41), (usePool p270), (usePool p28), (usePool p250), (usePool p13), (usePool p248), (usePool p271), (usePool p272), (usePool p273), (usePool p274), (usePool p9), (usePool p134)] #[] ((((((((((((((0x1a622e06000b0 : Nat) <<< 64) ||| 0x2ab5a7d4570a247d) <<< 64) ||| 0x977720b76277cd2c) <<< 64) ||| 0x202c22770f2aac32) <<< 64) ||| 0x806c8000b72cc77) <<< 64) ||| 0x2d526e5ddb223247) >>> (((h / 31 + (((((((0x2d83005 : Nat) <<< 64) ||| 0x87000944c126064a) <<< 64) ||| 0x42846003dc040008) >>> ((h % 31) * 5)) &&& 31)) % 93) * 4)) &&& 15))) (by decide +kernel)
def p275 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p276 : Pool R T := prefixPool s6 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p277 : Pool R T := prefixPool s7 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p278 : Pool R T := prefixPool s8 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p279 : Pool R T := prefixPool s9 [(2, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v53 : Closed T 8 := closeState (raw := R) properPN 8 [w34, w6, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p134), (usePool p9), (usePool p13), (usePool p250), (usePool p41), (usePool p205), (usePool p275), (usePool p6), (usePool p276), (usePool p277), (usePool p278), (usePool p279), (usePool p152), (usePool p29)] #[] ((((((((((((((((0x3 : Nat) <<< 64) ||| 0x389040aab0400c99) <<< 64) ||| 0x5a0900033a8b0b08) <<< 64) ||| 0x4061008034a3044) <<< 64) ||| 0x4906a310d7692303) <<< 64) ||| 0xb0300304140810ba) <<< 64) ||| 0xb60083b0332b0000) >>> (((h / 31 + (((((0x4660a2190500f : Nat) <<< 64) ||| 0x870100008c020005) >>> ((h % 31) * 4)) &&& 15)) % 97) * 4)) &&& 15))) (by decide +kernel)
def p280 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p281 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p282 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p283 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p284 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p285 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def w38 := combineObserved 2 w0 w12
def v54 : Closed T 8 := closeState (raw := R) properPN 8 [w38, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p7), (usePool p60), (usePool p139), (usePool p280), (usePool p9), (usePool p20), (usePool p68), (usePool p3), (usePool p152), (usePool p41), (usePool p14), (usePool p281), (usePool p15), (usePool p282), (usePool p16), (usePool p283), (usePool p17), (usePool p284), (usePool p285)] #[] ((((((((((((((((((((0x1 : Nat) <<< 64) ||| 0xa4f030a902606549) <<< 64) ||| 0x886824630266800c) <<< 64) ||| 0xe29812210c680006) <<< 64) ||| 0x5c113525a6231669) <<< 64) ||| 0x9804148049a5e431) <<< 64) ||| 0x5c08448c23a4630e) <<< 64) ||| 0x103000e3966c819c) <<< 64) ||| 0x1010c4019c601244) >>> (((h / 35 + (((((((((0x2318b : Nat) <<< 64) ||| 0x24e5803da0001050) <<< 64) ||| 0x400440002d200710) <<< 64) ||| 0x400305a3000c12c0) >>> ((h % 35) * 6)) &&& 63)) % 104) * 5)) &&& 31))) (by decide +kernel)
def p286 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p287 : Pool R T := prefixPool s1 [(0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000)] (by decide +kernel)
def p288 : Pool R T := prefixPool s1 [(0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p289 : Pool R T := prefixPool s5 [(0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p290 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p291 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p292 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p293 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p294 : Pool R T := prefixPool s1 [(0, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (3, 0xc000c000c000c000, 0xff00ff00ff00ff00)] (by decide +kernel)
def p295 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def w39 := combineObserved 0 w12 w3
def v55 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w39, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p9), (usePool p286), (joinPools p0 p287), (usePool p128), (usePool p288), (usePool p28), (usePool p289), (usePool p3), (usePool p290), (usePool p291), (usePool p292), (usePool p293), (joinPools p0 p294), (usePool p14), (usePool p15), (usePool p16), (usePool p17), (usePool p295)] #[] ((((((((((((((((((((0x1 : Nat) <<< 64) ||| 0xc0a00910388e559c) <<< 64) ||| 0x5430f1024896000) <<< 64) ||| 0xb5c14228162594e9) <<< 64) ||| 0x9200140101ced0) <<< 64) ||| 0x98c601e0424e92a) <<< 64) ||| 0x9cb49c06304e08a8) <<< 64) ||| 0xe70284013c025a8a) <<< 64) ||| 0x73b16a6380310812) >>> (((h / 33 + (((((((((0x16060228a1 : Nat) <<< 64) ||| 0x86c50200003120) <<< 64) ||| 0x1b004800744044) <<< 64) ||| 0xa080810000209) >>> ((h % 33) * 7)) &&& 127)) % 103) * 5)) &&& 31))) (by decide +kernel)
def p296 : Pool R T := prefixPool s1 [(1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p297 : Pool R T := prefixPool s5 [(1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p298 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p299 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p300 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p301 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p302 : Pool R T := prefixPool s5 [(1, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v56 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w2, w3, w21, w4, w5]
  (fun h => chooseRoute #[(usePool p296), (usePool p53), (usePool p297), (usePool p41), (usePool p9), (usePool p298), (usePool p299), (usePool p300), (usePool p301), (usePool p302), (usePool p13), (usePool p84), (usePool p11), (usePool p157), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[v11] ((((((((((((((((((((0xb11 : Nat) <<< 64) ||| 0xd08009e200a25029) <<< 64) ||| 0x11198e01148e0200) <<< 64) ||| 0x131800288a111842) <<< 64) ||| 0x185401a9a13c1823) <<< 64) ||| 0x80013b82100c4339) <<< 64) ||| 0xcc14246109405408) <<< 64) ||| 0x4211a0f390061000) <<< 64) ||| 0x5408029040810408) >>> (((h / 35 + (((((((((0x3a00 : Nat) <<< 64) ||| 0x788104f1d20663) <<< 64) ||| 0xc61c72023588cb00) <<< 64) ||| 0x33810c1080044000) >>> ((h % 35) * 6)) &&& 63)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p303 : Pool R T := prefixPool s1 [(1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def p304 : Pool R T := prefixPool s1 [(1, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v57 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w12, w1, w2, w3, w21, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p53), (joinPools p0 p303), (usePool p296), (usePool p152), (usePool p297), (usePool p20), (usePool p40), (usePool p41), (joinPools p0 p304), (joinPools p0 p294), (usePool p298), (usePool p299), (usePool p300), (usePool p301), (usePool p13), (usePool p11), (usePool p211), (usePool p212), (usePool p213), (usePool p214)] #[] ((((((((((((0x602902f0 : Nat) <<< 64) ||| 0x8dc52b40b2802028) <<< 64) ||| 0xc04a1d37ac067b4) <<< 64) ||| 0x6010529247a321) <<< 64) ||| 0x1504b21887404c05) >>> (((h / 20 + (((((0x654050da : Nat) <<< 64) ||| 0x2090e53184218c0f) >>> ((h % 20) * 5)) &&& 31)) % 60) * 5)) &&& 31))) (by decide +kernel)
def p305 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p306 : Pool R T := prefixPool s1 [(2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (3, 0xc000c000c000c0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p307 : Pool R T := prefixPool s1 [(2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p308 : Pool R T := prefixPool s5 [(2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p309 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p310 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p311 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p312 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (2, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w40 := combineObserved 2 w12 w3
def v58 : Closed T 8 := closeState (raw := R) properPN 8 [w40, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p9), (usePool p305), (joinPools p0 p306), (usePool p307), (usePool p308), (usePool p14), (usePool p309), (usePool p15), (usePool p310), (usePool p16), (usePool p311), (usePool p17), (usePool p312), (usePool p58), (usePool p152), (usePool p0), (usePool p225)] #[] ((((((((((((((((((((0x4a : Nat) <<< 64) ||| 0x259c0c01400680) <<< 64) ||| 0xc541442100445256) <<< 64) ||| 0x10015950001040) <<< 64) ||| 0x5880538da02a5456) <<< 64) ||| 0x9924581273c5f060) <<< 64) ||| 0x8d2ad65589a2010) <<< 64) ||| 0x4531ce2481a001da) <<< 64) ||| 0xe494a00280d01425) >>> (((h / 35 + (((((((0x51c108040229 : Nat) <<< 64) ||| 0xa001de10d869315e) <<< 64) ||| 0x4100400146019783) >>> ((h % 35) * 5)) &&& 31)) % 104) * 5)) &&& 31))) (by decide +kernel)
def p313 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p314 : Pool R T := prefixPool s5 [(3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p315 : Pool R T := prefixPool s1 [(3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p316 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p317 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p318 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p319 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0), (3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00)] (by decide +kernel)
def w41 := combineObserved 3 w12 w3
def v59 : Closed T 8 := closeState (raw := R) properPN 8 [w41, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p9), (usePool p313), (usePool p28), (usePool p13), (usePool p314), (usePool p84), (usePool p315), (usePool p11), (usePool p157), (usePool p0), (usePool p14), (usePool p316), (usePool p15), (usePool p317), (usePool p16), (usePool p318), (usePool p17), (usePool p319)] #[] ((((((((((((((((((((0x5028ab29 : Nat) <<< 64) ||| 0x5d0011cc844ec01d) <<< 64) ||| 0xe080002388ac3098) <<< 64) ||| 0x54b0458140511463) <<< 64) ||| 0x641c00b645148450) <<< 64) ||| 0x15502c9a7294a290) <<< 64) ||| 0x24f731c004a40216) <<< 64) ||| 0x42900102806b8222) <<< 64) ||| 0xa284473905073840) >>> (((h / 37 + (((((((((0x422704f : Nat) <<< 64) ||| 0xc43dd00724d0042) <<< 64) ||| 0xc00881c378500000) <<< 64) ||| 0x3800c1180181004) >>> ((h % 37) * 6)) &&& 63)) % 109) * 5)) &&& 31))) (by decide +kernel)
def p320 : Pool R T := prefixPool s1 [(3, 0xc0c0c0c0c0c0c0c0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0)] (by decide +kernel)
def v60 : Closed T 8 := closeState (raw := R) properPN 8 [w41, w0, w12, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p152), (usePool p20), (usePool p41), (joinPools p0 p304), (usePool p297), (usePool p13), (usePool p11), (usePool p314), (usePool p0), (usePool p289), (usePool p211), (usePool p212), (usePool p213), (usePool p214), (usePool p313), (joinPools p0 p320), (usePool p315), (usePool p316), (usePool p317), (usePool p318), (usePool p319)] #[] ((((((((((((0x4a0b46b9885a0ea4 : Nat) <<< 64) ||| 0x1653914ee846136c) <<< 64) ||| 0x43800601ce101c) <<< 64) ||| 0x3d0ef62c020148) <<< 64) ||| 0x11138d4872101) >>> (((h / 20 + (((((0x231862 : Nat) <<< 64) ||| 0x11027000645288e2) >>> ((h % 20) * 5)) &&& 31)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p321 : Pool R T := prefixPool s1 [(2, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00)] (by decide +kernel)
def p322 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00)] (by decide +kernel)
def p323 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00)] (by decide +kernel)
def p324 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00)] (by decide +kernel)
def p325 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00)] (by decide +kernel)
def p326 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xcc00cc00cc00cc00)] (by decide +kernel)
def w42 := combineObserved 2 w0 w23
def v61 : Closed T 8 := closeState (raw := R) properPN 8 [w42, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p74), (usePool p41), (usePool p321), (usePool p9), (usePool p83), (usePool p99), (usePool p240), (usePool p26), (usePool p28), (usePool p13), (usePool p322), (usePool p107), (usePool p14), (usePool p323), (usePool p15), (usePool p324), (usePool p16), (usePool p325), (usePool p17), (usePool p326), (usePool p3)] #[] ((((((((((((((((((((0x127c : Nat) <<< 64) ||| 0xa900ca5814b2881) <<< 64) ||| 0x700380cacdcb0024) <<< 64) ||| 0x578e202ad6ea5208) <<< 64) ||| 0x2146432574a4e842) <<< 64) ||| 0x94322c80d2d0f474) <<< 64) ||| 0x2a590249015742c0) <<< 64) ||| 0x89439c55acb490c0) <<< 64) ||| 0x700ab2a4021a9aa) >>> (((h / 35 + (((((((0x27802150e : Nat) <<< 64) ||| 0x5840c0058527a008) <<< 64) ||| 0x30b0400580208040) >>> ((h % 35) * 5)) &&& 31)) % 105) * 5)) &&& 31))) (by decide +kernel)
def p327 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xcccccccccccccccc)] (by decide +kernel)
def p328 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xcccccccccccccccc)] (by decide +kernel)
def p329 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xcccccccccccccccc)] (by decide +kernel)
def p330 : Pool R T := prefixPool s5 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xcccccccccccccccc)] (by decide +kernel)
def p331 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xcccccccccccccccc)] (by decide +kernel)
def p332 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xcccccccccccccccc)] (by decide +kernel)
def v62 : Closed T 8 := closeState (raw := R) properPN 8 [w19, w0, w23, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p327), (usePool p28), (usePool p9), (usePool p193), (usePool p240), (joinPools p328 p329), (usePool p330), (usePool p11), (usePool p331), (usePool p332), (usePool p328), (usePool p329), (usePool p0), (usePool p3)] #[] ((((((((((((((0x11d1bac9cc890 : Nat) <<< 64) ||| 0x9a87b179c1809aa1) <<< 64) ||| 0xc107b8d020017790) <<< 64) ||| 0xa0dc008c07021c00) <<< 64) ||| 0x9c047be7ba0b1070) <<< 64) ||| 0x8751a63abbd90ebb) >>> (((h / 30 + (((((((((0xd841 : Nat) <<< 64) ||| 0x22e38000b4219100) <<< 64) ||| 0x99a011450a00300) <<< 64) ||| 0x85082c6020200082) >>> ((h % 30) * 7)) &&& 127)) % 93) * 4)) &&& 15))) (by decide +kernel)
def p333 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p334 : Pool R T := prefixPool s1 [(3, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p335 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p336 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p337 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p338 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc00, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w43 := combineObserved 3 w23 w2
def v63 : Closed T 8 := closeState (raw := R) properPN 8 [w43, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p26), (usePool p6), (usePool p9), (usePool p333), (usePool p41), (usePool p334), (usePool p13), (usePool p295), (usePool p68), (usePool p307), (usePool p0), (usePool p289), (usePool p314), (usePool p157), (usePool p205), (usePool p14), (usePool p335), (usePool p15), (usePool p336), (usePool p16), (usePool p337), (usePool p17), (usePool p338), (usePool p3), (usePool p28)] #[] ((((((((((((((((((((0x32d20a28 : Nat) <<< 64) ||| 0x2942840588200194) <<< 64) ||| 0xf68146049cadb58e) <<< 64) ||| 0x719e939dee1908ef) <<< 64) ||| 0x7d86710e2009c006) <<< 64) ||| 0x1e075d2b63cad290) <<< 64) ||| 0x4058f60180a3a2) <<< 64) ||| 0x15a0cf81d0e728e4) <<< 64) ||| 0xa524138cee81e12) >>> (((h / 37 + (((((((((0xd7891a0 : Nat) <<< 64) ||| 0x2da1440030c73800) <<< 64) ||| 0x810c214e04014518) <<< 64) ||| 0x2081001141248081) >>> ((h % 37) * 6)) &&& 63)) % 109) * 5)) &&& 31))) (by decide +kernel)
def p339 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p340 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p341 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p342 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p343 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v64 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w23, w1, w13, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p129), (usePool p339), (usePool p28), (usePool p128), (usePool p295), (usePool p340), (usePool p341), (usePool p342), (usePool p343), (usePool p13), (usePool p11)] #[] ((((((((((((((((0x6045 : Nat) <<< 64) ||| 0x589302aa05205685) <<< 64) ||| 0x702650055803394) <<< 64) ||| 0x24aa80b485185257) <<< 64) ||| 0x5080200972029572) <<< 64) ||| 0x55556a6003074045) <<< 64) ||| 0x26b0876440092005) >>> (((h / 33 + (((((((0x1940c00035 : Nat) <<< 64) ||| 0xa734160080221100) <<< 64) ||| 0x30108f4b12038806) >>> ((h % 33) * 5)) &&& 31)) % 100) * 4)) &&& 15))) (by decide +kernel)
def p344 : Pool R T := prefixPool s3 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p345 : Pool R T := prefixPool s5 [(3, 0xf000f000f000f0, 0xcccccccccccccccc)] (by decide +kernel)
def p346 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p347 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p348 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p349 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v65 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w23, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p26), (usePool p41), (usePool p344), (usePool p6), (usePool p58), (usePool p11), (usePool p345), (usePool p3), (usePool p295), (usePool p346), (usePool p347), (usePool p348), (usePool p349), (usePool p1), (usePool p28), (usePool p13)] #[v12] ((((((((((((((((((0xf03124580 : Nat) <<< 64) ||| 0x22608884a1640288) <<< 64) ||| 0xb0200268d895a087) <<< 64) ||| 0x404405318040d0b5) <<< 64) ||| 0xac4e40c421298c59) <<< 64) ||| 0x1094144c00002428) <<< 64) ||| 0xa600a95108842d4) <<< 64) ||| 0x24061000810e08) >>> (((h / 31 + (((((((0xd0060e0401006 : Nat) <<< 64) ||| 0x2e0c304025800000) <<< 64) ||| 0x8081051203083004) >>> ((h % 31) * 6)) &&& 63)) % 97) * 5)) &&& 31))) (by decide +kernel)
def p350 : Pool R T := prefixPool s6 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p351 : Pool R T := prefixPool s7 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p352 : Pool R T := prefixPool s8 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def p353 : Pool R T := prefixPool s9 [(0, 0xcccccccccccccccc, 0xff00ff00ff00ff00)] (by decide +kernel)
def v66 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w23, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p83), (usePool p28), (joinPools p3 p41), (usePool p3), (usePool p307), (usePool p11), (usePool p345), (usePool p295), (usePool p350), (usePool p351), (usePool p352), (usePool p353), (usePool p134), (usePool p58), (usePool p344), (usePool p289), (usePool p13), (usePool p135), (usePool p136), (usePool p137), (usePool p138), (usePool p346), (usePool p347), (usePool p348), (usePool p349)] #[] ((((((((((((((0x1422808e92314 : Nat) <<< 64) ||| 0x88c1540969bc00f0) <<< 64) ||| 0x2dc0c0277092c020) <<< 64) ||| 0x1a0881c8148cf038) <<< 64) ||| 0xe8452ac411d34301) <<< 64) ||| 0x9cb5c10000032ace) >>> (((h / 22 + (((((0xa81c841c002 : Nat) <<< 64) ||| 0x480c00002134020) >>> ((h % 22) * 5)) &&& 31)) % 74) * 5)) &&& 31))) (by decide +kernel)
def p354 : Pool R T := prefixPool s1 [(3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p355 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p356 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p357 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p358 : Pool R T := prefixPool s8 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p359 : Pool R T := prefixPool s9 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def w44 := combineObserved 3 w19 w0
def v67 : Closed T 8 := closeState (raw := R) properPN 8 [w44, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p98), (usePool p0), (usePool p354), (usePool p9), (usePool p106), (usePool p75), (usePool p193), (usePool p26), (usePool p152), (usePool p13), (usePool p355), (usePool p84), (usePool p14), (usePool p356), (usePool p15), (usePool p357), (usePool p16), (usePool p358), (usePool p17), (usePool p359), (usePool p28)] #[] ((((((((((((((((((((0xad94865a0 : Nat) <<< 64) ||| 0x6e1b91481405595) <<< 64) ||| 0x6b6ace01c1554116) <<< 64) ||| 0x589645a521072e00) <<< 64) ||| 0x180a019e12054140) <<< 64) ||| 0x381458125200d270) <<< 64) ||| 0x46b74813881d220d) <<< 64) ||| 0x25a3253540ab295e) <<< 64) ||| 0x54168923c6001682) >>> (((h / 36 + (((((((((0xb2f878150006030 : Nat) <<< 64) ||| 0x4004348020e341) <<< 64) ||| 0x3811c04a0316683) <<< 64) ||| 0xa04180000200581) >>> ((h % 36) * 7)) &&& 127)) % 110) * 5)) &&& 31))) (by decide +kernel)
def p360 : Pool R T := prefixPool s1 [(3, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p361 : Pool R T := prefixPool s3 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p362 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p363 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p364 : Pool R T := prefixPool s8 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p365 : Pool R T := prefixPool s9 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (3, 0xcc00cc00cc00cc, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def w45 := combineObserved 3 w19 w2
def v68 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w1, w45, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p360), (usePool p361), (usePool p26), (usePool p40), (usePool p9), (usePool p225), (usePool p41), (usePool p362), (usePool p363), (usePool p364), (usePool p365), (usePool p0), (usePool p13), (usePool p288), (usePool p68), (usePool p308), (usePool p248), (usePool p297), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((((((((((((((0x46080a151 : Nat) <<< 64) ||| 0x4e001d4001507028) <<< 64) ||| 0x6948d45120b15944) <<< 64) ||| 0x51a8a103d050b401) <<< 64) ||| 0x49080b8b52a4039) <<< 64) ||| 0x1545a00c44820801) <<< 64) ||| 0xd853940039825280) <<< 64) ||| 0xc918153a80e8200a) <<< 64) ||| 0x96026aa014000525) >>> (((h / 36 + (((((((((0x1340c1 : Nat) <<< 64) ||| 0x48c0001800c20cf2) <<< 64) ||| 0x4000004404400008) <<< 64) ||| 0xc0014c60060c40c0) >>> ((h % 36) * 6)) &&& 63)) % 110) * 5)) &&& 31))) (by decide +kernel)
def p366 : Pool R T := prefixPool s3 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p367 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p368 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p369 : Pool R T := prefixPool s8 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p370 : Pool R T := prefixPool s9 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p371 : Pool R T := prefixPool s5 [(2, 0xcccccccccccccccc, 0xf000f000f000f000)] (by decide +kernel)
def v69 : Closed T 8 := closeState (raw := R) properPN 8 [w19, w0, w1, w13, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p40), (usePool p41), (usePool p366), (usePool p26), (usePool p3), (usePool p295), (usePool p128), (usePool p225), (usePool p13), (usePool p367), (usePool p368), (usePool p369), (usePool p370), (usePool p28), (usePool p11), (usePool p371), (usePool p58)] #[] ((((((((((((((((((0x711c : Nat) <<< 64) ||| 0xcc518403c1ab5816) <<< 64) ||| 0x1204000b3a84c) <<< 64) ||| 0x3896720c4b380006) <<< 64) ||| 0x28e77800270cec32) <<< 64) ||| 0x4c40180000129000) <<< 64) ||| 0xec4180a4a8013a9c) <<< 64) ||| 0x5088ec49c4b02d62) >>> (((h / 31 + (((((((0x58d60d : Nat) <<< 64) ||| 0x21034402c8681b01) <<< 64) ||| 0x82a8651800110020) >>> ((h % 31) * 5)) &&& 31)) % 93) * 5)) &&& 31))) (by decide +kernel)
def p372 : Pool R T := prefixPool s3 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p373 : Pool R T := prefixPool s6 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p374 : Pool R T := prefixPool s7 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p375 : Pool R T := prefixPool s8 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def p376 : Pool R T := prefixPool s9 [(2, 0xcccccccccccccccc, 0xff00ff00ff00ff00), (2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00)] (by decide +kernel)
def v70 : Closed T 8 := closeState (raw := R) properPN 8 [w19, w6, w0, w1, w2, w4, w5]
  (fun h => chooseRoute #[(usePool p225), (usePool p13), (usePool p11), (usePool p58), (usePool p41), (usePool p372), (usePool p26), (usePool p295), (usePool p373), (usePool p374), (usePool p375), (usePool p376), (usePool p128)] #[] ((((((((((((((0xb804004800508233 : Nat) <<< 64) ||| 0x90900bb59b60950) <<< 64) ||| 0xa025a94a8b8b3014) <<< 64) ||| 0x5a14590a3a003045) <<< 64) ||| 0x54a015c3478000ba) <<< 64) ||| 0x55061a950b3) >>> (((h / 31 + (((((((0x2801c41c00110 : Nat) <<< 64) ||| 0xb300200202ac400) <<< 64) ||| 0xd00030010e0006c1) >>> ((h % 31) * 6)) &&& 63)) % 97) * 4)) &&& 15))) (by decide +kernel)
def p377 : Pool R T := prefixPool s1 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def p378 : Pool R T := prefixPool s5 [(2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def p379 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def p380 : Pool R T := prefixPool s7 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def p381 : Pool R T := prefixPool s8 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def p382 : Pool R T := prefixPool s9 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xf000f000f000f000)] (by decide +kernel)
def w46 := combineObserved 2 w0 w13
def v71 : Closed T 8 := closeState (raw := R) properPN 8 [w46, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p3), (usePool p146), (usePool p0), (usePool p28), (usePool p11), (usePool p377), (usePool p41), (usePool p378), (usePool p9), (usePool p29), (usePool p166), (usePool p248), (usePool p171), (usePool p14), (usePool p379), (usePool p15), (usePool p380), (usePool p16), (usePool p381), (usePool p17), (usePool p382), (usePool p40)] #[] ((((((((((((((((((((0x20028c : Nat) <<< 64) ||| 0xaa748d29000144ba) <<< 64) ||| 0x4901ce984250000e) <<< 64) ||| 0x47a5d5814c849c07) <<< 64) ||| 0xa0e03a412024103) <<< 64) ||| 0xc9274492059da50b) <<< 64) ||| 0x949209291d2697c2) <<< 64) ||| 0x87724f4282456b8e) <<< 64) ||| 0x3a392c0027438d34) >>> (((h / 35 + (((((((((0x936b : Nat) <<< 64) ||| 0x20450400000874) <<< 64) ||| 0x820c204308504011) <<< 64) ||| 0x32c6043100002001) >>> ((h % 35) * 6)) &&& 63)) % 107) * 5)) &&& 31))) (by decide +kernel)
def p383 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xf000f000f000f000)] (by decide +kernel)
def p384 : Pool R T := prefixPool s1 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xccc0ccc0ccc0ccc, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p385 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xf000f000f000f000)] (by decide +kernel)
def p386 : Pool R T := prefixPool s7 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xf000f000f000f000)] (by decide +kernel)
def p387 : Pool R T := prefixPool s8 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xf000f000f000f000)] (by decide +kernel)
def p388 : Pool R T := prefixPool s9 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xcccccccccccccccc, 0xf000f000f000f000)] (by decide +kernel)
def w47 := combineObserved 2 w1 w13
def v72 : Closed T 8 := closeState (raw := R) properPN 8 [w47, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p9), (usePool p383), (joinPools p0 p384), (usePool p288), (usePool p41), (usePool p371), (usePool p13), (usePool p139), (usePool p308), (usePool p225), (usePool p84), (usePool p128), (usePool p193), (usePool p14), (usePool p385), (usePool p15), (usePool p386), (usePool p16), (usePool p387), (usePool p17), (usePool p388), (usePool p152), (usePool p3), (usePool p40), (usePool p28)] #[] ((((((((((((((((((((0x735406a8 : Nat) <<< 64) ||| 0x2828b8d9c3e66000) <<< 64) ||| 0x3c0c641de00000) <<< 64) ||| 0x1bcc6a900533d8c) <<< 64) ||| 0x7d26ba98d08cc018) <<< 64) ||| 0xb046885a0a8ab398) <<< 64) ||| 0x2a2a8a4a65d2f9d8) <<< 64) ||| 0xccb44c694dc630a2) <<< 64) ||| 0x2a9a60318c2144cc) >>> (((h / 36 + (((((((((0x903167 : Nat) <<< 64) ||| 0x14000640b0c01c22) <<< 64) ||| 0xc51c04550c100252) <<< 64) ||| 0xa100003000000182) >>> ((h % 36) * 6)) &&& 63)) % 110) * 5)) &&& 31))) (by decide +kernel)
def p389 : Pool R T := prefixPool s3 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p390 : Pool R T := prefixPool s1 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p391 : Pool R T := prefixPool s6 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p392 : Pool R T := prefixPool s7 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p393 : Pool R T := prefixPool s8 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def p394 : Pool R T := prefixPool s9 [(0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f000, 0xf0f0f0f0f0f0f0f0)] (by decide +kernel)
def v73 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w1, w13, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p389), (usePool p28), (usePool p390), (usePool p9), (usePool p205), (usePool p248), (usePool p13), (usePool p391), (usePool p392), (usePool p393), (usePool p394), (usePool p3)] #[] ((((((((((((((0x70c1a78b : Nat) <<< 64) ||| 0xa30a891811318800) <<< 64) ||| 0xa0b078a99091acb0) <<< 64) ||| 0xc32800991b005741) <<< 64) ||| 0xb33b0117a0a9392) <<< 64) ||| 0xa0bb0700006c1c7) >>> (((h / 30 + (((((((0x1e0280 : Nat) <<< 64) ||| 0x15514011a5612108) <<< 64) ||| 0x3100002a663180c2) >>> ((h % 30) * 5)) &&& 31)) % 88) * 4)) &&& 15))) (by decide +kernel)
def p395 : Pool R T := prefixPool s1 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p396 : Pool R T := prefixPool s5 [(3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p397 : Pool R T := prefixPool s6 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p398 : Pool R T := prefixPool s7 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p399 : Pool R T := prefixPool s8 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def p400 : Pool R T := prefixPool s9 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xaaaaaaaaaaaaaaaa)] (by decide +kernel)
def v74 : Closed T 8 := closeState (raw := R) properPN 8 [w17, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p39), (usePool p0), (usePool p26), (usePool p11), (usePool p395), (usePool p3), (usePool p396), (usePool p9), (usePool p134), (usePool p37), (usePool p205), (usePool p157), (usePool p14), (usePool p397), (usePool p15), (usePool p398), (usePool p16), (usePool p399), (usePool p17), (usePool p400), (usePool p28)] #[v7] ((((((((((((((((((((0x1c2748 : Nat) <<< 64) ||| 0xa6091e2f4d00921d) <<< 64) ||| 0x728d120a264929e8) <<< 64) ||| 0x7302a7031c98292e) <<< 64) ||| 0xa1dc0080ae900151) <<< 64) ||| 0x8da0a250748120a2) <<< 64) ||| 0x6d0034e9010104a1) <<< 64) ||| 0x6244a701d00393ce) <<< 64) ||| 0x97480541e0939e12) >>> (((h / 36 + (((((((((0x51c1 : Nat) <<< 64) ||| 0x44bbc101b0806900) <<< 64) ||| 0xc208c0030c0005ac) <<< 64) ||| 0x110f04320c141040) >>> ((h % 36) * 6)) &&& 63)) % 107) * 5)) &&& 31))) (by decide +kernel)
def v75 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w17, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p134), (usePool p41), (usePool p39), (usePool p395), (usePool p26), (usePool p28), (usePool p396), (usePool p397), (usePool p398), (usePool p399), (usePool p400), (usePool p6), (usePool p58), (usePool p37), (usePool p205), (usePool p13), (usePool p135), (usePool p136), (usePool p137), (usePool p138)] #[] ((((((((((((0x896a0a0f32bc534 : Nat) <<< 64) ||| 0x9c0394620840754) <<< 64) ||| 0x84212d8139c20680) <<< 64) ||| 0x40f2a3c0d8312) <<< 64) ||| 0x17d0060c48989021) >>> (((h / 21 + (((((0x14e9d0221080431c : Nat) <<< 64) ||| 0x50821000880040c2) >>> ((h % 21) * 6)) &&& 63)) % 64) * 5)) &&& 31))) (by decide +kernel)
def p401 : Pool R T := prefixPool s3 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xcccccccccccccccc)] (by decide +kernel)
def p402 : Pool R T := prefixPool s1 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (2, 0xaaaaaaaaaaaaaaaa, 0xcc0ccc0ccc0ccc0c)] (by decide +kernel)
def p403 : Pool R T := prefixPool s6 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xcccccccccccccccc)] (by decide +kernel)
def p404 : Pool R T := prefixPool s7 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xcccccccccccccccc)] (by decide +kernel)
def p405 : Pool R T := prefixPool s8 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xcccccccccccccccc)] (by decide +kernel)
def p406 : Pool R T := prefixPool s9 [(2, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00), (3, 0xf000f000f000f0, 0xcccccccccccccccc)] (by decide +kernel)
def w48 := combineObserved 3 w6 w1
def v76 : Closed T 8 := closeState (raw := R) properPN 8 [w0, w48, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p9), (usePool p401), (joinPools p0 p402), (usePool p58), (usePool p345), (usePool p152), (usePool p41), (usePool p403), (usePool p404), (usePool p405), (usePool p406), (usePool p307), (usePool p13), (usePool p139), (usePool p289), (usePool p295), (usePool p240), (usePool p11), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[] ((((((((((((((((((((0x480a548 : Nat) <<< 64) ||| 0xd244c13508045a5) <<< 64) ||| 0xc04a8f4310b52884) <<< 64) ||| 0x75946d1284832800) <<< 64) ||| 0x550012c1686940a0) <<< 64) ||| 0x148202ec54084701) <<< 64) ||| 0x4885150d014b1600) <<< 64) ||| 0x2b40149a800b3a5e) <<< 64) ||| 0x45152b010562aca5) >>> (((h / 36 + (((((((((0x20008aaa082800 : Nat) <<< 64) ||| 0x1190005011e163) <<< 64) ||| 0x409d003c68202081) <<< 64) ||| 0x8006000040204200) >>> ((h % 36) * 7)) &&& 127)) % 108) * 5)) &&& 31))) (by decide +kernel)
def v77 : Closed T 8 := closeState (raw := R) properPN 8 [w6, w0, w48, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p401), (usePool p26), (usePool p11), (usePool p58), (usePool p307), (usePool p345), (usePool p403), (usePool p404), (usePool p405), (usePool p406), (usePool p6), (usePool p134), (usePool p308), (usePool p289), (usePool p13), (usePool p295), (usePool p135), (usePool p136), (usePool p137), (usePool p138)] #[] ((((((((((((((0x1 : Nat) <<< 64) ||| 0x31120781e1048063) <<< 64) ||| 0x2c007b240251e681) <<< 64) ||| 0x889212710104f62e) <<< 64) ||| 0x267001400d10110f) <<< 64) ||| 0x3318c55340011140) >>> (((h / 21 + (((((0x1a2e01a14a08004 : Nat) <<< 64) ||| 0x5180300000000083) >>> ((h % 21) * 6)) &&& 63)) % 65) * 5)) &&& 31))) (by decide +kernel)
def v78 : Closed T 9 := closeState (raw := R) properPN 9 [w7, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p11), (usePool p9), (usePool p0), (usePool p13), (usePool p7), (usePool p6), (usePool p14), (usePool p94), (usePool p15), (usePool p95), (usePool p16), (usePool p96), (usePool p17), (usePool p97)] #[v18, v25, v14, v20, v19, v13, v15, v21, v22, v23, v24, v17, v16] ((((((((((((((((((((0x3 : Nat) <<< 64) ||| 0x4e101da001e493ad) <<< 64) ||| 0x6068401aac240242) <<< 64) ||| 0x480000004ef8e437) <<< 64) ||| 0xac0561021011585) <<< 64) ||| 0x81019a44a68461) <<< 64) ||| 0x930b9160342b300) <<< 64) ||| 0x2b084044813a0040) <<< 64) ||| 0x158c486846010960) >>> (((h / 35 + (((((((0x680070d9 : Nat) <<< 64) ||| 0x8f18029586e02034) <<< 64) ||| 0x40167b040050415) >>> ((h % 35) * 5)) &&& 31)) % 103) * 5)) &&& 31))) (by decide +kernel)
def v79 : Closed T 9 := closeState (raw := R) properPN 9 [w11, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p13), (usePool p9), (usePool p26), (usePool p11), (usePool p19), (usePool p27), (usePool p14), (usePool p153), (usePool p15), (usePool p154), (usePool p16), (usePool p155), (usePool p17), (usePool p156)] #[v31, v30, v26, v32, v13, v21, v28, v27, v33, v34, v29] ((((((((((((((((((((0xb40c0b : Nat) <<< 64) ||| 0x61a4016020a002a) <<< 64) ||| 0x6010121384011a50) <<< 64) ||| 0x8520081a7034ee) <<< 64) ||| 0x9c05c3641088d50) <<< 64) ||| 0x81ab5ac810082069) <<< 64) ||| 0x6b5200c4a0580) <<< 64) ||| 0x14a56f219615800) <<< 64) ||| 0x2000ab842700001) >>> (((h / 35 + (((((((((0x1 : Nat) <<< 64) ||| 0xdce2890c144e1) <<< 64) ||| 0x4f04200000314c00) <<< 64) ||| 0x2420101022c62c5) >>> ((h % 35) * 6)) &&& 63)) % 108) * 5)) &&& 31))) (by decide +kernel)
def v80 : Closed T 9 := closeState (raw := R) properPN 9 [w15, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p3), (usePool p11), (usePool p48), (usePool p13), (usePool p200), (usePool p14), (usePool p201), (usePool p15), (usePool p202), (usePool p16), (usePool p203), (usePool p17), (usePool p204)] #[v35, v43, v42, v46, v45, v37, v36, v39, v38, v15, v27, v40, v41, v44] ((((((((((((((((((((0x68 : Nat) <<< 64) ||| 0xd713032b1ece04a5) <<< 64) ||| 0x2c3ad60868000350) <<< 64) ||| 0xa01e840012912c00) <<< 64) ||| 0x1856504de06806a0) <<< 64) ||| 0x4a000008002eb38) <<< 64) ||| 0x1a058026494006e2) <<< 64) ||| 0xd26b8a7484002b5a) <<< 64) ||| 0x294b5200a001cac) >>> (((h / 34 + (((((((0xe400c1d288 : Nat) <<< 64) ||| 0xc0114431040402b2) <<< 64) ||| 0x205242888100860) >>> ((h % 34) * 5)) &&& 31)) % 104) * 5)) &&& 31))) (by decide +kernel)
def v81 : Closed T 9 := closeState (raw := R) properPN 9 [w34, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p41), (usePool p11), (usePool p243), (usePool p28), (usePool p13), (usePool p250), (usePool p14), (usePool p256), (usePool p15), (usePool p257), (usePool p16), (usePool p258), (usePool p17), (usePool p259)] #[v18, v30, v51, v53, v35, v49, v50, v52, v47, v48] ((((((((((((((((((0x11199030282003c : Nat) <<< 64) ||| 0xc33880029c0100c) <<< 64) ||| 0x540d5562a602c801) <<< 64) ||| 0x6a08042d82719870) <<< 64) ||| 0x2c800040a4052030) <<< 64) ||| 0xee4601804b0ce018) <<< 64) ||| 0xe4001801ece8300) <<< 64) ||| 0xe32900a380c70060) >>> (((h / 34 + (((((((((0x482 : Nat) <<< 64) ||| 0x21c0403100076050) <<< 64) ||| 0x804830510c604910) <<< 64) ||| 0x134100000106c009) >>> ((h % 34) * 6)) &&& 63)) % 101) * 5)) &&& 31))) (by decide +kernel)
def v82 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w12, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p9), (usePool p20), (usePool p152), (usePool p11), (usePool p13), (usePool p211), (usePool p212), (usePool p213), (usePool p214), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[v49, v58, v54, v60, v59, v13, v22, v33, v40, v55, v57, v56] ((((((((((((((((((0x2299054a408112 : Nat) <<< 64) ||| 0x4049486495b4298a) <<< 64) ||| 0x722c0729601b9922) <<< 64) ||| 0x3c709314452cca72) <<< 64) ||| 0x8aa3ca50c4144421) <<< 64) ||| 0x5401008231000400) <<< 64) ||| 0x20014af01800280a) <<< 64) ||| 0x22a58b4d9c2391aa) >>> (((h / 34 + (((((((((0xbc0 : Nat) <<< 64) ||| 0x28b1ec1017830c80) <<< 64) ||| 0x4201a0460c388100) <<< 64) ||| 0x12c30cf3870c1000) >>> ((h % 34) * 6)) &&& 63)) % 101) * 5)) &&& 31))) (by decide +kernel)
def v83 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w23, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p0), (usePool p9), (usePool p83), (usePool p28), (usePool p11), (usePool p26), (usePool p295), (usePool p3), (usePool p350), (usePool p351), (usePool p352), (usePool p353), (usePool p13), (usePool p6), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[v50, v62, v66, v65, v61, v63, v15, v23, v41, v55, v64] ((((((((((((((((((((0xa1d : Nat) <<< 64) ||| 0xd535b98f001c2129) <<< 64) ||| 0x2b5b12b198c44088) <<< 64) ||| 0x448c25031b33c82) <<< 64) ||| 0x8ae828a209529221) <<< 64) ||| 0xac701040200a122) <<< 64) ||| 0x1a43c0c832889402) <<< 64) ||| 0xa4588c45980b2680) <<< 64) ||| 0x40ad4937006ca120) >>> (((h / 35 + (((((((0x52ce000249b8 : Nat) <<< 64) ||| 0xa31082f400240800) <<< 64) ||| 0x17800140009100c2) >>> ((h % 35) * 5)) &&& 31)) % 105) * 5)) &&& 31))) (by decide +kernel)
def v84 : Closed T 9 := closeState (raw := R) properPN 9 [w19, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p9), (usePool p106), (usePool p152), (usePool p11), (usePool p13), (usePool p225), (usePool p40), (usePool p14), (usePool p226), (usePool p15), (usePool p227), (usePool p16), (usePool p228), (usePool p17), (usePool p229), (usePool p26)] #[v18, v51, v58, v70, v43, v42, v62, v69, v67, v68] ((((((((((((((((((((0xfa244411 : Nat) <<< 64) ||| 0x9a21b8ab91522001) <<< 64) ||| 0x2d03c00c08407bc8) <<< 64) ||| 0x8b5a6cbcc211849) <<< 64) ||| 0x12463d2f20a006) <<< 64) ||| 0xac876a44664de4a9) <<< 64) ||| 0x9215810058080018) <<< 64) ||| 0x800180241de65e94) <<< 64) ||| 0x711aa7aed7591a1) >>> (((h / 34 + (((((((0x32301486609 : Nat) <<< 64) ||| 0xd15834929ca900d0) <<< 64) ||| 0x300064b9c0130087) >>> ((h % 34) * 5)) &&& 31)) % 109) * 5)) &&& 31))) (by decide +kernel)
def v85 : Closed T 9 := closeState (raw := R) properPN 9 [w0, w1, w13, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p29), (usePool p128), (usePool p3), (usePool p9), (usePool p28), (usePool p13), (usePool p130), (usePool p131), (usePool p132), (usePool p133), (usePool p11), (usePool p40), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[v52, v69, v73, v71, v72, v24, v27, v34, v44, v55, v64] ((((((((((((((((((((0x88 : Nat) <<< 64) ||| 0x93818539825040) <<< 64) ||| 0x2f418e5280200800) <<< 64) ||| 0x600260001c06e448) <<< 64) ||| 0x19c002892502cc02) <<< 64) ||| 0xa5013a8064d14540) <<< 64) ||| 0xac309ab7d5254a4) <<< 64) ||| 0xc5865015044880) <<< 64) ||| 0x645d3a24905015c7) >>> (((h / 35 + (((((((((0x1483 : Nat) <<< 64) ||| 0xe8e0821cd26a0080) <<< 64) ||| 0xc414308200204010) <<< 64) ||| 0x3046186080003007) >>> ((h % 35) * 6)) &&& 63)) % 105) * 5)) &&& 31))) (by decide +kernel)
def v86 : Closed T 9 := closeState (raw := R) properPN 9 [w6, w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p41), (usePool p9), (usePool p134), (usePool p11), (usePool p58), (usePool p13), (usePool p14), (usePool p135), (usePool p15), (usePool p136), (usePool p16), (usePool p137), (usePool p17), (usePool p138)] #[v30, v53, v58, v70, v25, v46, v45, v75, v66, v65, v77, v73, v74, v76] ((((((((((((((((((((0x71a : Nat) <<< 64) ||| 0x4ab000ad0b4a629d) <<< 64) ||| 0xb1144220025b954) <<< 64) ||| 0x75aca0310ab2c002) <<< 64) ||| 0x29c186b5364800b0) <<< 64) ||| 0x9a265007692a961) <<< 64) ||| 0x5e32ad2e291672c8) <<< 64) ||| 0x20114214db92ec4) <<< 64) ||| 0x50251a10220000eb) >>> (((h / 34 + (((((((((0x6a622007000 : Nat) <<< 64) ||| 0xa205001e00001020) <<< 64) ||| 0xc00d030400402040) <<< 64) ||| 0x8000105800a08002) >>> ((h % 34) * 7)) &&& 127)) % 106) * 5)) &&& 31))) (by decide +kernel)
def v87 : Closed T 10 := closeState (raw := R) properPN 10 [w0, w1, w2, w3, w4, w5]
  (fun h => chooseRoute #[(usePool p9), (usePool p11), (usePool p13), (usePool p14), (usePool p15), (usePool p16), (usePool p17)] #[v81, v84, v86, v78, v79, v80, v82, v83, v85] ((((((((((((0x40e506d : Nat) <<< 64) ||| 0x2135061344012562) <<< 64) ||| 0x59603c5f06100060) <<< 64) ||| 0xb22040546703050) <<< 64) ||| 0x50000002332a8400) >>> (((h / 20 + (((((0x409200080 : Nat) <<< 64) ||| 0x180e002d6d5981c) >>> ((h % 20) * 5)) &&& 31)) % 71) * 4)) &&& 15))) (by decide +kernel)
theorem low : Lower true R T 11 :=
  fromClosed v87 (by decide +kernel) [(0xaaaaaaaaaaaaaaaa, 6, 7), (0xcccccccccccccccc, 5, 7), (0xf0f0f0f0f0f0f0f0, 3, 7), (0xff00ff00ff00ff00, 3, 11), (0xffff0000ffff0000, 13, 29), (0xffffffff00000000, 13, 45)]
    (proper_of _ (by decide)) (by decide +kernel) (by decide)
end B46

def fullRoots : List Sig := inputs
def fullWord : Sig := 0xe8a8e880e8808880
theorem fullBound : Lower true fullRoots fullWord 11 := by
  intro p bank h hit
  have hlow := B46.low p bank h hit
  omega
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (3903383680 * 2 ^ 32 + 3900737664)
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
  unfold PEqualNP.Outside.L_meta_89473.Model.Repr at out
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

def mono : List Gate := [⟨.and, [2, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [10, 16]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono, 17⟩ (List.ofFn x) = posted x := by decide +kernel

theorem solve (low : Lower true fullRoots fullWord 11) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383680 * 2 ^ 32 + 3900737664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383680 * 2 ^ 32 + 3900737664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
end PEqualNP.Outside.L_meta_89473

open PEqualNP.Outside.L_meta_89473 in
theorem PEqualNP.Outside.L_meta_89473 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383680 * 2 ^ 32 + 3900737664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383680 * 2 ^ 32 + 3900737664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve fullBound
