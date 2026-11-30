import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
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

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 512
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

def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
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
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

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
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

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

abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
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
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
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
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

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

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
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
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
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
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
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
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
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

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model

namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Atlas := Nat × List Decor × Sig × (Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → Nat) × (Nat → Nat → Nat)

def top (g : Atlas) := g.1
def first (g : Atlas) := g.2.1
def target (g : Atlas) := g.2.2.1
def count (g : Atlas) := g.2.2.2.1
def record (g : Atlas) := g.2.2.2.2.1
def tip (g : Atlas) := g.2.2.2.2.2.1
def locate (g : Atlas) := g.2.2.2.2.2.2
def items (g : Atlas) (k i : Nat) : List Decor :=
  let d := top g-k
  let v := record g k i
  selectLive (v >>> (10*d)) (decodeBank d v (first g))
def vals (g : Atlas) (k i : Nat) := (items g k i).map Prod.fst
def roots (g : Atlas) := (first g).map Prod.fst

def SBf (j : Nat) : Nat := [6, 2, 7, 5, 6, 6].getD j 0

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let b := v % 256
    (b/36,raw.getD (b/6 % 6) zero,raw.getD (b % 6) zero)::tips raw (v >>> 8) n

def deadTest (raw : List Sig) (ws : List Sig) (k hint : Nat) : Bool :=
  let j := min ((hint % 8)-1) 5
  let d := neg (raw.getD j zero)
  let cs := tips raw (hint >>> 6) (hint/8 % 8)
  (makePool true d raw cs).any (fun pool => poolCut true d (SBf j) k cs.length pool ws)

def mirrorSteps : List Move := []

def variant (g : Atlas) (code : Nat) (ws : List Sig) : List Sig :=
  if code % 2 == 1 && autoOK (target g) mirrorSteps then ws.map (movedWord mirrorSteps.reverse) else ws

theorem variant_ok {g k ws} (h : Impossible true (target g) k (List.toFinset ws)) (code : Nat) :
    Impossible true (target g) k (variant g code ws).toFinset := by
  unfold variant
  split
  next e =>
    simp only [Bool.and_eq_true] at e
    exact rotate_excluded h _ e.2
  next => exact h

def links (g : Atlas) (k tag : Nat) : List (List Sig) :=
  let code := locate g k tag
  let row := code / 2
  if row < count g k then [variant g code (vals g k row)] else []

def checkRow (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  let h := tip g k i
  decide vs.Nodup && !vs.contains (target g) &&
    (if h != 0 then deadTest (roots g) vs k h else
      testAll (k,ws.length,ws,preCov true ws,[],links g (k-1)) ws)

def Ready (g : Atlas) (r s : Fin 152 → Row) :=
  properPairs (target g) r s ∧ (∀ a ∈ first g, faithful r s a) ∧
    ∀ k i, i < count g k → tip g k i ≠ 0 →
      Slice true (roots g) (target g) (neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) (SBf (min ((tip g k i % 8)-1) 5))

theorem checked {g : Atlas} {r s} (ready : Ready g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, checkRow g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h := good k (by omega) i hi
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hn : tip g k i = 0
    · simp only [hn,bne_self_eq_false, Bool.false_eq_true,ite_false] at h
      by_cases hk : k=0
      · subst k
        intro n cap run
        have : n=0 := by omega
        subst n
        have hm : target g ∈ (vals g 0 i).toFinset := run.1 ▸ Finset.mem_singleton_self _
        exact h.1.2 (List.mem_toFinset.mp hm)
      apply node_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
      · intro a ha
        exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
      · simp
      · intro tag xs hx
        simp only [links] at hx
        split at hx
        next le =>
          obtain rfl := List.mem_singleton.mp hx
          exact variant_ok (ih (k-1) (by omega) (fun l hl => good l (by omega)) _ le) _
        next => simp at hx
    · simp only [bne_iff_ne.mpr hn, ite_true] at h
      have test := h.2
      simp only [deadTest,Option.any_eq_true] at test
      obtain ⟨bank,he,hc⟩ := test
      exact poolCut_sound (ready.2.2 k i hi hn) _ he h.1.1 hc

def segment (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && segment test start n

theorem segmentRange {test start n} (h : segment test start n=true) (i : Nat)
    (lo : start ≤ i) (hi : i<start+n) : test i=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    simp only [segment,Bool.and_eq_true] at h
    by_cases eq : i=start+n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (lt_of_le_of_ne (Nat.le_of_lt_succ hi) eq)

def blockOK (g : Atlas) (k start n : Nat) := segment (checkRow g k) start n

theorem block_range {g k a n} (h : blockOK g k a n=true) (i : Nat)
    (lo : a ≤ i) (hi : i<a+n) : checkRow g k i=true := segmentRange h i lo hi

def Interval (g : Atlas) (k start n : Nat) := ∀ i : Nat, start ≤ i → i < start+n → checkRow g k i=true
theorem concat {g k a m n} (x : Interval g k a m) (y : Interval g k (a+m) n) :
    Interval g k a (m+n) := by
  intro i lo hi
  by_cases mid : i<a+m
  · exact x i lo mid
  · exact y i (Nat.le_of_not_gt mid) (Nat.add_assoc a m n ▸ hi)

end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling

namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
def s0K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s0K4 : Nat → Nat
  | 0 => 0xcd5306501029008003a1610807be43bc43be42bc42bf41bd41be40bc40de30dc30ee20ec20f610f410
  | _ => 0
def s0K3 : Nat → Nat
  | 0 => 0x3800221800414610004b94a438f29c851c5350658a4a0ce14141e418041b040043a060087808010
  | _ => 0
def s0N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 14
  | 3 => 9
  | _ => 0
def s0R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s0K5 (i*5) 5
  | 4 => packedAt s0K4 (i*16) 16
  | 3 => packedAt s0K3 (i*27) 27
  | _ => 0
def s0I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s0K5 (6+((h/1+packedAt s0K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s0K4 (244+((h/4+packedAt s0K4 (224+(h % 4)*5) 5) % 17)*5) 5
  | 3 => packedAt s0K3 (255+((h/3+packedAt s0K3 (243+(h % 3)*4) 4) % 12)*5) 5
  | _ => 0
def s0Pos : Nat → Bits
  | 1 => 0xffffffffffffffffffffffffffffffffffffff
  | 2 => 0xfffffff807ffffffffffff80fffffffffc3fff
  | 3 => 0xff83fffff803ffff807fffff01fff807ffc7c7
  | 4 => 0xffc1ffffffc01ffff807ffffe03fff807f8f8
  | 5 => 0xf0001ffffffffe0000007ffffffc000007ff00
  | _ => 0
def s0Neg : Nat → Bits
  | 1 => 0x21108259092492588909168b162c5b4b49db5b
  | 2 => 0x422104af424924a952522b40ab56ad95942dad
  | 3 => 0x847609325762393247644dd5819b30c6e6c6c6
  | 4 => 0xe843b1c46473b1c4644771e6cd03c6e0c770f0
  | 5 => 0xf7bde078783c1f878787e78f1e2070707bf00
  | _ => 0
def s0Atlas : Atlas := ⟨5,rawDecor 62 s0Pos s0Neg, 0xccc0c000c0c0c000ccc0c000c0c0c000ccc0c000c0c0c000ccc0c000c0c0c000ccc0c000c0c0c000ccc0c000c0c0c000ccc0c000c0c0c000ccc0c000c0c0c000, s0N, s0R, (fun _ _ => 0), s0I⟩
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
def s1K1 : Nat → Nat
  | 0 => 0x7
  | _ => 0
def s1N (k : Nat) : Nat :=
  match k with
  | 1 => 1
  | _ => 0
def s1R (k i : Nat) : Nat :=
  match k with
  | 1 => packedAt s1K1 (i*3) 3
  | _ => 0
def s1I (k h : Nat) : Nat :=
  match k with
  | 1 => packedAt s1K1 (4+((h/1+packedAt s1K1 (3+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s1Pos : Nat → Bits
  | 0 => 0xffffffffffffffffffffffffffffffffffffff
  | 3 => 0xffffffffffffffffffffffffffffffffffde73
  | 5 => 0x6f9c
  | _ => 0
def s1Neg : Nat → Bits
  | 0 => 0xffffffffffffffffffffffffffffffffff8205
  | 3 => 0x2552
  | 5 => 0x1958
  | _ => 0
def s1Atlas : Atlas := ⟨1,rawDecor 41 s1Pos s1Neg, 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00, s1N, s1R, (fun _ _ => 0), s1I⟩
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
def s2K6 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s2K5 : Nat → Nat
  | 0 => 0x4634e212e000140001300001c000266c124322000012740125c0001e589c31f000001a40a800a16007004aa400c2cbc1902ab4c2b228820f02a000500060c00002000831a000024624100ff43df43fe43fd43fc43dc43ff42fe42fd42fc42ff32fe32de32fd32fc32dc32ff41fe41fd41fc41ff31fe31de31fd31fc31dc31ff21fe21fd21fc21ff40fe40fd40fc40ff30df30fe30fd30dd30fc30ff20fe20fd20fc20ff10fe10fd10fc10
  | _ => 0
def s2K4 : Nat → Nat
  | 0 => 0xa0430005600001d01c0001a7400003b001522d1916400203d865425f251c53601442d4000a00154008b42a04004b36ae400721e268446b040014a00001a8667d000011a04000000000499201a9c001f0424f188000015300756e001a23c6e005318400002d1040014570313e024aa44fc061b1488845370f5483a402a8a85304ab09c644f0b000001204c2407219e4005d000d4005c26000f0a2519fc00b3349d570ad02871043812908ac3f11800003b462bcb665420000096002481e1a14098b0b426a611483058b84e470007ca06344800205e149b11c77398e4f42f2bac4c41e4b924224033ad8a2180029c00000005c00300b2500000582accc00000010e6f540f854993400120003800036002300000005900418000c1850900400245c0000001c041024001440000c0020140018044000305004000024d04c0018040800085404142c00145804b80c04182800301006dca5a1db54b43bb28e877551d0ebca5a1f394b43a729687cd52d0ebca3a1f594743ab28e87d551d0ebaa1a1d794e43af2a0879e5410ebca421d794443aea80875e53d0abaa7a16710f42bb28e857551d0abca7215754e42bb28c85755190abea6a15714d42ce21a85ad4210a7ca9194f55232bb28c6575518cabca91967952328f2a4659d548cab8a9195794a32af28c65d6518caaca3197554632aea84655e540cab8a8195794832e729065ce420cb9a84195794432aea80655e53d06baa7a0e710f41b7296836d52d06bca720d754e41b7294836d52906bea6a0d714d41ce21a83b5411067ca918cf55231b7294636d528c6bca918e7952318f2a4639d548c6b8a918d794a31e7294634e528c79aa518d794631aea84635e540c6b8a818d794831af28863d6510c7ac8218f550431aea80633e54c867aa990d794f21aea9e43cc32c867ca910cf55221af29c435d53887a86310d7d4d21ae29a43cc32487a86290d7d4c21ae29843e521086bca7205754e40ce21c815f53502b8a6a05bd4940b6292817751502e8a2a05794c40aea98819c43102dca4205b54840bb288817551102bca9985715330af296615e51cc2baa7184fd51309e2a2616f524c2d8a4985dd4530ba28a619f544c2bca8985715130ce2a2611c544c39ea4985714930e6292614c524c3aea2985714530ea28a6154514c3b6a0985794c30afa9e415c53c82bca7105754e20e6194413f5448278a89057d4d20ae29a417751482e8a2904f950209eaa0415e53082baa610730c820bb288417551082bea7885714f10af29c215d53843a863084fd51109e2a2215f53442b8a6885bd4910b6292213e540427aa8085794c10aea98216e52042daa408750c410
  | _ => 0
def s2K3 : Nat → Nat
  | 0 => 0x5408800c3e407234688c0030000000002e3610704c58622c0000008486007a0000920052005666946a785a3a48420000000074500a389e007c001c00240026980028a2a00082005c603c182a009c22160e4e9614128a200288767e001a4a9a4404645e9006a432006e0046a66c1e8e020410e0000013240418800081810e6c0810c000880004000d194a51d0f455294743d194951d0e8d6295043a55865410e5661948439398a5110e4c6254043951855010f144354742959875350a566115232c5952518cb155494632c5951518ca56619503287992520ca8d6494832b1586520ca4d6590832b1586420cb0c545083287992510ca1c645403295185500cb0c4354b419398b535064e6215231c3952528c70d5494a31c3951528c64e629503187992520c61e6494431a5592510c6c5629443195596410c6c56290431c5151410c61c645403193189500c70d540cb21c5550318861e64d4d2187993530864e62d4c2195987530874453484219318953902546154e40c310d521031443544409398a54cc25661953308799252cc2566194b308799251cc24e629473087992544c24e629513095986544c30c54d4930c3d50524c30c5414930c5153514c34452d4530c5d50514c3145414530d1d48514c34452145308799353c825661d4f208719153882546154e2093594320830d540c820d10c9510821e64d4f109398b53c421c6454e10931895384255650c410c55503104345520c410
  | _ => 0
def s2N (k : Nat) : Nat :=
  match k with
  | 6 => 1
  | 5 => 48
  | 4 => 186
  | 3 => 84
  | _ => 0
def s2R (k i : Nat) : Nat :=
  match k with
  | 6 => packedAt s2K6 (i*5) 5
  | 5 => packedAt s2K5 (i*16) 16
  | 4 => packedAt s2K4 (i*27) 27
  | 3 => packedAt s2K3 (i*38) 38
  | _ => 0
def s2I (k h : Nat) : Nat :=
  match k with
  | 6 => packedAt s2K6 (6+((h/1+packedAt s2K6 (5+(h % 1)*1) 1) % 2)*1) 1
  | 5 => packedAt s2K5 (880+((h/16+packedAt s2K5 (768+(h % 16)*7) 7) % 69)*7) 7
  | 4 => packedAt s2K4 (5518+((h/62+packedAt s2K4 (5022+(h % 62)*8) 8) % 246)*9) 9
  | 3 => packedAt s2K3 (3388+((h/28+packedAt s2K3 (3192+(h % 28)*7) 7) % 111)*8) 8
  | _ => 0
def s2Pos : Nat → Bits
  | 0 => 0xfffffffffffffffe07ffffffffffffff87ffff
  | 1 => 0xfc0fc0fe0ffe07fff878383e0f07fe0ffa5273
  | 3 => 0xfff000fff07ff81fff803fc00ff83ff07c639c
  | 4 => 0xffff80001fffffc0000fffc0007f83e0
  | 5 => 0xffffff000000001ffffffffff00000007ffc00
  | _ => 0
def s2Neg : Nat → Bits
  | 0 => 0x44100020004000000884042220842420084a5
  | 1 => 0xa92299646528ae8e58321a344546b42d3a5252
  | 3 => 0x30a4aaa8a351a2b6ab042e9089d239a15c6318
  | 4 => 0xa2cb34d14a1d34db35de84212ee710c66f83e0
  | 5 => 0xc30c38e18c61c71dc6673739c0842108777800
  | _ => 0
def s2Atlas : Atlas := ⟨6,rawDecor 59 s2Pos s2Neg, 0xeeaaaaaaaa88aa88eeaaaaaaaa88aa88eeaaaaaaaa88aa88eeaaaaaaaa88aa88eeaaaaaaaa88aa88eeaaaaaaaa88aa88eeaaaaaaaa88aa88eeaaaaaaaa88aa88, s2N, s2R, (fun _ _ => 0), s2I⟩
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
def s3K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s3K3 : Nat → Nat
  | 0 => 0xcc32
  | _ => 0
def s3N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | 3 => 1
  | _ => 0
def s3R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s3K4 (i*5) 5
  | 3 => packedAt s3K3 (i*16) 16
  | _ => 0
def s3I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s3K4 (6+((h/1+packedAt s3K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | 3 => packedAt s3K3 (17+((h/1+packedAt s3K3 (16+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s3Pos : Nat → Bits
  | 0 => 0xfffffffc0fffffc0ffffffffff80ffff1ffe3f
  | 1 => 0xe07f01ffffffffff0781e07c0fffffffe493ff
  | 2 => 0xff8001fff03f03fff801ff800fff07c0f8e3cc
  | 4 => 0x1ffffc003fffffe00000ffff800ff03f0
  | 5 => 0xfffffe00000003fffffffffff0000000fffc00
  | _ => 0
def s3Neg : Nat → Bits
  | 0 => 0x220a100460821040188a228462884a4a092615
  | 1 => 0x491462c88514c18b0320c868853194b46490ea
  | 2 => 0x8526b55123a856d568497b2129da4706b8e34c
  | 4 => 0x1658d9a24a0e9b66b5ec12424e6ce218df03b0
  | 5 => 0x1860e1c38c30e3b8c6719c7380708420f6d800
  | _ => 0
def s3Atlas : Atlas := ⟨4,rawDecor 55 s3Pos s3Neg, 0xeaeaaaaac8c88888eaeaaaaac8c88888eaeaaaaac8c88888eaeaaaaac8c88888eaeaaaaac8c88888eaeaaaaac8c88888eaeaaaaac8c88888eaeaaaaac8c88888, s3N, s3R, (fun _ _ => 0), s3I⟩
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
def s4K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s4K4 : Nat → Nat
  | 0 => 0x28004401490980238d60a90bf43bd43ef32ec32bf41bd41ee21ec21be40bc40ef20ed20
  | _ => 0
def s4K3 : Nat → Nat
  | 0 => 0xc00200000c4722405088026aa3a1d994732c6a18651d53d069ca710e9504218ea9881355110298a6905914520
  | _ => 0
def s4N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 12
  | 3 => 10
  | _ => 0
def s4R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s4K5 (i*5) 5
  | 4 => packedAt s4K4 (i*16) 16
  | 3 => packedAt s4K3 (i*27) 27
  | _ => 0
def s4I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s4K5 (6+((h/1+packedAt s4K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s4K4 (208+((h/4+packedAt s4K4 (192+(h % 4)*4) 4) % 15)*5) 5
  | 3 => packedAt s4K3 (282+((h/3+packedAt s4K3 (270+(h % 3)*4) 4) % 16)*5) 5
  | _ => 0
def s4Pos : Nat → Bits
  | 0 => 0xffffff83ffffffe07ffffffff03fffff1ff1ff
  | 1 => 0x83f03ffc1f83ffff870783e0ffc3c1ffea4e4f
  | 2 => 0xfc003fffe003e0fff807fc00fffc01e0f38f8c
  | 3 => 0x3ffffffc00fffff80000fffffe00fc0ff0
  | 5 => 0xffffc000000000ffffffffff00000000fff000
  | _ => 0
def s4Neg : Nat → Bits
  | 0 => 0x80200088010000000808842210044422009095
  | 1 => 0x28c65910ca255865834323446642895c6a464a
  | 2 => 0x196aaa29474a89aab885e90abaa81586b38b8c
  | 3 => 0x528d34429460d2d355d04210cd333808dc0d60
  | 5 => 0x630e387318731cfc66e6739c0e222110ff6000
  | _ => 0
def s4Atlas : Atlas := ⟨5,rawDecor 47 s4Pos s4Neg, 0xeaaaeaaaea88ea88eaaaeaaaea88ea88eaaaeaaaea88ea88eaaaeaaaea88ea88eaaaeaaaea88ea88eaaaeaaaea88ea88eaaaeaaaea88ea88eaaaeaaaea88ea88, s4N, s4R, (fun _ _ => 0), s4I⟩
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
def s5K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s5K4 : Nat → Nat
  | 0 => 0xe45010000409018a0189608007bf43bd43be42bc42be41bc41ee21ec21bf40bd40ef20ed20
  | _ => 0
def s5K3 : Nat → Nat
  | 0 => 0x3280096292871d531063aa7a05914520
  | _ => 0
def s5N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 12
  | 3 => 4
  | _ => 0
def s5R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s5K5 (i*5) 5
  | 4 => packedAt s5K4 (i*16) 16
  | 3 => packedAt s5K3 (i*27) 27
  | _ => 0
def s5I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s5K5 (6+((h/1+packedAt s5K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s5K4 (212+((h/4+packedAt s5K4 (192+(h % 4)*5) 5) % 17)*5) 5
  | 3 => packedAt s5K3 (111+((h/1+packedAt s5K3 (108+(h % 1)*3) 3) % 5)*3) 3
  | _ => 0
def s5Pos : Nat → Bits
  | 0 => 0x7ffc1ffffffff03ffffc0ff83fffffe7e31ff
  | 1 => 0xfffffe07f03ffffc1e07fffffc1e07ff93fe4f
  | 2 => 0xf81ffff8003f07ffe007ff07ffe00781e3cf8c
  | 3 => 0x1fffffffc007fffff80007fffff801fc0ff0
  | 4 => 0xffe00000000007fffffffff800000001fff000
  | _ => 0
def s5Neg : Nat → Bits
  | 0 => 0x9044444122084100a4494848812294a4261095
  | 1 => 0x218888324452822c0a8291932414215890e64a
  | 2 => 0x52d51490eaa44d556144ea45cb40560d634b8c
  | 3 => 0x651a21248c06969a5390308672996011d80d60
  | 4 => 0x861c39c70f38e7e39de73ce063118461ffb000
  | _ => 0
def s5Atlas : Atlas := ⟨5,rawDecor 31 s5Pos s5Neg, 0xeac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88, s5N, s5R, (fun _ _ => 0), s5I⟩
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model
def gbK8 : Nat → Nat
  | 0 => 0x3f
  | _ => 0
def gbK7 : Nat → Nat
  | 0 => 0xe851920129a001c839c000c001b869f00180002950aa08018938916009080030002000196801b08178611119008800f8e07921d058b00041701001f8f1d948b871a80140d800a21848c95a10d1e999e0993000c240438518000021e002850090223002c000027fd5007fe54007f55007fc54027fd4c01fe53007f54c09fc5301ffd0c01fe43007f50c07fc43017fd4805fe52017f54805fc52017fd0805fe42017f50805fc42017fcc805fe32017f4c805fc32027fd4401fe51007f54409fc5101ffd0401fe41006f90401fd4101ff10401bc41007fcc401fe31007f4c401fc31017fc8405fe21007b88405fd21017f08405ec21027fd4003fe50007f54003fc5001ffd0001bf4000ff90001fd40006f50003fc40007fcc003fe30007f4c003fc30017fc8005ef2000ff88005fd20007b48003fc20007fc4003fe10007f44003fc10
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => 0x28001ef0814000f7c20a0007bc105000d7fb2e6004bf99730005facb9801afc65cc00d7fb266003bf99330005fac99801afc64cc0037f31e6006f794f30007baa79801aff62cc0057f316600bbf58b30015f8c598002fe61cc0017eb0e6000ef9073000778839801bdf31cc001ee98e6000fb8873005fd84398006fd60cc003dfa066001ef5033000fbc6198007fa30cc003ee1866001fbc8330005feca980037f654c0013fb2a6004bf99530005faca98012fc654c001be32a60049f19530005fec89800efe644c0017eb226003bf1913000dfec698003de534c001eea9a600abfd8930015fcc49802afd624c0057e3126000bfd8530005f8c298003be414c001de20a6000f7cc530007ba6298003ee214c015f610a6001bfd813000f7e8098007bd404c00dfd9826001f78c13000fb86098007f8304c003f79026000fbd952004fdcca90003ed6548013f632a4000fbd9120047dcc890003ed6448011f63224009fbd5120047dca890003ed5448011f62a24000fbd8d20007dcc690003ed6348001f631a4009fbd4d20007dca690003ed5348013f629a4008fbd0d20007dc8690003ed4348011f621a4000fbd8520007dcc290003ed6148001f630a4000bb1852004fdea290003ee5148001f6a8a4009fb14520047de8290003ee4148001d720a4000fb50520047d88290003ac4148001f798a4000fb8c520007da6290003ec3148003f7b024001bbd8120017d6c090007ef5048003f72824001fb5412000fd8a090007ef4048003d7a024001fb9012000fda8090007ad4048003f62024001fbcc12000fdc6090007ed3048003f61824001fb8412000fd82090002ff65c40097f32e2000bf59710025f8cb88002ff64c4001dfb262000afd931001dfcc988002fd64c40077e3262000ef1931001d78c988002ff63c400d7f31e2000bf58f10035f8c78801eff62c4001f7b162000bbd8b10015fcc58801efd62c40057e3162007fb18b10015d8c588006fe61c4001fb28e2000fd547100077c8388003bc41c4001fb18e2000fd4c710007dc438801fec21c40037eb062001efd031000f7a8188007ef20c4003f69062001fd8431000ff42188007f410c40017fb2a2000dfd9510004feca88012fe65440017eb2a2004bf19510006f8ca880127c65440017fb222000efd91100057ec88800efe64440017eb222003bf1911000778c88800ebc64440017fb1a2000f7d8d10005bec68801afe63440017eb1a2006bf18d10007b8c688002dc634400b7fb122000fbd8910005dec48800afe624400b7eb122002bf1891002fd8c48800aec62440037fb0a2000fd94510007eaa288003be4144001de20a2000fd8c510007ea6288003ee214400bf610a2001bfd811000f7e8088007bd4044003f79022001fb48110007f62088007f61044003fa0822001fe04110
  | 1 => 0xfef5388401f729c4200fb54e2109fd8a71084bef4388401f721c4200fb50e21097d8871080bee61884057730c4202f99862109fdea310803ee5188401f6a8c4213fb14621097de8310803ee4188401d720c4200fb50621097d88310803ac4188401f798c4200fb8c621007da6310803ec3188401f7b044211fb98221007dac110802ed6088423f63044213fbd422108fdca110847ec5088425f7a044211fb9022108fd88110847ee3088423f61844211fb8422108fd82110806ff65540017fb22a003bf9915001df8c8a8002ff635400d7e31aa004dfd4d50006faa6a8042ff62540057f312a010bf58950015f8c4a8002ff61540017e30aa004dfd4550006faa2a8003be4154001de20aa000fb88550087d842a8006ff6054009fda82a001df9415000ef8a0a8007f85054003f7902a003efd974001f7ccba000fbd65d0007de32e8003efd8f4001f7cc7a000fbd63d0007de31e800fefd4f400077ca7a0003bd53d001fde29e8003efd8b4001f7cc5a000fbd62d0007de316800eefd4b400777ca5a003bbd52d001dde296800eefccb400777c65a003bbd32d001dde1968003efd874001f7cc3a0002be61d0007deb0e8003ef1874007f7ea3a0003be51d0001dea8e800fef147400077e63a0003be31d0001de98e8000ef0c7400777e43a003bbe21d0001d710e800eef487400777843a003bac21d00035eb068001efd434000f7ca1a0007bd50d0003de2868001ef8c34000f7861a0007bf20d0003d79068001ef8834000f7a41a0007bc20d0003df0868001ef04340005fecaa00037f65500013fb2a8004bf99540005facaa0012fc6550001be32a80049f1954000dfec8a0037bf5450007df2a28000ef5514001f78a8a0002ff635000d7e31a8003efd0d400077c86a0003bd4350007de21a800cbfd8940015fcc4a0032fd62500057e3128003efd09400677c84a0033bd4250007de2128000bfd8540005f8c2a000fbf4150001df20a8000ef5054001f7882a0003ee2150019f610a8001bfd814001ff680a0007be4050003de2028001fe1014000fde40a0003bf65500019fb2a800def995400077acaa0037bc65500019e32a8000efd8d400077cc6a0003bd6350001de31a800defd4d400077ca6a0003bd535001bde29a800cefd89400677cc4a0033bd6250019de312800cefd49400677ca4a0033bd5250019de292800cefcc9400677c64a0033bd3250019de1928000efd85400077cc2a0003bd6150001de30a8000af1854006f7ea2a0003be5150001dea8a800def145400077e62a0003be3150001de98a8000ef0c5400677e42a0033be2150001d710a800cef485400677842a0033ac2150003dfb028001afd814001f76c0a0007bf5050003df2828001ef5414000f78a0a0007be3050003de1828001efc814000f5e40a0007be2050003de9
  | 2 => 0x410ef5e412087fbe209043bde904821fef082410ff7c212087fbc10904017fb2a8204bf99541005facaa0812fc65504077fb228200bfd8d41035f8c6a087aff6250401f7b128200bbd8941015fcc4a087afd62504057e312821efb18941015d8c4a080eff6150407fba0a8200ef9054101f7882a080ff4415043df610a8200bfd814100dfcc0a0806fc6050407dfa02821efbc814101f7eca2080fbe6510407deb288203ef1944101f7ec62080fbe6310407deb188203ef18c410e77ea620803be5310401dea98821cef14c4101f7ec42080fbe6210407deb108203ef188410df7ea42086fbe5210437dea90821bef148410df7e642086fbe3210437de990821bef0c84101f7cc220876be6110407db308821cefd44410077ca220803bd5110439de288821befc84410df7c422086fbd2110437de108821beb0844101f7ec02080fbe6010407deb008200af5804101f78c020873bf5010435df280821aef140410d77c602086bbc3010437df900821bebc80410d77c402086fbd2010435de100821aef840410d778202081aff65cc4097f32e6206df99731024fccb98802fd65cc40dbeb2e62009f59731035f8cb9881aff64cc4077f3266206ef9933101d7cc998802fd64cc40ddeb266200af59331035f8c99881aff62cc4057f3166206fb98b31015dcc598866fd62cc40df6b166200bb58b31015f8c598803be41cc401de20e6219fb0873100dfcc198802fd60cc4037e3066219fbc8331005fecb18812fe658c401bf32c62049f99631005facb188037d658c4013eb2c6204bf19631005fec91880efe648c4017eb246203bf192310bdfac718803de538c401eea9c6216bfd8a31015fcc51885afd628c4057e3146206bf986310077c8318803bc418c401ef98c6206fdcc6310b7d84318806fe608c4017eb046201bf182310c7bc6118863dc308c42df79046200bfd9531025fcca98802fd654c4097e32a6200bfd91310077ec898802bf644c4077f3226200bf5913101df8c898803bc644c4075e3226217bfd8931007dec498802ef624c4057f3126217bf58931015f8c49885fec624c405763126200ef9053100778829881bf7314c401ef18a6217fb08531005fec098806fe604c4037e3026217fbc8131035feca18812fe650c4017eb286206bf19431035fec81880efe640c4017eb206206bf19031035fcc61881bde530c401eea986206bfd8831015fcc418852fd620c4057e3106216bf984310077c8218803bc410c40def9886206fd8c431007ba621881bf5310c429f61086201bf98031005fac018806fc600c42bef1806206f70c0310a7de4018803ef6588427f732c4200fb5962109fd8cb10803ef6488425f73244200fb59221097d8c91084fef5488425f72a44200fb55221097d8a910803ef6388401f731c4200fb58e21007d8c71084
  | 3 => 0xfa9aa606df94d53036f8a6a9813dc5354c517fb12a602bf98953145fac4a980afc6254c09bfa92a628df54953005fec2a9802fc6154c09be28aa628fb08553005fec0a9806fe6054c037e302a604dfd4153147de40a981aff6590c097f32c8606df99643024fccb21802fd6590c0dbeb2c86009f59643035f8cb2180efd6490c0d7f31c8606efd0e4301fbe872181bdc4390c0d7fb148602bf98a4313dfac52180afc6290c4fdf2148603ef10a43005fcc321802fd6190c07de20c8627fb0864300dfcc121802fd6090c037e3048603efd024313fde4121802ff6550c097f32a8600bf59543025f8caa181aff6450c4ddfaa28603ef1514301dfec6a180fdf4350c0ddf21a8606ef10d4301fb886a1896ff6250c01f7b128600bbd8943015fcc4a1896fd6250c057e3128625fb18943015d8c4a180fbf4250c4bdea128600bfd8543005f8c2a180fbc4150c4bf610a8600bfd814300dfcc0a1806fc6050c07dfa028625fbc8143025facb2880efe64944017eb24a203bf19251035fcc728802fd6394409bfa9ca200df54e5111dfec52880afe62944477eb14a202bf18a51025fcc3288137f5194409fba8ca204fd1465111fd84328806fe60944017eb04a201bf18251126fca1288137c5094447f7904a204bfd9551005fec8a8803bf64544015fb22a203bf9915101df8c8a8803bc64544075e322a222df95151026f8a8a8802ff635440d7e31aa200df94d51026f8a6a8886ff6254401f7b12a200bbd8951015fcc4a8886fd62544057e312a221fb18951015d8c4a88137f5254443bea92a204bfd8551027eea2a88037e5154409be28aa204fd1455110fd842a8802ff60544037f302a201bf18151026fea0a8887ef20544017fb2c8204bf99641006fccb208127e65904017eb2c8200df59641004facb20812fc65904077eb248220efd524101f7ca920803bd5490407de2a48206bf98e41005fac72080fbf4390401df21c8200ef50e4101f788720876ff62904057f314821dbf58a41015f8c52080fbf429043bdf214821def50a4101f78852080efe6190407dfa0c8203fdd064101fe88320877ec21904037f3048200bf5824100df8c12080fbf409043fdf2048203ef102410efde4120803bf6590441df32c8200cf996410077acb208033d6590441de32c8200efd8e410077cc720803bd6390401de31c8220efd4e410077ca720803bd5390441de29c821defd8a410ef7cc520877bd629043bde314821defd4a410ef7ca520877bd529043bde294821defcca410ef7c6520877bd329043bde1948203af986411077ea320803be5190401dea8c8220ef146410ef7e4320877be219043bde90c821def086410ef584320803bf609043fdf3048200ef582410057ac12087fbc6090441dfa84821fef942410ff78a12087fbe309043fde184821defc82
  | 4 => 0xb000000a88a9420b44002cf662000a32010007ac500ac408734468b65988f4233a51e054c38a49426c38319a454c02c0000000a000000bf35864c0816e3d4d312d0000000a81c80027e960369ba3e064860161334115ad800176b500000000000000159596ac59b20d50c00136800144000b8a28000981553921f0a85b283f6967dd6e3420000002780622cd1c000003c03940000010ce50e0a9d440c4c522f723a000000212c0dec6eadf56c1e4000006aa505ac80033c2c5ae3395146dc4eb86448aec00174156128b3800304d81572440000000021522eb006612f1b87b8e73323a85756d15c4cc6593cb752c6cbc0001f2669f0ef92d7509ac2e1c556a000002923fc4380036831a9fc0007528e2b57f9776a0249a70000ac37875ad602cbcc00abd09c1900024a0007845f00c12ccd1298000001d1bf8e70003cdcb8006e44e06b0000000000000019aa0db1b1655000200c0700000401400002018028368070020ac020000640040480202c00c000000040ac0000b018000000000000040a81801401001800002010020080041ec01000002014000050000001088300c048028030020180280100000c018040120040a80100a00002001002020008040060280080c00600000002000014000000380900400000000c0183907c004048020000000080008e0000000000016c0700400e00c0084307c0040480500017003027000000000070080000480700005801000000004008000120000000000600c000000160540000f0720040d801000000038060460100000000a07005803006000020040600000701a00207000014002010198070000080080700000c0780c000000020000000040000803600c06802000008000040020ec0000301c028030030000040581c03400c0180500a0200800a00001c0283d03a01c00800010060088140160000000d04a0080e00a0020100d80001605c000030160100601902801c0103f0060000780800801c0003a020000070080440000300005a01000043008014028070061040a80001403c010000000180180400002c0681601c0440180c00203bfd955401dfec8aa013bf5455007bf2a2a803df1515401f78a8aa002ff635500d7e31aa82cbfd8954015fcc4aa0b2fd62550057e312a800bfd8554005f8c2aa00fbc4155059f610aa800bfd815400dfcc0aa006fc6055007dfa02a82cfbc8154025facb2980efe6494c0ddf324a603af99253005fac92981bbd6494c015eb24a606bf19253035fcc72981b7f5394c09efa9ca604d7d4e53037b8a72981aff6294c057f314a62abf58a53015f8c529802fe6194c017eb0ca604dfd4653157d84329806fe6094c017eb04a601bf1825315efca1298137c5094c55f7904a606bfd9553005fec8a980efe6454c077e322a629df95153026f8a8a9812ff6354c09e
  | 5 => 0xdb174319138d1652490a928c3aa8bc25a976e840c99330584dbc831cf014bd828a570fcc250425e560e680023f2ca48177b9623449c2b81a6a6094aab3819c3e4829ef5e89dcf28fc0009a9b21102b4d89ce1fa1944b0c58e14c80e0eeb56608a415a37973aa1c0028e00096cc199d1681bc1f1db704cb8598ff0f85c98c82336a1dc220354becb4fe200404685270cf366be09e96f4681e89d9d9104bb1652720007d96f2e93da420b136c2943dc181b27302e5458fa4dc2697811b64cbed049816f4984a6012666eac44a733d8c00dfb242d4c5c8982471069416b8523cda54f0870ecbd4ab36122a4e434119146d0dd39b86d679d21985092e2cb83a13ae4d03931a2ec8785c1360d4719928ec0743518a0c8700771502fe02ad290896b658850c300e42c230a02521b0560e5008706c194e0656505cdc6a173d073013b7850a5240da59504c8d0701e1a6c45670bd078849842cd4986b44f8ae06c1699eb156209bcbfb731dc2dd4ab030b60003c0005f2cf1c98000821c13db5a110df5759012ea294003840cedc4b68f12448b093294308d01680d957cb740014e5d0b616394514e82cb321d3e6a34ca0f65b6178bcb7c0000dc0b93c46e0000030b0fa4b8000e44ca228b49a84d8950000554345f447a1861aa58161c3460bc55217e29066009a0300086c001215c2d50000003c66a5150855ae92c85b443f279800114692db5200fe142654b238a0008c55100049e3a13a000490940d02fa1cca114c235570000bc2363d217c0000055898c0022240a0019f28f086aa46a80f000c6d3f04254e11cec3185a6579af17a06443d1e1c9712644b41280000000003d000dd8140005daae8ed267132a7d7320755a001850da0004300025d67474c9f000360000d78c21e8ea4fa800000afc000c50003c800000000008cb8620000004e00000038c00000510eb0af8003800000004c000120000aa0007e0001c2362324cf8000000012889e754db949b8f0ccbf414af21a07900c0844644e8811de000c04002b326a141810144141cd9a95400063d6c86c000788c52d515e9e8848983123040039f50075964b1c1d40011c1bb642c49752fc0000004882e18e448001d05ce01d4c8000a4000c800001a1b948b907020c4df14b00000187a4d4d27fdc70e2100000d586000068dca943472cec989bd55e61cfa0002f6df86fa716be0000000035c6300014d076000001b40080018ea460001a40000000000000337590000001420a8d210cb58238c14959006ee8b486a33354d04003a648a00000000556e89a6a7060e745c6053372cfd62b6620813569346186b0da29802887c9861fb0009055294f6ce885cda2620e20d711181d2065720cb338e90ab80045c00d23800102da995a55012001c3800000000e59d223e4c1210000fe000d32294d0c785e22
  | 6 => 0x5d2f883c0ea620660ac7d8d764e00076a9b5dc56c002766ae001950e0578b058f822644e81b81990000004580031c00144a1f47600088a060803bc0000014c49570000474348cd9a73fa0000000058c6d911a5c4fad3c0022512a0bc8506b5c67107e8000006f0003990685b0e3ba33e20007a87b0009580000013609808ab24eae78002b95460005ab5d41825c592810004a8623510c27213c0005ca164583521265411f3913448715b80003824054000534238c4058040251621372464a590
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => 0xb6010520004ee76cc520004ed76cc52004d6e75cc5200056d75cc520045ae74cc520005ad74cc520006e461cc52004d6e758c5200056d758c520004ef764c520004ec764c520005af744c520045ac744c520006e4610c52000dea700c520005e9700c520004bf745971001cbc7459710004ef7259710014ec72597100247e75d93100047d75d9310006ac62d93100d5b671d93100063e75d93100063d75d93100d4be71d9310006b671d9310006ac21d9310006b970d93100feaf20d93100fead20d9310004ef7259310014ec7259310006ac62193100fdb671193100247e75d8f100047d75d8f10004bf7458f1001cbc7458f10004ef7258f10014ec7258f10006af64d8b10006ac64d8b1016de671d8b1016cee71d8b10006e671d8b10006e970d8b1008eaf40d8b1008ead40d8b1000cf57694710026766594710006af62907100eeac6290710005b9709071001cbc7610710006af62107100deac6210710005b9701071000cf5768c71000575758c710014ee7688710006af6488710096ac6488710005e970887100247e76d95100066c62d95100066c21d95101263f40d95101263d40d95101266f20d95101266d20d9510004bf745951001cbc7459510004df7359510034dc7359510004ef7259510014ec72595101247e76195100066c621951001cbe76d91100063f65d91100063c65d9110006ac62d911001cbe71d911001cbc71d9110006ac21d91100fcbf70d91100fcbd70d91100feaf20d91100fead20d91100047f75591100247c7559110004df7359110034dc7359110004ef7259110014ec72591100fcbe76191100063f65191100063c6519110006ac6219110034de76d8d100065f65d8d100065c65d8d100069f64d8d100069c64d8d10006cc62d8d10006cc21d8d100c69f40d8d100c69d40d8d100c6cf20d8d100c6cd20d8d100047f7558d100247c7558d10004bf7458d1001cbc7458d10004ef7258d10014ec7258d100c4de7618d100065f6518d100065c6518d100069f6418d100069c6418d10006cc6218d10036d57118d10006cc2118d100ae9f4018d100ae9d4018d100aecf2018d100aecd2018d10014ee76d89100066f65d89100066c65d8910006af64d8910006ac64d8910006cf63d8910006cc63d8910014ee71d8910014ec71d891008cef70d891008ced70d891008eaf40d891008ead40d891002674659451000cf476545100d4be76905100063f65905101063c65905100069f63905100069c6390510006af62905100eeac62905100fcbe76105100063f65105100e63c65105100069f63105100069c6310510006af62105100deac621051000575758c510036d4638c51000cf4764c51016cee76885100066f658851009e6c6588510006af6488510096ac6488510006cf6388510006cc638851000cfa76c4110
  | 1 => 0x8540005af7258540065ac7258540005bb70585400063f65185400063c6518540007a42118540006b72118540006ac2118540006b42118540006a4211854001cbd70185400d6af20185400d6ad20185400d6b51018540004bf7654540004bc7654540005af7254540065ac7254540004be76cc540004bd76cc54006d3e75cc5400053d75cc540065ae72cc540005ad72cc540006b461cc54006d3e758c5400053d758c540004bf764c540004bc764c540005af724c540065ac724c540006b4610c5400072f65885400072c658854016dae7188540067a67188540006ac618854008dad708854008eaf6088540097ab6088540004ef7259330014ec72593300247e75987300047d759873000cde7398730004bf745873001cbc7458730004ef7258730014ec72587300c4df764c73001cbe74d9530004bd74d95300247e76d95300063e74d95300063d74d95300066c21d953015e3f40d953015e3d40d953015e6f20d953015e6d20d953015c7e76195300047f75591300247c7559130004ef7259130014ec7259130004f77159130004f471591300265c6594d3000cdc7654d3001cbe74d8530004bd74d8530014ee72d8530004ed72d8530006e421d8530006e421185300063f65905301063c65905300063f65105300e63c6510530006b76110530006b461105300acde76cc5300055d75cc53000cdc764c5300066f658853009e6c658853004e6e65d9520005af7459520045ac7459520005cf7359520005cc7359520005e77159520005e47159520175eb70595200056f755912004d6c7559120005cf7359120005cc7359120005e77159120005e47159120075eb7059120055e97098d200056f7558d2004d6c7558d20005af7458d20045ac7458d20005e77158d20005e47158d2005deb7058d2004d6e7518d200056d7518d20045ae7418d20005ad7418d20045ae7494d20005ad7494d2004f4f5394d2004d6e7590d200056d7590d20004ef7650d20004ec7650d20045ae74d8520005ad74d852002de970985200056f755852004d6c7558520005af7458520045ac7458520005cf7358520005cc735852003deb705852004d6e75185200056d7518520006e561185200066e75185200066d7518520006e75118520006e45118520006e74118520006e44118520014ed701852016eaf401852016ead401852016ee51018520004ef7654520004ec7654520005af7454520045ac745452004d6e75905200056d75905200072e75905200072d75905200d5ae7190520006ac61905200fdad70905200feaf60905200efab6090520004ef7650520004ec76505200fdae7110520047a67110520007a76110520006ac6110520007a46110520006a461105200d5af70105200d7aa70105200d5ad7010520047a97010520005a970105200d6af60105200dfa
  | 2 => 0x56d75d8e21095ae74d8e21005ad74d8e210a5e671d8e2109d6e7598e210056d7598e21095ae7498e21005ad7498e210b5e67118e21095ae7494e21005ad7494e2109f4f5394e2109d6e7590e210056d7590e21004ef7650e21004ec7650e2109f6751946211acef7654621005af7454621095ac745462109d6e75906210056d75906210072e75906210072d75906210ddae71906210eeae61906210efa66190621005ad70906211a4ef76506210edae7110621097a671106210deae61106210dfa66110621005ad70106210bced76cc62109d6e75cc6210056d75cc621095ae74cc621005ad74cc62109d6e758c6210056d758c6210ccef764c621005af744c621095ac744c62119de671d82210056f755822109d6c75582210066f75582210066c7558221014ec7158221006ae4158221006ac415822108ee8105822100c7c7654d5001cbe74d8550004bd74d8550014ee72d8550004ed72d8550006e421d8550006e4211855000c7c765455001cbe7694f40004bd7694f4007f1f5394f400063e75987400063d759874001eb67198740006ac21987400feaf20987400fead20987400feb51098740004bf765474001cbc7654740005af7254740075ac725474001cbe76cc740004bd76cc74007d3e75cc7400053d75cc740075ae72cc740005ad72cc74007d3e758c7400053d758c740004bf764c74001cbc764c740005af724c740075ac724c74016dae7188740077a67188740006ae618874008dad708874008ead608874000cbd74d954006e3f54d95400247e76d95401963e74d954018e3d74d95401963c41d95400066c21d954018e6f20d954018e6d20d954018c7e761954000cbc765514000cbe7690d4006d3e7590d400053d7590d4000cbc7650d401363c6550d400369c6350d40005af7250d40065ac7250d40014ee72d8540004ed72d8540006e421d8540006e4211854000cbe769054006d3e75905400053d75905400063f65905401063c6590540006b4619054000cbc7650540005af7250540065ac72505400066f658854009e6c658854006e3e65d954017d3e76d95400072c21d954018e3f60d95401973b60d954018f2f20d954018f2d20d9540005bb705954018d3e761954006e3e76195400063e62195400063c62195400072c211954017e3f60195401873b601954017f2f201954017f2d20195400063c65d8d4006d3e7598d400053d7598d40005b97098d400053f7558d4006d3c7558d400063c6558d40005af7258d40065ac7258d40005b77158d40005b47158d40005bb7058d400069d6318d40004be7694d40004bd7694d4006f1f5394d40065ae72d8540005ad72d8540007a421d854006d3e75985400053d75985400063f65985400063c6598540005b970985400053f755854006d3c75585400059f73585400059c735
  | 3 => 0xf76596410063f74596411163c74596410066c21596411163f40596410066f2059641024bf76552411053e7590e410053d7590e41034bf7650e411363e6550e410369e6350e41005af7250e410edac7250e41005b671d96410053d76996410063e62996410063c62996411e63e61996411e73661996410072c21996410072f20996411063c65596411053f76596411063f76596411163e61596411173661596410072c21596410072f20596411053e75d8e410053d75d8e410063e65d8e410edae72d8e41005ad72d8e41005b671d8e410069f6398e410063e6558e411053e7518e410053d7518e41005b67118e41004be7694e41004bd7694e411071f5394e411073751946410e4bf7654641005af72546410edac72546411053e75d82410053d75d82410063e65d82410063d65d82410063e65582410063d655824101cbc7158241006ac21582410feaf20582410feb81058241104bf7459541004ef7259541014ec7259541014ee76d8941096ac41d8941004ed70d8941096af40d8941006af62905410eeac629054100cbc74d8141014ec72d814101cbe7694c41004bd7694c410e71f5394c411dfa42194441104bf7654441005af72544410ddac72544411d7a421544410063f75580410063c7558041006ac215804101ebb70580410d6af20580410d6ba2058041006b920580410d6b810580410365c31597310066c21597310365f30597310066f2059731006ac2159331004bf7059331006af2059331004ef7058b311063e65907310063d65907310eeae6290731006ad62907310e63e65107310063d65107310deae6210731006ad6210731014ee72583310047d7699631004bf745963101cbc74596310247f76596310063f74596310063c74596310066c21596310066f20596310247e75d92310047d75d9231014ee72d9231004ed72d92310265e6594e31024df7654e311063e65906310063d65906310e63e65106310063d65106311cfa421106310055d75cc631004bf745953101cbc7459531004ef7259531014ec7259531004fb705953100cf870595310247e75d91310047d75d913101cbe76d9131006ac62d91310063e75d91310063d75d9131006ac21d9131004bd70d9131006af20d9131004ef7259131014ec7259131004be7619131006ac6219131014ee76d8931006af64d8931006ac64d8931004ed70d8931004be7690531006af62905310eeac6290531004be7610531006af62105310deac62105311c7a42110531014ec72d8131004ef7259031014ec7259031004df764c43100794414c4311bfc4214c4310047f75580310247c7558031095ae74d9621005ad74d9621005ce73d9621005cd73d96211b5e671d962109e6c655962109d6e75d92210056d75d9221005ce73d9221005cd73d92210dde671d922109d6e75d8e21
  | 4 => 0x64d1b80e3882ec8500030e0012a8003a2000000ab0000002c8f61d00000001a0001a4d5ace1265b0c0000584591698000009f4000003180016f800000a7000122000001468fc0000000024200000000000000001150000008452ca943822bcb68285249dc3f9ae4800000019c3ac850000000001040013100000000000000ac8000000001406a00051698d1e80d0000000003c2f66d8002da3da000cc000000000000a5000000000000f6000e50000000000000013e000ab09600000007ac3000000448000000000020e0000000000000043800000552000000003f000000000000000001d9430000000004063c8001e80003c1238230000000000056c000000300006fd59955000a040008e000000002261024c0001910543e087ae5000000b7000000000000000003550f0d32ae2d091a5f0ae94c6b95c3d4000000000000000014610e0000100200000000000803006000008000000000080100a00000000000000000000000080100400600c01002000008000010000080100200200000802006004038000000000000000200001001006000020000020000000200000800800000000018000000000000000600000000000010000040040000000000000000800000000010000020080080000001000800000000008000020040080700801400000004000010000080040100300200c0000000000000800000004000000000000080000200000000002008008000040000180000000000000000000000010000040080500800001000002000030010040180180200200c000010000140300100a0000000000a0000180401a0000000300600000001000004028010000000000100200000800006010000000080040200100c00000000002004008040060080080000200000801006000000000020000380000001c00002014ee72d8554004ed72d8554004bc7159253006ac2159253004bf7059253006af2059253006e42198653004bf745865301cbc7458653034dc7358653004ef7258653014ec7258653006e4215865315e7a50582530347d75d915314e3e54d915301cbe74d8553004bd74d8553014ee72d8553004ed72d855314e3c41596430066c215964314e3f40596430066f2059643006e42198643004ef7258643014ec7258643006e42158643034bd74d95431363f54d9543004ef7259543014ec7259543014ee76d8943004ee71d89431eeac41d8943004ed70d89431eeaf40d8943014ee72d8543004ed72d8543014ec7218543014ec72d81430347f7654e511163e54d915101cbe76d9151006ac62d91511163e75d9151006ac21d9151004bd70d9151006af20d9151006ac62191511153e7494d510065f6394d51014ee76d8951006af64d8951006ac64d8951004ed70d8951014ec72d81511147d76996411063f54596410247
  | 5 => 0x795445e5e1448000000000014d52e0000018e0000000000000000000000000000002c00000007a89733e7000004600093153800590934000000000000000001800000000000000000914740013c800000000270000001840000000061400000000000d98005ac0000012d3cc00000000000a080000000056c00000000000de2bc0c48900020b0000000000000000000000000000001b000000000000362910a280000060800000138040000000004d41202000000000000000b715a90c50a7e8a80000006d000000000000001a803600000000000000000000000000006d3f20000025d2329600000057a000000000000009200020a28400000000000001ec00099c00000000000001704a0b285800220e0000028e0f402000000000620db8aa0b08d000000000000000ee39c00000113000000a48000000011706400079000000000000000003700000000014e5a4832e2444000f725754a54ce280017e45c0014f342000f280007e0016308d328929128bd000afc002762e80006e0005963d00a8001be00000000000000000c92d42e800800518000000e600000000000236304000000000016889b376000750002044e800000000000002ba390000000000005300024606669c0001900aa694c19b2687300023c252001639da0000f4000000000009384f198130a10000000000000045a0b8b00370001440019e000198000000005007f0001a20514e800000000000001bc0002e2e11623100015a0001680000000000070a7a00000000000000000000000000000004b53c2640001632c0000000000000085800000000002c500011000264000000000002ba0009798b4821348e80000000000000000250158004960005923f000b810080003000000000000000340000007f0bc883000000000a600022c00000446000002c12588b05602200000121800000000000000000000005d000000002481ac4107b8001ca924000000007ed5c800000000000000000000000052c000d7800000000001615a85794c8000000000000000071cd01e024a34008a6246400000000000000002d041a00000000000000000000000000000013410c00000514a1c00177000958000002b0000319de0e824000000570000108000000007600000039c002db000001108000007cd4200027c17d3613f33a000000f90000000023b000b340000022214c3aab004a00d6c8000000000000040c1b00000000000107aae26652c000000004c80011a00000000038000828000000000000000047c760000000009f019000000000000340009a4420e40000000001e0000000000054600000000000114be800000000000000001e461000118000000000009f8000000000e81caad5765280000056200000000000000ef800000001370004cc00000000000000001fe52a59cda8
  | 6 => 0xc90000000f90ba7100000000141000000000000005cc00047000000000000002f0f100000000042800384000000000009d0000000001f89e8000000000000034c0000000022c000d600000000000000000a8400000000000f88000e08214d8000000010c8000000000f8350000007687c3de00000000000718e9000024000478000000000012e43e33cac8c83ec0000002c242978ee8002c4000630da0e22b91400023eab0b190100000000000000000a3800000000000001c05d8000001d2a981385e3540000017f000000000000000013011200000000000000150002135560013f800000784000000000000000005a000b88003e036d3aae422800000000000000c78004ca000fa800000000000a23960000490300075000000000001480000d6944000003720ecea9100f0000000fd000128652a40e600103a352f49a000000000001352091300000000025400102000000870de8b714037539add1529e0a18003081800028643a74d30800000001278000000000000032e1b92d8000003e8000000000000000000000000000000000000003460000000000000000000000840000884d6000000000000011982900086800006000000098005920000000029c000000000000009d8000000000022900000000000170108fe85214600000080000881158000000000017c39e001000cb3324f0001445880000000000000000000000000001860000000015200019c00000000001660c32000712e00042a0000029f0000000001757c75c000000000000000000001c0000000000000000000000352d523c001441ff0000016c000000000000fb000000000000006047f800000000188001480003e8004e016c5f1750000000000000000000000000248ee00031a0008a8000004e032909290000000000927a4000004702e40000046c000f3a272ca000000000001dc0013624c2cc000c0000000f18003e43340000000000000000000000940000000012a00000084884000230000541eb000000000000000000029142c91506230000470000b60002180024e000000000000e4000d68001d602c62983000000001ba00000000000000000000002a20289016b008000378000000016f1391b2641512b4000000d200006c7dc000000000000000000031c002394f6968671cd5a4001498d204c00000000000000001b2000434001f44de38c2a9be4620000000000000000040000000c52d74e4158c4937000000000000000000028300000000000000254002cf0000015501d56e1d8b9000000000002a039259800000000000779d034a2d47980000000000000000000000000006680021b55e000958822d0360ed8005009b4af8481c45f9540000000000028f3860010100013a001292050000000000000000045000000278568f13440bccaae3000000b
  | 7 => 0x6a40000000000
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => 0x5634000064571c2a04516425140b3c0802200c4eb208c161f0a65680003d7a3184cc000068bb300409244e943aa0c000001c6d4a640244020030852041810804471652480065220ce3b128640e2661085659040185ce532ec720802a3a0b6398e4100554c0042b00823c83f87596418c401c4842b288318802b8600211854000594c0043b2a8000b29800846550001858e432ac6a00030d1947158d4000546412c631a8000a948158c63500017430010ec2a000389d942118540007123284230a8000ba180084615000155300108c2a0002ac6002118540007134284230a8000e2585084615007fd4500108c2a00faa9600211854000750c004230a8000aa180084615000194ce430e62a00020f219758c5400041ec3ecb20a6000a6485584614800154908b08c290002b120d611852000553426a230a4000ac683d446148001c4d0a30882900038961461105201ff51380c220a403fca5701844148001d42e030882900034ae1570105200069442ae020a4000da3615c04148001950c2b808290003681857010520006333a8c398a4000ca674187314807f94ce2316c9880ff299c421d931000554c0043b26203eca67119362c407d54d03b1083880032ad897010710
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => 0x900020018001a2365600211854000688195800846150001a228560021185400068861580084615007f8a27160021d9310
  | _ => 0
def gbHint : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x3
  | 3 => 0x5
  | 4 => 0x6
  | 5 => 0x94b
  | 6 => 0x4
  | 7 => 0x138b
  | 8 => 0x98d
  | 9 => 0x98e
  | 10 => 0x9cb
  | 11 => 0x168b
  | 12 => 0xa0b
  | 13 => 0xa0e
  | 14 => 0x180b
  | 15 => 0x180e
  | 16 => 0xa4b
  | 17 => 0x1409
  | 18 => 0x140d
  | 19 => 0x140e
  | 20 => 0x24b
  | 21 => 0x249
  | 22 => 0x144b
  | 23 => 0xb4b
  | 24 => 0x1449
  | 25 => 0x16cb
  | 26 => 0x289
  | 27 => 0x28b
  | 28 => 0x28e
  | 29 => 0x148b
  | 30 => 0xb8b
  | 31 => 0x1489
  | 32 => 0x148e
  | 33 => 0xbcb
  | 34 => 0xbcd
  | 35 => 0x14cb
  | 36 => 0x14c9
  | 37 => 0xe8b
  | 38 => 0xe8e
  | 39 => 0x178b
  | 40 => 0xecb
  | 41 => 0xecd
  | 42 => 0x17cb
  | 43 => 0x17c9
  | 44 => 0x104b
  | 45 => 0x209
  | 46 => 0x198b
  | 47 => 0x749
  | 48 => 0x14d
  | 49 => 0x1949
  | 50 => 0x134d
  | 51 => 0x4b
  | 52 => 0x184b
  | 53 => 0x19cb
  | 54 => 0x2cb
  | 55 => 0xb4253
  | 56 => 0x28b53
  | 57 => 0x29453
  | 58 => 0xbc293
  | 59 => 0x14c293
  | 60 => 0x19cd
  | 61 => 0x170d
  | 62 => 0x28211
  | 63 => 0x20291
  | 64 => 0x20bd5
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | 7 => 68
  | 6 => 941
  | 5 => 742
  | 4 => 52
  | 3 => 5
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (i*15) 6
  | 7 => packedAt gbK7 (i*26) 17
  | 6 => packedAt gbK6 (i*37) 28
  | 5 => packedAt gbK5 (i*48) 39
  | 4 => packedAt gbK4 (i*59) 50
  | 3 => packedAt gbK3 (i*70) 61
  | _ => 0
def gbH (k i : Nat) : Nat :=
  match k with
  | 8 => gbHint (packedAt gbK8 (i*15+6) 9)
  | 7 => gbHint (packedAt gbK7 (i*26+17) 9)
  | 6 => gbHint (packedAt gbK6 (i*37+28) 9)
  | 5 => gbHint (packedAt gbK5 (i*48+39) 9)
  | 4 => gbHint (packedAt gbK4 (i*59+50) 9)
  | 3 => gbHint (packedAt gbK3 (i*70+61) 9)
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (16+((h/1+packedAt gbK8 (15+(h % 1)*1) 1) % 2)*1) 1
  | 7 => packedAt gbK7 (1922+((h/22+packedAt gbK7 (1768+(h % 22)*7) 7) % 82)*8) 8
  | 6 => packedAt gbK6 (38260+((h/313+packedAt gbK6 (34817+(h % 313)*11) 11) % 1130)*11) 11
  | 5 => packedAt gbK5 (38333+((h/247+packedAt gbK5 (35616+(h % 247)*11) 11) % 1733)*11) 11
  | 4 => packedAt gbK4 (3170+((h/17+packedAt gbK4 (3068+(h % 17)*6) 6) % 63)*7) 7
  | 3 => packedAt gbK3 (354+((h/1+packedAt gbK3 (350+(h % 1)*4) 4) % 10)*4) 4
  | _ => 0
def gbPos : Nat → Bits
  | 0 => 0xfffc07ffffe00ffc03fffffff423e3fe7e31ff
  | 1 => 0xf01ff81e03fffffffc0f80fffbdc9d4993fe4f
  | 2 => 0x1fffe003fff03ffff000f80c1f1e71e3cf8c
  | 3 => 0x1ffffffc00003fffffff000fe01f81fc0ff0
  | 4 => 0x1fffffffffffc0000000000fffe001fff000
  | 5 => 0xffe0000000000000000000000ffffffe000000
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => 0x10c400a424a082440090924920012012261095
  | 1 => 0xa108580a414d1c99a40d0496c1cc8d4890e64a
  | 2 => 0x8256ad60a276a22ecba00ae06c171671634b8c
  | 3 => 0x41b3653c8030433734e6c008ee01b81d80d60
  | 4 => 0x89fc79df39bcf00618430430f7be001ffb000
  | 5 => 0xcf020401001c0803820840840fbedfec000000
  | _ => 0
def gbAtlas : Atlas := ⟨8,rawDecor 63 gbPos gbNeg, 0xeeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88, gbN, gbR, gbH, gbI⟩
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_3_0 : Interval s0Atlas 3 0 9 := block_range (n:=9) (by decide +kernel)
theorem alls0_3 : Interval s0Atlas 3 0 9 := bs0_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_0 : Interval s0Atlas 4 0 14 := block_range (n:=14) (by decide +kernel)
theorem alls0_4 : Interval s0Atlas 4 0 14 := bs0_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_5_0 : Interval s0Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls0_5 : Interval s0Atlas 5 0 1 := bs0_5_0
theorem alls0 : ∀ k ≤ 5, ∀ i < count s0Atlas k, checkRow s0Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls0_3 i (by omega) hi
  · exact alls0_4 i (by omega) hi
  · exact alls0_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_1_0 : Interval s1Atlas 1 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls1_1 : Interval s1Atlas 1 0 1 := bs1_1_0
theorem alls1 : ∀ k ≤ 1, ∀ i < count s1Atlas k, checkRow s1Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls1_1 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_3_0 : Interval s2Atlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_3_32 : Interval s2Atlas 3 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_3_64 : Interval s2Atlas 3 64 20 := block_range (n:=20) (by decide +kernel)
theorem alls2_3 : Interval s2Atlas 3 0 84 := (concat bs2_3_0 (concat bs2_3_32 bs2_3_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_0 : Interval s2Atlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_32 : Interval s2Atlas 4 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_64 : Interval s2Atlas 4 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_96 : Interval s2Atlas 4 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_128 : Interval s2Atlas 4 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_160 : Interval s2Atlas 4 160 26 := block_range (n:=26) (by decide +kernel)
theorem alls2_4 : Interval s2Atlas 4 0 186 := (concat (concat bs2_4_0 (concat bs2_4_32 bs2_4_64)) (concat bs2_4_96 (concat bs2_4_128 bs2_4_160)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_0 : Interval s2Atlas 5 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_32 : Interval s2Atlas 5 32 16 := block_range (n:=16) (by decide +kernel)
theorem alls2_5 : Interval s2Atlas 5 0 48 := (concat bs2_5_0 bs2_5_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_6_0 : Interval s2Atlas 6 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls2_6 : Interval s2Atlas 6 0 1 := bs2_6_0
theorem alls2 : ∀ k ≤ 6, ∀ i < count s2Atlas k, checkRow s2Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls2_3 i (by omega) hi
  · exact alls2_4 i (by omega) hi
  · exact alls2_5 i (by omega) hi
  · exact alls2_6 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_3_0 : Interval s3Atlas 3 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls3_3 : Interval s3Atlas 3 0 1 := bs3_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_4_0 : Interval s3Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls3_4 : Interval s3Atlas 4 0 1 := bs3_4_0
theorem alls3 : ∀ k ≤ 4, ∀ i < count s3Atlas k, checkRow s3Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls3_3 i (by omega) hi
  · exact alls3_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_3_0 : Interval s4Atlas 3 0 10 := block_range (n:=10) (by decide +kernel)
theorem alls4_3 : Interval s4Atlas 3 0 10 := bs4_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_4_0 : Interval s4Atlas 4 0 12 := block_range (n:=12) (by decide +kernel)
theorem alls4_4 : Interval s4Atlas 4 0 12 := bs4_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_5_0 : Interval s4Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls4_5 : Interval s4Atlas 5 0 1 := bs4_5_0
theorem alls4 : ∀ k ≤ 5, ∀ i < count s4Atlas k, checkRow s4Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls4_3 i (by omega) hi
  · exact alls4_4 i (by omega) hi
  · exact alls4_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_3_0 : Interval s5Atlas 3 0 4 := block_range (n:=4) (by decide +kernel)
theorem alls5_3 : Interval s5Atlas 3 0 4 := bs5_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_4_0 : Interval s5Atlas 4 0 12 := block_range (n:=12) (by decide +kernel)
theorem alls5_4 : Interval s5Atlas 4 0 12 := bs5_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_5_0 : Interval s5Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls5_5 : Interval s5Atlas 5 0 1 := bs5_5_0
theorem alls5 : ∀ k ≤ 5, ∀ i < count s5Atlas k, checkRow s5Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls5_3 i (by omega) hi
  · exact alls5_4 i (by omega) hi
  · exact alls5_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 5 := block_range (n:=5) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 5 := bgb_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_0 : Interval gbAtlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_32 : Interval gbAtlas 4 32 20 := block_range (n:=20) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 52 := (concat bgb_4_0 bgb_4_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_0 : Interval gbAtlas 5 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_32 : Interval gbAtlas 5 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_64 : Interval gbAtlas 5 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_96 : Interval gbAtlas 5 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_128 : Interval gbAtlas 5 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_160 : Interval gbAtlas 5 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_192 : Interval gbAtlas 5 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_224 : Interval gbAtlas 5 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_256 : Interval gbAtlas 5 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_288 : Interval gbAtlas 5 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_320 : Interval gbAtlas 5 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_352 : Interval gbAtlas 5 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_384 : Interval gbAtlas 5 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_416 : Interval gbAtlas 5 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_448 : Interval gbAtlas 5 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_480 : Interval gbAtlas 5 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_512 : Interval gbAtlas 5 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_544 : Interval gbAtlas 5 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_576 : Interval gbAtlas 5 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_608 : Interval gbAtlas 5 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_640 : Interval gbAtlas 5 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_672 : Interval gbAtlas 5 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_704 : Interval gbAtlas 5 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_736 : Interval gbAtlas 5 736 6 := block_range (n:=6) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 742 := (concat (concat (concat (concat bgb_5_0 (concat bgb_5_32 bgb_5_64)) (concat bgb_5_96 (concat bgb_5_128 bgb_5_160))) (concat (concat bgb_5_192 (concat bgb_5_224 bgb_5_256)) (concat bgb_5_288 (concat bgb_5_320 bgb_5_352)))) (concat (concat (concat bgb_5_384 (concat bgb_5_416 bgb_5_448)) (concat bgb_5_480 (concat bgb_5_512 bgb_5_544))) (concat (concat bgb_5_576 (concat bgb_5_608 bgb_5_640)) (concat bgb_5_672 (concat bgb_5_704 bgb_5_736)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_0 : Interval gbAtlas 6 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_32 : Interval gbAtlas 6 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_64 : Interval gbAtlas 6 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_96 : Interval gbAtlas 6 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_128 : Interval gbAtlas 6 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_160 : Interval gbAtlas 6 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_192 : Interval gbAtlas 6 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_224 : Interval gbAtlas 6 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_256 : Interval gbAtlas 6 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_288 : Interval gbAtlas 6 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_320 : Interval gbAtlas 6 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_352 : Interval gbAtlas 6 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_384 : Interval gbAtlas 6 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_416 : Interval gbAtlas 6 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_448 : Interval gbAtlas 6 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_480 : Interval gbAtlas 6 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_512 : Interval gbAtlas 6 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_544 : Interval gbAtlas 6 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_576 : Interval gbAtlas 6 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_608 : Interval gbAtlas 6 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_640 : Interval gbAtlas 6 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_672 : Interval gbAtlas 6 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_704 : Interval gbAtlas 6 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_736 : Interval gbAtlas 6 736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_768 : Interval gbAtlas 6 768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_800 : Interval gbAtlas 6 800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_832 : Interval gbAtlas 6 832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_864 : Interval gbAtlas 6 864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_896 : Interval gbAtlas 6 896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_928 : Interval gbAtlas 6 928 13 := block_range (n:=13) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 941 := (concat (concat (concat (concat bgb_6_0 (concat bgb_6_32 bgb_6_64)) (concat (concat bgb_6_96 bgb_6_128) (concat bgb_6_160 bgb_6_192))) (concat (concat (concat bgb_6_224 bgb_6_256) (concat bgb_6_288 bgb_6_320)) (concat (concat bgb_6_352 bgb_6_384) (concat bgb_6_416 bgb_6_448)))) (concat (concat (concat bgb_6_480 (concat bgb_6_512 bgb_6_544)) (concat (concat bgb_6_576 bgb_6_608) (concat bgb_6_640 bgb_6_672))) (concat (concat (concat bgb_6_704 bgb_6_736) (concat bgb_6_768 bgb_6_800)) (concat (concat bgb_6_832 bgb_6_864) (concat bgb_6_896 bgb_6_928)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_32 : Interval gbAtlas 7 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_64 : Interval gbAtlas 7 64 4 := block_range (n:=4) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 68 := (concat bgb_7_0 (concat bgb_7_32 bgb_7_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_8_0 : Interval gbAtlas 8 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_8 : Interval gbAtlas 8 0 1 := bgb_8_0
theorem allgb : ∀ k ≤ 8, ∀ i < count gbAtlas k, checkRow gbAtlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allgb_3 i (by omega) hi
  · exact allgb_4 i (by omega) hi
  · exact allgb_5 i (by omega) hi
  · exact allgb_6 i (by omega) hi
  · exact allgb_7 i (by omega) hi
  · exact allgb_8 i (by omega) hi
def Complete (g : Atlas) := ∀ k ≤ top g, ∀ i < count g k, checkRow g k i = true
theorem frozen {g : Atlas} {p n} (ready : Ready g p n) (complete : Complete g)
    (atRoot : vals g (top g) 0 = roots g) (row : 0 < count g (top g))
    (xs : List (Sig × Row × Row)) (pr : proper (target g))
    (test : checkEssential (target g) (roots g) xs=true) (names : xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact checked ready _ complete 0 row

theorem bounds0 (cert : Complete s0Atlas) : Lower true (roots s0Atlas) (target s0Atlas) 6 := by
  have ready : Ready s0Atlas (asRow s0Pos) (asRow s0Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 1 zero, 12, 14),(inputs.getD 2 zero, 10, 14),(inputs.getD 3 zero, 6, 14),(inputs.getD 4 zero, 6, 22),(inputs.getD 5 zero, 26, 58)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds1 (cert : Complete s1Atlas) : Lower true (roots s1Atlas) (target s1Atlas) 2 := by
  have ready : Ready s1Atlas (asRow s1Pos) (asRow s1Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 8, 9),(inputs.getD 3 zero, 1, 9),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds2 (cert : Complete s2Atlas) : Lower true (roots s2Atlas) (target s2Atlas) 7 := by
  have ready : Ready s2Atlas (asRow s2Pos) (asRow s2Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 42, 58),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds3 (cert : Complete s3Atlas) : Lower true (roots s3Atlas) (target s3Atlas) 5 := by
  have ready : Ready s3Atlas (asRow s3Pos) (asRow s3Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 18, 22),(inputs.getD 4 zero, 6, 22),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds4 (cert : Complete s4Atlas) : Lower true (roots s4Atlas) (target s4Atlas) 6 := by
  have ready : Ready s4Atlas (asRow s4Pos) (asRow s4Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 10, 14),(inputs.getD 3 zero, 1, 9),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds5 (cert : Complete s5Atlas) : Lower true (roots s5Atlas) (target s5Atlas) 6 := by
  have ready : Ready s5Atlas (asRow s5Pos) (asRow s5Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 10, 14),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 6, 22)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem boundgb (cert : Complete gbAtlas) (ss : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val)) : Lower true (roots gbAtlas) (target gbAtlas) 9 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ _; exact ss ⟨min ((tip gbAtlas k i % 8)-1) 5,by omega⟩
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 10, 14),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 6, 22),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 4 zero,inputs.getD 5 zero]
def fullWord : Sig := 0xeeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88eeeaeaaaeac8ea88
theorem fullBound (certs0 : Complete s0Atlas) (certs1 : Complete s1Atlas) (certs2 : Complete s2Atlas) (certs3 : Complete s3Atlas) (certs4 : Complete s4Atlas) (certs5 : Complete s5Atlas) (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 9 := by
  have s0 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 0 zero)) (SBf 0) :=
    slice_correct (ms:=fixRows 1 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds0 certs0)
  have s1 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 1 zero)) (SBf 1) :=
    slice_correct (ms:=fixRows 22 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds1 certs1)
  have s2 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 2 zero)) (SBf 2) :=
    slice_correct (ms:=fixRows 4 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds2 certs2)
  have s3 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 3 zero)) (SBf 3) :=
    slice_correct (ms:=fixRows 8 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds3 certs3)
  have s4 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 4 zero)) (SBf 4) :=
    slice_correct (ms:=fixRows 16 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds4 certs4)
  have s5 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 5 zero)) (SBf 5) :=
    slice_correct (ms:=fixRows 32 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds5 certs5)
  have allCuts : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val) := by
    intro v
    fin_cases v
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
  have low := boundgb certgb allCuts
  have lift := lift_ok (u:=true) (ms:=fixRows 0 0) (raw:=fullRoots) (T:=fullWord) (xs:=[]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 0 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4008372906 * 2 ^ 32 + 3939035784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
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
theorem binaryLower (low : Lower true fullRoots fullWord 9)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 9 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.V_meta_76589__k10_aux.Sibling.Model.Repr at out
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

def mono : List Gate := [⟨.or,[1,5]⟩,⟨.and,[3,5]⟩,⟨.or,[3,6]⟩,⟨.or,[2,7]⟩,⟨.and,[1,9]⟩,⟨.and,[2,3]⟩,⟨.or,[4,11]⟩,⟨.and,[0,8]⟩,⟨.and,[10,12]⟩,⟨.or,[13,14]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem monoEval : ∀ x, Circuit.eval ⟨mono,15⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 9) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372906 * 2 ^ 32 + 3939035784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372906 * 2 ^ 32 + 3939035784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
    refine ⟨⟨mono, 15⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 10 := rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.V_meta_76589__k10_aux.Sibling

namespace PEqualNP.Outside.V_meta_76589__k10_aux
open PEqualNP.Outside.V_meta_76589__k10_aux.Sibling
theorem toMono : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372906 * 2 ^ 32 + 3939035784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372906 * 2 ^ 32 + 3939035784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve (fullBound alls0 alls1 alls2 alls3 alls4 alls5 allgb)

end PEqualNP.Outside.V_meta_76589__k10_aux
namespace PEqualNP.Outside.V_meta_76589__k10_aux.Core

abbrev B := BitVec 36
abbrev Sig := B × B
def top : B := BitVec.allOnes 36
def zero : Sig := (0,0)
def one : Sig := (top,top)
def target : Sig := (top,0)
def neg (a : Sig) : Sig := (~~~a.1,~~~a.2)
def bin (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then (a.1 ||| b.1,a.2 ||| b.2) else (a.1 &&& b.1,a.2 &&& b.2)
def sep (d : Bool) (a : Sig) : B :=
  if d then a.1 ^^^ a.2 else a.1 &&& ~~~a.2
def unionSep (d : Bool) : List Sig → B
  | [] => 0
  | a::l => sep d a ||| unionSep d l

def dropped (del v : List Sig) : List Sig := v.filter (fun x => !(del.contains x))

abbrev Cov := B × B × B

def addCov (z : B) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Sig) : Cov :=
  v.foldr (fun a c => addCov (sep d a) c) (0,0,0)

def takeOne (c : Cov) (a : B) : B := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : B) : B :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : B) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : B) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : B) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Sig} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (sep d a)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem cov_union (d : Bool) (v : List Sig) : (coverage d v).1=unionSep d v := by
  induction v with
  | nil => rfl
  | cons a v ih => change sep d a ||| (coverage d v).1 = (sep d a ||| unionSep d v); rw [ih]

private lemma bin_comm (d : Bool) (a b : Sig) : bin d a b = bin d b a := by
  cases d <;> simp [bin,BitVec.and_comm,BitVec.or_comm]

def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one

def Live : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target}
  | k+1, t, S =>
    (∃ u U a, t = u+1 ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧ Live k u (insert (neg a) U)) ∨
    (∃ U a b d, S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live k t (insert (bin d a b) U))

lemma Live.stop : Live 0 0 {target} := ⟨rfl,rfl⟩

lemma Live.unary {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)) :
      Live (k+1) (t+1) (insert a U) := Or.inl ⟨_,_,_,rfl,rfl,ha,hfresh,tail⟩

lemma Live.binary {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)) :
      Live (k+1) t (insert a (insert b U)) := Or.inr ⟨_,_,_,_,rfl,ha,hb,hab,hfresh,tail⟩

lemma liveInd {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)), P k t (insert (neg a) U) tail → P (k+1) (t+1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)), P k t (insert (bin d a b) U) tail → P (k+1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

lemma liveCases {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)), P (k+1) (t+1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)), P (k+1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail
    · exact binary ha hb hab hf tail

private lemma target_proper : proper target := by unfold proper target zero one top; decide
private lemma live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h using liveInd with
  | stop => simpa using target_proper
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using liveInd with
  | stop => simp
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

private lemma sep_unary (t : Nat) (a : Sig) (i : Nat)
    (h : (sep (decide (0<t)) (neg a)).getLsbD i = true) :
    (sep true a).getLsbD i = true := by
  by_cases hi : i < 36
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 36 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 36
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 36 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 36)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 36) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h using liveInd with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 36 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 36)] <;> simp [hi]
  | unary ha hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    simp only [Finset.mem_insert] at hx
    simp only [Nat.zero_lt_succ,decide_true]
    rcases hx with rfl | hU
    · exact ⟨_,Finset.mem_insert_self _ _,sep_unary _ _ _ h⟩
    · exact ⟨x,Finset.mem_insert_of_mem hU,sep_weaken _ _ _ hi h⟩
  | binary ha hb hab hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hU
    · rcases sep_binary _ _ _ _ _ h with h | h
      · exact ⟨_,Finset.mem_insert_self _ _,h⟩
      · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),h⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),h⟩
private lemma mem_unionSep (d : Bool) (v : List Sig) (i : Nat) :
    (unionSep d v).getLsbD i = true ↔ ∃ a ∈ v, (sep d a).getLsbD i = true := by
  induction v with
  | nil => simp [unionSep]
  | cons a v ih => simp only [unionSep,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp] <;> aesop

private lemma live_cover {k t S} {v : List Sig} (h : Live k t S) (he : v.toFinset=S) :
    unionSep (decide (0<t)) v = top := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨a,hm,ha⟩ := live_sep h i hi
  have hmem : a ∈ v := List.mem_toFinset.mp (he.symm ▸ hm)
  simpa only [top,BitVec.getLsbD_allOnes,hi,decide_true] using (mem_unionSep _ _ _).2 ⟨a,hmem,ha⟩

private lemma union_append (d : Bool) (l r : List Sig) :
    unionSep d (l++r) = unionSep d l ||| unionSep d r := by
  induction l with
  | nil => simp [unionSep]
  | cons a l ih => simp [unionSep,ih,BitVec.or_assoc]

def keepOf (U : Finset Sig) (del : List Sig) : List Sig := del.filter (fun a => decide (a ∈ U))

private lemma edit_list {v del : List Sig} {U : Finset Sig}
    (hv : v.Nodup) (hd : del.Nodup) (he : v.toFinset = del.toFinset ∪ U) :
    (keepOf U del ++ dropped del v).Nodup ∧ (keepOf U del ++ dropped del v).toFinset = U := by
  have memv (x : Sig) : x ∈ v ↔ x ∈ del ∨ x ∈ U := by
    change x ∈ v ↔ _
    rw [← List.mem_toFinset,he]
    simp
  constructor
  · rw [List.nodup_append]
    refine ⟨hd.filter _,hv.filter _,?_⟩
    intro a ha b hb eq
    subst b
    simp [keepOf] at ha
    simp [dropped] at hb
    exact hb.2 ha.1
  · ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,keepOf,dropped,decide_eq_true_eq,
      Bool.not_eq_true',List.contains_eq_mem,memv]
    by_cases h : x ∈ del <;> simp_all

private lemma recover_perm (del v : List Sig) (hv : v.Nodup) (hd : del.Nodup)
    (hs : ∀ x ∈ del, x ∈ v) : v.Perm (del ++ dropped del v) := by
  apply List.perm_of_nodup_nodup_toFinset_eq hv
  · rw [List.nodup_append]
    refine ⟨hd,hv.filter _,?_⟩
    intro a ha b hb e
    subst b
    simp [dropped] at hb
    exact hb.2 ha
  · ext x
    simp only [List.mem_toFinset,List.mem_append,dropped,List.mem_filter,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not]
    by_cases h : x ∈ del <;> simp_all

private lemma one_rest (d : Bool) {v : List Sig} {a : Sig} (hv : v.Nodup) (ha : a ∈ v) :
    v.length-1=(dropped [a] v).length ∧
      takeOne (coverage d v) (sep d a)=unionSep d (dropped [a] v) := by
  have p := recover_perm [a] v hv (by simp) (by simpa using ha)
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_one _ _).trans (cov_union _ _)

private lemma two_rest (d : Bool) {v : List Sig} {a b : Sig} (hv : v.Nodup)
    (ha : a ∈ v) (hb : b ∈ v) (hab : a ≠ b) :
    v.length-2=(dropped [a,b] v).length ∧
      takeTwo (coverage d v) (sep d a) (sep d b)=unionSep d (dropped [a,b] v) := by
  have p := recover_perm [a,b] v hv (by simp [hab]) (by simp [ha,hb])
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_two _ _ _).trans (cov_union _ _)

open PEqualNP.CircuitLowerBounds

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin false) one
  | .or => xs.foldr (bin true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v

private lemma get_rep (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

private lemma bin_laws (a : Sig) :
    bin false a one = a ∧ bin true a zero = a ∧
    bin false a zero = zero ∧ bin true a one = one ∧
    bin false a a = a ∧ bin true a a = a := by
  obtain ⟨p,n⟩ := a
  simp only [bin,one,zero,top,reduceCtorEq,ite_true,ite_false,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.and_zero,BitVec.or_zero,BitVec.and_self,BitVec.or_self,Prod.mk.injEq,and_self] <;> simp

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one,top]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def isNot (op : GateOp) : Bool := match op with | .not => true | _ => false

lemma isNot_iff (op : GateOp) : isNot op = true ↔ op = .not := by cases op <;> simp [isNot]

def witness (allow : Bool) (w : List Sig) (z : Sig) : Prop :=
  (allow = true ∧ ∃ a ∈ w, proper a ∧ z = neg a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)

private lemma bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witness false w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a0,az,ao,aa,aa'⟩ := bin_laws a
  obtain ⟨b1,b0,bz,bo,bb,bb'⟩ := bin_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · rw [bin_comm]; cases d <;> simp_all
  · rw [bin_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a=b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d,a,b,ham,hbm,hap,hbp,he,rfl⟩)

private lemma gate_rep (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2) :
    represented w (gv w g) ∨ witness (isNot g.op) w (gv w g) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  have nx (a : Sig) (ha : represented w a) : represented w (neg a) ∨ witness true w (neg a) := by
    rcases operand_cases ha with rfl | rfl | ⟨hm,hp⟩
    · exact Or.inl (neg_laws.1 ▸ ro)
    · exact Or.inl (neg_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨rfl,a,hm,hp,rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · exact nx _ (get_rep w i)
    | cons j l =>
      cases l with
      | cons a l => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)
        · exact nx _ (get_rep w i)

private lemma pull_gate {flag : Bool} {w : List Sig} {z : Sig} {k t S} (h : Live k t S)
    (hz : represented w z ∨ witness flag w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ t' ≤ t+flag.toNat ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨flagOn,a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (neg a)
        have ht : Live k t (insert (neg a) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,by simp [flagOn],Live.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live k t (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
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
        exact ⟨_,_,_,Nat.le_refl _,by omega,Live.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ t ≤ gs.countP (fun g => isNot g.op) ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0,0,{target},by simp,by simp,Live.stop,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,t,S,hk,hcount,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l,u,T,hl,hcnt,hu,hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    refine ⟨l,u,T,by simp; omega,?_,hu,hT⟩
    cases hf : isNot g.op <;> simp [List.countP_cons,hf] at hcnt ⊢ <;> omega

def bit (side : Bool) (i : Fin 36) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 36).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
private lemma bit_neg (s i) (a : Sig) : bit s i (neg a) = !(bit s i a) := by
  cases s <;> simp only [bit,neg,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (s i d) (a b : Sig) : bit s i (bin d a b) =
    (if d then bit s i a || bit s i b else bit s i a && bit s i b) := by
  cases s <;> cases d <;> simp only [bit,bin,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]

private lemma b_read (s i) (w : List Sig) (j : Nat) :
    (w.map (bit s i)).getD j false = bit s i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _ _).symm
  | some a => rfl

private lemma run_bit (s i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit s i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit s i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _ _
    | cons a l ih =>
      change bit s i (bin false _ _) = (_ && _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _ _
    | cons a l ih =>
      change bit s i (bin true _ _) = (_ || _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit s i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _ _

private lemma execute_bits (gs : List Gate) (s i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit s i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit s i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit s i g w (hg g (by simp))]

def pairList : List (Nat × Nat) := [(3, 21), (3, 26), (3, 38), (3, 42), (3, 50), (3, 60), (9, 21), (9, 26), (9, 38), (9, 42), (9, 50), (9, 60), (14, 21), (14, 26), (14, 38), (14, 42), (14, 50), (14, 60), (22, 21), (22, 26), (22, 38), (22, 42), (22, 50), (22, 60), (33, 21), (33, 26), (33, 38), (33, 42), (33, 50), (33, 60), (58, 21), (58, 26), (58, 38), (58, 42), (58, 50), (58, 60)]

def samplePt (s : Bool) (i : Fin 36) : Fin 6 → Bool :=
  let p := pairList.getD i.val (0, 0)
  fun j => (if s then p.1 else p.2).testBit j.val

def raw : List Sig := [(1056968703,1090785345),(67662508095,32723560350),(16773120,40359057765),(67645996992,45812984490),(67662249984,55630052595),(68702699520,65447120700)]

set_option maxHeartbeats 0 in
private lemma sample_oneEach (s : Bool) (i : Fin 36) :
    raw.map (bit s i) = List.ofFn (samplePt s i) := by
  revert s i
  decide +kernel

set_option maxHeartbeats 0 in
private lemma sample_val (s : Bool) (i : Fin 36) :
    (17215830545381517960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (samplePt s i)) = s := by
  revert s i
  decide +kernel

private lemma circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (17215830545381517960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    target ∈ execute C.gates raw := by
  let w := execute C.gates raw
  have project (s : Bool) (i : Fin 36) : bit s i (w.getD C.output zero) = s := by
    rw [← b_read]
    change ((execute C.gates raw).map _).getD C.output false = _
    rw [execute_bits _ _ _ _ (fun g hg => (h g hg).1), sample_oneEach s i]
    exact (hrep (samplePt s i)).trans (sample_val s i)
  have et : w.getD C.output zero = target := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project true ⟨i, hi⟩
      change (w.getD C.output zero).1.getLsbD i = true at p
      change _ = (BitVec.allOnes _).getLsbD _
      simpa only [BitVec.getLsbD_allOnes, hi, decide_true] using p
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project false ⟨i, hi⟩
      change (w.getD C.output zero).2.getLsbD i = false at p
      have hz : (0 : B).getLsbD i = false := by simp
      exact p.trans hz.symm
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)

def pickBits : List Sig → Nat → List Sig
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBits l (m / 2) else pickBits l (m / 2)

private lemma filter_eq_pickBits (p : Sig → Bool) (l : List Sig) :
    ∃ m < 2 ^ l.length, l.filter p = pickBits l m := by
  induction l with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, heq⟩ := ih
    cases hp : p a
    · refine ⟨2 * m, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBits, heq]
    · refine ⟨2 * m + 1, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBits, heq, Nat.mul_add_div]

def special : List Sig := []
def gateAvailable (v : List Sig) (g : Sig) : Bool :=
  !(v.contains g) && g != zero && g != one

def tryGate (k t : Nat) (r : List Sig → Bool) (v rest : List Sig) (n : Nat) (c : B) (g : Sig)
    (keep : List (List Sig)) : Bool :=
  let d := decide (0<t)
  let base := sep d g ||| c
  if n = k-t then
    base == top && gateAvailable v g && r (g::rest)
  else keep.any (fun h => decide (n+h.length+1 ≤ k-t+1) &&
    (base ||| unionSep d h == top) && gateAvailable v g && r (g::(h++rest)))

def unaryAt (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a : Sig) : Bool :=
  !(special.contains a) &&
    tryGate k t r v (dropped [a] v) (v.length-1) (takeOne c (sep (decide (0<t)) a)) (neg a) [[],[a]]

def unaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let c := coverage (decide (0<t)) v
  v.any (unaryAt k t r v c)

def allowedKeeps (a b : Sig) : List (List Sig) :=
  [[],[a],[b],[a,b]].filter (fun w => w.all fun x => !(special.contains x))

def fastBinary (r : List Sig → Bool) (v : List Sig) (a b : Sig) (ua ub : B) : Bool :=
  let rest := dropped [a,b] v
  let use := fun (g : Sig) => gateAvailable v g && r (g::rest)
  ((ua &&& ~~~b.1) == 0 && (ub &&& ~~~a.1) == 0 &&
    !(special.contains a) && !(special.contains b) && use (bin false a b)) ||
    ((ua &&& b.2) == 0 && (ub &&& a.2) == 0 && use (bin true a b))

def slowBinary (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a b : Sig) : Bool :=
  let rest := dropped [a,b] v
  let mask := takeTwo c (sep (decide (0<t)) a) (sep (decide (0<t)) b)
  ((!(special.contains a) && !(special.contains b)) &&
    tryGate k t r v rest (v.length-2) mask (bin false a b) [[],[a],[b],[a,b]]) ||
    tryGate k t r v rest (v.length-2) mask (bin true a b) (allowedKeeps a b)

def scanPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => false
  | a :: t => t.any (p a) || scanPairs p t

lemma scanPairs_complete {α : Type} (p : α → α → Bool) {a b : α} {v : List α}
    (ha : a ∈ v) (hb : b ∈ v) (hne : a ≠ b)
    (hab : p a b = true) (hba : p b a = true) : scanPairs p v = true := by
  induction v with
  | nil => simp at ha
  | cons h v ih =>
    simp only [scanPairs, Bool.or_eq_true]
    by_cases eqA : a = h
    · subst h
      exact Or.inl (List.any_eq_true.mpr ⟨b, (List.mem_cons.mp hb).resolve_left (Ne.symm hne), hab⟩)
    · have ha' := (List.mem_cons.mp ha).resolve_left eqA
      by_cases eqB : b = h
      · subst h
        exact Or.inl (List.any_eq_true.mpr ⟨a, ha', hba⟩)
      · exact Or.inr (ih ha' ((List.mem_cons.mp hb).resolve_left eqB))

def binaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let d := decide (0<t)
  let c := coverage d v
  if t == 0 && v.length == k+2 then
    let acts := v.map (fun a => (a, c.2.1 &&& sep false a))
    scanPairs (fun a b => fastBinary r v a.1 b.1 a.2 b.2) acts
  else scanPairs (slowBinary k t r v c) v

def stepTest (k t : Nat) (v : List Sig) (u b : List Sig → Bool) : Bool :=
  if t>k+1 ∨ v.length>k+1-t+1 then false else
    v == [target] || (decide (0<t) && unaryMoves k (t-1) u v) || binaryMoves k t b v

def search : Nat → Nat → List Sig → Bool
  | 0, _, v => v == [target]
  | k+1,t,v => stepTest k t v (search k (t-1)) (search k t)

private lemma gate_found {k t m : Nat} {v rest h : List Sig} {g : Sig} {opts : List (List Sig)}
    {S : Finset Sig} {r : List Sig → Bool} (l : Live m t S)
    (hle : m ≤ k) (hp : proper g) (ha : g ∉ v) (hh : h ∈ opts)
    (hn : (g::(h++rest)).Nodup) (he : (g::(h++rest)).toFinset=S)
    (hr : r (g::(h++rest)) = true) : tryGate k t r v rest rest.length (unionSep (decide (0<t)) rest) g opts = true := by
  obtain ⟨ht,hc⟩ := live_size l
  rw [←he,List.toFinset_card_of_nodup hn] at hc
  simp only [List.length_cons,List.length_append] at hc
  have hl : rest.length+h.length+1 ≤ k-t+1 := by omega
  have cv := live_cover l he
  rw [unionSep,union_append] at cv
  have cov : (sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest) ||| unionSep (decide (0<t)) h = top := by
    rw [← cv]; ac_rfl
  by_cases tight : rest.length=k-t
  · have hz : h.length=0 := by omega
    have hem : h=[] := List.length_eq_zero_iff.mp hz
    subst h
    have ok : sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest = top := by
      simpa [unionSep] using cov
    simp [tryGate,tight,ok,gateAvailable,ha,hp.1,hp.2,hr] at *
  · have hav : gateAvailable v g = true := by simp [gateAvailable, ha, hp.1, hp.2]
    simp only [tryGate, ite_eq_right tight, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, hav, and_true]
    exact ⟨h,hh,⟨hl,cov⟩,hr⟩

private lemma unique_needed (c : Cov) (a b : Sig) (op : Bool)
    (h : sep false (bin op a b) ||| takeTwo c (sep false a) (sep false b)=top) :
    ((c.2.1 &&& sep false a) &&& (if op then b.2 else ~~~b.1)) |||
    ((c.2.1 &&& sep false b) &&& (if op then a.2 else ~~~a.1))=0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh := congrArg (fun z : B => z.getLsbD i) h
  clear h
  cases op <;> simp only [sep,bin,ite_false,ite_true,takeTwo,top,BitVec.getLsbD_allOnes,
    BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,BitVec.getLsbD_zero,
    reduceCtorEq,hi,decide_true,Bool.true_and] at hh ⊢ <;>
    cases ax : a.1.getLsbD i <;> cases ay : a.2.getLsbD i <;>
    cases bx : b.1.getLsbD i <;> cases byy : b.2.getLsbD i <;>
    cases um : c.2.1.getLsbD i <;> simp [ax,ay,bx,byy,um] at hh ⊢

private lemma fast_ok {k r v c a b}
    (hlen : v.length-2=k) (h : slowBinary k 0 r v c a b = true) :
    fastBinary r v a b (c.2.1 &&& sep false a) (c.2.1 &&& sep false b) = true := by
  simp only [slowBinary,tryGate,Nat.sub_zero,hlen,ite_true,decide_false,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at h
  simp only [fastBinary, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases h with ⟨⟨ha,hb⟩,⟨hc,hav⟩,hr⟩ | ⟨⟨hc,hav⟩,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b false hc)
    exact Or.inl ⟨⟨⟨⟨h1,h2⟩,ha⟩,hb⟩,hav,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b true hc)
    exact Or.inr ⟨⟨h1,h2⟩,hav,hr⟩

private lemma unary_found {m t k : Nat} {U : Finset Sig} {a : Sig} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a U) (hle : m ≤ k)
    (fresh : neg a ∉ insert a U) (ha : a ∉ special) (l : Live m t (insert (neg a) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (neg a) U → r v = true) :
    unaryMoves k t r v = true := by
  let h := keepOf U [a]
  let rest := dropped [a] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨hn,eq⟩ := edit_list (del := [a]) (U := U) hv (by simp) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : neg a ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : neg a ∉ U := fun hm => fresh (Finset.mem_insert_of_mem hm)
  have hnd : (neg a::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (neg a::(h++rest)).toFinset=insert (neg a) U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a]] := by by_cases hm : a ∈ U <;> simp [h,keepOf,hm]
  apply List.any_eq_true.mpr
  refine ⟨a,ah,?_⟩
  unfold unaryAt
  obtain ⟨hlen,hmask⟩ := one_rest (decide (0<t)) hv ah
  rw [hlen,hmask]
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by simp [ha], gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩

private lemma slow_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Live m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    slowBinary k t r v (coverage (decide (0<t)) v) a b = true := by
  let g := bin d a b
  let h := keepOf U [a,b]
  let rest := dropped [a,b] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨hn,eq⟩ := edit_list (del := [a,b]) (U := U) hv (by simp [hab]) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : g ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : g ∉ U := fun hm => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hnd : (g::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (g::(h++rest)).toFinset=insert g U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a],[b],[a,b]] := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [h,keepOf,ha,hb]
  have allow : h ∈ allowedKeeps a b := by
    apply List.mem_filter.mpr
    refine ⟨opts,List.all_eq_true.mpr (fun x hx => ?_)⟩
    have hm : x ∈ U := (List.mem_filter.mp hx).2 |> of_decide_eq_true
    rcases List.mem_cons.mp (List.mem_filter.mp hx).1 with rfl | hx
    · simpa using fun ha : x ∈ special => (hra ha).2 hm
    · obtain rfl := List.mem_singleton.mp hx
      simpa using fun hb : x ∈ special => (hrb hb).2 hm
  obtain ⟨hlen,hmask⟩ := two_rest (decide (0<t)) hv ah bh hab
  unfold slowBinary
  dsimp only
  rw [hlen,hmask]
  cases d with
  | false =>
    have na : a ∉ special := fun ha => Bool.false_ne_true (hra ha).1
    have nb : b ∉ special := fun hb => Bool.false_ne_true (hrb hb).1
    apply Bool.or_eq_true_iff.mpr
    left
    exact Bool.and_eq_true_iff.mpr ⟨by simp [na,nb],
      gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩
  | true =>
    apply Bool.or_eq_true_iff.mpr
    right
    exact gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn allow hnd e (ih _ hnd e)

private lemma binary_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Live m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    binaryMoves k t r v = true := by
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h1 := slow_found hv he hle hab fresh hra hrb l ih
  have e' : v.toFinset = insert b (insert a U) := by rwa [Finset.insert_comm b a]
  have hf : bin d b a ∉ insert b (insert a U) := by rwa [bin_comm d b a, Finset.insert_comm b a]
  have ht : Live m t (insert (bin d b a) U) := by rwa [bin_comm d b a]
  have h2 := slow_found hv e' hle hab.symm hf hrb hra ht (by simpa only [bin_comm d b a] using ih)
  unfold binaryMoves
  split
  · rename_i cut
    simp only [Bool.and_eq_true, beq_iff_eq] at cut
    obtain ⟨rfl,hvlen⟩ := cut
    have hlen : v.length - 2 = k := by omega
    let f := fun x => (x, (coverage false v).2.1 &&& sep false x)
    have na : f a ∈ v.map f := List.mem_map_of_mem ah
    have nb : f b ∈ v.map f := List.mem_map_of_mem bh
    exact scanPairs_complete _ na nb (fun e => hab (congrArg Prod.fst e))
      (fast_ok hlen h1) (fast_ok hlen h2)
  · exact scanPairs_complete _ ah bh hab h1 h2

private lemma reduced_step {m t S : Nat} {s : Finset Sig} {v : List Sig} {u b : List Sig → Bool}
    (h : Live m t s) (hb : m ≤ S+1) (hv : v.Nodup) (he : v.toFinset = s)
    (hu : ∀ w, w.Nodup → ∀ l ≤ S, Live l (t-1) w.toFinset → u w = true)
    (hb' : ∀ w, w.Nodup → ∀ l ≤ S, Live l t w.toFinset → b w = true) :
    stepTest S t v u b = true := by
  have size := live_size h
  rw [← he, List.toFinset_card_of_nodup hv] at size
  rw [stepTest, if_neg (by omega)]
  induction h using liveCases with
  | stop =>
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [he])
    have eq := List.perm_singleton.mp p
    simp [eq]
  | @unary m t U a ha hf tail =>
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp, unary_found hv he (by omega) hf (by simp [special]) tail ?_⟩
    intro w hn hs
    exact hu w hn m (by omega) (hs.symm ▸ tail)
  | @binary m t U a b d ha hc hab hf tail =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply binary_found hv he (by omega) hab hf (by simp [special]) (by simp [special]) tail
    intro w hn hs
    exact hb' w hn m (by omega) (hs.symm ▸ tail)

lemma search_complete {m t : Nat} {S : Finset Sig} (h : Live m t S) (k : Nat) (hk : m ≤ k)
    (v : List Sig) (hv : v.Nodup) (hs : v.toFinset = S) : search k t v = true := by
  induction k generalizing m t S v with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    obtain ⟨rfl,rfl⟩ := h
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [hs])
    simp [search, List.perm_singleton.mp p]
  | succ k ih =>
    rw [search]
    apply reduced_step h hk hv hs <;>
      exact fun w hn l hl hh => ih hh hl w hn rfl

private lemma raw_nodup : raw.Nodup := by decide +kernel

def pk (word : Nat → Nat) (pos len : Nat) : Nat :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)
def poolW : Nat → Nat
  | 0 => 0x71c71c71cfc0000000618618618fc0000000514514514fc0000000492492492fc0000000451451451fc0000000410410410fc000000030c30c30cfc000000028a28a28afc0000000208208208fc00000000c30c30c3fc0000000082082082fc000000000000000003fffffff96596596503fffffff92492492403fffffff86186186103fffffff14514514503fffffff04104104103fffffc096596596503fffffc010410410403ffff03f96596596503ffff03f92492492403ffff03f10410410403ffff00096596596503ffff00092492492403ffff00086186186103ffff00014514514503ffff00010410410403ffc0fff96596596503ffc0fff86186186103ffc0fff04104104103ffc000096596596503ffc000086186186103f03ffff96596596503f03ffff86186186103f03ffff04104104103f03ffc092492492403f03f00082082082003f000fff96596596503f000fff86186186103f000fff14514514503f000fff04104104103f000fff00000000003f000fc004104104103f000fc000000000003f00003f04104104103f00003f00000000003f00000092492492403f00000082082082003f00000010410410403f00000004104104103f000000000000000000ffffff965965965000ffffff924924924000ffffff104104104000ffffc0965965965000ffffc0924924924000ffffc0861861861000ffffc0820820820000ffffc0145145145000ffffc0104104104000ffffc0041041041000fff03f965965965000fff03f924924924000fff03f861861861000fff03f145145145000fff03f104104104000fff03f000000000000fff000965965965000fff000924924924000fff000861861861000fff000820820820000fff000145145145000fff000104104104000fff000041041041000fff000000000000000fc0fc0861861861000fc003f861861861000fc003f000000000000fc0000965965965000fc0000924924924000fc0000861861861000fc0000820820820000fc0000104104104000fc0000041041041000fc000000000000000003ffc082082082000003ffc000000000000003f03f82082082000003f03f00000000000003f00096596596500003f00092492492400003f00086186186100003f00082082082000003f00010410410400003f00004104104100003f000000000000000000fff041041041000000fff000000000000000fc0924924924000000fc0820820820000000fc0041041041000000fc000000000000000003f92492492400000003f10410410400000003f04104104100000003f000000000000000000965965965000000000924924924000000000861861861000000000820820820000000000145145145000000000104104104000000000041041041000000000000000000
  | 1 => 0xfc71c71c71fc0fc003f8e38e38e3fc0fc003f79e79e79efc0fc003f4d34d34d3fc0fc003f492492492fc0fc003f410410410fc0fc003f082082082fc0fc0000ffffffffffc0fc0000fbefbefbefc0fc0000f7df7df7dfc0fc0000efbefbefbfc0fc0000ebaebaebafc0fc0000df7df7df7fc0fc0000db6db6db6fc0fc0000cf3cf3cf3fc0fc0000cb2cb2cb2fc0fc0000c71c71c71fc0fc0000c30c30c30fc0fc0000befbefbeffc0fc0000a69a69a69fc0fc00008e38e38e3fc0fc00008a28a28a2fc0fc0000861861861fc0fc0000820820820fc0fc000079e79e79efc0fc000071c71c71cfc0fc000069a69a69afc0fc0000596596596fc0fc00004d34d34d3fc0fc0000492492492fc0fc0000451451451fc0fc0000410410410fc0fc00000c30c30c3fc0fc0000082082082fc0fc0000000000000fc003fffffbefbefbefc003ffffaebaebaebfc003ffffaaaaaaaaafc003ffff28a28a28afc003ffc0fbefbefbefc003ffc0efbefbefbfc003ffc0ebaebaebafc003ffc0befbefbeffc003ffc0baebaebaefc003ffc0aebaebaebfc003ffc0aaaaaaaaafc003ffc0a28a28a28fc003ffc08a28a28a2fc003ffc0820820820fc003ffc028a28a28afc003ffc0208208208fc003ffc0082082082fc003f03faebaebaebfc003f03f79e79e79efc003f03f28a28a28afc003f000fbefbefbefc003f000f3cf3cf3cfc003f000ebaebaebafc003f000db6db6db6fc003f000c30c30c30fc003f000baebaebaefc003f000aaaaaaaaafc003f000a28a28a28fc003f0008e38e38e3fc003f0008a28a28a2fc003f000820820820fc003f00079e79e79efc003f00071c71c71cfc003f00069a69a69afc003f00038e38e38efc003f0002cb2cb2cbfc003f00028a28a28afc003f000208208208fc003f000082082082fc0000ffff3cf3cf3cfc0000fc0e79e79e79fc0000fc0c30c30c30fc0000fc0b6db6db6dfc0000fc0aaaaaaaaafc0000fc0a28a28a28fc0000fc08a28a28a2fc0000fc0820820820fc0000fc071c71c71cfc0000fc0208208208fc0000fc0082082082fc000003ff7df7df7dfc000003fc30c30c30fc000003fa28a28a28fc000003f8a28a28a2fc000003f71c71c71cfc000003f410410410fc000003f208208208fc000003f082082082fc0000000fbefbefbefc0000000f3cf3cf3cfc0000000e38e38e38fc0000000d75d75d75fc0000000d34d34d34fc0000000cf3cf3cf3fc0000000cb2cb2cb2fc0000000c71c71c71fc0000000c30c30c30fc0000000b2cb2cb2cfc0000000aaaaaaaaafc0000000a69a69a69fc0000000a28a28a28fc00000009a69a69a6fc0000000924924924fc00000008e38e38e3fc00000008a28a28a2fc0000000861861861fc0000000820820820fc000000079e79e79efc000000075d75d75dfc00
  | 2 => 0xfbefbefff000000f7df7df7dfff000000f3cf3cf3cfff000000e38e38e38fff000000d34d34d34fff000000c30c30c30fff000000b2cb2cb2cfff000000aebaebaebfff000000a28a28a28fff000000924924924fff0000008a28a28a2fff000000820820820fff00000071c71c71cfff000000618618618fff000000514514514fff000000410410410fff00000030c30c30cfff000000208208208fff000000000000000fc0ffffffffffffffffc0fffffffbefbefbefc0ffffffefbefbefbfc0ffffffebaebaebafc0ffffffbefbefbeffc0ffffffbaebaebaefc0ffffffaaaaaaaaafc0ffffff7df7df7dffc0ffffff79e79e79efc0ffffc0ffffffffffc0ffffc0fbefbefbefc0ffffc0efbefbefbfc0ffffc0ebaebaebafc0ffffc0df7df7df7fc0ffffc0cf3cf3cf3fc0ffffc0cb2cb2cb2fc0ffffc0befbefbeffc0ffffc0baebaebaefc0ffffc0b6db6db6dfc0ffffc0aebaebaebfc0ffffc0aaaaaaaaafc0ffffc09e79e79e7fc0ffffc0965965965fc0ffffc06db6db6dbfc0ffffc03cf3cf3cffc0fff03fffffffffffc0fff03ffbefbefbefc0fff03ff7df7df7dfc0fff03fefbefbefbfc0fff03fdf7df7df7fc0fff03fcf3cf3cf3fc0fff03fcb2cb2cb2fc0fff03fbefbefbeffc0fff03f7df7df7dffc0fff03f79e79e79efc0fff03f71c71c71cfc0fff03f69a69a69afc0fff03f596596596fc0fff03f514514514fc0fff03f492492492fc0fff03f38e38e38efc0fff03f30c30c30cfc0fff03f28a28a28afc0fff03f186186186fc0fff000ffffffffffc0fff000f7df7df7dfc0fff000f3cf3cf3cfc0fff000efbefbefbfc0fff000ebaebaebafc0fff000e79e79e79fc0fff000df7df7df7fc0fff000db6db6db6fc0fff000d75d75d75fc0fff000d34d34d34fc0fff000cf3cf3cf3fc0fff000cb2cb2cb2fc0fff000c71c71c71fc0fff000befbefbeffc0fff000baebaebaefc0fff000b6db6db6dfc0fff000b2cb2cb2cfc0fff000aebaebaebfc0fff0009e79e79e7fc0fff0009a69a69a6fc0fff000965965965fc0fff000924924924fc0fff0008e38e38e3fc0fff00079e79e79efc0fff00071c71c71cfc0fff00069a69a69afc0fff0005d75d75d7fc0fff000596596596fc0fff000514514514fc0fff0004d34d34d3fc0fff000492492492fc0fff00038e38e38efc0fff00030c30c30cfc0fff00028a28a28afc0fff000186186186fc0fff000104104104fc0fc0fffcf3cf3cf3fc0fc0fffcb2cb2cb2fc0fc0fff492492492fc0fc0fc0efbefbefbfc0fc0fc0cf3cf3cf3fc0fc0fc0cb2cb2cb2fc0fc0fc0c71c71c71fc0fc0fc08e38e38e3fc0fc0fc08a28a28a2fc0fc0fc04d34d34d3fc0fc0fc0492492492fc0fc0fc00c30c30c3fc0fc003fffffffffffc0fc003fcf3cf3cf3fc0fc003fcb2cb2cb2fc0fc003
  | 3 => 0x3cffffff03f7df7df7dfffffff03f79e79e79effffff000fffffffffffffff000fbefbefbeffffff000f7df7df7dffffff000f3cf3cf3cffffff000df7df7df7ffffff000d75d75d75ffffff000d34d34d34ffffff000cf3cf3cf3ffffff000b6db6db6dffffff000b2cb2cb2cffffff000965965965ffffff00075d75d75dffffff00071c71c71cffffc0ffffffffffffffffc0ffff7df7df7dffffc0fffefbefbefbffffc0fffdf7df7df7ffffc0fffcf3cf3cf3ffffc0fffcb2cb2cb2ffffc0fffc71c71c71ffffc0fff8e38e38e3ffffc0fff861861861ffffc0fff7df7df7dfffffc0fff4d34d34d3ffffc0fff451451451ffffc0fff0c30c30c3ffffc0fc0fffffffffffffc0fc0cf3cf3cf3ffffc0fc0492492492ffffc003ffffffffffffffc003ffbefbefbeffffc003ff3cf3cf3cffffc003fcf3cf3cf3ffffc003fcb2cb2cb2ffffc003f492492492ffffc0000fffffffffffffc0000fbefbefbeffffc0000f7df7df7dffffc0000f3cf3cf3cffffc0000efbefbefbffffc0000df7df7df7ffffc0000cf3cf3cf3ffffc0000cb2cb2cb2ffffc0000c71c71c71ffffc0000c30c30c30ffffc00008e38e38e3ffffc00007df7df7dfffffc00004d34d34d3ffffc0000492492492ffffc0000451451451fff03ffffffffffffffff03fffffbefbefbefff03fffff7df7df7dfff03ffffefbefbefbfff03ffffbefbefbeffff03ffffaebaebaebfff03ffffaaaaaaaaafff03ffffa69a69a69fff03ffff8e38e38e3fff03ffff7df7df7dffff03ffff2cb2cb2cbfff03ffc0ffffffffffff03ffc0fbefbefbefff03ffc0f3cf3cf3cfff03ffc0ebaebaebafff03ffc0baebaebaefff03ffc0aebaebaebfff03ffc0aaaaaaaaafff03ffc079e79e79efff03ffc028a28a28afff03f03ffbefbefbefff03f03ff3cf3cf3cfff03f03faaaaaaaaafff03f000fbefbefbefff03f000f7df7df7dfff03f000f3cf3cf3cfff03f000c30c30c30fff03f000a69a69a69fff03f000a28a28a28fff03f00071c71c71cfff03f00028a28a28afff000fffffffffffffff000ffff7df7df7dfff000ffff3cf3cf3cfff000fffe79e79e79fff000fffd75d75d75fff000fffcf3cf3cf3fff000fffc71c71c71fff000fffb6db6db6dfff000fffaebaebaebfff000fffa69a69a69fff000fff8e38e38e3fff000fff861861861fff000fff75d75d75dfff000fff451451451fff000fff249249249fff000fff0c30c30c3fff000fff041041041fff000fc0fbefbefbefff000fc0f7df7df7dfff000fc0f3cf3cf3cfff000fc0cb2cb2cb2fff000fc0c30c30c30fff000fc0a28a28a28fff000fc071c71c71cfff00003ff7df7df7dfff00003ff3cf3cf3cfff00003fc30c30c30fff00003fa28a28a28fff00003f71c71c71cfff000000ffffffffffff000000fbe
  | 4 => 0xffffffffffbefbefbeffffffffff7df7df7dffffffffff3cf3cf3cfffffffffefbefbefbfffffffffdf7df7df7fffffffffd75d75d75fffffffffcf3cf3cf3fffffffffbefbefbeffffffffffb6db6db6dfffffffffaebaebaebfffffffff9e79e79e7fffffffff965965965fffffffff7df7df7dffffffffff79e79e79efffffffff75d75d75dfffffffff6db6db6dbfffffffff5d75d75d7fffffffff4d34d34d3fffffffff3cf3cf3cffffffffc0ffffffffffffffffc0fbefbefbefffffffc0f7df7df7dfffffffc0f3cf3cf3cfffffffc0efbefbefbfffffffc0befbefbefffffff03ffffffffffffffff03ffbefbefbeffffff03ff7df7df7dffffff03ff3cf3cf
  | _ => 0
def poolN : Nat := 484
def tw8 : Nat → Nat
  | 0 => 0xee396092d0d4e40d55b1245dc7cfb80386a9c81aab6248bb7f796d2aa7206aad8ec49176ef47189802a720632d8922ed8857310a9c81aab63d1245dafb33a455394c81aab6248bb3cb4a396a7206aad8fc49176459d81054e40d55b1245c06bbd46e650054e40d55b12453624d9a8fb3a9c81aab6248ba9fa14956e553903556c49174dc0bd4b54e65206aad8922e9610ab0e0054e40d55b194931a204637d7a9c81aab6248ba304f6b96a7206aad8e249173f84bc23d4e83206aad8922e6f93c698a9c81aac65b1245cd58217d353903556c4917031aa7149531b53903556c491731d778d1d4e6f206aad8922e5d594d72a9c81aab6248b84294e31b4753903556c49170a4d9fbcbf2a720883556c4917195a5238d4e40d55b1245c082e31314ba9c81aab6248fc5c495b949953903556c65248b87defa71c01b3a9c816c49170e55bc8dd4e40d55b270922e12010649a9c81aab6248b82a11a11b1953903556c491700416aaec239353903556c4917017485c0f0aa7206aad8922e
  | _ => 0
def tn8 : Nat := 32
def tb8 : Nat := 95
def tc8 : Nat := 63
def tw7 : Nat → Nat
  | 0 => 0xe9006cea7206aad8ca49151c43520054e40d55b1245c1c14a6e6300054e40d55b154922e13849f49a9c81aab6248b82a0812f8a8a2006cea7205b194922e125c4181a9cde40d55b1d8922e1238c17fb954e65206aad8922e1215738da9c81aab63d1245c0c12089846a9c81aab6248b82a1211f0b9f8c6d4e40d55b1e8922e11775b60a9c81aac65b1b0922e11699d9fa9ca640d55b1245c0c1144e40ac6d4e53206aad8922e10f6c6290054e40d55b2c8922e1066c94a0054e6f20632d8922e102837f6a9c81aab64e194922e10101e07c354e40d55b1245c210ff4f76bf1d4e83206aad8922e0f25e5ee0054e6d206aad8922e0f012c23a9c81aab6248fc5c150e1e7517a9c8220d55b1245c010e0255d5c6d4e40d55b1245c160d8fe411a9c81aac65b1f8922e0d5b43efa9ca640d55b214922e0d51abcc0054e40d55b24c922e0d05e4f6ebecea7206aad8922e0cc7f1f7005caa7206aad8ca490c40da7d0054e40d55b298922e0c35b8030061a40d55b1c4922e0c099cc0d9d4e40d55b1c4922e0c069d50a9c81aab63b1245c210b035947a9cde40d55b1e8922e0af8a293e4d4e41106aad8922e0af65771006cea7205b270922e0af175570054e40d55b188922e0a7287c7a9c8640d55b1245c010a578359a9cde53206aad8922e0a5457ec0054e40d55b1245c090a54268ca9c81aab6248b810010a1125190054e40c65b1245c2109acdb400054e83206aad89229092ed09de0d4e40d55b1245c2908fc7909f06cea7206aad8922e08d08d8c0054e40d55b1245c0108bd2962a9c81aab63f1245c0c0899022da9c81aab6329245c1c08986fcdc6d4e40d55b1f8922e0890044e0054e63206aad892290853925ae270aa7206aad8922e0836f30ce154e41106aad8922e081d1fceb954e40d55b228922e07f654e3000036750902d8922e0779e2c9d0d4e40d55b1245c29072e5408e4d4e40d55b1245c0807166b4ca9c81aac65b1245c0606eb8c79a9c81aab64e1a4922e06d7ef53d0d4e40d55b1245c230642d3920054e40d55b250922e060bfc8ba9c81aab6389245c0205d0b366a9c81aab6248fc5c01057dc524a9c81aab6329245c1504adb516a9c81aab63d1245c21046ca481e154e40d55b1245c08043d9ddce4d4e40d55b124882e0401df28a9ca640d55b1245c2103c76a04ebdcaa7206aad8922e03aca375c9636a7206aad8922e03823840ebd4e40d55b1245c2a034aeb8f0070aa72069ad8922e030539e2e870aa7206aad8922e02df05150075ea7416aad8922e02cb21ceb954e40d55b1c4922e02aae0e2e4d4e40d55b1247e2e0243b09da9c81aab6248b81806021ef708c6d4e40d55b1245c0601ab0f1ca9cde40d55b1f8922e00611a380054e65206aad8ca49004be49f006cea7205b1245c15000b4ea20054e40e55b1245c08
  | 1 => 0x1aab6248fc5c082f114d82e154e40d55b1245c212e3c28f400726a7206a2d8922e2e1124ee0054e40d55b1245c102df897050072640d55b1c4922e2df76fada9c81aab6389b0922e2db6c825a9d0640d55b1d8922e2d934fc20054e40d55b19492062d5b1063a9cde40fd6aad8922e2cdedd650054e40d55b284922e2c9c1bbed0d4e40d5632d8922e2c8e72bc00682a720632d8922e2bc14fee0054e8320632d8922e2b41887ba9c81aab6248b852152b2ef1bf006cea7206fad8922e2b0c4094ebd4e40d55b1f8922e2ac03be5a9c81dcd55b1245c0c2a0ff85ea9c81aab63f1c4922e29fbb1d7a9c8220d55b194922e295606480075ea72063ad8922e280a2f730061ae5206aad8922e27de1430d9dcaa7206aad8922e27c9610fd0d4e40d55b1245c0c27a4a77ad0e36a7206aad8922e26d6b122dbdcaa7206aad8922e265ddfeba9d0640d55b1e8922e2631634ca9c81aab6329245c0826308723a9c8220fb6aad8922e2624dd8f0054e65206aad8922925b209fda9d0653206aad8922e24c9d152006cea720882d8922e24b829fc0054e40d55b130922e2492c7cfebd4e40d55b1245c062431f789a9c81aab6311245c2923ae1ca70054e41156aad8922e23967f99a9c81aab6389245c06232d16ed0054e40d96aad8922e2303b901000029b206aad8922e22d90981d0d4e40d55b124802e224a972dc354e40d5632d8922e22110fbea9c81aab6248b8520121f960a6a9c8220d55b270922e21dedcf60054e74d55b1245c0c21adf026a9c81aab6329247e2e21770727a9c81aab85b1245c0620ff82c7006cea7205b1245c0820e29f980054e40fb6aad8922e20b746c9d0d4e6f206aad8922e1ef615690054e40d55b16c922e1eeb3d3ae4d4e40d55b1245c291e411676a9c81aac65b1d8922e1e4100d8c354e40d55b1248c2e1e2f121ba9c81aab64e1245c081dcc439be554e53206aad8922e1d77dc7ec354e40d55b1245c0c1d5322e9c6e1aa7206aad8922e1d0595c0a9d0640d55b1f8922e1cb30b18a9c81aab64e1245c121c7c0fa1006cea7205b1247e2e1c298db3e154e40d55b1245c291bf63b43a9c81aab62d9247e2e1b773c71d9d4e65206aad8922e1b711ecf0054e40d55b1a4922e1a61a298d0d4e40d55b1245c2119ab9ef5a9c81aab64e1247e2e19ab768d00002a1206aad8922e198c53420054e41076aad8922e196e5bc7a9c81aab63b1245c0c1949a232c6d4e40d55b1d8922e1906015800002a7206aad8922a17b386140075ea7206aad892291778e3900054e40c65b1245c0c175429fb00636a720632d8922e174eedd4a9c8220d55b1245c1516e82e3ca9c81aac65b1e8922e16b73dde0054e40d55b1c49229168c1cfba9d0640d55b1245c061665c238c354e6f206aad8922e163c584ea9ca640d5632d8922e16066c
  | 2 => 0x81245c154214d121b4d4e40d55b1d8922e414bc6a8e154e40d5632d8922e413e0fd30054e40dc6aad8922e40f8a376c95caa7206aad8922e40d6e41100772a7206aad8922e40cf2831a9c81aab62a9245c2140ba7e36a9c81aab63b19c922e40a82ecc0054e5f206aad8922e4010aa0f00002a7206aac8922e3fc6f3b0ebe1aa7206aad8922e3f6af709b954e40d55b1245c063f3abb80e4d4e40d55b1245c0c3f1601ebe4e36a7206aad8922e3ecaab7ac354e40d55b1c4922e3ec505ff0054e40c65b19c922e3eba7910b3d4e40d55b1c4922e3e29484aa9c81aab6248b842153dee4c7ea9c81aab6329245c293ddbf2c0a9c81aabe5b1245c083d6512b20054e40d55b1e8ca493ce413690054e40df6aad8922e3cb93cc40054e53206aad8ca493c790bf9e154e40d55b1245c0c3c5859c00054e40d55f2d8922e3c545264e1636a7206aad8922e3c11cd6dd0d4e83206aad8922e3be979d5e254e41106aad8922e3bca3040006cea7206aad892293bbd72f9ebd4e40d55b1d8922e3b4e73bea9cde40d55b1245c013ac12ac3a9c81aab63b1c4922e3a8b485a006cea750902d8922e39f75ecb0054e83206aad8922d39c7fac20075ea720632d8922e397d980fa9cca40d55b1f8922e3945c9b8a9d0640d56a2d8922e3930b78fa9c81aab632924862e38cbb28c0054e40c65b1c4922e38bc6bf9006cea7205b1245c293862beb600002a7206aad8922c3828a13ae4d4e6f206aad8922e381bf26b0056a40d55b1245c0838028bfca9c8220d55b1245c0837d342220054e40d55b1245c173788b46be154e40d55b124802e3747f0fac6d4e40d55b1dc922e373b77d30077ea7206aad8ca49373757e5a9d0a53206aad8922e369b924a00712a7206aad8922e3698596b00002b5206aad8922e367ef2fc0054e41106aad8922e35ebfb4da9c81aab64e1245c2935cc900b0054e40d55b12452023566f1b3e154e6f206aad8922e3533016200606a7206aad8922e34f8cf8da9c81aab6248b8420134f43e6a0054e40d55b124521d3499247400002a7206aad8923b34648abfebd4e40d55b1e8922e3453a2ecee54e40d55b194922e342c070be5686a7206aad8922e340cc8870054e40d55b1f8ca4933b8b4d1ebd4e53206aad8922e337f18d6a9c8220d55b1247e2e33684289a9c81aab63d1c4922e33041f4aa9cca40d55b1245c0632d305ac0054e43206aad8922e32bc6c9ba9ca640d55b1c4922e328bb54e005caa7206aad892293233273cc0d4e40d55b1247e2e31d2fd09e4d4e40d55b1245c2131c048dcc354e83206aad8922e3192eb7f00002a72069ad8922e314d39d200742a7206aad8922e31389d6e0054e40d55b1245c1230cbeee30054e40d55e2d8922e30152c14dbecea7206aad8922e2fc3ee450054e40d55b124882e2fb4ca4ba9c8
  | 3 => 0x2e58721645a9c8226d55b270922e57cf5efdd9d4e53206aad8922e572bb07ea9cde40d55b194922e5708b3180054e40c65b1245c1d56a8fa62a9d0640d55b1245c015695a233b954e40d55b1d8922e569215410000293206aad8922e568ddbeba9c81aab63d1245c04567f0d4800481aab6389247e2e567bcd1eaad4e40d55b1d8922e563b7993a9c81aab64e1245c0c5616bffec6d4e40d55b270922e5598ac780054e9b206aad8922e550c88c5e154e40fe6aad8922e54b8cedda9c821cd55b1f8922e54a029fc005caa720632d8922e538327dee4d4e83206aad8922e535713190054e40d55b12452065319003400686a7206aad8ca4952519a0cefecea7206aad8922e51f9cff9006cea737902d8922e50d60c4da9c81aab6329245c2150c17857e154e83206aad8922e5063c170a9c81aac65b1245c154fbf752ea9c8220d55b1245c294f9ae7d0a9c81aab63f1d0922e4f4f06030061a40d55b1f8922e4f3cb9f9b954e40d55b1e8922e4f35c0c5e4d4e40d55b1245c2d4f295f4da9cde40d55b270922e4f22eac0d9d4e40d55b1f8922e4e90e40bb954e53206aad8922e4e384b2bc354e65206aad8922e4d88a115a9cda40d5632d8922e4d58397c005e640d55b1245c154d3591c0a9c81aab63f1245c044c6d06cf006370d5390354922e4c406a040054ea1206aad8922e4bf526a3a9c81aab6248b852084bdb6598006b6a7206aad8922e4ba42bc8006cea7205b1245c214b9d617ce5726a7206aad8922e4b9106c1a9c81aab6248b82a0c4b6c4d2cc6d4e40d55b1245c154a791fa0a9c81aab6248b852124a2eca74a9cca40d55b1d8922e4a2251f70054e652067ad8922e4a187841ebe86a7206aad8922e49cf9a2d0054e40d55b1245c2349cd0e7500726e5206aad8922e491c300bd0d4e40d55b1c4922e48dbb1f5e570aa7206aad8922e48d3bb1ca9c81aab64e1245c2148c77ba30061aa7206aad8ca4948be543b0054e40f76aad8922e48a971fbd9d4e40d55b1245c0648848b3f00716a7206aad8922e4839523d0054e6520632d8922e47fcbde80000383206aad892294771b37da9c81aab6248fc5c29473348b3a9c81aac65b1245c0146bc18fba9c81aab6248b80c0445e46fceb954e40d55b1f8922e45b3f8b40054e40d55b124862e4584b119e2d4e40d55b1247e2e452fc99c0054e40d55b1245c0744bdfaec0054e40d55b1d8ca49447eec7ba9cde40d55b1245c1544319b81a9cca40d55b1f4922e440d762fe4d4e40d5632d8922e431b97f70054e410c5b1245c1542d5e23aa9cca40d55b1e8922e42c882b500002a720632d8ca4942abd1c6a9c81aab6248b80c02426ce6040054e40d55b1245c0d42608e04a9c81aab6248b81801423bd46fc6d4e40d55b1245c01422a0c4ca9cca53206aad8922e421d1e52a9c81aab62
  | 4 => 0x263800716a6d55b1247e2e6d54569d006cea741902d8922e6d397aa6e154e65206aad8922e6d27bf5fdbe86a7206aad8922e6cf7a89b0054e41136aad8922e6cf5d6a60054e40d55f1245c086ce3d5bda9c81aab6389245c156cd5ddd3ebd4e40d55b2c8922e6cd070cda9cbe40d55b1245c216c93ec72a9c81aac65b1247e2e6c883ea400002f3206aad8922e6c44a4e9a9c81aab6248b818086c1feb54c6d4e40d55b1245c086b8a30430054e40d55b1248c2e6b723da600002a7206aaf8922e6ae0a4e80054e6f206aad8922c6ab0e5e2ad54e40d55b1245c086a8a5aa500726a7206aad8ca496a83e5f1a9d0640d55b270922e6a81be430054e40d55b1d8922969aa87660054e40b63f1245c21692d4ce20056aa7206aad8922e68fcd92ea9cde41106aad8922e688c460c00002a720632d8922967c8ab1e0070aa7206aad8ca4967c131c3a9c81aab6248fc5c0c679c782ec6d4e40d55b1247e2e66b2b2390054e40d55b214922e66afcd99a9c81aab63f1245c0665d0b45b0054e40d55b124802e65328aa3a9cde40d55b1245c0864f0a77bd0dcaa7206aad8922e64b5df860078aa7206aad8ca4964afa536ebd4e40d55b1245c01645cc4b3a9ca240d55b1f8922e644ce54800003035390354922e63dd9ddcd9e1aa7206aad8922e63cb2004e854e6f206aad8922e63b35d00a9c81aab6389245c0163ae4a6e00002c1206aad8922e6328d6090054e40d55b1e8922963108573a9c81aac65b194922e62a734fda9c8220d55b1245c21627d001b0054e53206aad89229624b9d1f00002a720862d8922e6189d2b2ebf26a7206aad8922e614d237a0054e40d55b140922e614d0b2200606a7206a9247e2e60af177da9cde40d55b1247e2e608d8a7ce4d4e40d55b1c4922e604c1a35a9c81aab63b1d0922e5fd9731fa9d0640d55b1245c155fd41d25d9d4e40d55b1d8922e5f8557e800002a720772d8922e5f21d21e0054e40d563ad8922e5edce672a9c81aab6248b842085ec8232bebf0aa7206aad8922e5e3dcac4a9c81aab6329245c0c5e2c50a0000033753902d8922e5e19112fc6d4e40d55b194922e5de6c425a9c81aab63b1245c045de34beea9ca240d55b1245c065ddea4ee006cea720632d8922e5dcbdaf5e154e40d55b1c4922e5d594d720054e40d55b1245c215c6effe4006369b206aad8922e5b2c767a0066ea7205b1247e2e5b0e3442a9c81aac65b270922e5a9f22eac35caa7206aad8922e5a59734ca9c81aab6248fc5c2159d08bde0054e40d55b1f8922959c2795d00002a7206a2d8922e590bea3f006cea7205b1245c0c58f331fba9c81aab63d1d0922e58e730aa006cf1b53902d8922e58d81a7d005b6a7206aad8922e58a7502e0061a40d55b1e8922e5889cfbcd0d4e65206aad8922e587b34ebd9d4e40d55b1e892
  | 5 => 0x54e40d55b1fc922e81e3f97ac354e40d55b1f8922e818b18b80054e40d55b270ca4980b15dfc0054e6f205b1d8922e808d1147a9d0640d55b1245c08808ce1f6ebd4e40d55b194922e7fed2cf3bcd4e40d55b1245c157fd69b1500682a7206aad8922e7fcc77db0054e40c65b1b0922e7f9099c0a9c81aab638994922e7f87d470b954e40d55b1245c017f2e04c6a9ca640d55b1e8922e7e90ec1ba9c822ad55b1c4922e7deca1550054e63206aad8922e7dda78c3a9c81aab63f1d8922e7d879c02a9c81aab64e19c922e7d0f8d32c454e40d55b270922e7cfa1a76b954e40d55b250922e7cf82d22c961aa7206aad8922e7cef73d5a9cde40d55b1245c297c6201ece4dcaa7206aad8922e7c54561900002a7206aad8c4497c51756ea9cca40d55b1245c157c099e21a9d0640d55b1247e2e7be991c4a9d0640d55b1245c107be5008c0054e40c65b1f8922e7b6a80b5c354e40d55b1245c067b5b01710075f6753902d8922e7abc112e0054e40d55b1245c2d7a92e87fa9c81aab632924602e7a91b15f00706a7206aad892297a6a2f300072640d55b1e8922e7a5eb93b006cea7205b1c4922e7a5bb9cb0054e40b63b1245c217a422af4ee636a7206aad8922e79fbe2ef0054e40d55b194921c79a05265e15caa7206aad8922e78dcc38b00686a7206aad89229788a90c5ebd4e40d55b270922e778e488fa9c81aab64e1c4922e7760fffea9c81aab63b1245c0677519584007836753902d8922e7729c453a9c81aaba5b1f8922e7723b1e50072aa7206aad8922e76e0a5e60054e40d55b19492157699cfa4a9c81aab6248b85221768d86cdf15caa7206aad8922e76819089a9c81aab63f1e8922e7653ee43a9c81aab6389a4922e75d5ba9ba9ca640d55b1f8922e756b87c70054e40c65b1245c06750df718a9ca240d55b1d8922e74eacc36a9cde40d55b1245c0d74e519020075ea7206aad8922a74e1ae23a9c8220d5632d8922e74d35b25f1e1aa7206aad8922e74cf720fa9c81aab75b1245c017320fcb1a9cca40d55b1245c0172863722a9d0640d55b194922e725384b8005ca40d55b1247e2e717cc6520054e40d567ad8922e71175f98a9c81aac65b1245c087111e5050072640d55b1f8922e7110bdada9c81aab63f1b0922e707b005e000038b536aad8922e700ef374a9c8220d55b1245c0c700817c4a9c81aab63d1245c0670002b970054e6f205b1f8922e6ffb2a2de4d4e65206aad8922e6fea39dfc6d4e41106aad8922e6f5f9dd20054e40d55b12468086f5c41d6a9ca640d55b1245c066e8b3efa0061aa7206aad892296e2f226dd9e86a7206aad8922e6e2924ec0054e40d55b124760c6de01df3ebd4e40d55b1245c156ddc04d200002a7206aad892346db50edea9ca240d55b1e8922e6db02d290054e40d55b19492016d7b
  | 6 => 0x55b1949208972d2387a9cc640d55b1245c2996e94deaa9c81aab6248b8420c96c49455c6d4e40d55b1245c2196963a27f1f26a7206aad8922e96433de500582a7206aad8922e963330ab006cee553902d8922e9595ebd60054e40d55b210922e9594d84b0054e40d55b1889229958dc836d0d4e40d55b1e8922e9583bb84d0d4e40d565ad8922e9519ff4b0054e40d55b2b4922e94f5cf0fe154e40d569ad8922e94e1f248d0d4e53206aad8922e93973214a9ce641106aad8922e9373f0800054e40d55b124520193678143005a6a7206aad8922e9362bfffb954e40d55b270922e9310d0e80054e40d55b194923f92ac0d1aa9c8208d55b1d8922e92952bdfc354e40d55b1d8922e925e0aa6ebd4e41106aad8922e920d2e580054e40d55b19c922e91f6c81fd9d4e40d55b1245c1591b63222a9c81cad55b1245c0891951f8800622a7206aad8922e9165d8e50054e40d55b228922e9161c270a9c8220d55b1c4922e90d8bf38a9c8212d55b270922e909fb3a80061aa720632d8922e908f05fda9c81aed55b1245c06908ec62f0054e85206aad8922e9058f62b00002a7206aad8b649904e1dfc00726a7206aad89229903299220054e40e56aad8922e90096f1fa9c81aab6248b82a048fd733a4a9cde40d55b1245c218f2857efb554e40d55b1e8922e8f03f35bc6d4e9b206aad8922e8efe3971a9cca40d55b194922e8e93bc1bebd4e40d55b1245c088e494a890054e73206aad8922e8d9773e5a9c81aab6389245c088d8c6e750070aa7206aad892298d591c050054e40d55b16c923f8d476da2d9d4e40d55b24c922e8c9632f10054e40c65b1d8922e8c357e0bd0d4e40d55b1f8922e8baebe57a9c81aabc5b1c4922e8b3c43a5c354e40d55b1e8922e8a906db7c354e53206aad8922e8a3e20bfd6d4e40d5632d8922e8a1048f5ebd4e40d55b1247e2e89f462730054e40d55c2d8922e89cc58ec006cea732902d8922e898047d10075f93536aad8922e892708b80054e93206aad8922e891400bfa9c81aab6389247e2e8906b72e00782a7206aad8922e88d448caa9c81aac65b1245c2988c64f62d9d4e40d55b1245c0188b84d2db954e40d55b1245c158732c2eea9c81aab63d1d8922e871629a40054e40d55b124602e86fbe840a9cca40d55b270922e8686ed00a9ca640d55b1d8922e85ca3e14aa54e40d55b1245c0185bc0546d0d4e40d55b1245c0685a07cdee4ecea7206aad8922e85555d790054e40d54e1245c0c853d4ab70054e40c65b1e8922e849174c90054e5320632d8922e845b8964000036753902d8ca4984575fd2a9d0641106aad8922e84018e1ba9c81aab6248b8520c83dcd486c6d4e40d55b1245c29835488b50054e40fe6aad8922e830ae89a0070b0d206aad8922e82decd57e16cea7206aad8922e829db28d00
  | 7 => 0x922eb19eca570054e40d55b1d0922eb1965b5ae154e40d55b1d8922eb1875e79a9d066f206aad8922eb0fce99da9ca640d55b1245c09b024f52ba9c81aab63d1245c01b01f6a39006dea7206aad8922eaffd23bda9c81aab63f1245c15afa0e3230070aa720632d8922eaf8c290c0054e40d55b1244215af791f3da9ca640d55b1245c01af512d400054e40d55b1949229af3974470054e40d55b1245c04ae2abbf900552a7206aad8922eae26f321d9d4e40d55b1247e2ead3639e0b954e41106aad8922eacff22a7e4d4e40d55b1e8922eacbd5529a9cca40d55b1245c0dac534cb9e4d4e53206aad8922eab392fe400002a7206fad8922eab31ba48a9d0640d55b1245c21ab292d120054e40d55b1245c02ab275336ee54e65206aad8922eaa9398510054e40d55b1949243aa50db710054e40d55b1245c1daa3d7320e154e40d55b1e8922eaa1f4cbb000036753902d89229a9919d32e154e53206aad8922ea983aaf8a9c81aab6248b82a06a96beb55b954e40d55b1245c08a923c710a9c81aac65b1245c0ca8ff0d7bc6d4e40d5632d8922ea7ce7d4000556a7206aad8922ea7a320910054e40d55b1245c2aa79ae6330054e83206a2d8922ea74edc0f0054e40d55b2709229a730a212a9ca240d55b1245c15a6ccab00a9c81aab63f1245c01a650a54debd4e40d55b1245c29a5b683ae00772a7206aad8ca49a55e518e0054e41096aad8922ea5545d17a9c81aab6389245c29a4e8782fb954e40d55b1247e2ea4cdc79c0072785206aad8922ea4a38c22d9d4e40d55b194922ea42c52ccc6d4e40d55b1245c0ca3a6d87ce4d4e40d55b1f8922ea2f0a57300481aab63d1247e2ea211accaa9cde40d5632d8922ea0f03127d0e1aa7206aad8922ea0e528f5e154e40d55b1f8922ea0cf6221a9cca41106aad8922ea053323ba9c81aab6248b80c019f1d321b005e6a7206aad8922e9e6a488f006df6753902d8922e9d3ef21ba9cde40d55b1245c0c9d3e4ae60058240d55b1245c0c9d2feff40054e40d55bad8922e9d2d5fb7e4d4e40d55b1245c069d1a3886c6d4e6f206aad8922e9d051396a9cca40d55b1245c089ce6b070d0d4e40d55b1d8922e9ca4693d0054e40d55b12452159ca13af1d9d4e40d55b270922e9c20df47a9c81b8d55b1c4922e9befc1b90075ea7206aac8922e9bbc0899a9c81aac65b1245c219b9da8f7e854e65206aad8922e9b651130b954e40d55b194922e9b5e92990054e41106aad8ca499af1383900686a720632d8922e9a6bb030e154e40d55b1245c0699a13863006cea1206aad8922e999dc9d70054e83206aa70922e99985b4800481aab63f1247e2e991558600054e40ee5b1245c0c9881a070a9cca40d55b1247e2e9849fa79a9d0640d55b1245c29980410fbc354e40d55b200922e9794440e0054e40d
  | 8 => 0x7b69feebe36a7206aad8922ec660a73a0054e51206aad8922ec6247b78006cea729902d8922ec5d8e2add0d4e40d55b1245c01c5d8970cefd4e40d55b194922ec5b3d5faa9c81aab6248fc5c06c5a3db5da9c81aab6389245c0cc57f21c8c6d4e40d55b1c4922ec4b7d6d9c354e40d55b1245c15c469af44a9c81aab6248b85202c3ffe0baa9c81aab64e1e8922ec3915da3a9c81aab6248b8521dc3540acca9ca640d55b270922ec33dceff0054e40d569ad8922ec33643ad0054e40d55b124762ec30cac61a9d0a6f206aad8922ec2c5866ea9c81aab63d1a4922ec2b31029e4e86a7206aad8922ec2a9e7c0a9c81aab63f194922ec271fe11f0636a7206aad8922ec238ed0f0054e40d55b1949221c21c8a900078ea7206aad8922ec128d487b954e40d55b1245c29c12255f00054e41106aad89229c0e0bae1a9c820ed55b1e8922ec0c730bba9ce66f206aad8922ec0b2d9c90067ea7206aad8922ec0ae5622a9c81aab63b1245c15c0a6b6870077f6753902d8922ec098a18700726a7206aad8922dc058675a0054e75206aad8922ebff160a2e1686a7206aad8922ebfe70c74e4d4e40d56a2d8922ebf8e094debd4e6f206aad8922ebeb8ddeb0054e40c65b1245c15be91c117a9cde40d55b1c4922ebe39563cd054e40d5632d8922ebdb75045a9c8220d55b208922ebd78073b006cea7205b1f8922ebd6c336ea9d0640d5632d8922ebd595aef0000383206aad8922ebd5807650054e40d55b1245208bcd9d53fd9d4e40df6aad8922ebc3aceaba9c81aab6261245c06bc306efba9c81aab6329245c06bbe71080b954e40d55b1245c07bbddbd900054e6d20632d8922ebbdc00620054e40d55b1245212bb875e1cc354e40d55b1245c01bb849d60f054e6f206aad8922ebb00e9c8ebd4e40d563ad8922ebaa7968fa9c81aab64e1f8922eba308213000035b53902d8922eb9556de8a9c81aab63d1245c15b938651cebd4e40d55b1245c21b8d4943f0054e40d55b1247e29b8a997faa9ca640d55b1245c15b89978bfa9d0640d55b1245c0cb874bf2ac6d4e83206aad8922eb86968ba0054e40d55b208922eb8618b98e4e1aa7206aad8922eb83c1ce6a9c81aab6389245c21b7bd9c70d0d4e40d55b1f0922eb77ddd65a9c81aab63b1245c01b6fe8e76006cea7205b1245c06b6bcb1640054e410e6aad8922eb674b4d2d9d4e41106aad8922eb59fdc11e161aa7206aad8922eb59d064ee154e40d55b294922eb588652e0054e40c65b1245c01b4c1fcc8a9cca40d55b1245c29b48b1f0fa9d0640d55b214922eb4580ae1e4d4e40d55b1d8922eb42e1dcaa9c81aab64e1245c06b30ec360a9cca40f76aad8922eb2e96c2ea9ca640d55b298922eb2aa6647d9d4e40d55b1245c08b2712ceb0075e93206aad8922eb26292aa00726a720632d8
  | 9 => 0xa9c8220d55b28c922eddd35a9ba9c8220d55b1e8922edd4f0f48d9d4e40d55b1245c21dd4a3d1ee4d4e40d55b1245c01dd2784ada9ca641106aad8922edcde8124a9c81aab63b1247e2edc843ee8006cf4353902d8922edbcd3577a9cca40d567ad8922edb61b648a9c81aab6248b84204dae908ed0054e40c65b1247e2edae88ff1ebd4e83206aad8922eda888d97e154e40d55b1245c01da663887b954e6f206aad8922eda090c10a9c81aab63d1245c08d9ec47bba9d0640d55b1c4922ed9e435bda9cca40d5632d8922ed9e12c570054e40d55b1f4922ed9b3ce3cd0d4e40d55b270922ed95d3622a9ca640d55b1245c08d92da6da0054e40d55d2d8922ed8b9ee780054e40d55b28c922ed87b665e0054e40d565ad8922ed7d99d220054e53206aad8922ed7a9bfbcefd4e41106aad8922ed7649adcc354e40d55b194922ed762bb13e4f0aa7206aad8922ed751f5a90054e6f20882d8922ed699dd210070640d55b1245c29d6791d72a9c81aab6248b8421dd58598eaa9c81aab63d1247e2ed5117b0ea9cca40d55b1245c0cd4ecc179c6d4e65206aad8922ed4d9c2fca9ca640d55b1247e2ed4cc1e1dbdd4e40d55b270922ed4c67b77a9c8218d55b1245c15d4970eed0054e40d55b1245c16d47b1070a9c8220d55b1f8922ed47366350054e40d5632d8ca49d4109456b954e40d55b1245c21d35b1a25a9c81aab63b194922ed34636b200636a7206a9245c0cd314a0340054e40d55b1b0922ed25bd8310077ea7206aad8922ed232ba57006cf0d53902d8922ed18e3ff4f170aa7206aad8922ed165a1ee0054e40c65b194922ed0fc51780054e41105b1245c21d0b0c1e5a9c81aab63f1245c08d06fe97fa9c81aac65b19c922ecfd33e5db054e40d55b1245c0ccfa0ab860054e40d55b194920ccf7bf1f100636a7206aad8ca49cf6249abc354e40d55b270922ecf095b6ad0d4e40d55b1245c15ce85462ec6d4e40d55b2b4922ece2939a0006cea7205b1d8922ece0197aba9c8220d55b1245c06cdff60c8a9cde65206aad8922ecd76ee9900002a72063ad8922ecd543ddf0070a40d55b1247e2ecc362bdad9d4ea1206aad8922ecc2d4ebfa9c81aab63f1247e2ecc0231eba9c81aab63d194922ecb72de42ebd4e40d5632d8922ecb58c8f4a9c81aab64e1d8922ecb565bfda9ca640d55b194922eca817e8ca9c81b2d55b1e8922eca76960ca9c81aac65b1c4922eca674f79d9d4e40d55b1245c29ca415c8d0064aa7206aad8922eca374920a9c81aab6248b81006c96350bd0054e40c65b270922ec8947e04a9d0640d55b1245c2dc88e91400054e6f206aad8ca49c813d208a9cde40d55b210922ec7a9bc97a9cca40d55b1245c21c6ffddef0054e40d55b1245c2cc6d05166006cea7205b1e8922ec6a02393ebd4e40d55b1245c0cc6
  | 10 => 0xd76aad8922ef899b9aea9ce665206aad8922ef8933d3a006b6a720632d8922ef8790a6600002a7206aad89230f7609240ebd4e65206aad8922ef72965450054e40c65b1245c29f71b6bdd006cea7205b1245c01f6d437f1b6d4e40d55b1f8922ef665ca57e154e40d55b194922ef6644a0aa9cca40d55b1c4922ef5c0bf2bb954e83206aad8922ef5646edd0054e40d55b124520cf53fb54800636a7206aad89229f4dbf221a9c81aab6248b84206f44afb31a9c81aab64e1245c01f3f6809f0054e410c6aad8922ef3f59959007276753902d8922ef3a3e76be2686a7206aad8922ef387481dd0d4e41106aad8922ef352febff154e40d55b194922ef1efc2b80075ea7206aad8ca49f1c5f542a9c81aab63d1245c29f133e9d20070b6753902d8922ef1303b680054e40ee6aad8922ef12528ade4d4e40d55b270922ef11a1f54a9ca640d55b1245c29f0f37a820054e40d55b1c4ca49efee4e6600706a7206aad8922eefd734200066ea7206aad8922eefbcf992d0d4e40d55b1245c08ef89886ed9d4e40d5632d8922eee637926e154e40d55b270922eee558ef3e8686a7206aad8922eee5254970054e6f206aad89229ecdb1bcacfd4e40d55b1245c21ecd759facdd4e40d55b1247e2eec1ef1f000002a7206aad8922debf5c9410054e40d55b1949230eb6d5cdd0054e40d56a2d8922eeb39866cd0d4e40d55b1247e2eeab6cdbfd9d4e40d55b1245c0cea92142ad9e36a7206aad8922eea8a12b2c354e40d55b1245c17e9a0885fa9c81aab6248b82a01e959e76ca9d0665206aad8922ee951b073005eea7206aad8922ee935c38cc354e41106aad8922ee8b39698a9c81aac65b1245c1de86dab17a9c81aab63f1245c29e84edc7900002a73a6aad8922ee7fcb0660054e40d55b1245221e7f2f28febd4e40d55b1c4922ee7d3f04b005aaa7206aad8922ee78ea31000636a74190354922ee67ab5dbe4d4e40d55b1245c15e64b0d7cb954e40d5632d8922ee56b7501c354e40d55b1245c08e54d40660054e40d55b200922ee52c42d5a9c8220d55b1d8922ee5062062ebd4e93206aad8922ee4040a62e861aa7206aad8922ee3febd3c0054e41046aad8922ee3e917e40054e83206aad8ca49e3e5063e0054e40d55b294922ee3d7a9970059ea7206aad8922ee3b90654e154e40d55b1245c15e3a4b379d9d4e6f206aad8922ee336ca9e0054e4110632d8922ee1f43252a9c81aab6248b85206e1b61f6dd0d4e40d55b194922ee17852cdb954e40d55b1245c0ce161f44aa9c81aab63b1245c08e1539938c6dcaa7206aad8922ee0e801dbc354e40d55b1247e2ee0ba8a0fe4d4e40d55b298922edfd1e2cd00002a72067ad8922edf95adf5c354e40d55b284922edf6c7c130054e40c65b1245c08de673305a9d0a83206aad8922ede07d603
  | 11 => 0xffe93156e154e40d55b1247e2effd63fe40078aa7206aad8922efeff3a1dd9d4e83206aad8922efe87b59d00002a72072ad8922efe7c2d910061aa7206aa70922efdfcbd0ba9c81aab6248d05c08fddcaa120054e40d55b1dc922efd7b73eea9c81aab64e1245c15fd285e33c354e40d55b1245c29fcc64425a9c81aab6248ec5c0cfc79240b0054e40d55b124682efc4d4c62a9c81aab6329245c01fb9c8a1d006cea7205b24c922efb556ae6a9c81aab63f1245c21fb319652a9cde40d55b1245c06fadf3554a9d0a65206aad8922efadd2a2c0054e40fd6aad8922efab5474a0054e40d55b1f0922efa37298c0054e40d5632d89229f9e867d2a9cea40d55b1245c0cf97dc421a9cde40d55b1245c2cf954f971b954e40d55b1fc922ef92779dee4d4e40d55b194922ef91edd7ca9c81aab63b1245c29f90c61490054e4
  | _ => 0
def tn7 : Nat := 891
def tb7 : Nat := 104
def tc7 : Nat := 72
def tw6 : Nat → Nat
  | 0 => 0xa248b81a6a6e9bc5c9903556c6524834431c2d4e40c65b1f8922906512484e154e40d55b124760c85a72553903556c94248b818fb780bc772903556c49170316f4cf54e5320772d8922e062af859a9c81aac65b1505c0c37febb539037d6c71248b818326c5b93539034d6c491702ff323575f6753902d8922905d9d457a9c81aab7248b8180b86eb698db0481aa491703016f4c1a6a7206aad8922e0882d8d05054e410c5b1245c1605aabb08e4d4e40d55b1245c0b1fe4496da9c818cb6248b81602e1133753902d8f4491702b94e4e56a40e55b1245c08055f7427a9c81aab6248b4520abe4fab86903196c7a248b8157aa61aa7206aad8923403029fb28fd2640d55b1d8922e0525e437a8481aab64e1245c0a1b2453c9903556c7a248a414144c3b83a1903556c491482810e1a6cea7205b1c4922904ff1cc4a9c816c76248a44209ecf57bb3a84816c491f8b81354e742a7206aad93c4917026a712b66ea729902d8922e04baf4f9e4dca40d55b1245a0900de0553903556c9c248a8102b8d62f3206aad8922e030200084ed4e40d55b1245c0f03fcd1bdbcd4e40d55b1949207de073800ad481cab6248b80f5674b6a720883956c491701e9d9ecd3640d55b1245c15037665d3c3481fcd55b1245c06dfe3c200e160640d5248b80dad6b33ad53903556c491701b390d46cea7205b1245c1c0351cbd3efd4e40d55a194920695d71fc2a9c81a6b6248b80d27b3a00149903196c491701a4f418edf6753902d8ca490336e4ef903196c71248fc5c061db74de0a9c81beb6248b80bd3896aa7206aaf8922e030178e2436cea7205b154922e02e90b81e154e40d55b1245c05c65c1c00a9ce9aa9c248b80b75f05b6751903556c4917015fc7d5e1a40d55b1fc922e02b5213de066ea7205b1245c052cafde00f054e4093248b80a551bf2a720883556849170128420fd4e9b20632d8922e024902c1c0d4e40d53f1245c043bd51160903556c6524830086240ca40d55b1e8b6491f8107c7cb54e40d55bad8ca49020edd76a9c81fad55b1245804060f8bc1a9c81a4b6248a407d3e1f7c1b3a9c816c491480f0390556a40d55b124682e01c714dee554e40d55b12452036fb4e57994481aab6248b806a99f9ec1206aad8fc491700cd4197636a720771245c0c018f5eb0a9ce9aab6248b85202ccff05e3e2d4daab6248b80503ac12a7206aad89a4917008b7080d4e40d45b1e8922e00f41302d9d4ea5205b1245c01d5656b53903516c491708003a870339d53903556c491d8067b0adf5ea7206aac8ca49007017bbe160640d5248fc5c00d616275394c81a8b6248b8011eea62a720862d8fc4917001c0ffbf8aa72069ad8922e00272650daecea7205b1245c001dd58153903196c4914818002f398b93a4a9c816c49170005a75154e40e55b1245c08
  | 1 => 0xd55b194922e0cfbf7aea9c81aab62490c6019b8dc9bc9a9c81aab6248b0336681fb3753902d8ec491706570e71556a7206aad8ca490c9e32d1e2f09aab6248fc5c1913b15200a9c8188b6248b8320b00cea7206aad8ca4915063d42ead4e83206a2d8ca490c7949f2c354e40d45b1245c1893204984a9c81aab6248b8310369f6a7206aad94c4917061c5347d4e40d55b12476010c35b803c3481aab6389245c182aa5a1539037d6c67248b82fe8934ea72067ad8922e1085f70fc4d4e40d55b1245c130be9ed340054daab64e1246017b3538b539031d8cb6248b82f60892ea7206aad8fc491a05d0a676606a7206a9e8922e0b8f4386e4c816c7e248b842170cd1c1b3a9c812649170542d5303d6a737902d8ec49148598e3e570683206aad8922e0b120902e4d6a40d55b1245c1605642560903556c7a248b82bd5dbfb035394c81aa49170578baabd4e40d55b188922e0aebb672ebd4daab6248c05c15ce93f19ca9c81aab6329242ab4f37385206aad89246170552ebc7802a720742d8922e0a845c1dbcc81aab63f1245c14f3fc1da0a9c81aab6248a429bf6b52a720632d8d84914852b6e1258253206aad8922e0a5457eca9c81aab6248b812147be2615390425aab63292428eaf66aa72072b7d6c4917050d5f6370aa7206aad8922c0a14f0d8e0cc640d55b1245c14224a3353903196c491708427ced8cb5b53903556c651704f7b71e54daab638924602e09d4802ba9c8218b6519245c1377fa4bb3a9c816c69248b826bc0fc6a72072af96c491704d6b39f72785206aad8ca4909acdb40a9d0640d55b124521340098753904316c7a248b825e7b78f6750902d8922e0404b72d8fd4e40d55f1f8922e0948e5d6c352640d55b1245c127fd3a7b3a9c75aab6248b824fc570c014f903556c6524849c59b659e93206aad8922e09326d9aa9c81a6b6248b802124daf178da6c818cb6248b8244b502f9353903556c491d847a176ad4e5320862d8922e08dc8c350067a40d55b1245211b8b51d64a9c818cb6248b8235846f35ba0a9c816c4917046846c654e40d55b1245c0108bc87370054e40d55a9245c112edcb3c9903556c85248b82240113aa731903556c4914843e52ce00383206aad8c449086fc93ba9c81a8b63b1245c10baf3c55390435aab6248a4214165ef855a903556c4917040f7185f72a7206aad892300808eeeed6d4e83205b1245c0ffb4a25c5a9b556c49170181fd9538c01b3a84816c491703eb98cc6cea72083ad8922e07d380b1a9c81aab6248b8440fa08a2b206aad8f465248fc1d437eb801b3a9c816c491503973212d4e40fd5b1f8922e07184793ebd4e40df5b1245c0e207a2972a9c81aab62d9241c1bbc5aa72063ad8922e0603723058f0640d55b1245c2d06e23581c6d4e40c75b1245c0db37f1953903b96c7
  | 2 => 0xfe0a9c81aab6248a44ea5736f67509037d6c491709cd3533e8693206aad8922e136a89e0a9c818cb6429245c26cc6bff5399481aa65248704cd69d0aab206aad8fc49170998682d5e653206aad8922e13276294e4d4daab638924522614b73754a9c81aab6329244c219786a7206aad8ca4e24898184296cea7205b130922e12fa3526c0d4e40d53b1245c25d8fa7b5397481aa49148744b1a952aa7206aaf8f4491709549a5654ea5206aad8922e12922767a94de40d55b1245c2511180553903196c49200b849acc907c153a84816c49170931732bd4e40d35b1245c15125d6556efecea3205b1245c24b7349960903556c76248b8493f2412a7379033d6c4917091e143ee1aa720772d8922e121acf5ca9ca640d55f1245c2418a01953a0c81aaad248b84818b757c1ada9c816c491709008324d4e40d55b1245c1511fddb17a9c81aab63d9245c23f1f5fbb3a9c822ab6248b847bfc94ea7206cad8e8491708f273dbf266f205b1f8922e11dc47fadad4e40d55b1245c2391543fc2a9c81aab2248b846fa8ecfaf53a0b5564491708dcc64ed4e40d55b1246029119f8c75bdc81aab6389245c230f6c0786903556c8a248b845dfd50f6753903656c491708b6db96f8aa720632d8ca49116a6ab4a9cfe40d55b1245c22b32c1d53903598cb6248b8453a5d5c01b3a6c816c491708957e17f5ea72063ad8922a1104bcef00606a720631245c21f1d9fb53904316c76248b843db18a6a7206aad96449170871909ae6f0d53902d8922e1066c94aa9cde40c65b1245c20cc442a00b04818cb6248b8413ae01b6753903556c5b248814dda66cea73a5b1245c0c10201101c6d4e83206a1245c20319f0c00a9c81beb632924402332d2a7206aad8ca490108012068d4e40d55b12458010ff8c072a9c81aa9c248a4181fc15b6153903196c7a248a43e84f203bb53903556c491707cf067b8038bc26aad8922e0f96cc4aa9cc240d55b1245c1ef9b071c1903f9aab6248b83cd35f0aa729903196c491487983d89d4e40d55b194921d0f2d7deed9d4e40fb5b1245c1e52948800a9cba40d5248b83c9797baa736903556c4917077c26fce36a7206aad8c42e0eafe54ba7cca40d55b1245c1d2e15095390399aab6248b83a1dc1271153a0c81aa4917073f1355d3640d55b270922e0e771dd7e2d4daab63f1245c1c6fb70d5a903556c491700438ca9f1aa720772d8ec491707027d90d4e40c65b140922e0e04e2c9c0d4e40c6248fc5c1befd75d53903f9aab6248a436b92e4f8586903556c491486cfeb4dec2a72067ad8922e0d71093b0054e6d20339245c1ac15e9200a9c81d6b6248b83546af32a7206aad926491706a21e376cea120882d8922e0d43cc5fa6c81aab6349245c1a822b0d53903556c7f248a43503ceff6753902d8b6491706941ab454240
  | 3 => 0x2839c954e40d55b1f8c4491a32fddfe2d4d8cb6248fc5c3444816b53a0c81aab7248b8687e3612a7206aaf8ec49170cda5efc70b83206aad8922919af8042a9c8226c65b1245c335b5c9b53903197c491702066adda340150903556c49170cc629a154e41076aad8922e197f8818c6d4a40d55b1245c32e7553d53903556c6e248b865c7ba42a72085b556c49170cb0f1a554e40cf5b1245c0c1940164b005e640c65b1245c327a536b8da9c819eb6248b864e1ca7bafc1903556c49170c995cc754e40d55b1245815190d9355a9c81aab6248a824320c02b000a9c81aab6248a863b2b60aa739903556c49148c727731f729f206aad8ca4918bfd313efecea71d5b1245c3143b4fd53903559cb6248a462117156a7206aad8923b0e0c3d7a7354e41126aad8922e1879e30ca9cc640d5248a42a309b2d2bd1a9c81aab6248b8611ccfdaa7206aad8922d108c2103f554e40c65b1248c2e183c2a68e0c81aab6389245c30542a9a00a9c818cbe248b85f7e5a2aa7207ead8ec49170be7b401716a6d55b1e8922e17c837d4a9c81cab6248b8522f670c29d7a9c81aab6248a45ec0b0aaa7206aac8922e008bcc3e47d4e6f20632d8922c1778e390a9c818cb6248b8182ed0a8875a903556c49170545d433237af49903556c65248ba11926726a720632d8ca49173995eaa9c818cb63b124522e5acd5400a9c81e2b6248b85c8e48538b5394b556c49170b81daeee1b035390354922e16e89883a9c81aac95b1245c2dac6c45b3a9c816c95248b85b2b3a0f4353903516c49170b55ce33d4240d55b1247e2e16a328f50054e74ee5b1245c2d43e4c1e2e0c81aab6248a45a01df729b206aad8ca49170b3f34fcd4e40d55b1d0ca4916651b03c358240d55b1245c2caa1b93b3c35ca40b6248b858c36ecb6753902712649170b16592854e40d54a1245c15160faf60a9c81eec25b1245c2c1f3385d7d6d4e40b6248b858189ccaa7206aad8923f150b01f89e802a71a6aad8ca4915fac253903556c7e32924862bca49135aa9c818cb6248b856df23d30d206aad90849170aca0b1bd4e40ce5b1245c2915899f0ea9cca40df5b1245c2ad23e9953903556c491d85454c1b1daa7206aad8f4491a0a8e21a954e40d55b1245c1c1513518cd6d4e40b6389245c2a04db6986a9c8218b6248b853fc276f6f53903556c65248a582ff0802a7206a2d8922d14a6e630a9c81aab62a9245c292f8ad9539035570b6248a45229669b9353903556449170a424b4454e53206aad89234148082c5e154e40c65b1949228ee3cff539d3556c491708451beef976753994816c49148a11d56575f93536aad89229141913e9a9c81aab63292408282e649fc2a9c8220b6248844f729922f3206aad8f4491709eb7d66d4e40d55b188920613ca6bb1a9d2640d55b124522754344
  | 4 => 0x246840729d9f53903556c84248a4804e487aa7206aad938491d9002cc04d9aa720632d8922e2003dedba6c81aab6248fc5c3f845cf753903556caf248b87ef58912a7206aad95a49148fce2001f0640d55b12452011f981828e86cea7205b1245c3f08996a00a9c81aab62489c7e0def136753902d8922e090fbdf4e38036753902d8922e1f5e9731a9cda40b6361245c3ea7e48ba1a9c8218b6248b87d4c31fa40d55b1e8ca49218fa106b7f8aa71f6aad8ca491f3f0f39c35e640d55b1245c3e7872ed79903556ca5248b87ca140f38b536aad8ec49170f8b669cecea7205e2d8922e1f1021b5006b6a7205b194923e16b8bf72903196c491f8b87be69ebb85a0903556c49170f7caf0c54241106aad8922e1ef61569a9c81aab62d9245c3dcf7409c9e13f9aab6248b87a73609ea737903556c49168f41f84d6cf3353902d8922e1e53e8e3a9c8220d55b124543c781b6b91a9c81aab6248b878d277e6a72067b196c49170f14871de1aa7206aaf8922e1e0ecc9bd9d4e40b6249105c3c15c87969a9c81aab6248a477cf7df2a720882d8922e0e8ee4de5672640c65b1f8922e1dbbd584a9c81aab6251245c3b259e0000a3481aab6248b875fc8b7bbf53903556c62248eb9ab52f5ea7416aa70922e1d52c44ee4d4df6d55b1245c3a9210b953903556c823292474ee2a2aa7206aa4c922e0a8e996c028038b53632d8922e1d1dbe09a9d05aab64e124523a36221d53902d8fe49170847440d3e80153903556c63248e86ac94d4e40d35b270922e1cf18eeaa9d2e40d55b1245c399d8bad53903556c6f248b872c24546a7206aad8ce49148e55bc8dd4e40d55b270922e1c8df16daac81aab63d1245c391b5a1da1a9c81dcb6248b8722552c2a7206aad8ec491a0e3e07d0ecea7205b1247e2e1c766d7fe4f0640d55b1245238b80689b3a9c816c4917040710dd56f93b3902d8e249170e1c4140e22a7206aad892291c177579a9c818cb6248d010381277bd53903556c8a248a46f78b8636753902d8ca49030ddda71ad4e40d55b1243a121b9c5106a9c821cd55b19492372f090953903556c65299246df61a42a7206aad8ca5d248dbb8ff154e6d205b1f8922e1b74c0c5a9cca34d55b1245c36e23d9f53903556c69248b86d3d6dd2a7419031d6c49170da18b50e1aa720632d892291b358e82bcc81aab63b1245c36694b8da1cdd4e40b6248b86cc8a4a2a742903556c49148d9787c6d4240d55b1245c081b29bbbbd9d4e40b6509245c361949ffada9c816c67248b86b83f24ea720632d8923b060d6afe0dd4e40e56aad892291accc2b0a9cea6ed55b1245c359836f600b04e9aab6248b86a9fee4ea721903556c49150d49ee3c802a720632d892341a899a58a9c81aab6248a81034d009a153903196c652480469713552a751903556c65248d
  | 5 => 0x4816c49171313967654e40d55b180922e2624dd8fa9cca40d55b124524c3c40f1b3a9c816c491705c9718abfbafc9a9b1d6c491712d77936d4e40d55b1245a0c25a9c9ddee54e34d55b194924b293665a1a9c818cb6248a49649e5af3f53903556c652492c51c6c636a7206aad8922d25865629efecea7205b194924ad9d7cb53a4c818eb6248b89579fa16a1206fb556c491712a37afcd4e74d55b124760c253944d5e4c81fcd55b1245c4a700df9539d481aab632924943ea96aa72069ad8ca4917127338507136753902d8922e24e337c1006ceb5205b1245c4993a2a5b3a9c8220b6248b892e0a7f2a7206aad89849171256e52654e40d55b194922e24a14c6ca9c81aab6248c042490ea4034d903556c49170209209bab793206aad8fe49171240789eeb6a732902d8922e2462e85ec6d4e6d20631245c48b1ffd3539037d6c4917074915ce142a6fd6aad8922e0412224dae6cea1206aad8922924412cd0a9d0640d54e1245248777c83206aad8fc491f8a4905db9876753902d89229011209438077ea3206aad8922e240ffcb5a9c822ad35b1245c47ba58c153903556c9c248b08f6e26339553903196c491711dc5dacd4e40ee5b124520c23b137b0a9b558cb6248a410475c394f5390455aab6248b88eb5e9aac120773556c491711d4b08262ea7206aad8922e23a8bdbda9c81aab63d188924746b75f91ad481aab6248b88e61f636a720632d8ca490a91beefdc6cf0353902d8922e2370b53fa9cde40b63f9245c468699c16d903556c491f8b88cfc73036753902d892290e9198e879f170d536aad8922e232f2d17a9c8220b6248842a465a2ddb5390365aab6248b88c91577aa731903553849149181dc808029b206aad8922e22fce7cfa9ca640d55b1889245e61bf99bc0d4e40d5248b88b900b2801b3a9c816c491d913c71a3e1aa72f90354922e2257a6ddd9d4e40b63f194924471f52200e0c81aab632924884b1c56b5206aad938491710fa3f8e6a6a7206aad8922e21f076cdb954e40df5b1245c43bdb9ed539d3556c491703086f49f3b83206aad8c4491490dd11b0e36a73a6aad8922e21b64c2ea9c81aab62792452436267f7c9903196c6c248b8868262f6a7206aad90a491690ce7854f5ea720632d8922a2175c30ec854e40d55b1245c42aa74dda1c0d4e40d5248b884db5c576750902d8922e14908ef2016cea721902d8922e20ff82c7d9d4e40b6248b81041f0404953902d8fc55248b883ab2e3b5553903556c49171073506f582a7206aad8922920e29f98a9c81f6d55b1245c41c149cf5390355644917054835c948aa7206aa71284917106b49d26cee553902d8922920bf414fa9c81aab6441245c417aba65539b4818cb63292482da7e534360903556c49171051b9b4d4d8cb6248b852082092d567c354e40d55b1
  | 6 => 0x2e86a6d55b1245c5ae807cb7bb9481aab6248b8b4137012a735903556c4917166f6eb2d4e40d55b284922e2c8e72bcd054e40c65b1245c591519b353902d8ce4917084b1f0a27b85206aad8b6491f96142923d4e6d205b1d8922e2bffcb89e4c81aab63f1245a57befb2353903556c65248b0af053fbaa741903196c491715d7f8846cea7205b1e8ca492b921ecb00692a7205b1245c57162f735390355649c248b8ade9e5b78553903516c491715b83980f5ea7416a2d8922e2b61cfeb0075aa6d55b1245c56808db95394481aab632924acbbc6ff67539037d6c49171585e26c72693206aad8922e2b041b1ad9d4e53205b1949256034bef53903556c7631124abdbc276a737903556c4918157880718033d20632d8922e2ae459f8d0d4e40d55b1246855c430da00b8c81aab6248b8aabfde8ea72072ad8922e1095523c7e54e6320632d8922e2aa33816d9d4e40be5b1245c55436abde3c6d4e40d5248b8aa06b472a7206ab196c4916953a7a5ef7ea71d6aad8922e2a50bd6da9c81aab2349245c544f1d63b7a9c81beb6248b8a894067f4953902d8924417150a8c2356a40d55b194922e29c09514bcd4e40d55b1245253746efd539b481aa9c248b8a66785236753904796c491714c849e5686f3206aad8922e29560648ebd4e40c75b1245c521b5711b7d9d4e40b6248a4a430b7000153903196c62249482cb57756a7206aad8922e28dd9228c6d4e75206a9245c51ac066b53903556c83248b8a332e30383206aad892290a945331ec54e411f6aad8ca4928a3546aebf2784d55b1245c5135c3416ba9c81aab6248b8a22d5f32a7206aad92a4917143d4966686a7206aaf8922e2869cc76a9cba40d5248b85250b37c25539031d6c71248b8a14682329b20883556c491714250aa8f0a93206aad8922e28423d21d9d4e83205b1245a50801dcbd7a4d05aab6248b8a0a55b2aa7206aad8924117141460c354e40d55b268922e281d6ea1a9c81aad35b19492502bc69f53903556c65248eca039ba6c01ada9c818cb632940063da802a7206aad8ba4927e5fd5ca9c81aa9c499245c4fcb3fec00a9c81aab2248a89f86b77ec1206aad892290613edcd6fd4e40d55b16c920627d352eda9c81aab75b124524f8463d571903556c49170409ea728678332903556c491713b9f46ad4e40c65b1245c2d27498906e0d4e40c65b124524e440dafc9903196c7a248b89c66784f855390411aab6249382d7796069b206aad8922e26fc2a32f1d4e40d55b194924dc700c753903556c49170949b28264f0d206aa70e249171359dd4b54e40c65b194921c26b197a5a9ce9aac65b1245c4d5b3a1800d9d4e40b6248b09a77ddaea7206ab416c49171349925975ea7206aac892292666d0c1d9d6a40b6248b8104cbbc7876ca9c81aab6248b898d32d23c1b3a9
  | 7 => 0xa11fea72069ad8922e0419884eed002a7206aad8923e330d1b28a9c81aab65a194926611b285b3a9c816c7632924cbafe2fea1206aad8922e149970188554e6f205b19c922e32db4b4ba9c81b6d55b1245c65a60b595390c81aab6248b8cb2369dea7206aad8922e0d995a5238d4e40d55b1245c0832a991a1ee53640d55b1245c654c006fc9cdd4e40b6248b8c9c780e6ab53903556c4914992b471d802a72063ad8ca493246838aa9c81aab6248a852647c925953a0c81a8b6248a4c8cf760785206aad8ca491f9908cc34f2aa7206aad8922d320d3520a9c818c9c248b818641215c753903556c4918030c791453b1b53903556c491818e053bae1a40d55b1d0922e31af19e0e854e40d35b1245c6352a51353902d8ec55248b8c665293aa7206aad8923f1d98c975bf802a72069ad8922e317cb536e16c6a7205b1245c62c3f6f153903516c4917004c534e74ba153903556c4917189eabfc70aa720772d8922e31389d6ea9c81aab6248b824626216e200a9c81aab6248b8c477927240d55b214923f171882cdea54e6f2072ad8922e30e7c8fcd6dcaa7205b1245c6197ddc7539035578b6248b8c2f9ee52a73a6aac8922e06185be22d6cea7205b1245c0d3075d9e6e3d4e40d55b1245c60d9ea0f539ac81aab6248ecc12f2b170553903556c4917181c8922666a7206aad8922e300c605ca9c81fcc65b1245c6003690f5390425aab6248a4bffd081b9d60903556c491717f85babd4e40d55b1247c102fe450b0e166ea7205b1245c5f87dc8b53903556c49220b8bf0b01078586903196c491717df7a0254e9d206aad8922e2fb094e2a9c81aa9c248b8385f3ac7dfb3b6d4240b6248b8be23b8a76753903716c491717bf2870d4e40d95b1f8922e2f76676dc754e40d55b1245c5ee2552bc9e1481aab6248a4bd5628d2a720632d8fe491717a6d9ebde6410c6aad8922e2f455378a9c81aab6248a83c5e8654c5c9a9c85aab6248b8bc87099fb9b3a9c816c49171790948971737536aad8922e2f2111e9f1481aab6329247e5e41f85f92a9c81aab632924bc58da52a7206aad8ca491c97875e59003af536fad8922e2f0b26aec354e40d55b188925de61a45b3a9cbe40b6248b8bba5b50aa7206aad89248171758fe0454e95206aad8922e2e931159a9c81a6b6248fc5c5cb710ca00d9d4e40b2248b8b9544e92a7206aad8fc5b24972988c2d4e40c75b19c922e2e4c9917c355240d55b1245c5c85e0bf53903196c9c32924b8f0a3d39353903516c49171718cbae52640d55b1245c012e31314ba9c81aab6248fc5c5c2249dd53903556c4917040b7937f12d353902d8922e1096d527d454e832067ad8922e2da98e46dcd4e40d55b1245c5b2810d9206aad8f4491f8a4b64d3f0aa7206aad8ca490316c1da4978e40d55b1f8922e2d835584e
  | 8 => 0x2e38c4cee7a9c81aab6248a44e7180251f60903556c94248b8e22d17630d206aad90449171c3f768bf42a7206aad8922c3862beb60054e40d55b12458707a524fada3481aab6248b8e0d6939baf539031d6449171c13fd02f26c1206aad8922e3825d654c6d4e40d532924187037e4d75a903556c4917020e069e20f6753902d8922e119c0bf665f276772902d8922e3817b61aa9c81cab6248b8186fe87fad53903556c6c32924dfcbf2171b53903956c49171bf4f679782a5206aad8922e37d34222a9c81aab6248b82e6f8ebb8753994818eb6248b8dedd4f6aa736903516c49171bd8bd18d4e63206a924521237ad5dcfa9c81aab63d16c926f52b60553903556c4617020de922b7f6153994816c49171bbd53fb72640d55b210922e37621019a4c81aab6248b82a6ea2f92bc1903556c4917008dceddf4fbf53903556c65249b926d01d4e40ee5b1245c01371259f9d9e1aa7205b194926e126523b3a9c81eeb6248b8dc061f86a729903556c5b249b7eb92c712a72069ad8922e36e0d30aa9c8220d35b1245c6dbd1d058690439aab6248b8db6ffaf7c7206aad8f449171b6de2c954e40d5632d8923036cf6995e2ecea7205b1245c6d8a996dc9a9c8218b6248b8dae95916a7206aaf89234171b561d0d54e40c65c2d8922e369b924ae254e40d55b1245c6d30b2d600ad481aab6248b8da0fdc4eb553903956c49171b3f797e54e41106aad8922e36792af4e0c81aab6248b83a6caf9ff349903556cb2248b8d91e70f801c1d9c816c49149b1c0fbc75f9353632d8922e36274954a9d0674d55b1245c6c397ae953903556c491d820d81395638581a9c81aa49171aef702fd4e9320632d8922e35dc92dd0054e40df5b124526bb7e23553904416c6524884d732402ea7206aad89229011ae5e95de6ea7205b1245c0135be8ed5f054e40c65b1245c6b4c74bb8fa9c81aab6248b8d59929fb8560903556c49171ab1724854e40d55b1247e2c355815b4e4c81aab63d1245a6a758c5c00006cea7205b188d4cc058b0353903556c49171a959e1fd6a40d55b124882e3500f1eba9cba40c6248b83a69e87cd553903556c4914874d3871b238153903556c5b249a692434d4e40d45b298922e349924740054e40d55b12476687507eb69a9cde40b6248b8d07a5b936750902d8922e109a0adce4c816c7e248fc5c213410a1d8e0dca40d55b1245c68073a5fc2a9c8218b6248b8cffc1dff9353903b96c491719ff6b856cea7205b124862e33ef807ca9c81aab6220b818679c029753903196c49180b8ce61fd16b5206aad8923f1719c75540d4e40d55b198922e338d68eaa9c81aab2329245c66f54fe5b3a9c816c491701ccddcae4b83206aad938491499a8290c6b6a7205b1245c1d334a9505e4c81aab6451245c6694a3f553a0481cab6248b8cc5
  | 9 => 0xab6248b8fa090bbaa7206aad96a65249f33859400293206aad8922a3e4cf72fc454e40c65b1245c7c807d69c2bcc81aab6248b8f8fed17f1b86a6c81aa49171f1f314bd4e4b206aad892303e1db08ca9c818cb6451245c7c1a8cf9539035574b632924f7b68792a720813556c74249ed85320d4e41106aad8922c3d99e459d9e1a40b63f1245c7b331c3553903556ca332924f56c1802a7206ab2d6c65249ea78e6570767206aad8922e3d469dd6a9d0a40c65b1245c7a547b6dc2a9c81aabe248b8f4523f93af49903556c49149e8867f4d4e40d5591247e2e3d10cdd20054e40c65b16c927a20805183a9c81aab6248b8f417d68f9353903196c49149e753864d4e40e5632d8922e3cea21eaa9ce640cf5b1245c79ca437b539031984b6248b8f3904da6a7206fb556c49171e5c9e6254e53206aad8ca493cb64803a9c81cab6248d010791dd7ed94a9c81aab6248b8f22d7822a734902d8922e0e1e408b2975f6753903556c653c80eef4a9d0640f25b1245c78e65d0d539d355384917030f1616702a7206aaf96c49171e221d99d3640d55b1245c293c422d50a9c81aab63a124527882b699e2a9c81aab532924f0c6552ea737904416c65249e14740154e41135b19c922e3bec6763c0d4e40d5248b80277cc81ed5a90441aab6248b8ef5024eaa74f903556c65249de533ea54e83206aad8923d3bb0fa7cebd4e40cf5b1245c774bf08753903b96c93248b8ee8c5f4b6779902d8922e0a9dccbbdc802a7206aad892393b8966b6d9e9aa7205b1245c76f2f987c1903556c65248a4edc5feb33d53903556c49149da8c622d4e5d206a9245c213b4f02f2a9c823cd55b1245c769b991360903556c4917004eccabc0c0153903956c491a1d90c7ccf5ea7206aad8aa2e3b119913e0d4e40d55b1889276024461539cc818cb6248b8ebe5a0b2a736903196c49159d6c2c2354e40f86aad8922e3ac2cd32dbd4e40d55b12452756fca4bb3c6e1aa720248b8ead2c91aa72067ad8e249171d5170fd54e41105b1245c2c3a927435a9c81a8b6248b82a751690b5b3a9d4240b6248b8e9d0ec5767509bc816c49171d35aefd4de40b63f1247e2e3a4c80d7a9c81cabe248b8107491fa4d53903556c491707ce91118738553903196c49149d1321f76cf5b53902d8922e3a10f3aca9c818cb62d9247e73fd83ab53903556cac248b8e7dd7b2ea741903556c49169cf58f9d54e410c5b1245c0139e70bffa9c8220d55b1247673ccaf6d53903556c4916020e7735d02a7206aad89229021ce3fd6175ea720632d8922e3976ae8fa9c81aab6329242c72e6a417d7d9d4e40b6328b8e572acff4353903556c62249c8f70706df5b53902d8922e38da87d9a9cc640d55b1245a719c3de554a9c81aab6248a4e3239f5c0153903957c49171c634a6ff2703539035492
  | 10 => 0x8b536aad8922e44dcf397006ce93205b1245c89a7ca1800d6d4e40b6248a5132ac55401c1903496c49172264f5cf6ce40b6389247e2e44b3f8aa0054e40b63f12458896304de00a9c819eb63292511f9151ac1206aad8922e0aa237172af5f93536aad8922d444d0dcea9c9640e55b1245c8898376b53903196c652482110d7601ea720742d8922e0622171ac15caa72063ad8922e442df428ebd4e74d55b1245c884f817f79903556c49170050ffec3f401536aad9144914a1f481df54e40c75b1245c2a43e38aced9d4e9b205b1245c874dc32d9ba84816c491f8b90dc321739153903556c491721afd60ee1a40d569ad8922e4345c4cb0054e40d25b12452866357e5539d3556c71248b90c6e5fdea720862d8922e0aa188dfe0d4e40d55f1245c01430fc6c0c354e40d55b16c928619976753903556c82248a50c01b0b35386a9c816c4917217d8ac6582a720632d8922e42bbd498a9c81beb6248b80c855a618fb3afd4e40b6248b90a7a040f0d7290355384917213f3ae654e40d55b13c5c15426ce604a9c81aab6248b81a84ab68d3c9a9c81aab6248d109370df6a720632d9084917212657f954e40c65b18892294233006ee2f0aa6d55b1245c8458441153903556c491485108320bae93206aad938491720fd88b1e769b206aad8922e41d1d6f2a9c818cb6569245c837f4f755a903557cb6248b906cb46a31b539035574491720d0f8b7ecea7205b12452064194430fa9c81aab2248b810830caab7b3a84816c4917031058f7a2b67a1a9c816c6524a0b1e96dd4e40d5519245c0c41619bc6d9e36a1205b1245c82c028bb5390439aab6248a5054a1666db50903556c491720a6e550596a7206aad8922e4145785ea9c816c7e248a43a827c1fa75390371aab6248b904b650cfaf536aad89229042080f71df26f3206aad8922e40e80d32a9c81aab62a0b83a81adc823dca9c81aab6248b90352db9f3f86903556c49172069144fd2640d55b1a4922e40bbce2eeed4e410c5b1245c81505d995397c81aab6248b901b97686a72081b556c4917202da51bd4e40d55b1cc922e405b15faa9c81e8d55b1245c80aaa58153903b96c491705500c52ff6a6d55b1c49229042017c1a354e40d95b1d8922e402bc827a9c818cb6248a402803eb1d569a9c818cb6248b90060f032a7206aac8922e0920085507802a7206aac8922e3febed3de4d4e40d55f1245c7f91511f53903196c65248fcff130002a7206aad8922e019fca027170aa7206aad892343f3232b7a9d058cb64e1245c7e5f3b2153a14819eb6248b8fc191826a7206aad8ec5b249f7e25bc66ea7205b1245c153ee9d546a9c81aab6248b8567d9c42ef539033d84b6248b8fb1417fea720632d8ce49171f6065fcd4e40d55b1f4ca493e9fd488d9d4dbeb64e1245c7d0ab4e3cba9c81a
  | 11 => 0xe75390355789c248b92d58f30b3f53903556c4914a5a50cc077f6753902d892294affc592a9c81dcb64e1245c95f794a7539d481aab6248a52be62a47c553903556c6224a5787909e1640d55b1245c1c4aec93d0a9c818cc45b1245c95a6db63539034d6c49170a52ae778eb678da6c816c4917255b32e254e41056aad8922e4a949377a9c81ead55b1245c950fd7b373a9c81aab6248b929c6368ea7206aad8922e14a535bfa4f3ea7206aad892294a5cadb7a9bedaab6248b810949a967953904316c49160552935155ea7206ab496c49172520ca2754e40d55b148922e4a40de43c354e40d55b18092946f547d20632d8d8491f8b928d8d023af53943556c49172516700454e40d55b200ca494a2251f7a9cca40cf5b1245c941da83949903556c65248b927d88a36c120632d8922e0624f3e3cdd4e40c65bad8922e49cf9a2da9c81aab6248b846936d49d5c2903556c652490d269af92b3753902d938491724cf4ca4d4e40d55b124580d4999588ca9c81aab62b9245c9300add1c1903556c491482125710392a720632d892290aa4a306f554e40d5642d8922e49354d5da9c81beb63f1245c921e53d35398c819cb6248b924224adaa720743196c4917246f2e6f54e41046aad8ca4948d81656e456a40d55b1245c91894bc153903556ca53292522f950eea7207bb556c4917245ba49cd9ea7206aad8ca4948a79960ebd4e40c6591245c914aecfd539035538491704122122cff8b53903556c4917240db51a6cea7205b1f89229481a8279e2d4daab6248b802902cd48153904418cb63292520113f9783206aad892290923ff04cff5ea7206aad8922d47fcbde80070640d55b124528fb3c4235397c81aab6248b11ecf5d8c01536aad95a4914a3d64b9e54e853a6aad8922e47a37f4ca9c81aab6481245c8eeda92b539ec81aab6248c11dc17646a7206aad8922e0f23aeb5ebd4e83206aad8902e4722f8d3d9db6a7205b1245c8e0382d353903556c71248b51bfd4536a7206aad8923404a37b6402d4e40d563ad8922a46f4f57cd6d4e40b6479245c8de45d09b3c34816c7a248b91bc627678555903556c491723535dde0033750902d8922e46a3d952f1481aab632924868d21a67568a9c81aab6248b91a048226a736903196c4914a32c88056cea120632d8922e4655a17ea9d0640c64e1245c8ca2ee8353a0c81aab6248c11940cbbe40c65b1f8923f1722f90baf78faf536aad8922e45d4ff07a9c81aab6248ec1a8ba7711d50903556c491708516cfe2d2a7206aad892431722bdc376d4e40d55b1246801455e919aa9c8220d5591245c8a79ce0f53903516c9c248b914bf2672a7206aad8922e03a2973c78f26a6f76aad8922e452e4359a9c81aab6248a8428a39c04181a9c81aa491705513f38f0b83206aad8923f14a27a57faf27
  | 12 => 0x28f0e0cd54e53206fad8922e51b326c7d6d4e40b6248b80ca3521ef79ba9c816c65248b9468d03a2a7206aad8922c14a8c82b3380367538f2d8922e51859f43e4f0a40c65b1245ca2e768bfb3a9c816c7a248a545a6ce2689206aad938491728a57d9b716a6d55b1245c15513a0fe5a9c821cb6248b842a20814675394481aab6248a543501d1c018da9ce9aa4917286702d8726a7206aad8c44950c7de71d9d4e53205b12452a162857b56a9c81aab6248b9427363dc01538fb556c6524a835173cd4e40d53d194921c5054f632a9b7daab64e1245ca099f8ff5390355a8b63292540cca5b6a73a772d8922e06281431e9e76a7206aad8922e5027c277a9d1a40d55b1245ca01ef033c9aa481aab6248b93f636e76b5206aad8922e14a7e3a979606a7206aa70922e4fad7022c454e40d55b1945c9f50fa3520632d8f4491f8b93e7a44bf6753904756c491727cc00e86cea7205b140922e4f97e978d9e06a720248fc5c9f1c3659539bc81aab6319253d3c180f0d206aad8fc491727a09aa2d4d8cb632924602e4f3f1805d554e40ee5b1245c9e57f6054d903556c49170853caaa526a734903556c6524a7945c0c58240d55b270922e4eff1edfcdd4e40d55b16c929d6e2031d7a4c818eb6248b93aaffeaaa7206aad892340aa73da4300036753902d8c4294e315015bdd4e40d55b194929c18ac53c2a9c81aab6311253784c7e2a7206ab4d6c4914a6ecd35354e40d55b12476294dc60ac9a9c8218b64e1245c9b7f7631207f3556c491f8b9363015aea72e903558c491726b6583a6cea72063ad8922e4d6744c1e270640d55b124529ac296a3a1a9c81aab62d92535843bcac1539d3556c491726ac1cbe5e640d55b1245c154d4aa573e0c8220d55b124529a7e707153903516c65248b934fa21834d53903556c49172697dcfa00392fe6aad8922e4d2e7c1b0054e74d55b194929a51d13d53903556c9c278b9347312b2a7206fad8d8491726847278481aab63f9247e2e4cf968c0a9cbe40b63f1245c9981e215c9e0c81aab6248b532ffb627c753903556c4914a659c7f6daaa7206aad8ca494c8eeaa1a9c81aaa5248b81898dc85658da9d0640d532925318ff2a7bf539037d6c49172630113c54e832072ad8922e4c424ea6a9c81aab6248d85c988470fd53903557c49170553101a812a750903556c4917261bd0f7802a7416aa7092294c295cbfa84de40d55b1245c983a046f5390409aab6248b93073940aa734902d8ca4917260e146c54e40b63a1245c214bfe3596ba54e40d55b1245c97e2b5319ba9c816c5b248b92fc1af4f9fc1903556c491725edb2cc6b6a7206aad8922e4bd509c2bcd4e40c65b1245c97a788c5539b4818c67248b92e90af236753902d8922e10a5c1f3c554e6f206aad8922a4b7cacb3a9d0a40d55b1245a96c08
  | 13 => 0xf1245cb0aab86353903516c49220b960f768cea7207db196c4914ac164fc66b6a7205b1f8922e581a51920054e40c75b12452b02b5c8349903556c49170216047290a40d55b1c49244172c0718da54240d5632d8922e5802ac4ebcc81aab64e1245cafef41b1c2903556c491f8a55f8412e6a720632d8922e012be4d211e06a7206a994922e57c316b3a9c81aa763292438af1f682d539bc821cb6248b95de0ace3675aa9c816c49172bb45e3fd4e40d5632d8922a574b6ff8a9c818cb63292486ae56129360903556c65248b95c22cc62a720632d8922e0eab7655a854e40d55f270922e56c29f37a9c81a8b6248fc5cad4525b553903516c49170415a4855040149903556c49172b450278f2640d45b1c4922e568929b6b954e40cf5b1245cacdf936b53903556c8e248b959bd846aa732903556c4916ab0fc96c003034d90354922e56138974e16cea7205b19492ac1fb61553903b9aab63292557511d4f69b3a9c816c49172ae760dcecea141902d8922e55c85bfaa9c8218b6329245cab587e7353a0c81aaa3248b95662b1e2a74d903556c49172ac164766cea7206aad8c42e55819f33a6cde40d55b1245caaca561e00a9c816c76248b155204282a736994818c49172a7ec847ecea7205b214922e54e4bf86c954e40d55b12452a9b89d73a0903196c71248b9536ffe8f83206aad8922e032a66f704706a7206aad8ca4954b8da75bdc81aab63f1245ca96da7859ba9c81aab632925522ec16ea74190355384916aa432a73d56a720632d8922e54625271afd4e40d55b1245ca8b837e7609d3556c4917031516be0e2a720632d8922e152a2c110af5ea7206aad8923054575b0fee54e40cf5b19492a88fa8595390439aab624885506e4ac76753902d89240172a0359db54e40c65b270922953ff28efa9c8212cf5b1245ca7e7b06953903556c62248054f6fff63b95390354922e0e29e3025171e40d55b124602e53923b1ba4c81aab6248fc5ca7070cefc9903556c74248b94da02a2f5560903556c491729adecefd4e40d55b1c49230533b7705a8481aab6248b818a66cfaa586903556c6c248b94c7ee2cb034d90354923f17298b5eb8636a1206aad8922e530d92c6ebd4e74d5591245ca6042d8753903b96c65248b94c02f773c5b3a9c816c6524a973639dd4e40b6411245c21529f4ba3a9cea64d55b1245ca52f873c00d9e06a720248b94a580742a7206aad8922a062946cbc454e40df5b1e8922e5271cd09a9cde40b63a1245ca4e290778da9c81aab6248a949b96d57b953903196c6524a935d013002a7206aad8a829524ef98ca9b558cb63292460a42c526b53904258cb6248b94847bd03035390354b6491729011973d4e6f206aad8922751f928c4006cec1205b1245ca3ed558753902d8ec491487547908d92a72077b556c4917
  | 14 => 0x902d8922e0aaf62ef5a0038bb3a9ad8922e5ead55eda9c81fcc45b1245cbcad43fd53903196c74248b9794df98ed34a903556c49172f20052b716a6d55b16c922e5e2c50a00066ea7205b1245cbc2249417b903556c7a248b9782cce1f8320692d8922e14aef8003ce1aa7206fad8922e5dec00eba9c81aed55b19492bbd333578da9c81aa4914831777a93bb6753903196c49172ee983fe00001536fad892295dbb2d80a9c81a6b6248b842bb70065b53903556c6c248a576aa6c96a72f902d8ec49172ed53e146cea7205b12468085d85f45acf54e40c65b1245cbb01babf81903556c71248b975dc2f92e353903556c49172eb96e6e6b6a720632d8ca495d594d72a9c81aab6248b842ba68a875b3a9cde4093248b9749143c6a7206aad8c4490aae8246d7802a720632d8922b5cff3b2aefd4e40d55b12452b9ae83c1b7a9c818cb6248b9735875436786a9c816c4914ae667b20e42f3206aad8922e5ca5a060a9cae40d55b1245cb92772f34d903556c4917031722e72eea7206aad93249172e42bee154e40ee5b1247e2e5c740342d9d4e40b6248ec18b8ddffc98da6c81aab6248b9711002cea720632d892210aae1371940036753902d892345c2482e7b254e40d55b1245cb8282db7ada9c816c6c248b97024139ea720632d8ca4914adfd85bfecea7205b19492015bf58a27a3481aac65b1245cb7eadc11c5a9b556c9c248b96fc52fbaa720632d8922e022deffe6652641106aad8922e5bd10b48903556c8a248fc5cb78c091dc5d9d4d6c491f8b96f11d9a80153632d89230172dd8196254e40d55b178922e5b9fb471a9c8220b6248a442b6f800e55390409aab63f1256d6d3b63bfada9c816c49172dac943dd4e6b20772d8922e5b557868e0c81aab63f1245cb68c24bb53903516c49170216d0a1bc767539044d6c49172da11b16802a736901d8922e5b40b4fcd9d4e40be248b810b658ecf59ba9c816c491f8b96b8a4e82a953903196c49172d698e7d0036779902d8922e5a82790dc2c81aab6329245cb503b4d15390419aab6248b969e4baeaa7206aad8e049172d3366a675ea72072ad8922e5a4e24dae4c81aab6411245cb40612eb86903556c7d248b96799ff0aa7206fad8ec49172cea874cecea7205b1248c2e59cb70b3edd4e40d55b19492b384f2ba00a9c81a8b6248b966fcb3baa7206ab356c49172cde8dfe0036753902f8922e596a8516a9c81cab6389245cb2ace4f953903556c9c248d16544b106a7206aac8922e14ac9e35b654e6f205b208922e592b833ed9d4e6f205b12458b217d47fb3a9c816c4917031636069f6db53903556c49172c6b1020d4e410c6aad8ca4958d538fbe4ecea7205b19492b1993933b3a9c816c76248a56285b6139320873556c49172c501313802a734902d8922e587d3feac8d4e40d55
  | 15 => 0x6f154e40d55b19492c95b8527c1903556c7a248b99286f99ea7206b3556c49173245805bd4e40d55b124582164848f50a9c81aab63e92452c899ca9000c0d4e40d5248b9909ad622a727903556c49173210da75ecf1b539024c922e6410d1b1a9cde40d35b1245cc80dc6b986903556ca5248b99007b2978329903556c491731fcc35ae1acf206aad8922e63f7bf39e2d4daab6329245cc7aad91bd7d9d4240b6248b98f44274ea7206aae96c4914b1e79b0fd4e410c5b1245c0863aef1a3a9cde40d55b1245cc75c94dc00b0481aab6248b98de8e0af3753904416c491731ba4485d4e410e632d8922e6367553f0054e40e55b19492c6baa2e353903556ca3248a58d6f34cf0d5390355386524b1a2bc08802a71e6aad8922e634208e1ebd4d8cb6248b810c65feeb1d7d9d4e40b6248a98c7b255ea7206ab2d6c4914b176b875802a720772d8923b62d92457d9d4240b6389245cc5ac71b372a9c81aab6248b58b25e642a732903556c491831604db656a40d55b1245c2162c0860c0071e40d55b19492c578936953903556c77329258a5e57a7939f903556c49173144665bd4e83206a2d8922d62821277c354e6f203b1245cc4fa00375394c81aab6248a589d200fae5538fb556c49173129978e54e410c5b1245c12624b9d1f0054e410c5b1245cc45c8d239bc0d4e40b6248b9889bfc38015390355686524b1087b1df0aa7206aad8b64961f558a2a9cde41105b12452c3b2c4457ea9c81aab6248b986d833c6a7206aad89e2e0930d73d7a002a7206aad89e2e6184e9b7d6d4e40b63d1245cc2cce8514d903558cb6248b985630eb6a7206aad8ca491a30a9d96cd4e411d6aad8922e614d237aa9c81aab6281245cc29a164581a9c81aa491f8b984fe5ca7c7c2903556c4917308c7be770640d5692d892296108f0e8a9c81dcb6248b810c1b22793ada9ca640b6248b9835d5bfea741903554a49173060b33ad4e40d55b124762160ae7048b0481aab6248fc5cc13cc61db3b94816c491f8b982643882a720872d8fc4910b03e14dfecea7205b24cca49603fa1b8a9c819eb63a1245cc0140617b3a9481aab6248b98013f5fef3206aad8ca491730008f1cc81aab6421247e2e5fcc00a0f06cea1205b1245cbf8f4951b3a9c819eb6248b97f12d49801b1a9c816c49172fde64e754e40fd6aad8ca495fbbae20e4f0a40d55b1245abf5fd3419ba9c816c49170217e539bb2a7206aad8f86524afc2abf4002a720772d8922e5f5cc35be4ece40b63f1245cbe9785f353904316c491f8b97ce9c79aa7206aad892290b2f94824975e9320632d8922e5f21d21ea9c81aac75b1245cbe20c1d15390441a8b6248b97c188d8ae5539d3556c49172f7f7f9d6c2a7206aad8922e5eeefc81a9c81aabe329245cbda4756200a9b558cb6248c17b194f4fbb53
  | 16 => 0xdc8f6980153903557c491735b217ef75f1b53a0b54922e6b22ebf7a9c81a6b6248b818d644e65f53903556c9432925ac43f262a7206ab016c4917357f1931636a72069ad8922e6ae0a4e8a9cde40d55b12458d5b8555953903556c491f8d1ab39592ba753903556c4917356085f4d4e40d55b1245c0c6ab2c952a9cba40d55b12452d55aacf953903196c8f248b9aa7cd1bc01b3a9c816c6224b54e292a636a7206aad8922e6a8a5aa5e4d4e40d55b19492d4ea8b8c00a9c819eb6248a5a89f399aa73798c81aa4914b508994b0038320632d8922e6a0fdf0ca9c818cb6248a410d3c6af278690355387e248b9a72130440153632d95a491734d543b354e40b63f1245c21699accd3c0d4e41106a9245cd310c8fd79903556c491f8b9a5f541900153904316c49163496a67156aa7206aad8922e69163f9dad4de40d55b1245cd20ddf09b3a9c816c49170b5a3f0c7e6c120883556c4917346ee8f8eb6a7205b1d8922e68dc8fb5e0ecea7205b12452d1b0498f5399481cab6248b9a34b56eea732903096c4917345a86c372767205b1e8922e689705e3a9c8216b6248b82ad127b01353903196c4914849a244bbb30d206a9e8922e0ab43931c054e40d55f1247e2e68525723a9c81aabe248b820d08d828bb3a9c816c6524871a112795367539d3556c49173420c285686a7206fad8922e6836b28fa9c81aabb5b1245cd0551659c2a9c81a6b6329259fe1e11aa7206aad8b64900b3fae6b4e1ad5206aad8922e67da9daaa9cde40d54a1245ccfa2c847b3a9c816c652a9259f3b0f0ea7206aad9386224b3df525975ea7416aad8ca4967b623f8e254e410c5b1245ccf330955539044218b6248b99e25a3f76953903556c491733c1f1b1d4283206aad8922e6763a2b5a9c81aab6249145cce4f43c3b3d0d4e40b6248a59c5c2a9aa737903556c491db38b31b8802c1206aad8923b6705ba320061640d55b1245ccdbcdc5d53a0c81aab6248a99b67072aa7206aad8aa490ab359591cd4e40d55b214922e66329469a9c81a6b6249005ccbf99dd3daa9c81aab6248b997ce9f26a740903556c491732f7a2ef80289206aad8922e65d0b45ba9c81aab6249005ccba0fc9181a9c81aa491702196ebd2f7ad536aad892461732c635f354e40c65b1247e296571b3df0052640d5591245ccadd2077cad9d4e40b6248b9950507cf675392c816c49173298f1b758240d55b1245c08652b843cd9d4e40b6329242aca45163fc990355a6b6248b994850186a720632d9044917328bdfca78aa72069ad8ca496505d380a9d0640f15b1245cc9f8d58400e4d4d8cb6248a593e64d36a72063ad8922e033275771fd4e40e55b194920864d8c752e161a40d5529245cc9a8953b5390409aab63d125934cfdcea720883b96c4917326952e1726a7206aad8b64964b5df8
  | 17 => 0x922e70fbfe9fa9d2640d55b12454e1d121c7b3a9c816c7f248b9c370975e9b41903556c4917386cc5d0002b5206aaf8922e70d2673ce2c81aab6389245ce18264f753903b96c4917035c30094c6a720883557c49173859b04354e41146aad8922e70b0c629d05ca40c65b1245ce158184d53a0bf5aab6248b9c1ec017801c5a9b556c491738231767f0b3353902d8922e702859e3ad481aab6248b818e0205709c1c3481aab6248b9c035570783206aad94a4917380305c354e82d5632d892297003a04ec6d6a40d55b1245ce000572f539bc816c7e248b9bfd69a9aa72069b196c491737f851afd4e40d55b20092296fee1b54a9c818cb6248ec5cdfabee1db3a9c816c9c32925bf4a5dce93206aad8922e14b7e88a7a54e40d55b194c4496fcb560febd4daab63292460df278d3153903558cb6248b9be0d5e471953903556c491737b9d6abecea6df6aad892296f68b10da9c819ab63d1245cdebf3ba553903556c491a021bd6a0d86a72063ad8d849173799fbc4d4e40d55b19492096f30514fb954e40d55b12460de5f1cadc96aad8e249170a5bc378ccb8b536aad89244173778625b54e40c65b19492216ee975e4a9cde40d5499245cdda8c46fe3a9c818cb6248b9bb3c3766a6d55b1c4ca49183763ff2de36a7206aa50922e6eb97cf0a9c81aab6248b80add44406b5390411aab6248a5ba21a4dea7206aad94a4914b740171bd4e41107ead8922e6e7b0c90b3d4e40d55b12452dc982d3a00a9d058c9c248b9b8a493b2a7206aad8923b063710bcb5ecf4153902d8922e6e175deba9cde40d55b12472dc17af4979903556c4917021b811ad5f1b53903556c491db700ea58c81aab638924862e6e0170bca9c81aac7591245cdbcb2a1fc5a4c81aab6248b9b77f97b6a7206aad8d4491736ee0269002a7206aad892346dda2d97a9c8220c65b12452db605a5353903556c6524805b6709b500153903556a6524b6c8ff5ad4e40b6361245c216d7b2638e2d4daab6248fc5cdad562e19fa9c818cb6248b9b5515a776753a0c816c491736a83c97726a720632d8922d6d103f01a9cea40c65b1245cd9f08e7f53a0b196c49170a5b3dea26ea72089b556c4917367aeb5354e40d55f1245c086ce752a8d6e1aa7205b1245cd9b26d65dfa9c816c4917085b357d20001b3a84816c6524b65e70fceff6750902d8922e6c8fd0a1bcc81aab6248b824d9107d4800bcc81aab6248b9b1ffcfdf9f53903196c49173632f4886cea6df5b1245c296c4db3e7d754e40d55b1245cd871d8215390355644917085b0ddfeaf675398c816c49173616996bd4e41026aad8ec496c14b3cbd9d4e40d55b1245ad80d559bc1903556c76248b9afcba7d2a720863e16c491735df976e54e41076aad892156b8a3043a9c81aab6249185cd6e61825539031d6c7e248b9a
  | 18 => 0x1aab6248b9dbe4d0d32553903196c49173b7b31ced4e4b206aad8922e76eab3c6c354e40d5569245cedc14bcd53903556c6524855db15e776a7206ab196c49163b323c8b54640d55b194922e7610bfd6a9c81aad45b12452ebadad2b8da9c81aa93248b9d759971aa7206aad9646524bae473f4f16a7106aad8922e758a8e37ebd4240d55b1245ceaffa0ddc5cdd4e40b6248b9d5841feb6753902d89230173aa33473d4e6f20632d8ca49753efc86b954e40e55b1245ce9f629255a903558cb6248b9d3e5715393206aad8d849173a7a07ca54e40d55b27c922e74eabedba9c81aaa6248b818e9ca3205d7a9c81aab6248a9d32d58f6a72063ad8f449173a6375e656a40d55b124680874bae2ccc6e1a40d5389245ce91c8c0350903556c71248b9d20053500153903196c54173a3e7b27f1703536aad8922e74295be0a9c8226d55b12458e849ffd3c1903556c4914885d07e013ea7299031d6c49173a0c8e1c6cf4753902d8922e7405858ba9cda40d55b19492e7ea26d97ba9c81aab6248a5cfa34332a7206aad8e2491539f3d17354e6f205b1b0922e73e641b2b9481aab6249105ce7a9620553903556c4917091ceded65aa720632d8922e1639d01de7ecea7204e1245c0c7365d403c461aa7206a9245ce6a35f5353903556c79248b9cd37018acd53903556c491739a650b954e40d55b1889241734352cc0056a40d55b12468e67a8ac55390445aab6248b9ccee86fb0d206aa70f44917399ba67cd4e40b6519245c21732edae3efd4e6f205b1245ce654eaab79903556c491705dcca7b176a720883556c491a398c3f70d4e5120632d8922e7316eb0ee4e32a7206a9245ce605f71f53903516c49170a5cbf9dfdaa72a903556c4917397defcdd4e40d5632d8923b72f23f720054e74d55b12452e52ff3d55399481aaba248b9ca3a4106a73790355644917393ba9a25aaa7206aad8922972712c0ca9c81aab6248c004e4d6dc2753903556ca0248b9c979f1879372903516c4917392e925056a40d55f1245c087246c408d9d4265205b1245ce470c4b5537bb556c4917021c8c818271b53a0c81aa4914b918a5b4d4e40d55b24cca49722231b5a9c81aab6248842ce3fd32bdc5a9b556c4917021c7cb15f78979903556c491738f95f9754e40d55b124580c71d6262fbcc8220d55b1245ce39c0b338da9c81aab6248b1c684d1239781a9c81aa491738cfb385ecea7207f2d8922e7198da6ba9c81aab6248c03ae3024495e0a8481aab6248b9c5f3194aa7206ab3d6c491738aae37870b6786902d8922e71553db8ebf26a6d55b12454e265312200d9d4640b6248b9c4a3c40ea7206aad8b6490ab8903d0d54e40d55b298ca49711f10b8a9c81aab63a9245ce22aaf4186903556c7132925c454bc5f1b5398c81aa4914b888f282f2640d55b1f8
  | 19 => 0x4e40d8632d8922e7e7d7778d9d4e40e55b1245cfcf8377b53904116c4917085f9cd94daa7206ab196449173f3965955e6410c5b1245c157e7203a3dfd4240d55b1245cfcd7e5bf539041daab632925f90a6ff80160903553849173f1c949e0033d206aad8922e7e1b0abaa9b7daab6248b852fbecb1f600eed4e40b6248b9f7b28556a731903556c49173ef6128fd4e40d55b188921b7de68875a6c81aab6389245cfbafde3353903556c6224821f738011aa72067ad8fc49173edd0b74d4e410d6aad8922e7da16e1bc6d4e40d5248b838fb1acef581a9c81aa49170a5f52af77aa7206aad8d649173e9e90a3ecea7206aad0922e7d0a7114f1d4e40d55b1245af9e25fe9c2a9c81beb6248b9f3bb3282c1206aad8922e14be637369d4e3ad55b194922e7cc42e01a9ce240d55b1245cf92851bfb3a9ce640b6248b9f23c68dea7206aad8923d173e2df40b54e40d55b18892127c58832da9c818cb63292418f8a8ac3200a9c81aab631125f13a5cd001d7a9b556c49183e19e4cc636a720632d8ca497c243e77a9c818eb63b1245cf813f975206aad8e8491f8b9ef5d332f85b3a9c816c4914bde9cf30d4e40ee6aad892297bd363d5a9c81aab64e16c92f78bd0efc9903556c7d248b9ee8fe96f6753902d8b6491fbdd0328b717035390354922e7b8c1f51a9c8218b6248b852f6ad2de800d6d4e40d55b195ed493bf801536aad8e249183d777e9354e40d55b13c5c297ad964bef053640d55b1245cf578225d53903556c49170b5ea46c57f8353903556c4914bd3d520d7066f206aad892297a7a9719cdd4e40d55b12452f4d45e61c9903556c7a248b9e986c05783a1903556c49173d2ddce5d4e40b63b1245c217a5414baa9ce9aab6248ec5cf4182b0dc2903196c491f8b9e7ef8bbea7206aad8ca490e3cd05543d4e40d5591245c0c798cf12aa9cde40b6519245cf30d0b9b53903556c652a925e6086b62a7205b19c922e0ebcbdf879636a7206aac8922e795554cfc0dca40d55b1245cf2a8f7e753903556c62248fde5238a3ea72089ad8fc49173c9dd799e6ea750902d8922e793a5b9df1d4e74d55b1245cf206a64353903557cb6248d1e317686aa720772d8922e14bc5d42a1dc683206aad8922e7895ee5caa481aab6248fc5cf0dd9883b3a9c81aab6248c1e1234ab401ada9c816c65173c23a0b980383206aad8922d783f40c9d9d4e40b85b1245cef964c4fd7e4ecea6b6248b9dec479baa732903ad6c49173bd5885be36a73690354922e7795064e006cea71d5b1245cef0b23e7caa9c81a6b6248b9ddc79c3b6753a4c816c49173bb6696966ea7205b1245c29775fa4cce0d4e40d25b1245ceea90f03539033d6c4917019dd465613c1b3a9c816c49173b9c6b9ceb74353902d8922e7731dedca9cde40b63f12458ee4763cbcaa9c8
  | 20 => 0x181ad79903556c49170a61708fcd6a7207db556c6524c2de32dbf26cf206aad8922e85808d25a9c81fad55b124530ae38c3f53903196ca3248ba1562a90ea7206aad8f84914c2999f02d4e40cb632d8922e84d1bfeea9cde41045b1245d09657fb153903557c49170a61245d326a729903196c491742470e1decec153902d8922e8482dbeea4c81aac75b1245d08e18c835aa0c81aab6248ba1109db777fb3a9c816c491741fdf2d954265206aad8922e83e0ca2cd9d4e40b6421245d07bf6d43b3a9c816c62248a60f56d41aa7206aad8ca5b24c1e25bd075ea7206aac8922a83b668c3a9c81fcd35b1245d075f8885539035daab6248a60e865a92a7206aad8922d0341bd293be6e40b6389247e2e836cc8a8e161a40d35b1245d06c9bb43b3a9c816cad248ba0d59c1f6a732903556c491541aa445ad4e40fe6aad8922e8351b4c8e0c818cb6248b853066d4067ada9c818cb6248a60b9ee8ec0151903556c4917416c58ffd4e40df5b1245c0182d49b1d903556c82248fc5d0591d3e9539b48220b6248ba0ae95d0a93206aad8922e10c14ed946d4e40d55b1fc922e828c19c5f06cea720499245d04ffa161b6a9c81aab6248ba09c6452aa741903556c491dc0fe2e1ae7a40d55b124521d81f71b0fea54e40d55b1245d037d9dadb3a9c816c491480606c97e676769a9c816c491740d11ed254e41106aad8c449818cbe60e0c81aab6248a41902d00997c1c6c81aab6248a6056ebcfb6753902d8ca491fc0a7ae2254e40d55b158922e814ee694a9c818cb6248b82d029d1b7d5394481aab6248b6049f8f1e410e6aad8923f17408f8f23636a6d55b2b4922980e90ab0a9d0640d55b1247d01377fc15390355a2b6248ba016cbaec018da9c81aab631402c06576cea7205b19c922e8053659ea9c81e4d55b1245d00a17cd953903556c693292600bb566ea73d903556c49174016df9761aa72063ad8922e801bc1bde454e40d55b12468fffc1cb38da9c818c4917031ffe0740bc586903556c49173feffeef6cf1153902d8922e7fd69b15d054e40d55b1245cffa3025b539d3556c4917019ff31df6ea720632d8d849173fe54f73d4e40b6401245c217fc4ad6be4d4dfcd55b1245cff65bef7c9a9c81beb6248b9fec2dcef6753902d91449173fb9e70ddcaa7206aad4922e7f6b5855a9d0640d35b1245cfe8528fd6fa9c81aab6248b9fc54d43ea7206aad95249173f89d7ec77ea720632d8922e7f12fd08ecd4e40d55b1245cfe12f08f53a0c81aab6248b9fc0291bf0d53903556e49173f716855f5e9b206aad8922e7ed9a485d9d4e85205b1245cfd5b378fb3b954240b6248b9fa8f520401b3a9c816c5b24bf4cf1cc54e410c6aad892297e98fc52e4ecea7205b12452fd162c5400a8481aab632925fa0d2327c1b3a9c816c49163f3f1d6d5
  | 21 => 0x1746430fe9d4e82d55b1c492298c75baf3a9c81a6b6389245d1880bf1f539bc81a8b6248ba304f6b96a7206aad8e249174604955e54e40df5b1245c158bfe8f67f170640d55b1245d17f45d73dca9c81aab6311262fa2088f85ada9c816c491745d6ccf4d4e40ee5b1245c218b89293cd9d8240b6248b81916f59c95b3a9c816eb6248ba2dca3c9ea73f9037d6c4917458f061667e40d55b1247e2e8aef4793d9d4e40b6248a42b155d632d53903956c491482229fd0eff43539031d6c4917453cd16ef8aa7206aad892298a707e20f1d4e40d55b1205d14c80f7f8da9ce9aa491703229524a873753902d8922e10c51d5007f5f6753902c8922e8a1b0f69a9c81aab63f1245b13fadf3353903e16c491705627e853d2a72089ad8ec491744fa3139d4e40d55c2d8922e89d64c21b9481aab62490c5d13770521c5a9b556c49170a626e2b1af936a903556c491744d4b877ecea720882d8ca49899ae71fc0c81aa71248fc5d132f933353903556c652612625289fe001538eb556c49174499959cd4e83206aa98922e892ddc7ca9c8234d55b1245d1256312c00a9c81cab6248a6249c22e2a749903556c4917448fc84561aa7206aa709229890ffb73a4cde40d55b1245d120d6e5de0a9c81aab6248ba23e0a5bb4f53903956c49174479134ef7ea3206aad8ca4988bd767ca9c81aa9c248ec19116a935753903557474248ba22d2193f0353a6c81aa49174446de2254e41156aad8ca49888203b8a9c819eb63e9245d11001a1753903556c77248a621d2f433857b903556c4917443209e4ecea1205b1d0922e8849ea36a9c8220b62a9245d109234895397481aa491707620d6871aa320883556c491744065b4554e40d96aad8ca4987e8a82dd9d4e83204e1245d0fc6b13c00a6c81aab6329261f8ce67b67205b1f8923f1743f188a0d4e6f205b1d8922c87d5d04da9c8210d55b1245d0fa01ccf53903556c54248a61f1f338faf53903556c501743e38585802a72085ad8922e8759d03fa9c81beb6499245d0e4c94e3539033d6c7a248ba1c721c12a7206aad8923414c38b14d254e40d55b124602e86f6f6f90054e40ce5b124530dd959b74d903556cad248ba1b92ceaf6fb3a84816c4917435f3e49d4e74d55b194920c86b2dd0ee654e40d55b1245d0d55987353903556c491706a1a640ffaa720632d8fa4917433d3a41d4e532067ad8922e8664b0abc3481aab64a1245d0cbef21fc1903558cb6248a6192be7caa73a6aad8fc4917431ff68b6cea7205b24c9229863b2b8ca9d0640d55b124590c408631539bc816c80248ba187a074ea7206aa7092461742ff5edcecea1205b1245c0485eabb5ea9c81a8b6248b8430bcafd03539031974b6248ba177c89936753902d8ca490442e71ef168ea7206aad8922e85c9c25ee4c81aab6529245d0b9
  | 22 => 0x6249005d258f074d5394c81aab6248b64a7e5276a7208233d6c4917494cdbeb8036750902d892299293a839a9c81aab6311243d251166c586a9c819eb6248ba4a0207bfbd53903556c4917493bb88af5eb5206aad8922e92700150a9cca410e6aad89324cf6a5153904316c50248ba4930246aa73690318f449174906972c54e40d55b19c922e9206542b0054d8cb6248a411240a301b53903196c80248ba480cf86aa737903b96c491749014b72802c120772d8922e91dc8f2ba9c81aab62d9241123a6150dc9e0c81aab6248ba474010bb5b53902d8922e00c8df3e8154e40d55b284ca4991951f88c454e40d55b1245d230f874bc1903556c49168a645eca37eb5206aad8e2491748b7092ce82a720632d8ca499165d8e5a9c81aab6451245d229054ee00cde06a720248ba44ee0f2767205b1e8923f1748731b4354e40d55b250922990b694e3a9c8208c65b1245d21546da59ba9cde40b6248ba4283be2ea741903196c6524c84e6ef2d4e40c65b294922e908f813eb3d4e40c65b1245d211eb4798dc35ca40d5248ba423b18bea742903556c4917483c1e0f75ea7206aad8923b90752749c0d4e40d5248b84320c57ae372a8481aab6248ba4163d8ac0153903556c5b24c8270efe726a7206aad8922990499b97006a6a7205b1245d207a371f53904420ed55b12640e1a9cfc153903556c491648194c9154e40e56aad8922e902d4a16a9c81aac25b1245d20442b7349903556c4917032403a457367539037d6c6524c7feae1263693206aad8922e8ffbaf1aa9c81aab6248c00d1fd9f2fd87a9c81aab6248ba3f5a31bec1206aad8922e10c7dea41e5caa7206aad8922a8fa3441da9ce9aab63d1245d1f15b3778dc0d3640d5248ba3defcfa2a7206aad8e2491dc7aa4a2d77ea71d6aad8ca498f442025a9c81a8b6429245d1e22b5ffc2e0c81aab6248ba3bddb8bea73a94b556c4917475518d57275b53902d8922e8e981073a9c81aab6391245d1d301f07538ec41aab6248ba39fccaaea72067ad8ec49174739ef9054e410c5b1245c218e494a89a9ce640d55b1245d1c90a0a39bc0d4e40491f8ba39064216a736903556c4915c71ad2f2f5ea72063ad8ca498dfe7785a9c81aace5b1245d1bdc9d07c2a9c81a6b6248a637a45b96a7419035564491746eb4009d4e63206a9245c158da9016290355a6b6248fc5d1b1e9e296ea9c81aab6248ba3631b9d78553903556c4914c6c13404f5ea7416aad892298d720329ebd4e40d35b1245d1ad020e3b3bcd4e40b6248ba35647016a7206aad8b6491fc6ab388fecea72075ad8922e8d542826a6cca40d55b1245d1a204637d7a9c81aab6248ba33a73c430d72903556c6524c6639f0054e5d20632d8922e8cbd0a87efecea7205a1245d194dbd59c5b9481aab6248ba326b0514018190354e249
  | 23 => 0x42903556c49164bde288c66ea7205b1245c0c97b3df63a8481aab6248b8092f654a935390c81aab6329265e69fe9ea7206aaf8922e10cbcbcbc1e6f1b53902d8922e9794440ea9c81aab632924112f141b5c00a9c81aab6301265de6adbb3d206aad8922e14cbb050c0d4e41166aad8922e975a2898a9c81aab6439245d2e465101b3a9c81e2b6248ba5c67135783206aad8c449174b89749ad4e40d55b13c922e96fc2c57a9ce9aab63b1245d2dc87ae353903556ca6248a65b646bdf0d206aad8e24914cb680d79d4e41106cad8922e96cd26dfad481aab6451245d2d9596f581a9cde40d5248ba5ace763aa7206fad93849174b58c0c6d4e82fb6aad8922e96964fb7c6d4e40d5248b8212cea4fbf53903556c7e248c259ca2c7001539034d6c6524cb219ef2d82a7206aad8922e962cd96fe854e40d55b194932c586141609bc81aab6248ba58656e5b6755a9c816c49174b0c1e85d4e40d55b19492129610ab0e0054e40d55b194932c14b4a353903956c491701a5826206af753903196c49174afbcc43efea7206aad8922e95edfee7d9d4e40b6248b8552bb8145c00e2d25aab6248ba5754aafb8341903556c4914cae4811af15aab6389247e2e95c35e43a9cde3cd55b1245d2b571d01539035578b632926569b76daa720883556c5b24caccf38e56a40e56aad8922e9599ba65d9d4e40b64e124532b2bd7ad53903556c84248ba5653612ea7206aad8c44914cabd7ee754e73206aad8922c9557f122f054e40b63f1245d2aaaf307c7a9c81aab6329265467fd2ea7206aad95a49174a835a10002a73a632d8922e94f8dd0ae0c81aab6248b80329ef75c153903556c491482653d341a293206ab196c49174a64c1a8d4e6f20862d8922e94b853cce0cc640d55b124532969101b53903196c4914886528e378aa7206aad8ca49224a481a3fd4e40d54e194921c948bc7f2b554e40c65b1245d28b5d83981a9c81aab62d9265119eadf1b53a0c818c49174a20eb3075ea7206aad8922c94413b6ff054e40d5499245d2831c40bb3a9c81c2b6248ba50058813b9b3a9c816c6524c9fb6f9954e85206aad8923b93ecb565a9c81aab6539245d27b01881206aad8e249230ba4ece6c0001509037d6c491749d497f26cea72084ad8922e9389bfcaa9c81aeb6248b84326e7e10153903556c49148064dcd6652a7206aad8f44916c9b3c0a1da6a7206aad8922e935279d5a9c81a8b6248b819268e569153903556c49168824d1638aaa7206aad8e249164996e020636a7206a2d8922e9320c7420061a40d5529245d26379123c9a9c81a8b6329264c6297cb93c2d9c816c49174988687454e40d55b194923f92fe22f9a9c81aab6248a80525e1891753903556c65248424b70c0238b496aad8923f17496c1b5172640d55b1c4ca4992cbf98acdd4e40b
  | 24 => 0x29dd9d4e40b6248b8093affa52f206aad8d8491f8ba75d9163401c5cdd4d6c49174e9f257358240d55b1245c0c9d301e4bc654e40d5249105d3a5fdfe953903556eb6248ba746645471b60903556c49174e7dc90456a40d55b19492089cda37f3d0d4e40cf5b1245d398f3e3753903556c84248b272cb86fea7206aad8ca490bce585f7a636a71e6aad8922e9ca6260de0d4e40c65b1245d3948ad5b79903556c50248ba728d097f8b536aad8922e10ce4785e3e6ea720632d8922e9c83d316a9c81cab63f1245d38fae2c753903b96c491d83271d6693f6754a9c816c49174e285d87d4e40e86aad8922e9c0275c7a9c81aab62488c2b37f66d2d539bc8218b6248b26fbf06e7af53903556449174df1ad5254e652069ad8922e9bdd1408d04818cb6361245d37b73b2f53904316c49170326edb900b1b53904316c49174dcd148ed4e40d55b2c892299b92fbe8c3481aab6349245d3702f52d5399481aab6248ba6decc79f8953903556c6524cdbbfc84002b5206aad8ca499b5e9299a9c8220d55b1949336563085206aad8fc49220ba6c28b0faa737903196c4914cd82d68761aa73a6aad8922e9b007cebd6d4e40b6248b82b35e6f30753903556471248ba6bc4e0e74353903196c49174d6620e754e40d55b1d8922d9a870c6da9b556c9c248c05d34ecd6cfc5cdd4d6c491f8ba69188b4baf49903556c49154d101d9670640fe6aad892299a193573a8481aab63a1245d342541ff81a9c81aab63292668111b4ea7206aad8923410ccefb1fdd4e6f206bad8922e99de4131a9c81aab8248b82b33995a7000a9cba40d5248a66725238aa736903556c4914ccdd7ff2dca9b206aad8922e99ae305bc34820ed55b1245d3356add160a9c81aab6248ee6693c552a73690318ec49174cd1eb95f7ea7206aad8923099a352f1e4c81a8b63f1245d334270c7b3a8481aab6248ba6675471ae153903556c49174ccdd876e36a7206aad8c429999aada9c2d4e40d55b1245d32e816d1b3a9c816c491700a654466b31b53903557849174c99fb83d4e40d5652d8922e99155860a9c81dcb6248b81931f7865db3a9c81aab6248aa63c27b2f1b53903b96c49174c6f3b53ecea7205b194924398d6c9970054e40c65b1245b3191b8b600e2b556c71248ba62c20296f3206aad8922e10cc56d07454e40c65b1949230989bb9c7d9d4e40b6248b83b3133aaabb7a8481aab6248ba623f2792a7206aad8922e134c435037783bf53902d8922e98843956a9d1240d55b1245d3101e5cb5398c81aa9c248ba617f99bfafc9a9b556449174c2d0449d4e40b63b9245c2198255c90d6d4e6d205b1245d304a690953903518cb6248ba601a9d5aa749903556449174bface5ce8240c65b1f8922e97f50ec0a9c81aab649924532fb869f94f903556c65248ba5f01e5d2a7
  | 25 => 0xa90bed8daa72083b556c4914d20f7b8a72b3753902d8922ea410d0e3cf4818cb6248b83b47b7ab25d7e0c81aab6248a68f3fe7030d208ab556c491751e3c6046cea751902d8922ea3bf00c5e4d4daab64e1245347494b3953903196c67329268e5b68d401c5c0d4daa491751b8bbf3d3640d55b1d0922ea36e7f17ad54e40d55f1245d469afe3553903516c49170b68cd82d4ea7206aad89247175199c97a636a6c65b2b4922ea2fb9d1ce4c81a8b63d1245d45f2f5afb3a6c81aab6248ba8be39a438b539bb556c4917516fc6ae70640d55b1c49229a2b32ddba9cca40d55b12459455f40df81a9c81aac6248ba89f226531b53a0c81aa4916d10e234254e40c65b124520ca2110595b0481aac65b1245d43ef19df8da9c818cb6248a687c278c393539031d6c491750f7efe2e0ea7206aad8ca49a1c3b306a9c81bed55b194934375f809e2e4c81aab6248ba86330c779353903556c5e24d0b57ed2d4e69205b194921ca14de6e4d04818cb63d1245d426ff2bb53903557cb6329268430875e9b206aad8922e02507e682d5ee40d55b1a4922ea0ecccf6a9c81aab2339245d41d191215a99481aab6248ba82f02d07afb3a4c816c491750572c2354e410c632d8922ea0a663e9b0481aab6248ec19413456bf81903556c7e248ba825c003f8b81a9b54923f17503a5f13622a7206aac8922ea059eb04a9cde40d55b124694069b3fd53a0481aabe248ba7fa6a2b76753902d8e849174fe6b90554e40d55b1e892309fbfa646a9c81aab6248a4393f6a3fa3caa9c81a8b6248ba7de3e64b6750902d8922e034fb573fbecea750902d8ca499f4ec9e7cddca40b6248fc5d3e94924953903556c55248a67cbbbaa785539031d6c49174f92741ef5ea74163ad8922e9f219c1ca9ca640d55b124613e3a643779a9c81aab6248ba7c6fb2eea73690354ce49174f85c964d4e40eb6aad8922e9f0624d6bccde40d55b1245d3dfca02b539043daab6248ba7ba64e66a732903556c491dcf6ae142e1aa7206aad8922d9eb5eebfa9c81beb6329245d3d5f5989539bc816c77248ba7a9e697faf53903196c6524cf53050d606a7206a9248c2e9ea4a34ea9c81aab6369245d3d3a76ee00c654e40d5248ba7a5a70dea72069b116c49174f47175f8033353902d8922e9e722c31efd4e40d55a1245d3cd4911fb7d9d4e40b6248ba78d2f0a6a7206ab116c49174f14aae3f0640d55b1245c159e076f40b0481aab6249185d3be047b1539bc81aabe248ba77a04c3ea720773196c49174eee72e0606a7206a9245c0c9dd70762d9d4e40b6248842b3b87c079539f481aab6248ba76e0b0af1b81a9c81aa49174ed6a295f2ea7206aad8b6499dab5229a9c818cb638994933b45a0a400bcc8218b6248ba767ce8ab8586903553849174ece05cb6cea7205b19492299d845
  | 26 => 0x245c1daa26deb8d9d4e40b6248a425541ed27353903556c652481ea82c035b8b536aad8922e0654f93ac560640d55b1e8922ea9e64741e2e36a6d55b1245d53c9062b53903196c54248baa767a69b6750902d8d8491754ea7c66d4e40d5632f8922ea9a0d007a9c81aabe248d0115332f0bb53903556c5b248a6a5980893c1b3a9c796c491754a9099554e5f206a9245c0ca93b8eb2a9c818cb6248742b5261f76553903196c491a0baa4b5d3040153903e16c49175493a38b686a7206aad8922da92121a3efecea1205b1245d51b0945553903c5aab6248baa34f226783206aad93849175450f3d0d4e83216aad8922ea8974270a9c8220b6248a43b512071f3539b4ca40d5248baa1f2606aa7206aad8c44910d4379c5a803037290354922ea8680901d054e40d45b1245d50be70f153903556c4a248a6a13831d6a73a773556c491754251931dcaa72069ad8922ea83955bea9c81beb6248fc5d504f1f5bc9903556c94248baa091dc4b41206aad8e24917540e9b83802a7206aaf89234a7fb3794a9c8218b6329242b4fd0a4ab72a9c81aab6248ba9f90b92f2953902d8923f1753e7852454e40b6499245c21a7ce7d40aad4e40d55b1245d4f58ebf3c5a9c81aab62d9269e8c8246a7206aad8922e1553cd7319d4e83206a2d8922ea79501d3a9c81fac65b1245d4eda3de353903196c7c248ba9db0152aa7206aad892340653a642d0d4e40d55b194920da7474bb5c6d4e40d55b124694e4cb48953903556c76248c29c7dca576753902d8923f14d35a23886cea7205b208922ea69245a2006b68d205b1245d4cb686c35390355a8b6248b69876bdc2a7206e3556c6524d30c1f8e5e640d55b1245c0ca61481c3a9c81aab634924534c12470fe0a9c816c76248ba981ea95b3953903556c491752f9c2c3e36f3206aad8922ea5f27257d9d4240b63f1245d4bb86ebd53903556c491706697707506a72072ad8f4491752ec2321d6aa7206aad89234a5ce03afa9c81c2d55b1245d4b8871e1539035d8cb6248ba96da0ebbb953903556c6524d2d577deeb6a7205b270922ea587ce69a9cbe40d55b194934adebd1f81b9481aa491f8ba9579463aa72084b556c491752ab98cfe86a73a6aad8922ea5513f15a9c81aab6571245d4a61c41a00a9c818cb6248c294c11d4ea729903956c49175297d3d5727852069ad8922ea51670b4a9c818eb6248b8034a0f1f75b3a9c821cb6248ba9408f87aa7206aaf8922e06527824d6002a7206aac8ca49a4dd8489c6d4e40d55f1245d49b7c6dd53903556c5b2490e928441daa71a6aad8ca491752445a01d4e40d55c270922ea483626d903556c7a249105d48d5042f49a0c81aab6248ba917dd884014f903556c491752276cc0802a1206aad89229a44e5d85a9c81aab6511245d4898bd75206aad8fa491f8b
  | 27 => 0xc81aab6248bac2ec14d75b53903556c6524d8445303d4e40d55b1245406b087176fa9c8220df5b1245d610796cbb3a9c816c6524886c1be44eaa72083b356c49175833b47378f6753902d8922eb04cb6080054e40d55b12457604813eb53a0c8218b6248bac07da8e76f53903556c491757e848d861640d55b194921cafca4567a9c81aab6559245d5f59076172903556c49230babe6fc992a7206aae8f4491757cb6e5bf5ea741632d8922eaf8c290ca9c81aab6248842b5eda688db3a9c8220b6248a6bd6e33c2a7206aad8984914d7a896a054e40d55b1949229af4abc82d9d4240b63d1245d5e72e88f53903556c4917012bc68166ae553903556c491657823f4475f67536fad8922eaf01f194a9cca40cf5b194935dfb703fb3cfd4e40b6248babb8dff7793b3a9c816c4916d770a8d0f5f93496aad8922eaeddbb85e2d4daac65b1245d5da47897539bc81aab631126babce72aa7206aad8ca4911d7565709726e5206aad8ca49aea345b0d9d4e75205b1245d5d3dcd29b3a84a640b6248baba1a5976a73290354922e0e5728bfcdd4e41156aad89229ae5038a1903556ca5248fc5d5c8dd2e3539031d6c4917056b90b6feacf206aad8923f1757155dfcd52a7206aad8922eae28c63fa9c81aab6271245d5c495cf3539bc816c93248bab885afbaa7206aad8922e13d7093882776a7205b140922eadd079e1a9c81b2d55b124535b85428d79903556ca0248bab6b503bb5b53902d8ca491756d38dfa8029b206aad89229ad9df3d8a9c81eed55b194935adfbd795393481aab6248bab590ab738b53903556c6524d6aee25f54e8320772d8922ead4fa04fb956a40d55b1245d5a7952a3539031d6cb2248bab4d415eea72072ad8ec4917568c78ed54e6520632d8ca49ad0e1738a9cc640d5248b825599d2da9537f3556c4917022b2f32392a7206fad8922e045656c5c954e40d55b1245c0aac8e178bf154e40c65b1245d59157d1d88a9c81aab64e196b208ffaaa73a6aad8922906561f5ffcd4e40d5632d89234ac3bcf91c354e40d55b1205d587371fb53903556c49210bab0170af00153904416c491656025ebb66ea741902d8922eabf8d640cb54e40d55b1245d575aa86753903556c63248baae90e51401c1d9c816c491755d172ddecea7205b1245208ab86028ca9c81f6d55b1245356a0d6b172a9c81aab6248eeace4bf9001539037d6c4917559a029c61aa72063270922eab2fdafbc354e40d55b1246156525a2553903556c491700aababe72ef3206ab196c4917557204388032953902d8922eaadc34eae0d4e40d55b1245b55ac659a00ebecea7205b196ab2961aa95206aad8ec4917554a40dcd4e40c65b1dc922eaa939851a9c81aab6329248754c2d67b9e903556c4917086a98464d2a7329035564491755286db8d4e40d55b1
  | 28 => 0xcd4e40c65b188922eb7a79401a8481aab63f1245d6f117e1f53903556c4917052de090166a7206aad9424914dbb8b27454e40cf5b1245c01b7655b99a9c81aab6248b8316e63ab61a0a9c818cb6248a6dcc29fb75b53902d8923f175b8f48b954e410e69ad8922eb70c2f8ea9c818cb6248b8136e043d9953903556c7e248aadbd36a7aa7206aae8ec49175b6cb7cb6cea737902d8ca49b6c7f0f3b954e40d5591245d6d7962c95390439aab6248badadf938aa7206aad8a649175b55c6ea6b6a720632d8ca2eb6a3a4bcd9d4240b63b1245d6d442acb53902d8fc4917076da779bbaa7206aad8ba49175b470da0eceb5206aad8922eb682bf2fa9c81aab2248b8556cdb4da5cae2d4daab6248bad9ac9e32a7206aad8922c025b32597154e8320632d89229b6274d78c3481aa9c349245d6bc8ad2353903556c6224832d74952cf67539037d6c4914dadfce7e636a7206aad8c449b5a6f802903556c712d9247f6b43220fd7a9c81a8b6248bad62194baa720632d8922e00dac0afc6686a7206aad89230b57cadb2a9d4640d55b1245d6aa63e6753903556c491609ed52f920001539031d6c49155aa55e22ecea7205b1245c2cb547dbf0a9cc640c65b1245369570b21b3a9ca240b6248bad2952346a7206a2d8e249175a4ea9e58038b726aad8922eb48ee64ad9d4e40d55b124776916b0a753903196c491708ad12e499393539033d6c49175a25996954e5f20882d8922eb42ea5a0c3481aab63f194936851aa1200a84816c4917086d05e2ffaf953903556c49175a02a760f729f206aad8922eb3f9693cebd4e40c75b1245367d76a79c5903556c7e248baceb888f7999ba9c816c491759d4d4f854e40ee4e1245c0cb3a15cfea9c9640d55b12469672476a75ba9c81aab6248bacbeaacd2a720632d9284917596f83bc54e40d55b18c922cb2ccb9bea9c81aab62490453655b24cf86b9481aab6248a6ca9d9856a7206aad892210e59389675f5e93206aad8922eb26292aae4d4e40c65b1245d649a5a1bc199481aab6248a6c8fc8abad5206aad8923f17591bec8cde640d55b1949215b225521ec0d4e83206a9245d64236b7bd7e4d4da8b6248bac802a996a72069ad8e8491758e711e775f92d55b1c4922eb1b4c8980061a40d35b1245d633d94af53903556c74248bac675e6978b726aad8923f1758c4f16ef0aa72067ad8922eb188ad55d9d4e40d35b1245d630d6e8960a0c81aab6248bac604880f6753902d8923b1758ba725ad2640d55b1c4922eb14ca66cc6e1aa7206a99493627d0c6586a9c81cab6248bac4b86cf2a1206aad8922e03589366a3ecea7206aad8922eb124519b0054e34d55b1245d6240134353a8481aab632926c46c8ac640d55b1f8924317586bc7bad82a7206aa70922eb0d619cae0c81aab6329245d619c39679ea9
  | 29 => 0xb0ddf9786903556c7a32926f5ff8be4015390409aab624debfe2e2002a734902d8ca49bd78073bd9d4e40b63f1245d7aecd1415390c81aab6248a6f5d4e59785538fb556c49175eb61eb5d4e40d55b124521bbd60ecece0c81aab6248b8257ab2b5de00e0c81aab6248baf5576bab93206aad8d249175eaa1dad0033753902d8b649bd43ff67e2c81aab63d1245d7a7a0497a4a9c81aab6248baf4b9b24ea720862d8e249175e644608726a73a6aad8922ebcb8f1f7c554e40d55b1245d7937c8c79e903558cb6248baf204e0b2a7206aad8b64910de3c2cee6cea7205b2d0922ebc364e730054e40d35b124537828143b92a6c81aab6248baefc2731ba153903556c4914ddf4295ad4e40c65b194921dbbe121e60054e5d20631245d77bb7b21539b4818cb6248baef758c02a7205b1f892210addee003154e40d55b1245212bbd46e650054e40d55b124537768e35153a0c81aab6248d2eed06c4f5b53902d8922e045dd0bf9ee9ea7206aad8922ebb9f1c35e16ce40b6248fc5d77201587a1a9c81cab6248baee3c2d42a1206aad8d849175db8da6f00293206aad8ca49bb710f5de4c820ed55b1245d76dea3af539035578b6248a6ed91be4baf53903b96c49175dafff0a54e40fb5b1245c21bb5eace5903556c71329247f7636479de0a9c79aab6248baebf0e5380153903556c5724dd6b21a6f7ea1206aad8922ebab71140a9c81aac65b18893756defc372a9b556c8a248a6eab495cf6786a84816c49175d455179e1aa7206aa8c922eba898cb4a9c816c6c248b83b750cbb614d903556c491701ae9f9e4e801509bc816c49175d3c260ad4e9b206aad8ca49ba736cdc903556c7a2490c5d74d04eb953903b96c71248bae99d44e6a7206aad8924414dd3136e6f8aa71f6aad8922eba60ab7abcd0640d55b1245d74b30193c1903556c491f8bae95184d33753902d8b6491fdd1f8d2361a6f206a9e8922eba308213006b6a7205b1245d7416d095d7cdd4e40b6248bae8260dbaa720632d92649175d036e44f0aa73a6aad8922eb9ceb6e5e6606a7206a9245d7372a437ada9c81aac65b196e5ff2666e553903196c6524dca5553e54e83206aaf8922eb93d1b62a9c81aab6489245d7240683753a1481a8b6248bae43c80533753902d8e249175c7c590fd4e40c65b298922eb8f15c43a9c818eb64e1245d71db1f4b86903196c71248bae37e2fa39353903516c4914dc6a4a1fd4e40d55b1247e29b8bb9f75ee54e40d5329243971690fc553903556c4914842e29690ff8f206aad8ca49185c5130e9002a720692d8922eb89bf9f9e4c81aab63892453711875c7b3c954e40b6248bae1a5a2eaa7206aad90449175c2c40466cea7206aad8922cb7fc5f28a9c81aab62b9247f6fa861998dc3481aa7e248badf4a71dac1206aa70922e065bd4a67
  | 30 => 0x49176209744154e65206a2d8922ec410b1f8a9c81aab64d9245d880ee49fe0a9c816c77248bb1005c6eea7206ab1d6c6524e1fc7741682e5206aad8922ec3d7e567006cea7205b1885d878d886d539047daab6248bb0f048c16a7206aad892341861e0402ed4e75206aad8923bc3be740ba9c81aab6248b40386e9a00400c0d4e40d52d9270dbc5602a720632d8e24914e19ee77fd4e40d569ad8922ec33643ada9c81aab6248ec5d8617e07a00cdd4e40b6329270b87b50f6753902d8922e0b616b6e2ed4e6f206aad8b649c2c3e1c8e270640d55b1245d857eaabf5a903556c49148230af9122f6753903196c6524e153a13d70641106aad8922ec29cf0a70054e410e5b1244384ed4a2d53903556c491485f08e3b43ea7206aad8ca4910e1179be1d4e83206a270922ec21c8a90f1d4e40d55b1245d83e9bf13c1903556c491480b07506bd2a720632d8922e0e60dad122d4e6f207dad8922ec1adbd13a9c81aab6248f85d83222a11b3c6d4e404917033057dfa2b6753902d8d8491760af5ee954e40c65b154922ec150cb89ebd2640d5591245d829d3f038da6c81aab63292704fbd4fb8953903556c4914e09dde2f802b5206aad89229c12c7af7c6e1a40d53d1245d8244abe15390441aab6248a7047237a383206aad892290ee08a5cebe7ea72069ad8922ec11050e400622a7206aad8cb82119a6fa7ad481aab6248bb03ff78b2a1206aad8f44917607feb3ad3640d55b1f8922ec0f3ad74a9c818eb6329245d81c508cd4999481aab6248bb0328a8efb9538d3556c4917605cd01975ea6df6aad8922ec0b2d9c9cfd4e40d55b1245d814d6d0fdfd9d4e40b6248bb0290581c0153632d8ca49186050eed2d4e40cf5b1245c15c098a187e4d4e40d55b1245b80e9ebb981a9c81aa5b248ff0169a3dea7206aad8f44915602c33ad54e75206aad8922ec054083ea84a640d55b1245d8057f9e5d7c0d4e40d5248bb0030585f3753902d8ca491fe00335f2ecea7206aac8922ebfee5e94a9ce9aab6248b8037facc8ad81a9c81aab6248a6ff2071439f53903556c49175fd74984d4e53206aad8922abf8d6218ebd8240d55b1245d7efcd33dada9c8220b6248bafcbed2f3035390354e249175f71895354e8520772d8922ebedcf3efe0c81aab6248b8117d680999c1b9481aab6248a6faa84ab401536fad93849175f510c7d002a7206a2d8ca49be9119e2b0481aab6389245d7d1a6c6153a0bddaab6248baf94db4d38b53a0b556c49175f155a64f5ea720862d8922ebdf57ed5a9c81aab6479245d7bd713b9b3a9c816c6524832f75bc8038553903556c4916dee675ca75ea7416aad8922dbdc6d047d9e36a7205b194937b6f74356da9c81aab632926f6ba772ea720632d96449175ed297b4002a7206aad89236bd9a7f88a9d065f206a9245d7
  | 31 => 0xab63d1245d94954d4400a34818cb6248bb2905c91fc5206aad8923f176520ae46e4aa7206aad8922eca3e3aa0a9c81aab6248b817946d2de553903556c491c8bb28c429db8553903556c491865166177d4e83206aad8c449c9e8f6a3a9c81aab62d9241993ab8e1b5399481dcb6248bb273f38f2a72072ad892341764e21e87636a7206aad8b649c9bb1c7cebd4e40d55b12469935895654d94c81aab6248bb25a1a3cea720632d8ce4914e4964272803035390354ca49c91ed751a9ce9aab6248b82b922b205d539034d6c491701b243faff6a731903556c6224e463fc0654e40ff6aad8922ec8bed446a9c81aab638924699167604153903556c491701b22bd2a4f6762a9c816c4917644e84fa7274753902d8922ec88dea0b0058240d55b1949390f97f8b9ba9cca40b6248bb21c3f6978b53a4b556c49176433ab2775ef3206aad8922ec858c666a8481aab63b1245d9058155bb3a9c816c7d248bb20abda4aa7206aad8d0491764147b38d4e40c65b1a4922ec8149731a9ce9aab6591245d902892d200a9c819ab6248bb2028126b675396c816c491763f93fdf70767206aad89229c7c83d2d0054e40d55b1505d8f66a26353903556c76248ab1e1dd976a7206fb556c4914e3bc42986cea7205d2d8922ec76b0e18bcc81aab6389245d8ea68f9553902d8ec49170771d455543af53903557c491763a35669e9aa7206fad8922ec72ec0fca9c81aab6531245b8e56797800a9c8218b6329271c78fb7bc553903556c4918638266676cea7205b28c922ec6ffddefa9c81aab6248b8598df7796953903557cb6248a71b96a6b801b3a9c81aab6316363225a6cea72065ad8922ec69c7d92d9e6ea1205b1245d8d2740ef9b902d8fc491f8bb19a6f1f69b206aad8922e0b6331a717802a120632d8922ec660a73aa9ca240d55b1245d8caa1a3553903557c71248bb194d67db1144903556c49176324473bd4ea1206fad8922ec6442ae4a9c820ec65b1245d8c66a4ed5390475aab63292718b30c5ea7206aad8ca5024e316555fe06a7206a994923fc62b8240a9c818cb6371245d8c538c65539042d8cb6248bb1891ede3675394c816c4917630fd724f0683206aad8922dc5e38a0bd6d4e40df5b1245d8ba6eae7c9a9b196c9c248bb16f763e80153903196c491562dadd5ce1aa7206aa94922ec592d8c2e4c822ad55b1245d8a5d569db3a9d4240b6248a714a3959001c7903556c49186291666470ea7206aad8922ec518e442c6d3640d5248b8198a127bc3e3903556c85248bb13faa81367a1a84816c4917627c4f8ad4e40d55b16c9240c4ec601aa9c81aab6248a43f89c976efc1d9c816c49170a7125e2972c153903b96c4917623cd90b54e40df5b1245c29c46b5db6ebd4e40c65b1245388c9ef0a00a9c81dcb632927113665fea7206aad8a2
  | 32 => 0xe553903516c49176837ea19eb6a7205b1245c1ed069cfe0a9c81aab6329248da0cbe89353904558cb6248bb415d6ea2a7206aad8924314e828eea1802a7206aaf8ca49d03fb5ade154e40e55b1245da06f879379a9c8218b6248bb407164f6ab206aad8e24917680c4640d4e40d55b1246001cfebeaa2cdc816c7a248fc5d9fcac6cb53903556c491601b3f93ba3ea7206cb196c491767ebb17b54e40d55b274922ecfd32c90a9c81aab6248a40f9f77214600a6c818cb6248bb3ed03d14018190354fc491767d1758c0038b536aad8b649cfa0ab86a9c81aab632924199f1e11e7539034d6c7e248bb3db8512401c1903496c4914e7afb9c1d4e40fa6aad8922ecf5b3180a9c81aabe569245d9e700bf1539d481aab2248bb3cb4a396a7206aad8fc4917678c746a54e432063ad8922ecefa8799a9c818eb6248b8119dcdf5b3c2903556c49220bb3b0f00c6a7206aad8922109675dd8a954e40d5632d8b649ce9d546dc0d4e65206a9245d9d2d6931539d3196c49170333a289c0ea7205b1f8ca4910e72f8fc30036752902d8922ece2d7b86a9c81aab65a1245d9c527341b3a9c816c76248bb386bf86ab5206aad8922e036707d9f954e40d55b12c922ece0cec7fad54e40d55b194939bfd73276099481aab6248bb37faba4f9353903556c481766df7d75d4e410c5b1245215cdb61dede1481a6b6248fc5d9b45367dd7e4dc9aab6248bb3669dceaa7207db196c491766bb774c802a72063ad8922ecd5f3588e4f0a40d45b1245d9aa87bbfc2903556c491f8bb35506ed401b0a9c816c491766a4ae12dca93206aad8922ecd27572c00002a6c65b124619a26270c00a9c81aab62f127344123e2a7206aad8922906e6821530d2640d55b1245c2accf2b9fde4d4e40d55b1246199ddd99153903556c491685733764a0ea72072b556c491a665a1a8fe0640d53f1247e2ecca310f2e2d4daab62d9247f99381889539948218b6248bb323a5596a7205b1d892210ae631238ee1aa1206aad8922ecc5a1808ebf16a6d55b1245d988c7b05e3a9c81aaa6248bb30cdd4dc018db0481aa4917660de491d4e40d55b1247606cbe559cf0061640d55b1949397c2e58f5390371aab6248a72ef347a30d53903556c491565d8bfa870b4120632d8922ecbaded0ba9c818cb62d9245d974becb553903556c5e249132e4a5d76c120772d8922e0665c928eb54e40d55b214ca49cb8b7026a9c81aab62a0a43b96f48e0bdca9c81aab6248a72d773f4b8b536aad8e2491765a6283bd4e40cf5b270922ecb4b91c0a9cbe40d55b124539633fa2153903556c78248bb2c470256a72081b556c4914e55a0681802a7206aac89229cab053f8a9c81aab63292481954580d3a9a9c816c49230bb29dc51cea72063ad8923f176539e5abd4e40e56aaf8922eca5820a0a6c81a
  | 33 => 0x5b19aa9c81aab6248d853adc799f153a8481aab6248a75b62b726f332903556c49176b59e5d7686a1206aad8922ed6ae4fb5c6d4e40d5248ec19ad33ba43c1903556c49170a75a66eb3c01b3a9ce96c49176b49e763f3f83206aad89229d687d717d9d2640d55b1245dacfd9119ada9c81aab6248a759d6535783206ab496c49176b39079054e6d2063270922ed65edc2aa9c81aab63f12459acb8cbdf53903559eb6329275943da72a6d55b2b4922e14eb25ce4ff2aa7206aad8b649d6478ebcd9d4e40b6248a443ac793d9972a9c81dcb6248bb589cdee2a72072ad8922e00eb0f6750eced553902d8922ed60e5679d0d4e40d55b12455ac18fe958190354f4491f8bb57c6128b93206aad8fc6524eaecc0b36cf1b53a0c80922ed5c2accba9cca40d55f1245dab75132386a6c81aab6248bb56e770278153903556c49176aaf3272d4e40d55b1244217d55a9ffb00716a6d55b19493aa79b16b80a9c81aab6248bb53c2a12ea7206ab496c4914ea71cbc266ee553902d8922ed4dfcb34a9cde40b63f19493a98b69d753994819eb6248a753081c570d72903196c49176a4b8776d4e40d55b1245c16d49476dfad481aab63f1245da90604cb53903556c8d248bb51cbf486a7206aad8922911ea3838b4f26e5206aad89229d4560df6e160640d55b1245da879770153903556c57248a7503d6c331b539035492461769e4a511d4e74d55b270922ed3b78af4a9c81b4d55b1245da76519bb5398c819cb6248a74ebe9acf1353903556c491769cc0f5e6cea7205b200922ed37c7404f054e40b6499245da6ef4f3400e4c81a6b6248bb4dc411175b53902d8922e14e9b0db97d4e40f76aad89229d35117e3a9c816c7e248b859a69d4351539033d6c65248bb4c9fb8cf8b53903556c4914e98a501a54e40d55b1b0922ed3016534e4d4e40e55b1245da5c2e89d206aad8e2652490f4b72d4c6a732903196c4914e9626b1254e411063ad8922ed29cd036a9b556c8a248b853a52a83d153903556c7e248ef496f60c7bf53903556c4917692d62eaf16a6d55b194923fd2499b92d9d4e41045b1245da472e89953903556c62248c348cfd8eb6753a0c816c6524e917f24a6cea7205b294922ed22287edd9d9ea7205b1245da439f71dc6a9c81aab6248bb484f0216a7206aad892290f68f1994054e40d55b1809246d1e2e404a9c81a4b6248b853a3ae9071539044daab6329274755d90ea7206aaf8ca490468e33199d4e40d86aad8922ed1b8d64fefd4e40b63292443a36211b54d903556c76248bb45edbdcae5206aad8b6491fe8b800cf54e40c65b130922ed167de41005e640d55b19493a1f8a2f153904416c49170874323a8baa6d55b270922904685702f8481aab64a1247e2ed08a36e2a4c81aab6248b805a10577d953903f1aab6248bb41e70106
  | 34 => 0x927788849db679ba9c816c49176f0c503df5b0d536aad8922ede0cc783a9c81aab23f1245dbc0a22e9d0a9c818cb6248bb77c1d442a720632d8922e096ef6608556a40d55b1e8922edde8e3130054e40c65b1245dbbb3832153903556c8c248bb772af4131b4f903556c49176ee464e900367536fad89229ddb71616a9cde40df5b1245dbb078d0b539031978b6248bb7503ac72b529903556c49176e9f492f802a7379024c922edd186799d9d4e40b6310b853b9a4114f539033d6c491f8bb72c37083c753903553849176e4e9976ecea737902d89229dc7bc5e7a9c818cb6249105db8e008ebc9d9d4240b6248bb7191091ea7206aad892300e6e2b469b802a72063ac8922edc313521f06cea7205b19493b806a305caa9c81aab6329276fb6304ea7206aad8f4491dedf1152d8038ad55b1f8922edbd6033aa9c9640d55b19493b79736a9539d3556c65248bb6d06d896a729903556c491ded821616606e55390354922edaecb8eaa9cea40d54e1245db5d211db53903196c491f8bb6b5304a2a7416aa70922e14ed65b7c1f16a7326aad8922edac8fc90a9c818cb6248b821b560dd4fc9903196c71248bb69d21d0b8553903556a49176d376cced4e7d206aad89234da69d046006cea7205b1245bb4cb22a572b0481aab6248bb6991b0f6c553903556c49176d2593b254e40c65b1949206da40a797d9d4e40b63292461b3e4d1ef86903556c7e248a76784b15ea7206aad8fa49176cdf932254e5b206aad8922ed9b83b33d9d4e40d45b1245db35ca9ddc2d9d4240b6248bb669a776ed54d903556c49176cd151a654e40d55b2d4922ed996b507a9c818cb6509245db2c2a1418da6d0640d5248bb652414faa7206aad892300aec96d36d54e40d55d2d8922ed9273919d6d4e8d205b1245db218b2e000c0c81aa7a248bb640b900ee553904316c49176c7cfbcb61adb206aad8922ed8e7531ea9c81a6b63d1245db1c4a06bc56aad8fc491f8bb62e7b9e2a7206aad94649176c42b98854e40d55b1e8922ed87b665ea9c81aacb5b1245db0c89b6953903556c89248bb61651312a7206aad8922e106c28cf9e66ea1206aad8922ed83b7d30a9ca640d35b1245db066db87d7a9c81aab63112760b1cfdea732903556c491a6c073d4077ea737902d8ca49d8051271a9cfa40d55f1245daff738e179903556c49148575f66748aa729903556c49176bd5810c54e40e55b1245c09d79c8ec9d9deea7205b1245daf32bf3553903556c9c248b75e4d3afaa7206aac8922e036bb8a9c4d4e40d55fad8922ed761bbaaf154e40d55a9245daec2e3cb539037d6c49170875d47d6a6a737904416c49176b9b92c6d4e40d55b1c4c449d7332455b9481aab6329247fae20d3878dc354e40d5248a75bd1a662a74f903556c49176b78ad20481aab63f1248c2ed6e
  | 35 => 0xaad89234e48b19c4a9c818cb6248b82fc8cbb8a200a9c81a8b6248a79126f03f0d539034d6c49177223732654e40d35b294922ee442a71ed9e06a7206a9245dc82dea73b3a84816c93248bb90092922a7205b1d8922e1671ff5e9e54e41046aad8922ee3f785a09041daab6248fc5dc7e6f02153903556c9c248c38fcd3dd7bf53903196c6524f1f94e52f66a7206aad8ca49e3e917e4a9d0640d55b19493c7cfb80386a9c81aab6248bb8f9418faa7206aad94a491771ebd4cbd9ea7206aad8922ee3b640b9a9c818eb6248b83dc75e9a67b3a9c816c49148338e9031136760903556c491771c549cf6cf1b53902d89229e37b7d71b6d4e40d55b12453c6a6d3d9c4a9c818cb6248bb8d40c434015a903196c491771a5599161a40d55b1e89229e346744da9c81aab63b12477c67f0b1179b9481aab6248bb8cece79f67538f3556c4917719b654f54e4110632d8922ee30ed991d9e12a1205b1245dc59881e55398c81aab6329278a476732a7206aad9544917714233d6d4e40c65b1245202e2810db8c6d4e40d53292439c482bdebb3a9c8218b6248bb88ea69838ad55b1e8923f177114c2455caa7206aaf8922ee2093bafa9c81aab95b1245dc3d5b20981a9c818cb6248bb8710e6c3c5206aad892431770d60b0654e40c65b124521de16eb9d4a9c81aab6329247bc2aaf79b539033d6c49170238543f0580153903196c491df09abc1a80293206aad89229e122703c903556c71248fc53c2117ebf53903556c54170a7831280a6a720632d8fc6524f05a297b586a7206aad8922ee0a6babaa9c8218b6248842bc1355943539044e20b6248bb8249bc6001c96aad8e24914f02a02fad4e410c5b1245c04e049a46b903556c7a249185dc08d044753903196c66248bb8100ed62a72069ad8ec4917701e07b654e9b206aad89229e03aa10eebecea7205b19493c04c57c1b3a9c81aab6310a7805104c00152903556c49177007b32cd4e5d206aad8922ee00c0e22d0d3640d55b1245dbfdc225dd0a9c819eb6248bb7f796d2aa7206aad8ec49176feb1f62803c150902d8922edfd1e2cd0054e40cf5b1245dbf6e4cab53903556c7a248b37e6ec32ea7206aad8ca4916efcaeb7cecea1205b1245c01df8add4ea9c8640c65b1245dbf08d6db539bcc640d5248bb7dfd8a5f83206aad89229036fbd8cdf6cea720772d8922edf57b075a9c81cab6248b82bbe939d9bc9903556c7a329277d0e33c2e553903196c4914ef9f2c6c6cea7205b1c4ca49df3b5968a9c816c763292443be73f061538fb556c65248bb7c2d419ea729903556c49166f7cb56a54e40d55b248922ede83a8eea9cde41105b12459bcb6500200a9d058cb6248a7795c9542a736902d8ce49176f20ec5a70aa720622d8922ede392cbce0ecea7205b1245dbc62c60353a0c81aab62d
  | 36 => 0xa9c81aab6248abaaecba8aa7206aad90c49177559fd7bf5ea7416aad8922aeab1d4c4a9c81aab6249105bd55bf0f9e3a9c81a8b6248bbaa6780e7794d903556c4917754853bd5e640d55b1245c04ea8f987ec6d4e34d55b1245dd4d4cd1be3903556c71248bba951d2fea7206aad8922e07752584d3d4e69206aad8922eea34fd16a9c81aa9c3292419d45175b800a9c81dcb6248a7a873a952a720632d8f46524f50111a3d4e40e55b270922ee9fd2eb4a9cee40d55b1245dd3a4eaf3539d3556c4917023a73191ff0d205b1f8922e10f4e29a8954e40d563ad89229e9abb36f000035b53902d8cbd337d617539037d8cb6248bba60673c383206aad8922e10f4b88a3354e5320632d8ca49e95b425aa9cde4076248b819d2a360e77ba9c81aab6248bba53ca7ef0d5a903556c491774a361cc652a720632d8922ee9306b70a9c81fad55b1244fd2541ee7c9a9c81a8b6248b7a4a0220b6753903f56c4917748f8be554e40d55b1247e2de9103162a9c818cbe5b1245dd2004b41b3a9c816c7c248bba3fc2db6a7206aad8922d0874733ec272640d55b1c4922de8cfb3940066ea7205b12453d18c9f6db3a84816c4917057a2081f8b6753903196c4914f4276e3c802a73a6aad8922ee8342852a9c81fcd55b19493d0429181ada9c818eb6248bb9ff2c19aa7206aad8922910f3f5441bf0b0d206aad8ca49e7d3f04bb554e40d55b1245dcf8eb3b000a8c81aab6329279e9e5f4f8bc2903556c491773bea91554e40d55b1fcca49e76511aea9c81aab23d1245dceae7f3fb3a9c81aeb6248bb9d3fd4130d53903556c491df39923a1716e5536aad8922ee71262d8c6d3640d55b12453ce201d1f53903556c76248b39b523d4b0d206aad90a49177361f45e0036753902d89230e6bdc880a9d4240b6248b843cd7277815394c81aab2248bb9addc32ea72063ad8922e14f3579b36d4e8320632d8922de6a4c53ea9cca40d55b18893cce3983d8da9cc640d5248bb996310535b53902d8922e10f2fc6dae70640d55b1f89229e5dc512d903556c69248fc5dcba86e5f5391481aab6248bb973f65bb3753902d8923f14f2ca18b9d4e6d206a9e8922ee590fd99a9cde40b63b19493ca9e04a7539d3556c491f8bb9535019aa7206aad900491772a2d4a256a40d55b1d8922ee53a748600715aab63d1245dca63031553903556c8b248bb94bbd7daa73a6aad8922e0872929eae54e41066aad89229e51fca58a9c8220cf5b1245dca352cb000a9c818cb6248b39439d4e2a73d903556c6524f27a8064eb68d20632d8922ee4d7bc9ff161a40d55b19493c9ae0a91c2903556c49218bb934f2836b520632d8922e047264982e54e40df5b1245c0ce4b63ab2d054e40d55b19493c9582ef153903196c6c329279291db1f1b539037d6c49177249a5db5caa7206
  | 37 => 0x40854e4b206fad8922ef0c41e47a9c81aab4329245de14b06dd53903556c4915007c1d05d3ea7206aad8924014f838611a71767536aad8922ef02208b0c34de40b63f1245ddfdc9ccdc1a9c81aab6248bbbf5d04878337903556c491777eb9a1066ea7206aad8922eefc648a2bbd4e40d55b1245ddf5eaf454d903556c77248bbbdf7adf001536fb556c4914f7bbddb6f72a72067ad8922eef512587e0c81aab63d12453de920c515397c819eb6248bbbc94f18741206aad8d8491777925ed354e40c65b1245c0deef21526a9ca240d45b1245ddde0907800c0d4e40d5248a7bb500842a7206aae16c6524f75efcf454e40d5591d8922eeeb5ebbeb9481aab63292487dd5ee25f53903558cb6248afbab2cf46a73a903b96c49177755fc44ecea732902d8ca49eea882190054e40f25b1245ddd4a9f33c194c81aab6248a7ba6d028343539034d6c4917772ff3b775f93536aad8ca49ee51ad620058240d55b12453dc72c125a1a9c81aab6248bbb8a71e5401538eb556c6524f712930ff26a1206aad8922eee211e3af16cea7205b1245ddc329e0b208ab556c491f8bbb852e7c293206aad8922e037708c779e1aa7206aa98922eee0d7c19a9c8234d55b19493dc0d50ab53a4c81aab632927b7d79dd6a7206e3196c491776f8fd7c802a7206aad8923dede656cbf054e40d55b19493dba38d51b3a9c81aab6248d3b68a2bc2a7206aad8922d0476cff26a54e40c65b1505c1ded9cc404a9cea20d55b1245ddb1d7767dca9c818cb6248bbb5fec3ab9353903556c491576b7acf554daac65b124602eed60066ea9cbe40c65b1245dda26d96353a84de40b6248bbb3da4842a720862d892290976778009802a720862d89229eced19ada9cda40d53b1245dd991036200a9c818cb2248bbb31c2f9f6786a9c8138491776573422eb6a737902d8922eec97ef2cbd54e40d55b1245dd8fc00f5b3bcc81aab6248bbb1c09cd401536fad8922e14f62cb7f2d4e40d55b13c5212ec51dde80054e40d55b13c53d8701babd7a9c81aab62d927b09e21a36753902d8ee4917760f78f8002a7206aad8922debf5c941a9c81aab63292461d7e1a15b72aac81aab6248bbafc219baa7206aad8a04914f5f8370b606a7206a9247e29ebbd39550054e3ed55b1245dd76deaf800a9ce9aab6248efae86b3a2a720632d8922e15f5c91ee10036753902d0922eeb901363e16370d206a9245dd7185917539bc81aab8248bbae2a3b5ea7206a9e8922e0e75c44dcb54e40f25b1245c10eb6d5cdda9c81aad45b1245dd6cffef9b3a9c81aabe248bbad8dda638550903556c4917759ee28968240d55b1f8922eeb3bc59fa9c81aab63896c93d656d6db53903d9aab6248bbac663d1b0d53903556c49167571ae1fde640d55b1244215eac40261d9d4e40b6248d05dd57c02c7c2
  | 38 => 0x9ee66672b79903556c491484bdcb9ec5c01539d3556449177b95d0cc002f3206aad89229f71b6bddd9d4e40b6248b803ee0ff92f53903b96c491701bdbb337d6a7206aad8ce6524fb74adb3f0640d55b1245c0cf6dae29fd9d4e63205b12453ed8943a5c1c6c81aab6248bbdaa8370783206aad8ec4914fb53a721726a6d5632d89229f68771cfa9c818cb6248b847ed09cc2fc9b94818cb6248bbd9d2fc971153903556c6524fb263bdd54e40d55b1889202f6457882a9c81aab64519493ec5b266f53903556c49230a7d85682680153903557c4914fafb4dad75f1b53903556c65f5cc16e3a8481aab6499245deb67055560903556c491d8bbd6bbd53f3753902d8922e037ad66e4154e40d55b0fc5c10f5a748afaac81aab63a1245deafea68b86a9c818cb632927d5e4c102a7206aad8923f187abb15eed4e40f7632d8922ef5742619a9c81aab6311243beadccb9953a1481aab632927d5ac4f5f4353903556c49167ab2376ed4e40d55b124520cf53c62e1e2d4e40c65b1245dea70c8cfe3c0d4e40d5248bbd448e2fea72072b556c6524fa75e888f6ea7206aad8922ef4e771ceebf25aab63f1245de987f67784a8481aab6248bbd2eee433854d903556c49177a5a4ac50038320632d89229f499c98df1d8240d55b1245de930a8d753903b9aab6248efd2583cf741206aad8f449177a47195ad2640d55b1f8922ef48db1e3d9d4e40b64a1245de89bd4b553902d8fc4914887d0a0d4cea720632d8922e0f7a11ad2e8034753902d8922ef3f6809fa9c8218d55b1245de7eb32b3c9d9d4e40b6248bbcfc1fcbaa7206aad8a82e10f9e857eb56aa7206aad89229f3c1f86aa9c81aaba4e1245de7810517ada9c816c4917033ce82ba33435a903556c491779cde47b6b71b53902d8922ef39989fbe4d4d8cb6248b853e6e18511b3a84816c9c248bbcd55e3e6db53902d8922e10f99e5e09d4e40d55b2a0922ef328ea26a9ce640d55b19493e61739fb72a9c81aab631127cb8ddc46a7206a9d8922e0e796eaf6e54d8cb64e1245c08f2d7f8690052640c75b1245de5ab4caf609d481aab6248bbcb1dea7f0d53903556449177963359cd4e40d55b188922af2798d3cc6d4e40d55c1245de4d7a0ad53903196c49218bbc811d1e2a72072ad8ca491778f3d09f54e40c65b1245c07f1d178b4d8d4e40d35b1245de37643b1d7e2d25aab6248bbc685e6574353903556c491df8c6e7ce54e40d55b260922ef18a9024a9c81dcb6248ec5de2eba51d53903196c7632927c5be629b6353903556c491778b66cbdd4e41106aad8922df15da545e3c81aab6329245de2ac2a5b53903556c85248a7c52be28ea1206aad8922e00f8a28f0654e40d45b1245c06f1303b68a9c81dcd55b1245de253c6cdd7d9d4e82b6248bbc436f582a72067ad8922e06f87f4
  | 39 => 0x6c49177ea6a4b154e40d55b25c922efd475f6c0054e40d55a1245dfa754de54994c81aab6248bbf4b2adbaa7206aad8a849177e8c7f98686a7206aac8922efcf6e7acb9481aab6248fc53f9bf343353a34818cb6248bbf2a6ecd3c153904416c49177e41db85d4e40d55b1243a15fc7a7747e4d4e40d55b17493f8f2481753903556c491a0bbf14e50000153903396c49177e250bf7ecea7206aad8c449fc39460da9c81aab5329245df850dc299ba9c816c7e248bbf080a51aa7206ab3d6c4914fe0e844600295206aad8922efc06dda5c34818cb63f1245df7fc3bba009034d6c491f8bbef3e27df035390354922e037dde0b0b70640d5632d8922efbb547f9e4c81aab63f12453f739143bb3a9c816c93248bbee1f6ddea72072ad8923f177db997c8d4daac65b2b4922efb7313b9d9d4240b6329245df661de3b60903556c491701beca0cf92a720863556c49167d916ec1582a7206aad8ca49fb1e635200716a6d55b12453f625a091b3b954e40b632927eb74a8b2a7207eb556c49177d5e6b4c726db206aad8922efab5474aa9c81aab63e1245df5671cf1c1c3481aab6248a7eac2e2d783206aad94a4914fd54b2a854e65206aad8b649faa38e8ba9cde40b63f12453f546762f4d903556c4917007ea51b9d76784a9c816c49177d45dc676cea7205b298922efa809654d9e1a40b6389245df4f6e2c150903556c4917057e9d62dcea7206aad9086524fd27c18770b37205b1247e2efa3f03e6c454e40d5248b819f420223d79903196c4917057e7f28d9aa7206aad89230047cfccf7454e40d55b2b4ca49f9d5fc2ba9c81aab6248a82bf39c839d53904316c491701be738f502a7206aad94849177cd58e955b6a737902d8922ef99f309aa9c818eb6248b843f309fdf800a9c81aab6240bbe4f14ea36753902d8c449177c926f38e370d5390318922ef9236aaaa9d05fcd55b1245df224c9ff539033d6c49170a7e44672eaa7419037d6c49177c8630a4d4e40d76aad8922ef8f841a6a9d4240c65b1245df197781753903556cb2248abe31ccaa77953903556c49177c602301481aab63f16c923ff89f363dd9d4e40b6248b813f1267a75ada9c818cb6248bbe202718ea7206aad89230097c3c8533002a7206aad89230f875aa04a4c81aab6361245df08e41c169a9c81aab632927e07a24b38b536aad8923f14fc0d37ced4e410c5b1245c2cf7f7b991d9d4e83205b12453ef7d2da353903516c7e248bbdef7636f8f53903556c49187bcd85c7d4e41136aad89229f799399aa9c81aabe248a411eefad127c9a6c81aab6248bbddece3a2a728904316c49177bb010c677aa7206aad8ca49f75f2b97a9c81eecf5b1245deeb1f2799e903556c4917077dd353b8b93537eb556c49177b9de93ad4e40d55b204922ef7352fe0a9c81aab6248d81
  | 40 => 0x1ffedf43b53a0b558c9c248bbffd3532ea7379031d6c49177ff72a7a61a40c65b1b0922effd63fe4f154e40d55b1245dffa1afada1a9c818cb632927fed5241767539fc816c49177fb3560554daab64e1949230ff41a47ad9d4e40b6591245dfdb08c7b53903556c5024887fb21a2bb1b60a9c81aa49177f43dace802a72072ad8922efe8266910054e40c25b1245dfd01b001b3a8481aab632927f9f5a5d2a74190355386524ff3e16c8e1aa7206aa70922efe7a4d46c2d4e40d55b19493fceff5cb206aad8fc65248fff942f6a6a7206aad92c49177f1fddfcf5f92d55b1e8922efdf4f7fda9c81dcb63292419fbd835a3ddd9d4e40b6248bbf799f38293206aad8f449177ef073350038f206aad8922efddcaa12a9c81aab63b9245dfb8de3e35390441aab6248c3f70f8ea6a7206aab4922e067ed1d75c54e8337901d8922efd820304e754e40d55b1245dfb02eab953903b96c7e248bbf5c310ff67539b481
  | _ => 0
def tn6 : Nat := 3479
def tb6 : Nat := 95
def tc6 : Nat := 63
def tw5 : Nat → Nat
  | 0 => 0x6248ec2d6c4d436753902d8c6490ad8aee8a6c81aab6248a82abe4ba2a6d55b1a492300aaf8659a4b556c49148202aae8969aab63892488290aa5d78fa9c81d0b6248b82a5400b32753902d8922e0a611aa3a9c81beb62d92428879ffea72063ad892340a0bf330ca54e40b62d924281195e719206a9f8922e09c80b34f054e4093248b026d1d71793b3a9c816c6209a18981f1bf9aab6248b826526e538b46632d8922e09868368a9b557c9c248a424fc570e9f206aad8ca490923dd09e4b516c71248a424799d16a72069ad4922e0916f9d1d9d8274b6248b823b94422d353902d8922c08e93fb6cf4ba40c6248b82397fbdec1206aa70922908dd6f8fe2e6d6c7e248b8237230d73d206aad8922908ce21d1bcc818eb6248b822f21cdea7206aad4922e08a26a7ad6d4e8d205b1942266efd3bb53902d8922908864c8ea9c81aa9c248f421f2967383206aad8c449087679d7e2e06a6d532924207681e392fe6aad8922d07f654e3d9d4240b6248b81ee0834ea72063af8922e07972374c0dca40d52d9241e4ff876a7205b19c922c0758a909a9c81aab2248c01d437ebb6753902d8922a07389fe3d6e7a40b6248b81bcb18fb85b3a9c816c6206e2b5a7a9c8216b6248ac1b26e7cb03206aa50922e06b757a9a9b196c49180301a4a78531b53632d89230065bb0a8a84816c4910854192d1c46a73a6aa70923b06079ea4cde06407a248b816e5a39ea72072ad8922c05aa7fa2cf481a4b6248b8154f33035b53902d8c4490532eca2a4c819eb6248b8149dbe82a6df5b1e892290507bb80a34816c491707411ee66caa7296fad89229044ecf93d9d4e34b632924107ddd6f93c2632d8922903ef039cad481cab6248b80f7fea9bc5b3a9c816c6203d1d1efe160640d3248b80f16b1fea720692d8c44903aeb1f3a9c81aaa6240b80e2a31b71b5390354ca46038760e0a7c81aab62d9240df36c67195390354ca49036ff1e1e160640d5248b80db739873353902d8ca4903524c70a9c75beb6248b80d27b3a29320632d8922e03405e7aa9c81aab6308b00bffb7e7032069ad8922e02fa01c0a9cde40b4329240bb0d69b5b53902d8ca2902e32e0ea9ce9aa9c248b80b5da9ff034d90318922e02bec4f4e2e06a6d52d9240a595fbfc1539024c922e0288ebd1e0c7daab6248a40a09bfd2f320862d8ca490255e52fe2e6ea6b63292408e1a51f67538ead8922901efcea5a9c81cab6248ec06de5c32932063ac8922e01ad8e0dc34de4074248b806a5c51b93b1902d8922e019db94ed9d9ea7205b1940621855aab20813556c4901806c74a8481aab6248a804d998c36753902d8c4540120630da84816c491707402bde1d2a7206aad0923b0092c875c0d4e40c7248b801ce30af67528f2d8922e005d2649f160640d5248b800d4e90aa6d55b2c89230
  | 1 => 0x53902c8922a160ac106d9d4e40b631054580fc4f6a71a6aad8ca4915d3f575d6d4e40b63288455d411db9320692d8922d15536819e0c81cab6248a4552886b737539d2d8922e1503e2b5a9c8182b6248b853416bf73d206aad8a82e14b05fe1a9c81a8b6248b45291fcff9f20692d8922e1470322ad6d1a40c65b19450654246a7206aa70902e140c89e7d254240b6248b84fb62bc6a71d6aad8922913ce3b18b04818cb6248ec4f14fa2b8b726aad8b64913bd91d9c2c818cb6248b84e03952e40d35b124862e135cafa4c6481aa7a248b84cc06c33035290354922e131f467ce0c819cb6248a44bf9ca076798902d8922e12f7d508e2b556c94248b84bb6f2a703539033c922e12ecaf5da9c958cb6248c04bae1f6aa7206aad8c45412a71d86a24818cb6248b849a9b812a72085ad89229124f21cfb04819eb6248b849267a7f5b538ead8922e1235b9bae2e6d6c7a248b848a62e1a9320632c8922e1228add5a9479aab6248b847aaadabc1508f2d8922e119437a60054e36b6248b845ffef1693206aad8922d116ab90aa9cf240d5248b8456d9a276753902d92662114e9757d9d3640b6248b84412f3bf035390318922e10e04a6aa9ce9a8b6248b8422762470d536fad892291083d8e7e0ece40b63292441988856c120632d8922e102113b1a9bedaab6248c040633e1aa7206fad8ca490fffed05e2f09a6b6248b83ff53ee2a71e632d8922e0fc3a813ca54e40b6329243ed63806a73f9019c922e0f9e0cf7e2f09aab6248b83e51faaea720872d8921d0f80e2f4e4c81aab5329243de176cf8f20632d8ca490f445934e2ee1aab6248b83ce0a2cf3550902d8922e0f294a44a9cba40d5248b83ca020a36750902d8922c0f1f2b0d902d8fc491f8b03bf810df8b816a9f8922e0eded6b5a9c818cb4329243b2d709ad3539b480922e0e6ae3606aad914491f8a439994a6ea720632d89e2e0e5219a6d6d4e40c65b1883837c24aa720742d8923b0e0d1463a9c81f0b632924373cac2f6753902d892270db0f72e903496c491f8a436bf993a933a6aad8922e0d9f27fca9c5daab632924362c74d2a3206aad892290d71093ba9cda4067248b835bec50ea72e9044092290d675440a9c81cab2248b83582bd26a72075ad8922e0d5b525dd9d6640b6248b8353b615f037290354ca490d0f8664cdd4a40b6248b8336921276753902d8c4010ccd1893cbd4e40b6248b833038e2f8b5363ad8922e0cb789a3a9d05aa9c31124322d057fc5c56aad8922e0c89d8a9a9c8188b6248b8320df8fb838d903556c620c8057daa9b7d6c76248a4317421e38b536aad8bc490c24a03aa9c81aab5248ec2fa7b4d2a6d55b27092300be730e2d6d4640b6248b82f76b55b6746902d8922e0b9124f9a9cda40c2248b82dc795135b46902d8ca490b5e6de6d9d4240b
  | 2 => 0x6bba9d05f0b6248b87bbc23eea6d54e124601c1eb00bddcce1a40b6248b87a70c3cac1206aad8922d1e6d4f52ad481aab6248a8795bf7e6a1206fad892291e52efb00054dbeb6311247916205b6778902d8922e1e34347eb04e9aab6248ec78ba8ebb82c65b12452081dda143ba4c81aab6248c077442bd6a720813656c491dcf658ba84816c49170b07710a8ef0d206aa9492291db5314a006cea1205b18876b04e7c0198902d892291d92cf00a3481aab6248b876458d1eb520632f8922e1d820174a9c81a4b63292475b1be6ea720862d89e291d6518bca8c816c4917084754f0d12a6c64e1245c101d4cb3f5e3c7daab63292474e60e8ea720862d8922d1d370b1ee4b556c71248c074cb60178b53632d8922e1d138f90a8481aab6248ec7440d3eaa7206aad8c6491ca5f9deb0481dcb6248a472412bdb83536fad892291c8f84eca4ce9aab2248b8720516bb83206aad8b6491c7cdc33a9c819eb6248d071c4d97f47205b1c4922e1c44318aa7c81aa652487070a6669b5b539bc816c651c25215ba9cf58cb6248c0707545faa6d55b28492301bf8052fc0c81aa69248b86fae35c33781a9c8092291bcce6d5d054d8cb6248c06dfc3f078320882d8921d1b7a8438a9cba407e248b86daad95703539d354922e1b291605bcc819eb6248b86c202d6a3ed55b194923f1affc407a9d058cb6248c06bebbf830d2083b5492151aecfe90d4d4e40b6248a46b8c696ea7206aad892371adb5d22d0d4dbeb6248a46b306deec13a6aad8922e1ac31b84903554a49230b86a4f71e6a720632d892341a733e6ca9c81dcb6248b469b5976367536fad892301a53fe7ba9c818cb532924691c9422a72066ad892151a39f366c6e1a40d3248b868caa70b29205b1b0922e1a1339a2c0c820ed5248b8684c541ea72067af8922e1a0d569ba8481a6b6248b8682d07e2a73a772d8923b19fb18cca9c81aab62a05466b2b907adb3a9ad8922e19ab768da8481aab6248b865f3cdb78b726aad8ca4919696e2ca9cea18b6248b8659f859aa72069ad8922a19586cd2d6d4e40b62d9246500592ef320632d8922e192cf6c3d9dc640b6248b86468dc933753902d8922d190874aba84816c652488464180562a7206aad8922a189a3946a9c818eb6311246251e987af5363ad8923018564e62e2e05aa7a248b860a85536a720632f8922e179c7a21d6d4e40c75b1945e2a965ea7206aad8b249178927ceebd41beb6248b85cf890fb03206a9c49229172d66aaa9c81e2b6248b85b8eca67af536fad8922a16d5f381d9d4240b2248b85a8ca3d6a73a772d8922e1694683ac3481a6b6329245a0da3aaa7206a2d8923d165afd89a9cba40d5248b05945df5b8b2069ad8922e164ba60bd9d4e40b62e924592cc9cf29205b1f8922e16428fd5a9b1964491702058c1f93367
  | 3 => 0xa3d9e7baa7206aad89e3028e9b453a9c81e4be248b8a326e7daa7206aad8923328b78509d9d4e40b632988a2c71893afb3a9ad8ca30289a74d6d048188b6248b8a22c54aea1206aac8922e2888872ce4bf988b6248b8a1d145a38ec65b124602e286832bba9c7daab6248d0a19cadeeb1206aad8922e2846334bbcc8218b6248a4a0ebb52ab4fd6aad8922e282854bda9c7daab532924a09881178ad55b1a4922e2819a886e2e6ea6b6248a4a039ba6f5b53903196c65280a26a5a9b196c71248c0a0031ed6a7206aad8ba4927e59ff6a9c81aab2248a89ea44482f3206aad89e292794ecaaad3558cb6248a49e4cd1b392d55b1b0922927762528bcc81aab6248b49d4fdc42a6df4e1245c0c27259a1ca9c816c74248b09c63c8baa720722d8922e26dfe3bfa9cea5ed5248b89b355b8aa720772d8923026bdbd97cd54e40b6248b89ab674336753902d8922c266bd204a6c81aab6248ec998d8d4240d55b1f8ae492660242aa9c81aabe248b4990552e38b076aad8922e262a5a36c6d4e40d5248d8988fed32a72073ad8922e25f4fcbbe0cba40d5248a496c95be6a728632d892292582c793a9ce9dcb2248b895f149db9353632d8c44925744f9acdd4e40b6248c0954c8932a6fe6fad8922e253a291fa9c81d09c248b893fc646b8320632d8922d24f9d5dfa9ce9aab6248d0938cdf07675a902d8922e24b67a27a9cd240b4248b892ce50af31206aad8922e24872863ad3196c49170a4915712b393536aac8922a2452bc50a7c69aab6248b890d40c1f03208ab54922e23efba13a9c8220b6248ac8fa2fdca932072ad8922e23c78679a9c756c49170848eeaf3b6a337902d8922e23a60fb1bcce9aab6248b88e26c93ea6df5b270ca49236c3f54e2b556c71248a48d96643e9b2069ad8922e23558b20e0c8188b6248a48ceecfb35b53902d8ca0c2316fa57d6e36a7205b1948c0ee4069b206aad8922e22e402cad9d4e40b6248ec8b2f740ea6d559194923022900eb3a9ce9aabe248b888e3ea4783206aad8ca4922166ceda9c81a8b6240b88845e716a7216aad8923021d2dafe903556c71240b885b8e93fc753632d89229215b7c30d9d4e40b6248f88429e15ea7206a2d8923020dd29d2a8481aab6248b083030622a72e90318ca4920b533d8d9d4e40b64e1888294531fafb3a9d056c6520a2ec34bb481aab6248b881fdb49f8b496aad892291ffb2a73ad4818cb6248d07fa09486a734902d892301faa1719a9ce98cb6248a47e8df27b29205b1e8922e1f8839aee0c81aab5248a47e1132d6a7206aad892271f7be9c7d9d4e40b6248b87d87ee1ea72e901b0922e1f5e18dca84de40b6329247ceb2f33035390354922d1f1bd7bfe2d4d9eb6248b87c669667c3206aad8ca491f107407acc81aab6248b87c4086d75b53902d8ca491efc5
  | 4 => 0x94924332568e3ba9c818eb632924c932de4f93536fad89229324a8f53d9d4d6c8a248a4c8ebb0236753902d8c43f3233bb57d854e40b632924c887b56f8b4963ad8922e3219d1df0060640d3248b8c7a0853767539024c922c31e3579fa6c81aab2248b8c72ca17377206aad8922931c1b83aa9c81e29c248b8c68e3de7035390394922e3192eb7fa9c81a6b6248b8c5a60546a73a6aaf4922e31377a85a9ce9dc9c248b8c4d6a26f5b46902d8922931310b71a9c81aab6248b8c44c53671b6090354ca493104f49fb0481cab6248b8c3e5b317495a902d8922e309c2242a9c79cab6248b8c1acdc43859bc0c80922e3063def9a9cba40d52a0a4c18c78778b156aad8922e30127764a6cda40d5248b8bfeaa702f1206aad8922e2fbbad7b903556c7a2b924be7e478aa320632d8922e2f8b080ce154dbeb6248a4bd3c78a001536aac892302f38e268c0d2a40d5248b8bca919128d20632d8ca492f294874bac81aab6248b8bc67dee70320699247e2e2f0ebcb2ebd4dbeb6248b8bc0b646a9f206aad892292edbfa04c0c81aa7e2d924b987c47ea720862d0922e2e5b8865d9d4e40b2248b8b936e4b30b206aad892302e3a3d2ee2e06a6d5248a4b80de862a6c65b19c92302df0387fa9c816c82248b0b68af86ea7206aaccca492d130662c6d4e40c65b188b40a94eaa736901d0922e2cf3e90ba9c819ab632924b306ab5ae3206aad8923e2cb1e97ed9d2640b6248a8b29f733ea7206aad8ca542ca0d8d8c0d4e40d5240b8b27b6562a72063ad8b6492c438129a9c821cb6248b0b0cc461f6753902d8c4412c2bb69da9cba4076248b8b08a1e0aa6df6aad892302c023dfeb0481aab6240b8afd698bea71f622d8ca492bd586a9a9c816c7e2489cae6eafa2a720772d0922e2b9af816a9b197c9c248b8ae53910b03539035492302b921ecbd254e40b6248b8ae0856bf8ed5632d892302b68e6e2e2d4daab6248b4ad873fafad536aad8922e2b42edd1a84818cb632924ac6b19eaa74163ad8922a2afa73a5b04818c9c248b8abd925a2c1206aad892302af52d7aa9c819eb631124abc4038f3d20632d8922e2ae2186db8c81aab6248b8ab1286068720632d8922e2a65c297a9c81aab631154a9536a02a7206fad8922b2a356c46a6c81aab6248b0a8bf9e2763205b1247e2e2a1d2aaaa9cde3ab6248b8a791583f6753902d8923929d6087ca9c81d4b6248b8a6e8d51f115390354ca0c29abba19b04e9aab2248b8a64e7066a720862d8923029848bdec354daaad248a4a585bbbaa7205b1f8c64929409e70c654e40d5248a4a4e7f486a74163270922d293191b8ccd4e40b6248a4a46f2736a72049924421529184dc0cdd2a40b6248b8a4530ceea6df5b124602e290c2dc0a9c818cb631124a4243412a71a6a994921c29066edbebd4d8cb6248c
  | 5 => 0xc69aab6248a4ee718dbaa7416fa70922e3b9977b9a9c81aab6248e4ee32ebd2a741632d8922a3b7a984ae4ecdfcb6248b8ede569c767539d2d8ca493b6ef8b1d6daaa7205b0b8edad04e2a720882d8a82e3b4812cfe2b4d6c491f8b8ece718d2c1206aad4922e3b32af03a9c81cab6248d0ecb7cc6af320862d892213b19d9b1d6d4daab6248c0ec48baeb6781a8480922e3b0a151ae2b556c7e2d924ebf3320aa72e90318922b3afa5cc5d9d4dbeb6248a8eb5cbf7b93496aad8922a3a8bdfd0e3c81aab6248d0ea22b6e76753904416c623a828045d9d4e829c248a4e9fd0e47195390354bc493a511160b0481aaa3248b8e905ba27ad536aac8922e3a12a153a9c816c7631924e82b060f67508f2d8922e3a00726ead481aab6248ece7cea15ea6df5b24c922939df73e0d9d7a40b6248b8e77ba356f32072ad8922e398684f3a6b556cad248a4e56566e2a7369023c922e39571cda9034d6c49230b8e54a63b30320631c4922e394d4835a4b556c65248c0e530b2bf5b53902d8922b3932aff1a9c81aab62a048e49c3f033d206aad8922d39172b77eed4e40b6278a4e33bcfbb8b536aad8902e38c8e7d7a9c81cabe248b8e3127b12a72069ad8922c38c43ef0c3481a4b6248b8e18afadaa7206aad8922c38578beab254e40c65b194e15d1cf3932069ad8ca4938563dcfe4d9daab6248a4e1450c635ba0a9c816c653845adcfd1dca40b6248b8e0d110bf03206a9e8b649380c156ad6d4d6c49180b8e01d64de40d55a994923f37fcc854a9bddaab6248c0df1a64a2a71c6aad8922e37c2ff58e2d4daab6248c0deeae0c2a72e90350922e379371e2a9b7d6c62248a4de10812b5b53a0c816c653777c656a9cc98cb6248c0dd85fd9f83206fad8922e3735df8ac354e4076248b0dc76aadea7207eb556c61371898e2a9b7d6cad248b8dbe8e5e6b52069ad8922e36f9ee3be2d4daab62e124dbd6cdf36750902d8c42936e08402a9c7daab631124db4a54d36753902d8c41b36be5f2ed9d4e40b631020da6165aeb5206aad8922e36479c3ee0ece40b6248a4d82353229b206a9245c1c3601ff9fa9c758cb6248b8d7fad6e767535b2b4922935dc92dda9c81beb6248a4d61dadab2953902d8922935728a17a9b7d6c4914804d581b42ec13a6aa70922e3542582bd9d4e40b631048d4eb18b801b3a9c816c6234fb0482a9c81a6b6248ecd2ab123fc1538f24c922e349b3045a6c818cb632924d26491d2a7206aad8923b3493aee7c0c81aa7e32924d1aa12771b8590354ca4933d0d7baa9c81f0b6248a4cf40f67af3206aad8923033c63136a9c81aabe240b8ce4ee47f11536fad8922e33722726a9ce9aab631124ccfafca36752902d8ca4933129baec0dca40d5248a4cc42776aa7206aad8923e32ba3ca0a9c81aabe248c0ca2b4b0e3ed55b1
  | 6 => 0x85efad536aa70922e45d0895a00525aab6248c116f60585aab6389247e30458acb1eebeb6a7205b195160b2ab2a7206aad8c44445812836cf481aab6248c11602d00b8ac65b1c4922e457c2926b0481aaa5248b915dfe026b5206aac8922e457669fdb8c81aa9c248b9148770cea137902d892294511492debd69aab6248a513cf834aa5206aad8ca4944e09eceee6cea7205b1891373ce5f6749902d8922e44d3e50cd6d4e40b6248a5132ac5578320692d8922e44b5de67f054240b63292512cfe2aaa7205b1f8922c44b1826fa9c819eb632925128539136750902d89234448e82e8d6d4e40b63899511a9c4bb6781a6c80922e44625f45e2b556c7a2d925116879cf9b206aad892364441e555a9c818cb630125105403deb4d55b1c492294413ba6abcc81aab5248b90ffec3f6a6d55b228922943de9e15b954d8cb6248c10ead693b67538ead0922e439d42f7a9c81aa93248b10e2b798faf53903556c634378c312a9c81aab2248ed0d392bab7db3902d892294345c4cba9c81a4b6248a50c500c22a720662d8922e42c882b5a9c818cb6329250afb37170d20872d8922142b9e6cee2f0b02d5248b90a9ad35f1b4d9d354922e4293e1d5e2d258cb6248b90a2575c39b206aad89229423ce479a8481a8b6248b908de1c636750902f8922e421e3201a9cde40933292507418696a7206fad8a82e41b04fafa9c6d6c50248b9065dbd12a7206a2d8922a41815f31f06b6a7205b1950510270b93ada9ad8922941362cd9a9c818eb23292503b7389b67539037d6c6240c1c9fde2b556c7e3292502d9f9f36753902d8a8294099fcfdad481cab6248d1023dfac2a720499245c2c4082eefda9d05aab2248a501cbab7f9399902d8922e40728a1da9c81a6b2248b90042a83ea7206aac8922e3fe397abd9d4e3cb62489cff81d992a31d6aad8ca493fd89ee9c34818ca5248b8fe43469f5b53902d8ca303f40b6c4e2dc9aab6248a4fc7b9677678da9ce8922e3ef9cd8ca9c819eb62d924fbaf90ef11536aad8ca303ee7b74dd9d4e3eb632924fb30e00aa1205b12452213ea302d4a9b7d6c4914854fa44d7e30b206aad4922e3e670b28a4c81aab6248a8f91fb3d401c569ad8922e3e3035d1ad481cabe248b8f8319cfea73f6fad892293e02a1a5c454e83206a994f7e6379b832081b556c493dee5b50ebd4dbeb2248b8f7afe44b03206a9e8ca493dd1aa8fe2d4dcab6248b8f72832c2b5206aad8922c3dc4020be4b556c71248a8f7012043858c90354922e3da7526eb9481aab6240b8f687005f0d20813556c493d48ec91d9d4640b4248b8f48c5a32c120742d8922e3d10cdd2a9c818cb62d924f265489b8bc2cdad8922e3c8e6abda9c81aa94248b0f21ae43aa7205b1d892273c75058be0c81aab6248acf160ae470d2069ad892293bc7b494a9
  | 7 => 0xe50c7b3d4d6d4e40b62a0b9430b66efad496aad8922e509ede63a9c8218b62489d427363dea71f6aad8ca49509235a1a9c81a8b62e92542489bcaa71d6aad892305071dd64d9d4e40b432925413ac7738b81a9b18922e504ea3b2903556c712e925412893076753a84816c6250410716cc54e40b6248a54000d3ab83b3902d8c42e4ffefe30cdd3640b6248b93fe5652b6753902d89e2e4f8a20a0903556a652490d3e032596cd53903196c654f74f035f054e3ab6248b93bf838eea3206aad0922e4e7b4860d9d4e40b6310a5398118dea6d563ad892304e40be3da9c816ca3248b139018ac6b4fb6aad8922e4e2ac6a8a9c8218b631925368e1eb3412069ad8922e4d919a02e4bf9a6b6248b9351aa71a93206aac8922a4d2fb9f4e4bf9aab6248b934b9f06ea73a6aad8ca494d1d1907d9d4d8cb6248c1331d4193035090354922e4caf7e6fa9b7daab6248a93268ef2b8f20692d892304c37a1efa9d05aa9c248a530c4aeeea7206aad89e1d4c21db2fc0d4e40d5248a92eff8cb6a11e6aad8922e4ba0b3c7d2c81aab6248b92e6402330d53632b4922e4b9526eda6c81a8b6248b92e52562abd206aad8922e4b834055b0481aab6248a92de8613b6753902d8c41e4b55131ec654e40c6248b92d4a07c2a6c75b124602e4b2b327aa9c81aab0248b92c6583e7bf53902d892394ac6083ba848218b6248b92a4ed6775b53a0a70922e4a8e142fcdd1a40b6248b92a1f596f5b53902d8ce654a2fb935a8c81aab6248c128824c1aa720862d8922a4a1a1428e2b556c7a329252832b3efbb53902d0922e4a07150ae165240b6248b927d002c2a6d55b21c922949cd7eebe0c81aab6248d926ac012aa72072ad8c44949a1ba28a9b7d6c49170a9260dc36ea7206aad89e2a4966fef7ad3556c8a248a52535d69aa6df5b2709229492067f2b04e9dcb6248b9244a09e3c151902d8922e49043117e3c81aab63112523f9c8cbafc76aad89230489b6ff9a9c816c6c248b121aaa866a7206aad0c449485e9df6e0c81a6b6248a520fc810b6350902d8922e48362687c34819ab6248b920bf42beb520632d8ca49481b513aa9c81e6d55b1252008a7f38ed55b1c4923047ffc304a8481dcb6248b91ff2f7a383206aad8922947eab1ada9c816c7e248e51f8a9fdbbf53902d8922c47c8e8cca2c81aab6248b91ecf5d8ea6d55b2b492294776deada9c819cb6311251ddb1ce2a73a6aad8b649475a4dcfa9c81dcb6248a91d097552a7206aac8922c474049d0e2ecea0b6248b91c92234783206aad8ae49471f78d2a9b196c49180091b814b3f1b53a0b18922946b2ba1dd9d4dc2b6248a51a9aeef33750902d8922e468484dfa9cba40c6248a51963465b83ad902d8922e464d731800541beb6248a5191c9cc6a6c65b124601d46014687cdd4e40b6248a917d8
  | 8 => 0xb6248b96a771cef71206aad892295a871df2e4c81a4b6248b9697bce729b20632d892295a57723ec0c81aa7e248a5693253b2a72e90354c4495a1f45e7e1481aab62b925687196a2a5206fad8922e59fa2e44a4c81aab6248ed6709e576a7206a2d8922e59bd1bfcd9d4e40be248b9667cf873832063ad8922e5991f674cf48188b6248b9662c87ef195390354922d59858d01a9c8208b6248b16584327aa6c65f1245c29595f00ddc0db640d5248b9640be7ff4753902d8ca495902827fd9d4a40b6248a563d5adeb8b506aad8922e58c209acd9d4e3cb6248b16280989ea734902d8922e589be412a9c816c76248e5619f6f1ea6e16aad89229584ff645e2d4daab6248a96069464aa72063ad8922957fd417aa9c8204b6248855fddfabb6153902d8922957eb172da9b556cae248a55ede602e932063ad8ca4957b69e36a9c819e65248715d34d1a3afc969ad8922e57045a2fa4d05aab6248a55bcfd53e932069ad8922e56dc5c86e0c81aab2248a55b5b60c31b6090354922956a0d229a9c75cab6248b95a48550693206aad8922e567725c7c6d4e40d5248f559892d6ec753903196c2e56566feea8481aab6248d1587e4b63034d90354922e55aaceb9a9c81aab6248c55594ac3ea7205b1d8922c556141c7d9d8240b6248ed5581efe2a71d6aad0922e55509888d9e1640b6248b9549c4173037290318922e551825a1a6c79aab6248b9540db2537d206aad8922954ee099ba34818cb6248a553543abaa720632f89234548a7648e4d4d8eb6248a552285ffabb206aad8922e546fc682ebd25beb6248b9518c83daa720813356c49545d348bbcc81aab6248a950f0812b1b539d354923b543a2435d9d1240b6248b950792abe9b20862d8922e541dc95ba9cda40a3248b94ff08a675b53994816c6553f08cb0e0c81aab62a0b94fb2a30aa1206aaf8922e53dfd1dfa9c81aab5311254efb182f037690354922e53bc9235d9d2640b2248b94ebeafa3acd55b1c4922e53910612a9c65aab6248b94e287a270d206aa88922e538821bba9c81e4b6329254dce1966e3206a2d8922e5347338da9c81aabe248a94c667e2f6750902d8c449530df931e0ece40d55b1894c01360a9f2067ad8922e52b7ac62a9c819ab6248a54a5f0e7b6781a9c80922e52863bdfa9b196c622482149e14e9ea72e90318a82e526ba026a9c81aab62a0a54895bcc6a74163ac8922e51f928c4d9d8240b6248b94717ce838398902d8922e51acb1c8a8481fab6248b946a0854ea720632c8ca495198b955a9c79aab62489d4641599f67538f2d8922e51580578a6c81dcb6248b9453f1b5ea6df5b194922951174dc8a7c818cb6248b9442d918b8fb3902d8ca495106b128a84818cb6248a543fae416a71f69ad8ca4950e0756da9ce9e0b6248b943501d1f1b539d354922
  | 9 => 0x3539034c922e64aa963cd6d1a40b6328b992a7ef82a6c65b12460066481acc7e4c821cb62488591339523035390354922e64102a7cb0481a6b6248b99038816aa72063ad8a82e63b33072a9c8214b6248b18ebef1a703206a9e8922963ae4a6eb0481aab6248b98e4e7a6b375a902d8922e6367553fa9c81cab6329258d8818cea720612d8ca4963457811a9c79aab6248b98c83be1ea7106fad892296308926fa9cd240b6248e58bb5c3aea720772d8923b62cb8374d6d4e40b6328758b0218338f206aad8ca496297dc9be160640d52d9258a5d8eaea741632c8922e625700f1a9ce9beb6248b98936b7bb8b4d6aad8922e624b9d1fa9c8218b6248b988af8cdb1b86a9c81aa626226ff0ea9c81aab4329258828a72b1b5390354902e6205057cd9d4dbeb2248b986b9ebd2a7206aad89e2e619a41ffd6d4e40d55b1898651a68f3753902d8923b618e3122d9d6a40b6248d1858c20bf6753902d8c42161552b72e2dc98cb6248b98516a2376753902d89429613d1dc8d9d4e74b6248a584ccce8aa720672d8ca4960fca82ea5481aab63292583d0b28aa7206a2d8922c60ddbd7f9034d6c65248fd818be9635b72a9c816c65602eeeb2a9c818cb6248e1803dc5ab67508ead8922e5fd1d96ca9cd240b6248b17f3a1fdaa720762d8922e5fc528fca9c699eb6248b97f12d49b6353902d8922e5faeb262a6c81aab6248d17e2a117f47205b1f8922e5f8557e8a9c81dcb6248b97d927c679320813556c495f62981fa9cda4104248b97d5a83f2a6df5b12452085f29c757ad481a8b6248b97c91a7db675a902f8922e5ed23ab1a9b558cb6248c17b177ad38bb3a9ad8922e5ebcda1aa9c816c7e2a0a57a31f6e35b53902d8c42e5e7da9c2eb606a6d5248b979927a7aa7206aad8ca485e52e5aba9cde41025b12578b142833753902d8922e5e1b0a93e4c81a6b6248a5777c3ba3ad606aad8922e5ddc2942a9c698cb6248b9776a67e6a6df5b12452125dda2223a9d058e9c248b9774c1ff001536fad892295dc3c886a4c81aab6248b176be8172a72072ad8b6495d86baf3a9cfe4076248b97513acda9b206aaf8922e5d4048ca6aad8e249218c174aa4982a7206a2d8923b5d14d185a9bf5aabe248b9741236bea720632d8922b5cdcc3ede2d19aab6248b9732b6aa367538f24c922e5c817d2da9c8214b6248b971bb4396a6d5632f892295c31680fcf4ba40d5248b970a08cdaa7206aad8922f5c26e328d9d4e40b6248d170386ae6a73a6aac8ca495c083f2aa9cd240b6248ed6fccdceeaf206aad8922e5be7052ad9d4e40b5329256f11d9aaa6c65b124602e5ba20bc6a9c81a8b6248f96e6be6869ac65b2b4922e5b42362da9cda4076248b96c98227240d35b16c923f5ad4102ba9c816c80248b16b4cb75aa6df5b1247e295ad31cfad9de640
  | 10 => 0x2160a9c821893248b9b5c62fdc0153903556c616d51d00fa9c81aabe248f9b42fbcfb3753902c8922e6cea1eb2bcc81a6b6248b9b357d2036750902d8ca496c8d7a54d9d82409c248b9b220fa92f3206aad8922e6c840792d9e7a40b6248b9b08c6c8ae5206aad8ba496c20ba5aa9c8204cf5b125afe8c943832067ad8922e6bdf1673c347daab6248b9af5076d2a72069af8922e6ba7751ba7c81aab6248c1adfa6237035390354922c6b766dc7a84816c55248b9adc8f69aa7206aaf8922e6b2374a5a9b196c7e248c1ab7ff6cec1206aad8922c6adc13b8e2e92a6b6248b9aade90a6a5206aad892296a9f346fd9d4e40b631125aa65d62bafb3a9ad892306a837784e0d058cb6248a5a9e686fbc150902d892296a772b56a9c79aab6248b1a9d5171aa72067ad892296a6dd335c2c81aab6248eda9741c3ea720632d892366a37baa0a9c8204c65b125a8c5b71b03203f1245c216a113296e0c818cb6248b9a7e41627932066ad8922e69f11955e0ecdbeb6248a5a77317e28d36902d8922e69d58284eed4e40b631925a7213046a6c65b2b4922e69b43342c0d6a40d5248b9a685d52b67ada9c816c65699d2d54d9d4d6c71248c1a5f54192a720862d8922c6913b7d7d6d4a40b6248b9a3e5848b33205b1247e2e68e44345006cea6df5b189a38b3a2b47205b1e8922e68cea339ad481cab632925a311e78aa73190430922968abcf91dad4240b6248b9a2885feea7206a2c8922e689a123cdbeb6a7205b195a2311832a720632d89229684f917ee160640d532925a107ba475b53902d8aa2e6839f24ba84fe40b6248b9a0a632169320632d8ca49682757b7a9cc640d5278a59f87d562a7379024c922967c2cdaba9ce9aa9c329259ee2b18367539bc816c6267b85a83d6d1a40d55b1959ed3f92f035390354923b67b410f5a9c818cb62b9259ecbac66b520862d8922e67a6b7cedd52a40d55b1259e1d1b1801ada9ad8ca306775f78cf054e4093329259ce6626703206aa14922e6725bddbebd698cb6248b99c78fe776750902d8b64967166371b0481aab6248ed9c16e8cb0b206aad8922e66f9f030a9c818eb2248a59bc4bc1f195390354902e66e912efa9cea6e76248b99adc2cb6a720772d8922c66921fc9e0ece40b6248b59a1635538ad55b1f8922966774926a9c821894248b999c3105fbb50902d8922e665385aea9ca1f0b6248b9989c59a2a7206fad8922d65f56d85a84da40b6248b997bd177e89206aad8922e65b3b622a9c8218b6248ed96346fcf8b6d6aad8922e6571b3dfa4c81aab2248b995780f973753902d8922c653cc5e6f160640d532925948d2a8ae3206aaf8922e64fc6ac2e4d4d8cb6248a593bcd732a72e90338922964eca5e2ad481dcb6248b993b0a3fa40d55b1f8902e64cec135a8481aab63112592bb155b0
  | 11 => 0xb9da419e7783b1902d89229767026d8d6d4e40b647995d982713aa71f6aad89229765f88dce2ad8fc4917085d944297f8320772d892297635a0bbd9d4e40b4248a5d8b8dbd3674d902d8ca49761c1754ad3ddaab6248b9d7917233035390318ca4975e24e58e2d69aab6248b9d7049f8392fe6a2d8922e759b69d7aac81a6b6248b9d5cf84e2a72072af892347545c1b2b04818cb632925d479a25f5b53902d8922d750cf297a9c81aab6248c9d3e00c5f839b902d8922974cee47da2481aab2248b9d3243f6ea7416a270922974c30075a9ce9aab6248d9d24f464aa6d54e124600c748014d4a9c818cb62a0b9d1f6b2538bc26aad8ca49747bbed0a9b196c7a248c1d1dcaff3833a6aad8922e746ccaeda9c81fa93248b9d023a786a72e90354ca4973e31961e2d4daab6248edcf3fa38aa729632d8923073ba2726a9b7daab2248b9cee7c7a6f3206aad8922c739d8155d9d4e40c65b189ce41215aa720692d8922d7367b3afe2b556c85248b9cd8de75ea7205b1dc922c734c72fcc3481aa9b248b9cd0d4b32b5206aad8923473341c7ba9ce9aab6248f1ccb1942aff5390354922e732b0258c6d4e40e8248b9cbc8fdcaa73a6aad8922972c56151efd4e3cb6248b9ca8fc3aea7206aaf8922c7292fccea9bf9aab6248c1ca37a432c1206aac8922e72812edea9c81beb6248c1c942a362a7369019cca4972404ee6a9c81d6b632925c8b7712f1b4d903556c6271e0bd0be3c818cb6248c1c71e1f1faf536aad8923d71c49314a8475aab6248b9c5ab83f3c5c56aad8ca4971697846a9c8188b632925c555d747c7206aa94922e714e5320d6d4e74b6248b9c4ca62476751902d8922e712b3bbda9c8218b2248b9c37381b38b5369ad8922e70d98ba0ad481aabe248b9c323eff2cb53903556c65708e2bd4e0c81a8b6248a5c238664aa7206aac89e2e708711f7c0cde407e248b9c1ec017b8b536aad8922e702ca7a9c0d4e40c62d925bfc15e9ef3206aad8923b6fefb302e4b556c69248a5bf775dff8ad55b1e892296f96b205a9c796c7e248b9be15dcb2a720742d8ca496f842358eb5c9aab6248b9bdb831fea7205b1d8a8296f0aebf4a9b196c6c248c1bc041e479f206aa94922e6eda56a9a9c81aabe248edbb2b1a9b6753902d8c40c6ec5f7b1e2f09aab62d925ba983447678da9c816c626e96f6e4b6d4e40d55b189ba4cc43aa7206bad8922c6e7ffc52a9c79aa93248b9b993da1aa720772c8922e6e5223f1efd4d8cb6248c1b937ccaf5b535b12452086e4c169da9d058c9c248b9b911cca640d55b1e8902e6e3de4e0a9c81a6b6248d1b89c0ea69b206aad8c4496dfe06e2a9c81a6b532925b7ce501ab520632d892296ddc04d2a9c81aab6248d1b75ff582c1206aa98922e6dc8288bc454e40c65b195b6709b52a7206aad4ca496d86
  | 12 => 0x124520881868253ded4e40b6248ba05e204375b53902d89230816ba598d9e1a40a5248ba052e89c6a6d55b19c9230812e5823d6d4e40b63281a034e4e8711536aad8923080a44cfea9b556c8a248c2016cbaef1b53903556c6280535e3bc0c818c6c248ba011f91aaa71e5b1d8922e7fea60cca9c81a4b6248c1ff789f070d53632d892307fb5134de3c7daab6248c1feca45cf1b53903c4922e7fabbb18b04e9aab632925fdf7d5bea7205b19c922b7f5a9efce2d4daab2248b9fca14efb1b539d3b8922e7f23832da4c81a8b6248b9fb1af55b4753902d892297ea3d481d9d4e40b62d925fa6c252b3d2069ad8922e7e8b162aa8481aab632925f9d6b302a71a612d8922e7e429bfeb0481aa9c248b9f8e4a4f33d206aad8922e7e1fb5e8bcc818cb632925f83cf04ea733902d8922e7e0cc9daa1c81aab6248b9f7d963efbb53902d8922e7db66572bcc8220b624885f6c400578b496aad8922a7d7b5b62a4c818eb6248a5f426d3aaa720632f8ca497cbba370a9c81aab2248d1f2d8d89ea72069ad8c4497cb52d0de2cdd6c7e248b9f1af9bb30320631f8922e7c5ac2bfe2d4d8cb62d925f1515866a7206aad8c4497c4e9734ebd4daab6248c1f034191ea72078ad8ca497bd4a70aa9b196c76248c1ee98ebff82df6aad892297b82c892a9ce9dcb632925ed9f750af3206aac8922e7b5696f4d6d4e40d55b195ed493bfaa6d55b1c492307b51b43ea9ce9aaad248b9ec625eff83819035492297ae59f9bd9e064071248b9ea2a1092a6c65b1245c197a4bb044a9c81aabd248b9e7fe2f6ea6c65b2b8922e79fc9e84a8481b2b6248b9e7acb5a3af536aaf8922979ea8965a9c821cb62a925e78213af4d536fad8922979caeb2da9c818cb62f125e70a564f3781a8480922e7953cd9fedd4e40d524871e52f944aa720792d89229794084f5a9cda4077248b9e45d3e5b8320862d8922978eee532a9b557c71248a5e3ad337b1b6090318922e78e2668fa9d41beb6248a5e34d851ea1206aad8b64978c406b3d4d4240b6248b9e274c5db0b20632d8ca49789876b8e0b7d6c49170a5e1f5888f5b536fad89229787a2d6be0c81aab6278a5e1b62f16a72080b556c49786c5095a9c69aab6248c1e195f346a7496aad89230786084e89034d6c652490de14cc9775b53902d8982e7848d2add6d4e40b6328b9e11d05cf83206aad8922d7843793cd154e40b6248b9e0b734daa7206aad8b04977f8e72bebe8ea6b6248b9df962363831f6aad8922e77ccd47bc454e74d5248b9deb2ce8f8b536aad8922c7795064ed9d4e3ab6248b9de1c773f6784901d0922e776f2b38e0c81aab62d125ddaf92aaa720632c89229774f83e4a9c81beb4248b9dd23b4c5fcd55b124882e770bffe1a9c81aab631141dbebd613c3206aad8923d76d70a74a9cd98cad248
  | 13 => 0x9cda4067248ae3205e5478ac65b1b0922e8c3fb85ab0481a8b6248ba2f0f1806a1205b124521d8b9fb443b254e40d55b1962e3d20df5b53902d8d8658b61b058e0cc640d5248562ccfd2dea7206aac8c4498b2e35d2ebd4daab2248c22c7f91876753902d8c4308afe25cca9b556c89248a62be82dc2a73f9024c922e8ad68034efeb6a7205b1962ac01483832072ad8922e8a7a6011eb6a6a6b6248ba29490b9b7f50902d892218a2fac52d0d4d8cb6248c228066d12a73d6aa70923089fb49fda9b7d6c4914886270b5d7b675a902d8ca4989adef18c0d2640d5248ba266958b2a72086ad89221899619c4a9cd240b4329262540ffd76753902d8ca46894a27f8a9c75aab6248ba24f0fde709206a9d0922e89325beda7c69aab63292624c5badea72e9037c922e8930dd3ceed4e4093248ba24ac625aa72072ad892298925c98aa9c8184b6248a6237991430d206aad4922e88dc3df0a9d05aa9c248c222d61aaaa7369024c922e88a72616a9c756c65248862269722aa337902d8ca49889a0202e2b196c7e248ba2211258f8f206aad89229887be383e0c819cb6248ba21935476a72063ad8922d88178b8ed9d4e5d20248a62029b752a72076ad8922e87eb155c90409aab6248fe1fab0996a7206aad0922987e3589ea6c81aab6329261f1c2c2ea72085ad8922e87aca6efa4c8218b6248ba1e9f43a35b53902d8fc6587a5f1d5c0d7640d5248ba1e1150fab9206aad8922e8746b2d5e2f05aab6248a61c4eeac78bb35b1c4922e870899dbccd4240b6248ba1bdbdbe6a720672d8922986c06b85a5481aab6248a61ac838a6a7206aad8c22986a180d69034d6c491f8a6191b584f5b53902d0922e85f0b0a9e2e6ea0b6248ba1753b0136753902d8c04985c43117c0c818c7a248ba1548f3438f20692d8922e85280c40eed4e40b6248b2139986e29320772d8922e84a159e9e0c81aab6248c21252fe9aa73a63ad8922e845b8964d9d4e40b6329261161cd92a6d55b2b49230842861f5a9c81aab6240a6109ba2138bb3a4ad8922e83db6f15c0c81fcd5248ba0e3569c33749902d8922e8367a4e7a9ce9aab7248ba0d4519131b609d354922e832498edc0c81aa7f248ba0c6b601f3781a6c80922e831a46eca9bedaabe248ba0c4ccc136753a0c816c62830d9435903496c491f8ba0b9ee8eea3206aad8922e82d87b8ca9c816c93248b20b31392aa72e90440922e82726e9da3481aab6329260912e166a3205b1949221823df01de0c81aabe248a608ae8eee9b206aad8b6498224c577d9d4dbeb6310a60849de8b8b53632d8ca4981f65c12d9d4e63205b18a07d42662a6d55f2b4922981d1de10a9ce9aab2248a606ee904eb5206aad8c44981b67338ebf1daab6248ba06aad406c1206aa70923b819a0bc2c2c81aa9c248ba06517ec6a6c75b
  | 14 => 0x28bb8b496aad8922e95c04425ad481aab62d9265660fc8e99206aad8922e956aafe8b0481dcb6248ee55a61f178b81a6b54922e956776f6c0d4e410c248ba5524ea0ea720742d892299519ac90bcc81a8b6248ba541ad082a73a632d8922e94e4d6b5e0c81aab5248ba53237072c120862d8922e94beed93a9c818eb6248c252598936a720813557449947f317fa8c818cb6329265114b1af6750904096c499403ab92a9c81a8be248ba4fb9713faf536fad8ca4993e6fab4eb636a6d5248ba4ece6c02a1206fad8922e938afd62e6606407e248ba4e0a9d430d2069a94922e93745e44a9ce98eb2248ba4d9fc6ca40d55b1f8ba4993674336c6dc640d5248ba4d7fa8aea7206aad4922993509de9ebecea1205b1964d199bdb85a3902d8922e933d0ea2a4c81aab6248d24ceca00b6753902c8ca49932750bba9c8220b62489e4c831d0b0d206aa94922e930e25cba9c81beb6248aa4c22c2980198902d8922e92c90ca2a9c8218b6278ba4aa951df674f902d8922e92a131bfc0d4e40ee248ba4a66df5f6750902d89229927f7bcc903356c491f8ba487a2a26a1208f2d8922e920296e5b0481dcb6248ba47c930b78ac65b1e8922e91ecbf45c0c81aa8a248ba4786e22f8bb3c0d4c922e91bad228eb54daab6301264627e5f367538dad8922e91482a77cde06a720248ba44677763afb3a9c816c6291001b13d6d4e40b63d196434d1dda93206aaf8922e90bad639a9c81a6b62d92642cce402a720882d8c64990a98f9dcdd8240b6248ba41c6f9a34953902d8ca49906fe907c653640d5248ba4163d8aea7206aad8b64990544525d6d4e53205b1964143b8baa7376fad89229904de296cf481a4b6248a641266e5f5353902d8922e90416f88eb54daab6329264076568b6753902d8e26290098a2be2bf9aab6248ba3fb7eff78320692d8c4498fe97727f1c81a6b6248ba3f4282033d20632d8ca498fc1b80ab8c81aab6329263d4ad00f8ad55b1fc922e8f4ab438f1d4daa9c248a63cc919340150902d8922c8f159dffa9b196c49220a63c40f09ea7206aad8a8308efcca47a9cde3ab6329263bcb9d670d206a9e8922c8e926690ad481cab6248a639d353a30b34902d8922e8e658e1ee4c81a6b6248b63913d36ea72e90354922b8e1354d5e160640d5248a637d6bd92a71d6fad892298df462d8a9b7d6c65248c237b53f729320632d892298de2656da9cde408f248ba3687d5d7931f6aad8922e8d869102a9ce9aa9c248a6358b52a2a6c65b12452108d53f105e3b196c65248c235291aff92c65b1c492298d39bae3f054e4093248a63441c7afc1b3a9c816c628d08230a904396c491f88633a06737678ca9c80922e8cde5334c0d4e40d4248ba3330635ea520632d8922e8cabb5c2c348188b6248ba326b051703206a9c4922e8c8cb3d2a
  | 15 => 0x219e48b186d9d4dbeb6311267918cccaa71e5b1dc922e9e1ada5be2b556c8a248ba7869887aa737902d0922e9df44fcba9c820ed52487277bdf28ec1206aaf8922e9db481eba9d05aab2248aa76a21dd2a72072af8ca499da2d052bcc8218b6248ba768755d76798902d892299d99dbc3a9c818ab6248ba761aa91aa71e6aaf8922e9d76458de2e6ea6b6248ba742f75d29b206fad8922e9d05ae27bcc81aab6278ba7410fa97c6d55b1c492299cf00b3ea54de40b6248ba73aed41f5b535b19492309cdbc3c3a9bf5beb6248ba7300ef7640d55b1e8ba499cbabaaedd54e40d55b1267298e316a71c6aad8ca499c8ccf54a9c8218be248ba718a10135b86a9c816c659c35c323a9b7d8cb6248a670c14526a720772d892349bffa216ebd4d8cbe248ba6fc7e92f674d902d892299bd18047a9c81f2b6248ba6f322e93c553632d892309baa097aa9b197cb6248a66ea07f8f03539031892299b77f908ad481aab6329266d6719fea7319035492279b5199c2e0cba40d5248ba6cf4b0a38b576aad8922e9b098509b04818cb6248a66c0bcdcfaf5378ad8922e9ae87465a6c81aa65248726b867cf2a71d632d8ca499adf613aebe36a7416a9966b722c6ef320772d8922e9ad74a01cdd4e40b6248d26b1db32aa720702d8922e9abfc951a9c819eb6248b66aa74a82a720632d8923d9a77a3fd0054dbeb6248c26905bfaf8bc26aad8922999d7322a0071d8cb6248c26732b4e2a72e90354922999c68a1da9c81dcbe248ba670a9182a720782d8922e998383d3cdde640b6248ba64ea930b92fa6aad8922e990c6e4ae2d4da8b6248ba642c7edb034490354922e9909b58fa9c818cb6278a663f93b47498ca9c80922e98d6c997a9c818cb6248b66323716f8ad55b1c4922e98b22827e0c8188b6248ba62a02e5785206aad8902e987b0e16ec54e40d55b12661d443f2a71f632d8922e986f6fcba9b196c491a0c261bb348ea73a632d8923b986d82d5cdd4e40be248ba61640d375b53902d8ec65984018d5d852a40b6248ba60a3039b5b5397480922e98146c2fa9cda4067248a6601048f6a72075ad8922997c4bdeda9c816849170865e6bcdce8d206fad8922e978a0daea9c81aab6301265e02d816a7207c2d892279777b663a84be40b6248ba5db68896b4c65b124520897630874a9b7d6c49148325d1730032946902d8922e973e4edfc6d4dbeb6248a65cb4ee76a720622d8922996f97c94a9c816c672a0ba5bbecf6aa73a67ad8922e96ca2445c0d8240d5248ba5b23e7a3acd55b1f8922e96ba170bd9e06e520248ba5a699c3695205b1245c2196728b1ca9c81a6b63292659b5cafaa7206a2d8923496696f58a9c81f6b6248b259a055776753902f89234961cd236c0c81aa84248ba5842ac3aa7206aad8ca4995ea0925005698cb6248a6577
  | 16 => 0xb62b926a4cce016f3206aad89234a92d74c1a9c81f0b6248baa49976aad353903556c62a91ebe2fe4dc98cb6248a6a35380ce9520632d8922ea8bf885aa9c5daab6248baa1bce2d7037290354922ea83631f4a3481aab6248a6a074dc1ea7206aaf89234a7d63af9e2d4d8cb6248a69d4fefbf1153903556c62a7465783ebf2767535b1969c9f158f77206aad8922ea7247dc9a837d6c9c248ba9c67871ea72067ad89230a6e7c112a9b196c62248c29b2a5ca33d206a2d8922ea6c970d9bcc81aabe248ba9ad022575ba1a9c816c65a69245a2d6d1a40b6248ba98f35a8ea720632d8902ea61de72ca9cba407e248a697e93856a120813556c49a5ebd201a9cbe410e5b12697a807b75b53632d8ca30a5cea676cdd4240b62d92697194c9aa73a792d8922ea5c07c00a9cba40d52a0ba967665df93537c2d8922ea56f7e6fb04e9aab6248a694e4eb338b446aad8922ea530e20da9c818cb6248c294b9435b83206aad8922aa4f76538a4481aab6248ba93c126b2a7206aac8ca49a4e5c405a9c81a8b63112693520e5ef320862d8922ca4c6d947a9b196c491800692eea3338b496aac8922ea45f7621a7c81aab6248ba913b6606a1206aad89229a4097e46a9b197cad248ba901225c7195a90354922ea3e652bea9ce98cb2248ba8f8de4fef320632d89229a3c370cfa9cd240b6311268e6180a2a7256fad89229a396da35e2e06a6d5248ba8dc356570b206aad4ca49a33f1b26a9c6daab6248ba8cf30bf6a73a6aad8922da2f83f5be2d81aab6248ba8bdbfcae9b1a6aad8922ea2e83221e2ecee4b6248ba8b84157f1186a9c81aa65a2d5fa38a9c81aab6309268b35e106a720632f89229a2c8f1beb354e40d55b1968b092102a724902d8922ea2aaed2fd6d4240b6248ba892bb5338ad55b210922ea23f51afb04be40d5248ba889cf66e8d205b1245c1ea20577fad6d4e40b6248aa875f5f2b7f53902d89221a1d0c99ea9c81e2b6248a686d57fa693206aad8c449a1afa104ebd25aab6248c286841b0f9353632d89230a195920ce2d4e18b6248ba851a2fa6a73a772d89229a11256cce4b556c713112683df7aa70353903549234a0d8af5fe0c81a8b6248b681eb1ca30d536fa70922ea05943cfb0481aab6248d28085104facd55b1e8922e9fef7229a9cde40d55b1867e9061ef037990354922e9f8b3553d9d4e65205b18a7dcef7c73d206aad8a8299f6f2ff1d9d4e34b6248ba7d1f88cf9f20692d892299f3894c9a9c81aab22d9267c08269b0d7790354922e9ef69680a9c8218b6248d27b7d5cf38553632d892309edb0fb5a9d058cb6311267b3d33578b53772d8922e9ec59395f054e40d55b18a7a74eddf195390354922e9e97945ed9d4e40b6248ae7a38baff3353902d8922e9e6dc688d9e12407a248ba798304cbbd53902d892
  | 17 => 0xa72c903556c49b305384fa9c7daab6248c2cbe72d5ea7186aad8922eb2f55fbba9b7d6cb2248bac9ab8ca6a7206fad8922cb22904dac2c81aab631126c896c2df03206a9d0922eb20f5991e4bf9aab632926c7c97dc801539024c922cb1bfae58d9e06a7202d926c6f024db935363ad8922ab1b4c898c3481a6b6248bac5e636bbc1529024c922eb1724c6bea54e40d55b196c57ca39bc75363270922eb124519ba9c69aab6248bac44a3c36a6c65b124601cb10ce1a7c6d4e40d53106ec2c92f3ab4fe6aad8922eb0a2d009a9ce9aab6240bac281f77ab5206fad8922eb05f2806a9c81f0b6248b2c176ef06a6d556924520cb04cb608a9c81aab6248aec0c88636a6c75b1949230b02e9cc8a9c816ca224886c09f260f858190318922eb022e832c2481aa7a248babff74cc2a6df6aad8c449afe2ff6acdd4640b6248babe74cc52a7206aad8a82aaf9b05b0a9ce98c9c248babe5b6dcea73a6aad89230af869ab5d9d6a40b6248a6bdc0bfc3035390354c449af6014cad9d4240d55b18abd6cbceb6788a9c816c65af56f71fcc481aab6248a6bd4a42269b20813556c49af3c7bbfa9c8220b6248e6bccb9f3f6753902d8c402af1140e1d1d4e40b6248b6bbca157ea73690198922eaee6516ca9cde4092248babb46545ac1206aad8c449aeb1a259c0d5240d5248baba85239ea7206fad8923bae73c87eeed4e40b6278bab9ba53139320622d8922eae5a962ed9d4e40b631076b7dd4812a6c65b1246015adbb34e7a9c796c93248bab69c6fd69b206aad89229ad848501ad481aabe248d2b5bb9f1ea720862d8c449ad25f9bfe2d4daab6248d2b495dbfaa720712d8922eacf00ee9a9b7d6c62248bab3471672a7206aad8c44fac96e875b0481dc9c248bab149420f6750902d8c42eac4932d8cc4816c49170a6b0170af2a720882d8922cac032fa3d6d3640b6248baafc8344b6772a9c816c62abf00dbed9d4e40b6248daaf5951fbaf536aad8ba49abd23391e2de5aab6248baaf2b053f6753904096c49abacdb4ed9d4e40b6310aaaeb270cf83206aad89227abab74d2a9d05beb6248a6ae90e51783b3902d8922eab865b59cdd4240b632926ad193ca2ed206aad89229ab392fe4a9c81beb6248baac70c6a6a736632d89230aaf5fb8fa9bddaabe248baab9021c72953902d8922eaabddfeda54819eb6248baaaf0ca4f8b536aaf8922eaaa8a290a9c81dcb631126aa850d4b93206aad4922eaa99477de0cc640d52484aaa62f8478f20632d8922eaa8e9de0a9cc5beb6248a6a87d32ef6753902d89229a9ff3713a9c818cb4248baa6f24cd36749902d8ca49a9aa73b4b1d4e40d55b0baa6a943cb8320692d8ca49a996689da9c81e4b6248b6a5bbd8b001ada9ad89230a96934dda9d05aa9c248aaa53e6d233753902d8c449a94717a4d9d4e4
  | 18 => 0xf42c7c6d7640d5248baf35256b6a6e56fad89229bcc85c65a9d05fa76248baf2d58ac8015363ad89230bc9deffca9c816c7e248aef15792678bc2632d8922ebc364e73a9c81a6b6248a6f0592dbaa7206aad8923cbc09c5b2a9c8219075b126ef84879aa72e90318922ebbd46e65a9c81aab6248a6ee792c1b8b536aad8c449bb71b4dea4c81aab632926ed8ecdff85ada9c816c65bb5df1dcd9d4e40b62f126ec126ba801536fad8922abaff3275c0d3640d532926ebf0e53aa7206aad8ae49badfbd6fe2d51aab6248baea8b1c075b53a0ad89229ba7e793aa84de40b6248bae9f94e37678db0480922eba401b95a9c75aab432926e8e817dfc3206aad8922eba37cf88a9cbe4093248bae8c2084f5b53902d8922eba303825d9e1640b632926e8633a0aa7206fac8922eba14ffa8005423cb6248bae79bdbe69b2066ad8922eb9d8b228a34818eb6248bae6d745afafb3a9c816465b9b21fa6ebd4dbeb6248a6e65819d33781901c4922eb9759c21a9c81cab6248b6e53630bbbb79902d8922eb8feeb59d9d4e40b2248a6e3c13c6b03206aa08922eb8ea6417a9c81a8b62d926e36f170b0d20861e8922eb8cecceee3c81aab6248b6e2d75dc2a6df5b1c49229b8aae7f1df6ce40b6248bae289874aa720692d8922eb8a1c4d6a9b196c9c248c2e1c296bea7196aad8ca49b86d1453e3c7daab6248bae1439f9fc5ada9c816c65b8102d7ca34816c4917086df97e9df9b206aad8922eb7dfed1fa7c819eb632926deae2532f3206aad8c449b78d6e29e2e8aa6b6248badddd8cef6781a9c80ca49b76491e8a7c81aa4917072dd0e5f13032087354922eb7417a84a9c819cb6248b6dc7a742af72069ad8922eb6e86221a9c819eba248badb6321876760902d8ca49b6cf1991a9cba4076248a6da56213aa7206aaf8c449b66ff604d9d4e3cb632926d8d606ff4953902d89229b6286bb88fb556c491f8bad84c6e0f6753902d8a82eb60532dfeb54daab6248a6d7dbb5969f20632d8ca49b5f159b5a84818eb6248bad7abc51fa553902d8922eb5b9fffba4c81aab62d926d6ce9b931b539d354ca49b5a8b3b9f054dbeb6248a6d69d4dc75b53902d8ca54b5a586aaa9ce9cab6248bad6518f5f3d20632d89229b5857b61b8c81aab6248a6d5d17b66a720632d4922eb54be480a9c818eb6248aad51df64b034d90354b649b5347d3ee0c818cb631126d41a72b392f66aad8922eb4e82bdbd6d4e40b6280bad37a8ebaa7208f24c922eb49d53cbe2dc9aab6248bad1e5adc2a720752d89229b472e580a9c81aab6240b6d0e0e202a73190354922cb435ed1da4d05aab6248aad0a493db6fb3a9c816c62b428d509a84816c4917086cf76b762a3206aad0ca49b377170ba9c81aab6248e2cdcf0eeb8fb3902d89230b33a2af8f054e408f248bacc9e7006
  | 19 => 0x18b1acbc1baa720632d8a815c68e1a91a9c81aab63293f198d38bea120632d8922ec64334eed9d41beb6248a7183a90b2a720882d8a829c5f52159a9c75aab6248d3173ed25ea72072ad89230c5c4218ae2e6d6c71248bb16f763eaa720632d8922ac5b8fd7ba84de4093248bb167690773153902d8922ec528e564e3c81aab6248c31479a8c38ad55b208922ec4d5d5c3c34816c7e248b31298a07ea7416aab49229c4a4c899a9c699eb6329271291530f6353902d8ca49c48f5e66a9c81aab4248c3122c38d383206aad8922cc464f785a9c81dcb63292710ae0c7aa72063ac8922ac4296d62a9c69aa49170731086385b0cd55b2289229c41108b1f1481aab62e9270f5f959f6753902d8c42ec3c73032a848226b6248bb0f12d57f03206ab4c922ec3a57e51e2ecea6b6329270e6e4beaa720672d89230c389512da9cc5aaad248a70dd3400b035390354b649c37227a9f054e40b4248bb0dc6cb6b8b0e6aad8922ec36c4acba9c81cabe248a70d9e87930d20692d89229c365756ed4e06a720248bb0d22d46ea71f6aad4922ec31e3e3ebcc8216b6248bb0c2fc0f73753902d8ca49c2e43b62d9d4240b6248b70b84e4aaa6fb6fad8922ec2d74f5de2e6e92b6248bb0b58d4a2c1206aad8b649c2c6da94d4d8240b6248bb0aef237ea71a632d8ca49c29cf0a7a9c821cb624887094c5136a6d55b1b09230c22dfdb0e4d4d8cb6248ab0813896f83206fad89229c1c739c4a9d4240b6248b3070ea25ea73a742d8922ec1b02c7fa84de40b6248b30620ca7f3d20632d8a82ec17387d9a9c8218b62d92705961f4ea7206aad89235c16315ac0070767205b18b0588d5635b53902d8922cc14b358ad6d4e40b63280704eef17eb5206aad89229c139c029cfe0640d5248bb048521731153a0b549229c11050e4c454e40d55b1970305cfcb83206aad8923bc0a41607a9b196c65248c30257e346a7206aad8be49c085674ba9c816c6c248af00ffe67aa7206aae0922cc021d5caa9cda407632926fee73b42a7206aad89228bfb2bc97d9de640b632926fe5f40375b5a902d8922ebf499c29a6c818eb6248bafc5097af67509d2d8922ebef1a36ba9ce9aaa3248bafabcab8ea6df5b19c9229bead42a2a9c81dcb62d926faa84ab6a6df5b270922ebea218faa9c81a8b632926fa72ee676753902f8ca49be65d1ada34de40b6248baf94f2f378ad55b1d0922ebe256306e4eb6a7205b196f83c3db6a7203b124580cbdfeed9bd9e06407e248baf7b725bb8bb3a9ad8b649bdec3d61a9b556449180baf7870c1ea7208134d6c49bdca21a0a9cba40cf248baf6ecebf7832069ad8922ebda52f68a9c81aab6248daf6626c5b5b53902d8923bbd7fe2f9a9c8204d55b126f5ff1712a734902d8ca49bd595aefe0c81aab6248baf550ed6b3753902d8b649bd0
  | 20 => 0xb1f89229d0560d64a84816c652a9274147750ea7206aaf8ca49d0373c9debece93205b19740a001ef82d55b2289229d023d260a9ce9aab6248ab401218b2a7206aad49230cffa6442dc481aab6248bb3fcb41d78ad569ad8922ecfefef82c454e40d5591973fbd79e801ada9c816c62cfbb90a3a6c818cb6248bb3ed03d1703206a9f8922ecfa2eb18e2d4daab62d9273e6e38eb1b6090354923bcf8ae4fbc6e1640d5248bb3e015a2f6749902d89229cf6e1449e0c81a4b6248a73cf94f636750902d89230cef0d233e0c818cb6329273b75dbdea6df5b284922ecedd4d6ee4ecd6c71248a73aabc0b2a6c65b1246008cea7ebaea9b196cad329273a1e06f78320882d89221ce5f1f86d9d4a40b6248bb397ba8f6db53902d8922cce0b04e3a8c81aab63112737f5575aa73f6fa70922ecde93387a9d058eb6248a736dd97f2a720662d89229cdab33218fb556c49218bb365bad435b53902d8ca1ccd76ee99a9c818eb6248bb359f6cff8b9f6aad8922ecd541bb5d854e40b6248bb353c8986a7205b1d8922bcd2ee929a9b196c491804b349d5cb00153632d89230cd131386a9c81aab62f12732f5ab776753902d8c406cc6c25a1e3d4d8cb6248c3312468a30d2069a70922ecc478660a9b197c491482330f0915ea720632d89227cc38f98de0c81aab2248bb30cdd4df1b6090354922ecbe559cfc2c81aab6329272f92d8cb8b816a9c4922ecbcf9d62a9c81bab6248bb2ec0a57af3206aad8b649cacee57ca2481aab6329272b0fb5800153632f89229cab40d03a9c81aab2248a72a979e17035390354c049ca9a2860a9c81aabe2d9272a1371ffadc26aad8922eca7bae47d6d4e40b6328572980266f7d206aad8922eca51537ca4c81aab232927292a9a8a8d20632d8922eca3a5a8ed654e40b6248bb28b422c78bb35b1f8922eca277d06a9b196c491f8c32872ecc6a73a6aa94922eca1730c3a9cba40d5248b7281d32aec1206aad8c049c9e496eea9b7d3893248bb27203272a720632d8c649c95c73e4cf481aab631127252ed46367518ead8922ec92c84e5c0d4e40d532927244082c75b53902c8922ec8f7e405e2e0692d5248bb230c79e6a7206aacc922ec88dea0bb0481aab63292721fbf272b553632d89229c84c4de9a84819eb6248bb20f61332a723902d8922ec82517aea9c79aab632927208ddc86a7326fad89229c8144969a9c819ab6248bb1f20f4b6a7206aad8a82ec7b9da77a9b5596b6248c31e9b62d2a72067ad8922ac7a08decd6d4e6d205b1971e0fcc76c13a632d8922ec77426e0d254e40b62f1271d5cdf1b6781901e8922ec72ea963c654e40d4248bb1cacf2f2a720862d8ca49c72431b9e4d4daab2248a71c8f512785206aad8ba49c716068da9c7d88b6248bb1bac5dd319206a9c4922ec6e5a9aed9d4e40d55b
  | 21 => 0xd9d4e40b6248f770cee56f67538f2d89229dbe357dfd9d4e53205b18b6f88a96f8ad55b1f8922edb776a3bc6d4e74d5248a76da7eda35153902d8922edb3fb2c6a9c81f4b6248876c035b0aa31d6aad8922edaacee50a4c818eb6248ab6a8e5f7b83b3902d8c429da9cbc3ed9d4e40b6278a769a7411b6753902d8922dda6812b7c0c81aa7d248bb69778312a736901d8922bda4bd2d3a9cba40ce248bb688628269b3a6aad8922eda0817abd9d4e3eb6248bb68074f4b67539d2d8923bd9d9c2b5a9c81bcb6248bb66ef7bab92c65b1e89229d95fb471a9c818cb632953643165c303206a9e8922ed8de23f4a9c81a8b6248af631ac7b7935363ac8922ed899c82de3b556c9c248c3617fc5b783416aa709229d83980f8a9c81aa9c248db60669e37ad53632d8922ed800ee70a9c816c6c2a0bb5fe15a62a0df6aad89229d7d31ce8e4bf9aab6248a75f2ca676a6df5b1245202d799f00fb8c818cb6248bb5e217716c9539b480922ed77b4ff8c0d3e40d5248bb5bd42c1e40c45b1247e2ed6f2d7fca9b7d6c49148775ba1f05ea71e882d8922ed6c06987a9c821ccf5b1275a8916536753902d8942ed699bacfd9d4e74b6248bb5a4790aea72086ad8921dd6714939a9cba40d5248c359964bbbbfb3a9c816c62d612382ed9d4640b6329275835dbf801ada34816c65d5b92b3dad481aabe3292756434b2f6752902d8922cd56a7de4cde06e520248bb556a7fef8b536aad8ca49d5262119d6d4e40b64e19753aa4946a0df5b1245c29d4d19f3ea9c85beb6248bb52e27d5ea720632d8ba49d4ac9f28ad3556c9c248a752a2877aa72063ad8922cd49d7798a9c818cb2248ab52657432a1206aad8922dd48a4ee0b954dbeb6248a751b6a24e92d55b124602ed46d72a0a9c75aab6311275166b352a71b862d8922ed44b0c0ee4b196c6c248a75065dc86a7205b1f8a82ed4156cabc454e40d5328735032a37b6750902d0922ed3dc26e1e0b556cad248a74e6e1a5303206a9b0922ed38552dce2ecd6c7a248bb4dde9e6b932069ad8922ed3591962a9b556c88248a74cdcdc02a6df5b1245c12d336e3a2d9d4e40b63f18b4cc791bb29205b1c4922ed32bb63aa9d058c9c329274c9ee65640d55a9247e2ed3161db0b3d4daab6248c34b94880f178690354922ed2de3c93ad4818eb6248bb4a9e0b82a6f85b1245c08d27a6180ad481aab62f12749d4fadea710632d89230d272306fa9b195a4917033495def2ea741901d8922cd21b4d29a9c81e2b6248b7469241769b2067ad8922ed167de41bcc81aab63292745287ac33750902d89229d109955fe4bf56c7e248bb43f0d22b83ad902d89229d0df079ca9c818eb6248ef43251e56a13a6aad8922ed0beb610c347daab6329274268e6d293206fad8922ed0921f64e2e6f0353248bb418e52ff92c65
  | 22 => 0x584b57afc76aad8ca49e6906317bcc81beb6248bb9a1d255ea72089a4c922ee680054ad254e40b6248b799e6ad7f0b206aa70ca49e667d95ea9b196c49180a79972ae12a72072ad8922ae6111cdcd5d4e40b6248bb97ab236f83206a2d8922ee5e59921a9cda4076248a79791b46392d55b2289229e5dc3a8fe2eb68cb6248bb973ffbb2e3206aad8922de5c1ca88a8481aab4248bb9630c026a6fe6aaf8922ee57a6219a9c81bebe248bb95e565b767539d2c8922ee5767feed9de640b6248a794e9d21b8ad55b1e8922ee53930c7ad4819eb6248bb94aa039b9320692d89229e51a9658a9c818cb6248b3943e363afb206aad8922ee4caa986a9c816c762a0bb92129fd2f3207c2d8922ee47045a4a9cde4093248b391afb27b03206aa94922ee465dc51a9c81a8b6248a79181fbc36753902f89229e45e8ff7c0d9e40d5248bb910a8443832063ad89229e3e81607d9d4e40b63b18b8ef65ce3c146902d8922ee3554c5da9c6984b6329278d40c436b520632d8922ee34a154b903556c712b9278d0e246ea734902d89229e339fbd0a9c819eb6248ef8cd6f42b1153a0b18922ee3223b9bb0481aa9c329278c6323673d206aad8ca49e2eedbb0a9cce40b6329278b57e263bb53902d8ca49e2bf8ee4c65ca40d5248bb8922037ec137901d8922ee20fa4f5a8c81aab62d927883d0e8401536fac8922ee1ffe975b8ce9aab6248bb86a911bea6c65b1248630e19898fae2e6ee4b6248bb8627b6078320823556c49e16747b6a9c8218b6248af8543f05aa720632d8923be1357835a4c81aab6248a783cdd60aa1206aad89230e0c2f5ccc0d3640d5248a78249bc6392d55b1c49229e0144130a9481aab6248bb7f9a48ff6386902d8922edfd63ec5f054240b6248bb7f478b36a72067ad8922edfc9a1aae2b556c6c248bb7f21d5f2a720632d8923edf918be3d6d2640b6248bb7e31d1eea720802d8922edf0370fea9ce9aab2248ab7a4fbe9383206aad8a829de7fafe4ebecea6df5b197796ca006a741632d89229de5a89a6a9cba4067248bb795426ef03539037c922ede2116e9a9cc6410c248bb77ff89232981a9c80922eddf19f80a6c81aab6248b777a38c4ea720632d8922edde73064e2e32a6d5248bb7723274b67536fad89229ddb66ee1b0481beb6248bb769673af93496aad89229dd83f4bea9cc640d5278bb760992979950902d8922edd4d9c84a9c79beb6248bb74fa497ea7379024c922edd3b2692d9e06a720248a77354633401538f24c922edccd2fccee54d8cb6248c373293c1a9b3690318922edcc166c4dbd4dbeb6248a7727715e74750902d8922edc9c8bb8d9d8240b6248a7723cb7376753902d8f462dc7aa564a9cba40c2248bb71d297af67538ead8ca49dc695694e0e6240b6248a7715a34dea72063ac8922edc3cd94f
  | 23 => 0x22cef7deb7ca9b7daab6248a7bdf5654aa7417ab54922eef7ab2f3a9c81aab6248ebbcdf9c66a6c65b1245408ef065bdeca5ca40b6248bbbbe66beb5b53904416c65eef0483cc0d4e40d5248a7bac605aea72067ac8922eeea88219a9c81e4b6248bbb9cfb2778320862d8922eee51ad62b0481aab6248a7b8a71e56a71d6aad8ca49ee181325c0d4e40d52b927b7c7ebe6a7206aad8923dede8db05a9c79aab6248a7b75b29cb83206aad89e2eedcf4afca9c69aab6248d3b6f80fb70d206aad4ca49edbaa1aac354daa9c248c3b6d8a9ceb53a6aad8922eed4c5bead6e06a720248bbb3bc004ea720862d89229ece0a130a9cda40cf248bbb32206c6a720632c8922eecadc110d6d8240b6248bbb2a7cc7ea7508f2d8922eeca6aaa8a9c8216b632927b20347faa72069ad8922dec702735a9b7d6c49170a7b14777a2a7206aad89e29ec44eeb3d6d4e3cb6248bbb0af13038fb3902d8922eec1f1963a9c7da6b6248bbb07bc7c2a7206aad8922debf97bdfa9c81dcb6248dbafb4129383b1902d8922eebc2abffc0c81aa712d927aef4e556a71f6aad8922eebb6f57ca9ce9aab6248efaeb69d9b8320772d8922eeb923dc2d9d4e40b4248bbad960f42a71a6aaf8922eeb46dbb5a9c81aab62d127acbd31bf5b53902d8ca08eb1ee2caa4c818cb6248abac430c1bc1509024c922eeabcedcda9bddbeb6248bbaaaa03fa40d55a924862eea8324d1e2d4dbeb6248bba9a0606b6353902d89229ea67e6e2d9d2a40b6248bba987b1d2a7206aad8c227ea54a01ee0e6e40b6248bba92edfda9b206aad89230ea31dc6de3c81a4b632927a8b9bb8aa73a6aad8923eea2dfd5ee2e52a6b6248bba8a3601ea720862e0922eea28badca9c81dcb6248a7a86e7916a6fd6aad89230e9fb577a00705beb6248a7a6aecdbc01ada9c816c65e99dc282a9c8236b6248bba5a506a38bb3a9ad89229e938a667e4d4d8cb2248bba4bf82b35b53902d8c429e92cdd2de0c818cb6248afa4144c671b5390354c40ce8cfb394cdd4e40b6248a7a2c2f21ea73a69ad8922ee85ad6abc0daa40d5248bba1663c56e320792d8922ee8514f5ba9c818cb6248e7a13b71e6a73a6aad8922ee800cd59d954e40b6248bb9fddf9f73753902d8ae49e7f196bed9e1aa7205b18b9f90a516a7206fad89234e7d1b153d6d4d8cb6248c39f3f754b6753902d8902ee7c759d8a8c81aab6329279ee4b68b8b81b9354922ee75d32eca9c81aab1248bb9d33e1da8f206aad8922ee745f475a9481aab6248b39c1fc82bc150902d8922ce7039612a9c819eb6248b39c0882e6a12072ad8922ee6d4cb03cf4ba40d5248a79b0fa2f36753902d89230e6be27c0a9c8200b6248b39aea7336a741632b4922ee6abd949d6d4e40b6328ff9a62d31793205b1f8922ce6962dcde2b556c7d248bb9a
  | 24 => 0xaab632927e9c853b32b53902d8922efa462e3be2d4daab62b927e900ec42a72074ad8922efa34cb85d9d4d6c9c248c3e8d0eac36765a9c816c2efa202ed0a9c8186b6248bbe868e1429b206aae8922efa045450e0c81aab6248d3e79e465b92fe632d8922ef9e653bda9ce98cb632927e691aa179f206aa949229f984fefca9c81aab6240bbe5e9dc038bada9ad8922ef9518c0fee6b6a7205b197e53e64b6a6c65b1246021f94e1909de60640d5248bbe4c8a91b5b536aad8ca30f8ef7991a9d058c9c248a7e36ba9d2a72069ad89230f8933a9da8481beb632927e1e4299aa7206aad89230f8414dafcf481beb6248bbe0920936a7205b1fc922cf80066dfc3481aaa532927dfc31c578ad55b1c4b649f7aff949a9c81aab62e127de6a349383206aaf8922ef789f414d9d3e40b632927de12fe0393b96aad8922ef781627ed9d4dbeb6310bbdcb9ec5ea73a6aac8922ef72ba198bcc81aab6248a7dc9daa1b679e902d89229f7076588d9d4e40b5248bbdb88da0ac120772d8ca49f6db7b74d6d4e40b6248d3db1e0fb783b3902d8c449f6c113d6ad3196c9c248bbdac488bac1206aab4922ef6a29dd4d4d4e40b630127da765513832067ad89229f65c7a8ca9c81beb631127d89f28533781a9c80ca49f62465ffd6d4d6c65180bbd856826aa7206aaf89229f5db1a60a8481d6b6248bbd73a2d4b1144903556c65f5a48172a9c81a8b62f127d61ed51b5b79902d8922ef57d6da2d7d4e40b6248bbd57aed9f5b539037d6c65f555acaba9b7d6c491481bd4a4ecd35353902d8ca49f503f4e8e2d25aab62d927d2d2562b8320632d89229f4b0a2aee3c81aab62e927d223c7078b6a6aad8922ef471b448d6d4e40be248bbd1aebc16a6c65b2b49229f42e1b22a9b55644914823d08d69774753902d8922ef3f80923e0ecea7205b18bced70ddbad536aad8902ef3547485c2cd240b632927ccd82fe2e3206aad8902ef32c426bc458240d5248bbcb831fa3abc96aad8922ef2d7f869a4c818eb6248bbcb5bfa52a720679245c1cf2819512e4c7daab632927c9e23daea73a6aa98922ef2643279a9c6d6c4917057c90c6d3f67a1a9c816c62f1bad032e16cf0320248bbc6a4749b0b206aad89229f1863feaad481aab6248b7c5e9838b03206a9c4ca49f12e0c5fd9d4e749c248bbc492e90393c1632d89229f124874fad47daab6248bbc3c81ce2a7206aad8c849f0b7889fa9b196c8a248a7c2681ed38ad55b294922ef092a8d3a2481aab6248a7c232ac378b676aad8922ef0881482a9c81e4b6248fbc1d4d31b838190354922ef0701531cde06a7202d927c1698cb69b2072ad8922ef0226e65b0481aab6248dbc0545b4e93206aac89229f00468b0eed4e36b6248bbbf2d2b176750902d8922aef82c0c9a7c81aab631127be023efaa73a6aad89
  | 25 => 0xfff42d96b04818eb6248bbffac163f5b53902d8ca1effb897d4e0c81a4b6248b7feda72fea6df5b1b09229ffa7d1c1a8481e2b6248bbfe94f57aa737632d89230ff399db7a9c81aab627887fc8ddf22a720632d8a829ff1e8cbbb9481aab62b927fc73ed5aa7205b2a09221ff1a8ef0e0ce9aab6248a7fbf752f3bf536fad89229feec4cf6ad481aab6240bbfba4cbaea72071ad8922efec712d7b0481aab7248bbfb0ed952a7203b124421cfe87b59da9c81cab6248bbfa099a46a720612d8922efe2ea0b2d6d4e40b63290ff7a3ad238bc2d9ad8922efde0e66ae3c81aab6248bbf7816182b5206aad89230fda87bf8e2b556c7132927f64b32cad553903556c62fd90dad79034d6c49220bbf62f7ba71b539d318922efd7c8b83a9cba40d52489ff5d0a257675397480922efd54b099a9c7d8cb632927f535fddf1b53a0c81aa62fd49fe94a9c758cb6248c3f51d7db2a7206aad0922efcefdeaea8c81beb6248bbf2bd51d33781901f8922efca45d8aa9c81686524887f28d3f738bc16aad8922efc9e3047e2e6ea6b62d927f1c6c93640d55b214902efc539400a9c819cb6248bbf11e710ea71a6aad8c449fc3529bfc34be407e248bbf0c2a2171b5398c81aa62fc1d088ca5481aab6248bbf03aacc2a7206aad8c22efbfe1ddd9034d6c491f8bbef57ee176751902d89229fbcf2570a9b7d6c7e248a7edf3ba52b5206aaf89229fb742c17c33556c71248c3ecfd3a46a6d54e1245210fb1e6352e2d4daab6248a7ebfa423aa7206aac8922dfabba9cbe2d25aab632927ea5a506aa73a6aac8923bfa8f26c5d9d4dbed55b18bea1f06bb1b60903b8922efa77dec0a6481
  | _ => 0
def tn5 : Nat := 2438
def tb5 : Nat := 86
def tc5 : Nat := 54
def poolAt (i : Nat) : Sig :=
  let x := pk poolW (i*72) 72
  (BitVec.ofNat 36 (x >>> 36), BitVec.ofNat 36 x)
def skey (a : Sig) : Nat := a.1.toNat * 68719476736 + a.2.toNat
def bidx (key : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, lo, hi =>
    if lo < hi then
      if pk poolW (((lo+hi)/2)*72) 72 = key then (lo+hi)/2
      else if pk poolW (((lo+hi)/2)*72) 72 < key then bidx key f ((lo+hi)/2+1) hi
      else bidx key f lo ((lo+hi)/2)
    else 0
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::l => if x ≤ y then x::y::l else y::ins x l
def isort : List Nat → List Nat
  | [] => []
  | x::l => ins x (isort l)
def packIdx : List Nat → Nat
  | [] => 0
  | x::l => x + 512 * packIdx l
def code (v : List Sig) : Nat := packIdx (isort (v.map fun a => bidx (skey a) 12 0 poolN))
def decode : Nat → Nat → List Sig
  | 0, _ => []
  | f+1, c => if c % 512 = 0 then [] else poolAt (c % 512) :: decode f (c / 512)
def setEq (a b : List Sig) : Bool := a.length == b.length && b.all (fun x => a.contains x)
def hk (x : List Sig) : Nat := (x.foldr (fun a s => s + skey a * skey a % 4294967291) 0) % 4294967291
def tget (word : Nat → Nat) (w cw key : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, lo, hi =>
    if lo < hi then
      if pk word (((lo+hi)/2)*w) w >>> cw = key then pk word (((lo+hi)/2)*w) w % 2^cw
      else if pk word (((lo+hi)/2)*w) w >>> cw < key then tget word w cw key f ((lo+hi)/2+1) hi
      else tget word w cw key f lo ((lo+hi)/2)
    else 0
def entry (word : Nat → Nat) (w cw i : Nat) : List Sig := decode 12 (pk word (i*w) w % 2^cw)
def lookC (x : List Sig) (c : Nat) : Bool := c != 0 && setEq (decode 12 c) x
def look (word : Nat → Nat) (w cw n : Nat) (x : List Sig) : Bool := lookC x (tget word w cw (hk x) 16 0 n)
def chk (S : Nat) (word : Nat → Nat) (w cw n : Nat) (v : List Sig) : Bool :=
  decide v.Nodup && !(stepTest S 0 v (fun _ => true) (fun x => !(look word w cw n x)))
def base (v : List Sig) : Bool := decide v.Nodup && !(search 5 0 v)
def segB (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && segB f start n

def Good (k : Nat) (v : List Sig) : Prop := v.Nodup ∧ ∀ m ≤ k, ¬Live m 0 v.toFinset

private lemma segB_ok {f : Nat → Bool} {start n : Nat} (h : segB f start n = true) (i : Nat)
    (lo : start ≤ i) (hi : i < start+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [segB, Bool.and_eq_true] at h
    by_cases eq : i = start+n
    · exact eq ▸ h.1
    · exact ih h.2 (by omega)

private lemma tget_sound {word : Nat → Nat} {w cw key : Nat} : ∀ {f lo hi : Nat},
    tget word w cw key f lo hi = 0 ∨ ∃ i, lo ≤ i ∧ i < hi ∧ pk word (i*w) w % 2^cw = tget word w cw key f lo hi := by
  intro f
  induction f with
  | zero => intro lo hi; left; rfl
  | succ f ih =>
    intro lo hi
    simp only [tget]
    by_cases hlt : lo < hi
    · rw [if_pos hlt]
      by_cases he : pk word (((lo+hi)/2)*w) w >>> cw = key
      · rw [if_pos he]; exact Or.inr ⟨(lo+hi)/2, by omega, by omega, rfl⟩
      · rw [if_neg he]
        by_cases hl : pk word (((lo+hi)/2)*w) w >>> cw < key
        · rw [if_pos hl]
          rcases ih (lo := (lo+hi)/2+1) (hi := hi) with h | ⟨i, h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, by omega, h2, h3⟩
        · rw [if_neg hl]
          rcases ih (lo := lo) (hi := (lo+hi)/2) with h | ⟨i, h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, h1, by omega, h3⟩
    · rw [if_neg hlt]; exact Or.inl rfl

private lemma setEq_sound {a b : List Sig} (ha : a.Nodup) (hb : b.Nodup) (h : setEq a b = true) :
    a.toFinset = b.toFinset := by
  simp only [setEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨hl, hs⟩ := h
  have sub : b.toFinset ⊆ a.toFinset := fun x hx => List.mem_toFinset.mpr (hs x (List.mem_toFinset.mp hx))
  have hc : a.toFinset.card ≤ b.toFinset.card := by
    rw [List.toFinset_card_of_nodup ha, List.toFinset_card_of_nodup hb]; omega
  exact (Finset.eq_of_subset_of_card_le sub hc).symm

private lemma look_sound {word : Nat → Nat} {w cw n k : Nat} (hT : ∀ i < n, Good k (entry word w cw i))
    {x : List Sig} (hx : x.Nodup) (h : look word w cw n x = true) : ∀ m ≤ k, ¬Live m 0 x.toFinset := by
  simp only [look, lookC, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hz, hs⟩ := h
  rcases tget_sound (word := word) (w := w) (cw := cw) (key := hk x) (f := 16) (lo := 0) (hi := n) with h0 | ⟨i, -, hi, he⟩
  · exact absurd h0 hz
  have g := hT i hi
  simp only [entry, he] at g
  rw [← setEq_sound g.1 hx hs]
  exact g.2

private lemma chk_good {S : Nat} {word : Nat → Nat} {w cw n : Nat} (hT : ∀ i < n, Good S (entry word w cw i))
    {v : List Sig} (h : chk S word w cw n v = true) : Good (S+1) v := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hn⟩ := h
  refine ⟨hv, fun m hm live => ?_⟩
  have st := reduced_step (u := fun _ => true) (b := fun x => !(look word w cw n x)) live (by omega) hv rfl
    (fun _ _ _ _ _ => rfl) (by
      intro x hx l hl lx
      cases hc : look word w cw n x with
      | false => simp [hc]
      | true => exact absurd lx (look_sound hT hx hc l hl))
  rw [st] at hn
  exact absurd hn (by simp)

private lemma base_good {v : List Sig} (h : base v = true) : Good 5 v := by
  simp only [base, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hn⟩ := h
  refine ⟨hv, fun m hm live => ?_⟩
  rw [search_complete live 5 hm v hv rfl] at hn
  exact absurd hn (by simp)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_0 : segB (fun i => base (entry tw5 tb5 tc5 i)) 0 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_256 : segB (fun i => base (entry tw5 tb5 tc5 i)) 256 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_512 : segB (fun i => base (entry tw5 tb5 tc5 i)) 512 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_768 : segB (fun i => base (entry tw5 tb5 tc5 i)) 768 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_1024 : segB (fun i => base (entry tw5 tb5 tc5 i)) 1024 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_1280 : segB (fun i => base (entry tw5 tb5 tc5 i)) 1280 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_1536 : segB (fun i => base (entry tw5 tb5 tc5 i)) 1536 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_1792 : segB (fun i => base (entry tw5 tb5 tc5 i)) 1792 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_2048 : segB (fun i => base (entry tw5 tb5 tc5 i)) 2048 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb5_2304 : segB (fun i => base (entry tw5 tb5 tc5 i)) 2304 134 = true := by decide +kernel
private theorem ok5 : ∀ i < tn5, Good 5 (entry tw5 tb5 tc5 i) := by
  intro i hi
  have hf : (fun i => base (entry tw5 tb5 tc5 i)) i = true := by
    change i < 2438 at hi
    rcases Nat.lt_or_ge i 256 with h | h
    · exact segB_ok cb5_0 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 512 with h | h
    · exact segB_ok cb5_256 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 768 with h | h
    · exact segB_ok cb5_512 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1024 with h | h
    · exact segB_ok cb5_768 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1280 with h | h
    · exact segB_ok cb5_1024 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1536 with h | h
    · exact segB_ok cb5_1280 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1792 with h | h
    · exact segB_ok cb5_1536 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 2048 with h | h
    · exact segB_ok cb5_1792 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 2304 with h | h
    · exact segB_ok cb5_2048 i (by omega) (by omega)
    exact segB_ok cb5_2304 i (by omega) (by omega)
  exact base_good hf
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_0 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 0 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_256 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 256 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_512 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 512 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_768 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 768 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_1024 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 1024 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_1280 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 1280 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_1536 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 1536 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_1792 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 1792 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_2048 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 2048 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_2304 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 2304 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_2560 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 2560 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_2816 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 2816 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_3072 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 3072 256 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb6_3328 : segB (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) 3328 151 = true := by decide +kernel
private theorem ok6 : ∀ i < tn6, Good 6 (entry tw6 tb6 tc6 i) := by
  intro i hi
  have hf : (fun i => chk 5 tw5 tb5 tc5 tn5 (entry tw6 tb6 tc6 i)) i = true := by
    change i < 3479 at hi
    rcases Nat.lt_or_ge i 256 with h | h
    · exact segB_ok cb6_0 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 512 with h | h
    · exact segB_ok cb6_256 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 768 with h | h
    · exact segB_ok cb6_512 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1024 with h | h
    · exact segB_ok cb6_768 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1280 with h | h
    · exact segB_ok cb6_1024 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1536 with h | h
    · exact segB_ok cb6_1280 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 1792 with h | h
    · exact segB_ok cb6_1536 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 2048 with h | h
    · exact segB_ok cb6_1792 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 2304 with h | h
    · exact segB_ok cb6_2048 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 2560 with h | h
    · exact segB_ok cb6_2304 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 2816 with h | h
    · exact segB_ok cb6_2560 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 3072 with h | h
    · exact segB_ok cb6_2816 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 3328 with h | h
    · exact segB_ok cb6_3072 i (by omega) (by omega)
    exact segB_ok cb6_3328 i (by omega) (by omega)
  exact chk_good ok5 hf
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_0 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 0 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_64 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 64 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_128 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 128 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_192 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 192 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_256 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 256 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_320 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 320 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_384 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 384 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_448 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 448 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_512 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 512 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_576 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 576 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_640 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 640 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_704 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 704 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_768 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 768 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb7_832 : segB (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) 832 59 = true := by decide +kernel
private theorem ok7 : ∀ i < tn7, Good 7 (entry tw7 tb7 tc7 i) := by
  intro i hi
  have hf : (fun i => chk 6 tw6 tb6 tc6 tn6 (entry tw7 tb7 tc7 i)) i = true := by
    change i < 891 at hi
    rcases Nat.lt_or_ge i 64 with h | h
    · exact segB_ok cb7_0 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 128 with h | h
    · exact segB_ok cb7_64 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 192 with h | h
    · exact segB_ok cb7_128 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 256 with h | h
    · exact segB_ok cb7_192 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 320 with h | h
    · exact segB_ok cb7_256 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 384 with h | h
    · exact segB_ok cb7_320 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 448 with h | h
    · exact segB_ok cb7_384 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 512 with h | h
    · exact segB_ok cb7_448 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 576 with h | h
    · exact segB_ok cb7_512 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 640 with h | h
    · exact segB_ok cb7_576 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 704 with h | h
    · exact segB_ok cb7_640 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 768 with h | h
    · exact segB_ok cb7_704 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 832 with h | h
    · exact segB_ok cb7_768 i (by omega) (by omega)
    exact segB_ok cb7_832 i (by omega) (by omega)
  exact chk_good ok6 hf
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb8_0 : segB (fun i => chk 7 tw7 tb7 tc7 tn7 (entry tw8 tb8 tc8 i)) 0 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb8_8 : segB (fun i => chk 7 tw7 tb7 tc7 tn7 (entry tw8 tb8 tc8 i)) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb8_16 : segB (fun i => chk 7 tw7 tb7 tc7 tn7 (entry tw8 tb8 tc8 i)) 16 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cb8_24 : segB (fun i => chk 7 tw7 tb7 tc7 tn7 (entry tw8 tb8 tc8 i)) 24 8 = true := by decide +kernel
private theorem ok8 : ∀ i < tn8, Good 8 (entry tw8 tb8 tc8 i) := by
  intro i hi
  have hf : (fun i => chk 7 tw7 tb7 tc7 tn7 (entry tw8 tb8 tc8 i)) i = true := by
    change i < 32 at hi
    rcases Nat.lt_or_ge i 8 with h | h
    · exact segB_ok cb8_0 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 16 with h | h
    · exact segB_ok cb8_8 i (by omega) (by omega)
    rcases Nat.lt_or_ge i 24 with h | h
    · exact segB_ok cb8_16 i (by omega) (by omega)
    exact segB_ok cb8_24 i (by omega) (by omega)
  exact chk_good ok7 hf
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rootOK : chk 8 tw8 tb8 tc8 tn8 raw = true := by decide +kernel
private lemma excludedRaw {m : Nat} (h : Live m 0 raw.toFinset) (hk : m ≤ 9) : False :=
  (chk_good ok8 rootOK).2 m hk h
private theorem fullRoot : ∀ b : Fin 64, unionSep false (pickBits raw b.val) = top → pickBits raw b.val = raw := by decide +kernel

theorem refute (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C) (hsize : C.size ≤ 9)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (17215830545381517960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
  have hf : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    obtain ⟨ho,n⟩ := hm g hg
    change g.op = .and ∨ g.op = .or at ho
    exact ⟨by rcases ho with h|h <;> simp [h], n⟩
  obtain ⟨m,t,S,hk,hn,live,sub⟩ := extract C.gates raw hf (circuit_target C hf hrep)
  have hzero : C.gates.countP (fun g => isNot g.op) = 0 := by
    apply List.countP_eq_zero.mpr
    intro g hg
    have h := (hm g hg).1
    change g.op = .and ∨ g.op = .or at h
    rcases h with h|h <;> simp [h,isNot]
  have ht : t = 0 := by omega
  subst t
  let v := raw.filter (fun a => decide (a ∈ S))
  have hv : v.Nodup := raw_nodup.filter _
  have eq : v.toFinset = S := by
    ext a
    simp only [v,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨sub a h,h⟩⟩
  obtain ⟨b,hb,cover⟩ := filter_eq_pickBits (fun a => decide (a ∈ S)) raw
  have bound : b < 64 := by simpa [raw] using hb
  have hc : unionSep false v = top := by simpa using live_cover live eq
  have fixed : v = raw := cover.trans (fullRoot ⟨b,bound⟩ (cover ▸ hc))
  rw [fixed] at eq
  exact excludedRaw (eq.symm ▸ live) (hk.trans hsize)

end PEqualNP.Outside.V_meta_76589__k10_aux.Core

open PEqualNP.Outside.V_meta_76589__k10_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.V_meta_76589__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830545381517960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830545381517960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  constructor
  · exact ⟨⟨[⟨.or,[1,5]⟩,⟨.and,[3,5]⟩,⟨.or,[3,6]⟩,⟨.or,[2,7]⟩,⟨.and,[1,9]⟩,⟨.and,[2,3]⟩,⟨.or,[4,11]⟩,⟨.and,[0,8]⟩,⟨.and,[10,12]⟩,⟨.or,[13,14]⟩], 15⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · intro t ht
    obtain ⟨C, hm, hs, he⟩ := toMono t ht
    by_contra! h
    exact Core.refute C hm (hs.trans (by omega)) he
