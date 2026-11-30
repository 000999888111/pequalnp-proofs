import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91602.Model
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
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> simp_all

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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
    simp only [mass_cons,List.length_cons,cost,ite_eq_left ha,ih (fun x hx => hc x (by simp [hx]))]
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
      (correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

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

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (_raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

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

def asRow (cols : Nat → Bits) (i : Fin 128) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 6 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp)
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
  rw [leq,ite_eq_right (by omega)] at test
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
    · exact List.Sublist.cons_cons _ (ih _)
    · exact List.Sublist.cons _ (ih _)

end PEqualNP.Outside.L_meta_91602.Model

namespace PEqualNP.Outside.L_meta_91602
open PEqualNP.Outside.L_meta_91602.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Atlas := Nat × List Decor × Sig × (Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → Nat) × (Nat → Nat → Nat) × List (Sig × Nat) × List Move

def top (g : Atlas) := g.1
def first (g : Atlas) := g.2.1
def target (g : Atlas) := g.2.2.1
def count (g : Atlas) := g.2.2.2.1
def record (g : Atlas) := g.2.2.2.2.1
def tip (g : Atlas) := g.2.2.2.2.2.1
def locate (g : Atlas) := g.2.2.2.2.2.2.1
def items (g : Atlas) (k i : Nat) : List Decor :=
  let d := top g-k
  let v := record g k i
  selectLive (v >>> (10*d)) (decodeBank d v (first g))
def vals (g : Atlas) (k i : Nat) := (items g k i).map Prod.fst
def roots (g : Atlas) := (first g).map Prod.fst

def cuts (g : Atlas) := g.2.2.2.2.2.2.2.1
def sliceDomain (g : Atlas) (j : Nat) : Sig := ((cuts g).getD j (one,0)).1
def sliceBound (g : Atlas) (j : Nat) : Nat := ((cuts g).getD j (one,0)).2

def projectChoices (raw : List Sig) (v bits : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let a := raw.getD (v &&& 15) zero
    let b := raw.getD ((v >>> 4) &&& 15) zero
    let choice := ((v >>> 8) &&& 3, a, b)
    let later := projectChoices (raw ++ [choiceVal choice]) (v >>> 10) (bits >>> 1) n
    if bits &&& 1 == 1 then choice :: later else later

def deadTest (g : Atlas) (ws : List Sig) (k i hint : Nat) : Bool :=
  let j := hint % 16 - 1
  let d := sliceDomain g j
  let cs := projectChoices (roots g) (record g k i) (hint >>> 4) (top g-k)
  (makePool true d (roots g) cs).any (fun pool => poolCut true d (sliceBound g j) k cs.length pool ws)

def mirrorSteps (g : Atlas) : List Move := g.2.2.2.2.2.2.2.2

def variant (g : Atlas) (code : Nat) (ws : List Sig) : List Sig :=
  if code % 2 == 1 then ws.map (movedWord (mirrorSteps g).reverse) else ws

theorem variant_ok {g k ws} (mirror : autoOK (target g) (mirrorSteps g) = true)
    (h : Impossible true (target g) k (List.toFinset ws)) (code : Nat) :
    Impossible true (target g) k (variant g code ws).toFinset := by
  unfold variant
  split
  · exact rotate_excluded h _ mirror
  · exact h

def links (g : Atlas) (k tag : Nat) : List (List Sig) :=
  let code := locate g k tag
  let row := code / 2
  if row < count g k then [variant g code (vals g k row)] else []

def checkRow (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  let h := tip g k i
  decide vs.Nodup && !vs.contains (target g) &&
    (if h != 0 then decide (h % 16 - 1 < (cuts g).length) && deadTest g vs k i h else
      testAll (k,ws.length,ws,preCov true ws,[],links g (k-1)) ws)

def Ready (g : Atlas) (r s : Fin 128 → Row) :=
  properPairs (target g) r s ∧ (∀ a ∈ first g, faithful r s a) ∧
    autoOK (target g) (mirrorSteps g) = true ∧
    ∀ k i, i < count g k → tip g k i ≠ 0 →
      (tip g k i % 16 - 1 < (cuts g).length) → Slice true (roots g) (target g) (sliceDomain g (tip g k i % 16 - 1)) (sliceBound g (tip g k i % 16 - 1))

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
          exact variant_ok ready.2.2.1 (ih (k-1) (by omega) (fun l hl => good l (by omega)) _ le) _
        next => simp at hx
    · simp only [bne_iff_ne.mpr hn, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have test := h.2.2
      simp only [deadTest,Option.any_eq_true] at test
      obtain ⟨bank,he,hc⟩ := test
      exact poolCut_sound (ready.2.2.2 k i hi hn h.2.1) _ he h.1.1 hc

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

end PEqualNP.Outside.L_meta_91602

namespace PEqualNP.Outside.L_meta_91602
open PEqualNP.Outside.L_meta_91602.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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





def cut0K2 : Nat → Nat
  | 0 => 0x42350e32
  | _ => 0

def cut0K3 : Nat → Nat
  | 0 => 0x2811aa0a85f32dc65b4cae994d32
  | _ => 0

def cut0K4 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def cut0N (k : Nat) : Nat :=
  match k with
  | 2 => 1
  | 3 => 5
  | 4 => 1
  | _ => 0

def cut0R (k i : Nat) : Nat :=
  match k with
  | 2 => packedAt cut0K2 (i*26) 26
  | 3 => packedAt cut0K3 (i*15) 15
  | 4 => packedAt cut0K4 (i*4) 4
  | _ => 0

def cut0H (_k _i : Nat) : Nat := 0

def cut0I (k h : Nat) : Nat :=
  match k with
  | 2 => packedAt cut0K2 (27+((h/1+packedAt cut0K2 (26+(h % 1)*1) 1) % 2)*2) 2
  | 3 => packedAt cut0K3 (78+((h/1+packedAt cut0K3 (75+(h % 1)*3) 3) % 8)*4) 4
  | 4 => packedAt cut0K4 (5+((h/1+packedAt cut0K4 (4+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def cut0Pos : Nat → Bits
  | 1 => 0x7f55527f55527f55527f55527f55527f
  | 2 => 0xc9aaafc9aaafc9aaafc9aaafc9aaafc9
  | 3 => 0x92f0f492f0f492f0f492f0f492f0f492
  | 4 => 0x24ff0924ff0924ff0924ff0924ff0924
  | _ => 0

def cut0Neg : Nat → Bits
  | 1 => 0x3f00003f00003f00003f00003f00003f
  | 2 => 0xc0000fc0000fc0000fc0000fc0000fc0
  | 3 => 0xf0f000f0f000f0f000f0f000f0f000
  | 4 => 0xff0000ff0000ff0000ff0000ff0000
  | _ => 0

def cut0Atlas : Atlas := ⟨4, rawDecor 30 cut0Pos cut0Neg, 0xfcfcfcc0fcfcfcc0, cut0N, cut0R, cut0H, cut0I, [], []⟩

def cut1K3 : Nat → Nat
  | 0 => 0x389d3870288f9e266130f18208203a392a1049d3891a01191066c515246538b0818d162e14a244e2c92053403c102d90732b541ccad90632b5418cb34c832ae42cc6b50b31ae428c6b50a31d5310c6790f219d43c86790e219d43887948421af424c2b10930b7414c2d10530ae420c2b50830b6410c2d504309f43482710d20b741482d105209e43082750c20b641082d504209f43442710d10af42442b109109e43042750c10ae42042b50810
  | _ => 0

def cut1K4 : Nat → Nat
  | 0 => 0x3013030a030c2472e614b28c3049a230aa63968107868b008e20fd00fe65f8cbe997c32fe63f8c7e98fc31fe43f887e90fc21fe61f8c3e987c30fe41f883e907c20fe21f843e887c10
  | _ => 0

def cut1K5 : Nat → Nat
  | 0 => 0x10f
  | _ => 0

def cut1N (k : Nat) : Nat :=
  match k with
  | 3 => 39
  | 4 => 24
  | 5 => 1
  | _ => 0

def cut1R (k i : Nat) : Nat :=
  match k with
  | 3 => packedAt cut1K3 (i*26) 26
  | 4 => packedAt cut1K4 (i*15) 15
  | 5 => packedAt cut1K5 (i*4) 4
  | _ => 0

def cut1H (_k _i : Nat) : Nat := 0

def cut1I (k h : Nat) : Nat :=
  match k with
  | 3 => packedAt cut1K3 (1068+((h/9+packedAt cut1K3 (1014+(h % 9)*6) 6) % 45)*7) 7
  | 4 => packedAt cut1K4 (390+((h/6+packedAt cut1K4 (360+(h % 6)*5) 5) % 32)*6) 6
  | 5 => packedAt cut1K5 (5+((h/1+packedAt cut1K5 (4+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def cut1Pos : Nat → Bits
  | 0 => 0xfffd575ffd57affffeabaffeabd7ffff
  | 2 => 0xcaa6bcf326be7a65535e79935f3d32a9
  | 3 => 0x14cbe8fc4be87d8a65f47e25f43ec532
  | 4 => 0x2713ffa093fdd01389ffd049fee809c4
  | _ => 0

def cut1Neg : Nat → Bits
  | 0 => 0x3fe00000fc00001ff000007e00000ff8
  | 2 => 0xc0003cf3003e7e60001e79801f3f3000
  | 3 => 0x3c0fc03c07f8001e07e01e03fc000
  | 4 => 0x3ff0003ff800001ff8001ffc00000
  | _ => 0

def cut1Atlas : Atlas := ⟨5, rawDecor 29 cut1Pos cut1Neg, 0xfaaaaaa0faaaaaa0, cut1N, cut1R, cut1H, cut1I, [], []⟩

def cut2K3 : Nat → Nat
  | 0 => 0x240d1a71a1cf0a0288a1a309d38c3a18b1f2098ca72a1502738913a74a3c1174e9d39b4e110a74e393a726445881234005100400206d90732b541ccad90632b5418cb34c832ae42cc6b50b31ae428c6b50a31d5310c6790f219d43c86790e219d43887948421af424c2b10930b7414c2d10530ae420c2b50830b6410c2d504309f43482710d20b741482d105209e43082750c20b641082d504209f43442710d10af42442b109109e43042750c10ae42042b50810
  | _ => 0

def cut2K4 : Nat → Nat
  | 0 => 0x14a2c8b04b0c1ac30030c24bb0730c30c30c20a842963864309b0c0cc02c18c1e2300090811c7fe65f8cbe997c32fe63f8c7e98fc31fe43f887e90fc21fe61f8c3e987c30fe41f883e907c20fe21f843e887c10
  | _ => 0

def cut2K5 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def cut2N (k : Nat) : Nat :=
  match k with
  | 3 => 39
  | 4 => 24
  | 5 => 1
  | _ => 0

def cut2R (k i : Nat) : Nat :=
  match k with
  | 3 => packedAt cut2K3 (i*26) 26
  | 4 => packedAt cut2K4 (i*15) 15
  | 5 => packedAt cut2K5 (i*4) 4
  | _ => 0

def cut2H (_k _i : Nat) : Nat := 0

def cut2I (k h : Nat) : Nat :=
  match k with
  | 3 => packedAt cut2K3 (1068+((h/9+packedAt cut2K3 (1014+(h % 9)*6) 6) % 54)*7) 7
  | 4 => packedAt cut2K4 (396+((h/6+packedAt cut2K4 (360+(h % 6)*6) 6) % 45)*6) 6
  | 5 => packedAt cut2K5 (5+((h/1+packedAt cut2K5 (4+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def cut2Pos : Nat → Bits
  | 0 => 0xfffd5b6ffd5bb7fffeadb7feaddbffff
  | 1 => 0x9aa6b6da66b76d4d535b6d335bb6a6a9
  | 3 => 0x24cbe4fc8be47e9265f27e45f23f4932
  | 4 => 0x4713ff9113fec82389ffc889ff6411c4
  | _ => 0

def cut2Neg : Nat → Bits
  | 0 => 0x77e00001dc00003bf00000ee00001df8
  | 1 => 0x880036da20376f44001b6d101bb7a200
  | 3 => 0x3c0fc03c07f8001e07e01e03fc000
  | 4 => 0x3ff0003ff800001ff8001ffc00000
  | _ => 0

def cut2Atlas : Atlas := ⟨5, rawDecor 27 cut2Pos cut2Neg, 0xeeaaaa88eeaaaa88, cut2N, cut2R, cut2H, cut2I, [], []⟩

def cut3K2 : Nat → Nat
  | 0 => 0xd02c320c020d030043808010
  | _ => 0

def cut3K3 : Nat → Nat
  | 0 => 0x6166366064566666202f185c30dc41b083b087410
  | _ => 0

def cut3K4 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def cut3N (k : Nat) : Nat :=
  match k with
  | 2 => 3
  | 3 => 6
  | 4 => 1
  | _ => 0

def cut3R (k i : Nat) : Nat :=
  match k with
  | 2 => packedAt cut3K2 (i*26) 26
  | 3 => packedAt cut3K3 (i*15) 15
  | 4 => packedAt cut3K4 (i*4) 4
  | _ => 0

def cut3H (_k _i : Nat) : Nat := 0

def cut3I (k h : Nat) : Nat :=
  match k with
  | 2 => packedAt cut3K2 (81+((h/1+packedAt cut3K2 (78+(h % 1)*3) 3) % 5)*3) 3
  | 3 => packedAt cut3K3 (95+((h/1+packedAt cut3K3 (90+(h % 1)*5) 5) % 17)*4) 4
  | 4 => packedAt cut3K4 (5+((h/1+packedAt cut3K4 (4+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def cut3Pos : Nat → Bits
  | 0 => 0xffffffffffffffffffffffffffffffff
  | 1 => 0xf7ad6f7ad6f7ad6f7ad6f7ad6f7ad6f7
  | 2 => 0xbdd6bbdd6bbdd6bbdd6bbdd6bbdd6bbd
  | 4 => 0x4affd4affd4affd4affd4affd4affd4a
  | _ => 0

def cut3Neg : Nat → Bits
  | 0 => 0xef18def18def18def18def18def18def
  | 1 => 0x73a5273a5273a5273a5273a5273a5273
  | 2 => 0x9cc639cc639cc639cc639cc639cc639c
  | 4 => 0xffc00ffc00ffc00ffc00ffc00ffc00
  | _ => 0

def cut3Atlas : Atlas := ⟨4, rawDecor 23 cut3Pos cut3Neg, 0xa8a88080a8a88080, cut3N, cut3R, cut3H, cut3I, [], []⟩

def cut4K2 : Nat → Nat
  | 0 => 0x1344420096418ca390a318c424c2510530
  | _ => 0

def cut4K3 : Nat → Nat
  | 0 => 0x331032b330a182f195c32bc6370c6f985d30
  | _ => 0

def cut4K4 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def cut4N (k : Nat) : Nat :=
  match k with
  | 2 => 4
  | 3 => 6
  | 4 => 1
  | _ => 0

def cut4R (k i : Nat) : Nat :=
  match k with
  | 2 => packedAt cut4K2 (i*26) 26
  | 3 => packedAt cut4K3 (i*15) 15
  | 4 => packedAt cut4K4 (i*4) 4
  | _ => 0

def cut4H (_k _i : Nat) : Nat := 0

def cut4I (k h : Nat) : Nat :=
  match k with
  | 2 => packedAt cut4K2 (107+((h/1+packedAt cut4K2 (104+(h % 1)*3) 3) % 7)*4) 4
  | 3 => packedAt cut4K3 (94+((h/1+packedAt cut4K3 (90+(h % 1)*4) 4) % 12)*4) 4
  | 4 => packedAt cut4K4 (5+((h/1+packedAt cut4K4 (4+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def cut4Pos : Nat → Bits
  | 0 => 0xdf5d77df5d77df5d77df5d77df5d77df
  | 1 => 0x75b6dd75b6dd75b6dd75b6dd75b6dd75
  | 2 => 0xbaebaebaebaebaebaebaebaebaebaeba
  | 4 => 0x20fff820fff820fff820fff820fff820
  | _ => 0

def cut4Neg : Nat → Bits
  | 0 => 0xc30c30c30c30c30c30c30c30c30c30c3
  | 1 => 0x3430cd3430cd3430cd3430cd3430cd34
  | 2 => 0x38c30e38c30e38c30e38c30e38c30e38
  | 4 => 0xfff000fff000fff000fff000fff000
  | _ => 0

def cut4Atlas : Atlas := ⟨4, rawDecor 23 cut4Pos cut4Neg, 0xe8e8a8a8e8e8a8a8, cut4N, cut4R, cut4H, cut4I, [], []⟩

def cut5K2 : Nat → Nat
  | 0 => 0x982320c020d030043808010
  | _ => 0

def cut5K3 : Nat → Nat
  | 0 => 0x33331330b3331a282f185c30dc41b083b087410
  | _ => 0

def cut5K4 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def cut5N (k : Nat) : Nat :=
  match k with
  | 2 => 3
  | 3 => 6
  | 4 => 1
  | _ => 0

def cut5R (k i : Nat) : Nat :=
  match k with
  | 2 => packedAt cut5K2 (i*26) 26
  | 3 => packedAt cut5K3 (i*15) 15
  | 4 => packedAt cut5K4 (i*4) 4
  | _ => 0

def cut5H (_k _i : Nat) : Nat := 0

def cut5I (k h : Nat) : Nat :=
  match k with
  | 2 => packedAt cut5K2 (80+((h/1+packedAt cut5K2 (78+(h % 1)*2) 2) % 4)*3) 3
  | 3 => packedAt cut5K3 (94+((h/1+packedAt cut5K3 (90+(h % 1)*4) 4) % 16)*4) 4
  | 4 => packedAt cut5K4 (5+((h/1+packedAt cut5K4 (4+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def cut5Pos : Nat → Bits
  | 0 => 0xffffffffffffffffffffffffffffffff
  | 1 => 0xb7adeb7adeb7adeb7adeb7adeb7adeb7
  | 2 => 0x5dd775dd775dd775dd775dd775dd775d
  | 3 => 0xeafabeafabeafabeafabeafabeafabea
  | _ => 0

def cut5Neg : Nat → Bits
  | 0 => 0x6f1bc6f1bc6f1bc6f1bc6f1bc6f1bc6f
  | 1 => 0x93a4e93a4e93a4e93a4e93a4e93a4e93
  | 2 => 0x1cc731cc731cc731cc731cc731cc731c
  | 3 => 0xe0f83e0f83e0f83e0f83e0f83e0f83e0
  | _ => 0

def cut5Atlas : Atlas := ⟨4, rawDecor 15 cut5Pos cut5Neg, 0xa880a880a880a880, cut5N, cut5R, cut5H, cut5I, [], []⟩

def cut6K2 : Nat → Nat
  | 0 => 0x341402096418ca390a318c424c2510530
  | _ => 0

def cut6K3 : Nat → Nat
  | 0 => 0x198d480502f195c32bc6370c6f985d30
  | _ => 0

def cut6K4 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def cut6N (k : Nat) : Nat :=
  match k with
  | 2 => 4
  | 3 => 6
  | 4 => 1
  | _ => 0

def cut6R (k i : Nat) : Nat :=
  match k with
  | 2 => packedAt cut6K2 (i*26) 26
  | 3 => packedAt cut6K3 (i*15) 15
  | 4 => packedAt cut6K4 (i*4) 4
  | _ => 0

def cut6H (_k _i : Nat) : Nat := 0

def cut6I (k h : Nat) : Nat :=
  match k with
  | 2 => packedAt cut6K2 (107+((h/1+packedAt cut6K2 (104+(h % 1)*3) 3) % 6)*4) 4
  | 3 => packedAt cut6K3 (93+((h/1+packedAt cut6K3 (90+(h % 1)*3) 3) % 8)*4) 4
  | 4 => packedAt cut6K4 (5+((h/1+packedAt cut6K4 (4+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def cut6Pos : Nat → Bits
  | 0 => 0xdf5df5df5df5df5df5df5df5df5df5df
  | 1 => 0x75b75b75b75b75b75b75b75b75b75b75
  | 2 => 0xbaebaebaebaebaebaebaebaebaebaeba
  | 3 => 0xe0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0
  | _ => 0

def cut6Neg : Nat → Bits
  | 0 => 0xc30c30c30c30c30c30c30c30c30c30c3
  | 1 => 0x34334334334334334334334334334334
  | 2 => 0x38c38c38c38c38c38c38c38c38c38c38
  | 3 => 0xc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0
  | _ => 0

def cut6Atlas : Atlas := ⟨4, rawDecor 15 cut6Pos cut6Neg, 0xe8a8e8a8e8a8e8a8, cut6N, cut6R, cut6H, cut6I, [], []⟩

def minorK2 : Nat → Nat
  | 0 => 0x408830681124b28e0a188610504245651c14310c10
  | _ => 0

def minorK3 : Nat → Nat
  | 0 => 0x5a16b52c625ac853812b584cb5800004141410094414141009481e879954310c2181d86dd54310f20c1a651c14310f20a0c825954310c20c19651c14310c20c88641c1430c82081d86dd54310f10c1a651c14310f10a14815954310c10c19651c14310c10c90641c1430c410
  | _ => 0

def minorK4 : Nat → Nat
  | 0 => 0x9864e63148414c326b18a420a61c350c5210530cacc6288829865563144414c38aa18a220a611bdca65085308eee3328429866521994214c332908ca10a61c94875408530c3cc62a0429861d63150214c392908a810a611b5d85208530c9cc6290429864d63148214c2b2b88a410a611d5d85108530cacc6288429865563144214c2b2b90a210a61879d165d0c30c3ae8b2e861861c42597430c30e20acba186187d0165d0c30c3a80b2e861861d5498b430c30eaa4c3a1861475d743908308b8e6b28841861f43594420c30fbb2a919061871d9548c830e1ee4aa4641870c72552320c387312a91906187989548c830c3ec0aa4641861d60552320c30eaa4c3190610f9d16590430a3aeba1c821843d74594410c22e39aca2086187d0d6510430c3eecaa4621861c76552310c38bb8aa918861c51c5548c430e2cc2aa4621861e61552310c30fb02a91886187581548c430c3aa9314621866521d94210c22e39aca10861994856508430e4a432a0421861f63550210c30e31aa810861c948554084308b8e6b2c879045d73d9543c828fbaa8621e41475d54310f20c3ccaa18879061c6550c43c82cc3828621e418794d6414c208beeca98a61061d6454c530832ab0aa629841179ce6590c20c9864b2c861046d7598a430822eb98caa18411d9c46550c208eae232a861046d751894308326a98c4a18411e5d46050c208d8e4b28861061f6550c430830eb2a8621841661c14310c20c9acaa18641068c6450c32082e438286190419554563144208bee6b2c621045c735943108236392ca18841930c9650c420acaeb288421054d750ca300830f29ac8180418754d640c020d1864b20601045c7359643c422eb9ecaa1e2147dd54310f10a3aeaa18878861e6550c43c430e32a8621e21661c14310f108daed29065884757598432c42f138864106218794d6414c108beeca98a60861d6454c5304326b12a629821179ce6590c10ca862b2c860847575986430422eb98caa18211b9c86550c108dae432a860847575185430432aa98c2a18211e5d46050c108e8e2b28860861f6550c430430eb2a8621821661c14310c10c9aa4b18a40845d7698c520430f324c62902117dd96314810c3cc8b18a40861d6458c5204326b1cc4290219558e61148108bee6b2c640846d7694a320423abacc319021171cd650c8108e8e2b28640865431594320432ab2a8618821a5191430c410ba0e0a1862085657594821042aaba863180218794d640c010c3aa6b2060086943159030042f139063900211d5d661080109caec1084008565750842004332b284210021f00c83108010dc2ec10840085e17608420042f1ba84210021d85d42108010bc2ea10840086e36508420043b13284210021d85942108010dc2ca10840086616508420042f13984210021781cc2108010
  | 1 => 0x12c9e2d34e129c18202900a404b278b49384a506080a4069528a1292142002c18200200014821402140020214181080004128029020404a020212294428400583040010800200014c2140214003021410108000530a00200000000308041812904a00060424528000810209a020204181040d10204d1a49f751814310f0eba8c0a1887275d46050c4383aea3028621e9a701814310f0fa80c0a1887a69406050c43d32a03028621e1d501814310f0ca80c0a188787dd94394843c38eca1ca421f0f7250e5210f863928729087c39894394843c3cc4a1ca421d1c7050e5210f0eb0287290878750e6194843c3eeca1ca221e1c7650e5110f8bb8a8728887c51c54394443e2cc2a1ca221e1e6150e5110e8e3828728887875814394443c3a87314a221c5d75982438ca66b90c2a1865175d46050c32c38a8302861961e6450e510ca2ebacc121c630fdd16590a318bee6b2c8518e1d43596428c786a1ca521463a550e6190a31878e8b288518cd571189430c62eba8c0a1863871506050c31c3cc8a1ca418c5c73596420c636bb4a421063c350e52108318eaeb3088418e9543984420c70ea9cc9a9843a948664d4c21d4a42b26a610e4d5398b530872aa9cc3a9843a94866494c21c38a6b24a610ea521592530868f3a6a729843875935394c218beeca98a610f452154c5308672b94c2298430f5d26590c21cca4332c8610c5c73596430873290acb21843175cf6550c218daea3128610ce571189430863aba8c2a1843395c86150c218bce73288610d1f7550c430868ebaa8621843879954310c21c38caa188610f852150c430876290ec6a8043b14846354021d8a43318a010ec52158c500863dbb2a028043879914394b30e1a87290859861e6450e51cc38aa1ca220e610f9d3650873087ae9b28439846d7694821cc2b2b8ca410e611d5da5108730acae5288439861f54988438c30faa4c221c610fdd16590a30878e8b28851845f73594428c326b106528c610fdd16590630878e8b28831845f73594418c2aab8ca418c610fdd16508630878e8b28431845f73594218c30e328872046187dd26590d30c38e932c869861e40996434c30e204cb21a61c350f6414930a9ce7320a49854d73990524c2a6b98c829261c350c6414930e1ae9218a49854e7090c524c2a63848629261c39024314930e1881218a49854d73184524c332b08c2292618750e6590930e1a86294849864e63148424c326b18a421261c350c5210930e2a87b20a29855673990514c2aab9cc828a61555cc6414530e2a86320a2987157490c514c2ab3848628a61551c24314530e2c81218a2987144090c514c2aab98c428a61995886214530e2a87210a29855673108514c2aab988428a61c550c4214530878e932c829861d43996414c386a18a520a61c550c519053087ee932882
  | 2 => 0x4446d57876a113402a4c4f66647a4e5aa6e07e8c4f475c78288d2529ac4fa761ac50728eb9b83b022352153588d799225a5420467e764b14f395a4124be19a769d965388e6209719d0916410d66cee40a07828330f82b2f49510d1f1d45c37c9b3ccdc1c5206f89a55d3d789100fd922f14c9d980129a8930260c8393dd25909685457e1096c888c48250e090a457cff56a76229c24167676250902764ac8c989ce8483d2a2762da762c0280be137d1371bd6b9713b644e72aa2d329967a2336d1a789cef038da7f8de248304850627d520da2a11a296b4cc9da766395e49dc158a7687276621345127660610168949da645547351c1618a088d88348e398ea0d4a2768ece09d9ee2797f16c6e8f276734895d46a56e2b21e545e9fd629e758e76682766ea767d46524c6319c8d405b64116a2b19a61d738b8ab978105a52d00c35430e82800a1de0343d53731410061b759c6634250606413d420a52941cbf25cba7e9848b1b306a60359e422176352764c88e9d9f238cf0938b29d9f767508425720891e200f19a95649870138ec22e002e496050fc0d1009d8fe9d89c42e249d9b700a2087d1959dc40e0413e1a1764fa6985e8e0903545471e341c9b99d86c7b2769997b7cc6d876561002063276838db615143edc30b92e62e764be166b9f17a9ff0303c46cdd64cea5ba7652276748cf53652476762de76651d5861f85de7685448740b5079c834412744ed2187672e68895035b5b14e87c51406456016c20c211fc9d92231a2f76e1e5760b3f5d4654f5134e435d1c2ccce899e081460771974595c4c2443618944a708ca3073cbb591a59d9439d8585667652d2479a7638676260ae444748644c159588a2763a5172980411d9c3e67607217818529b27683d18334b808d3c8fa144a83a6f1a9309af86a767c17c5bdbf321c97e560501541a19e80a585c11a09d38525749d82c1a5984fe469c8192d00a0f802271150808712c00468ad00e02034360fc04124032940f00046020003b0002ec5f0001016419010400086e1389a07c000701401c0d034a403c3d2e80b0080d0d402050050f01721c2e04c540d0011fc6e1800d0b01e02c080300403c0102c3f028660b8000000c070070340c0600101020000090a82d0d01e0000402c0a0100000c1f0000f00c000000d01001058150b80108400028020780b0c00303c0400011004020100888862210a8624442869a5a69425301040524b49284a402080420d0c40c841824a972830486206041000500171620a17104c400000c4082e20988282040c1840014004c58b162c4003000c0030702080838b14183020c102020838602902a142862930a162a483060c10ac92a588152c524142c549060c182159c548162814a9528188152c40a94081a54a9440b480c40a080c40a0f0842c5b0e18f1c00
  | 3 => 0x9d9c5518c06c8998f5de34d8f364f2701360024a60d864cd0a5f5820dda2599ab44d4e7d9613
  | _ => 0

def minorK5 : Nat → Nat
  | 0 => 0x432c427e650cb109f59432c427c650cb10d794c32c435d530cb10db94832c436d520cb10bd98432c42f5610cb10de59420c42f96508310fa98820c43eb5208310ded4820c43795208310fa14820c43eb3208310fa0c820c42fb6108310be58420c43ea2108310fa08420c42fa60d4c109f596530435f5394c109fd95530435f5354c10af99053042bd6414c10d794c530435d5314c10bb98853042ed6214c10be980530427f6590c109f996430427d6590c109f196430435e5390c10d754e43042f66190c10bd586430427f6550c109f995430427d6550c109f195430435e5350c10d754d43042f76150c10bd18543042fb6050c10be181430427f6510c109f994430427d6510c109f194430439d4310c10bdd84430427d6594810dbd4a520427e63948109f58e520436d32948109fd86520427e61948109f586520427c6194810db886520436c21948109fd82520427e60948109f582520436e2094810b798c52042dd6314810db54852042fa6014810d798c520427e63148109798c520435d63148109f58c520425d6314810db988520427e6214810dd984520427e6114810de980520427e60148109fd96320427e658c8109f596320427c658c810d7d4e320435c538c810db94a320436d528c810bd98632042f5618c8109fd94320427e650c8109f594320427c650c810d7d4c320435c530c810bdd843204375650c410bd5943104275650c410bd99031042f4640c410f598c31042f6630c410ddd4c31043d6530c410f554c3104375530c410f590c31043d5430c410bd98831043d6320c410f50c831042f7600c410fc98031043f1600c410bd58031043f2500c410dd94031043756508410bd59421042756508410bd98c21042f46308410f998821042f66208410ddd4821043e65208410f954821043755208410d954821042f76008410fc98021043f16008410bd58021043f25008410dd94021043e620084109fd96300427d658c010d794e300435d538c010bd98630042f5618c010f50c6300427f650c0109f994300427d650c0109f19430042be640c010af590300435e530c010d754c30042f6610c010bd58430043d4310c010de59720042f965c8010be98b200437b52c8010de54b20043f361c8010bed8720042f961c8010fc18720043f251c8010de94720043f331c8010fc0c720043f321c8010fc087200427f65080109f994200427d65080109f194200436e5208010db54820042f66108010bd58420043e42108010fa48020043f11008010de59420042f965080109e59420043ea6208010be988200437b5208010fa94820043e95208010de54820043eb3208010fa0c820042fb6108010fc98420043f16108010be58420043f25108010de94420043f33108010fc0c420043f32108010fa88420043f02108010fa08420043e02108010
  | 1 => 0x835f5390f20d714e43c827f6550f209f99543c827d6550f209f19543c835f5350f20d714d43c82fb6050f20be18143c827f6510f209f99443c827d6510f209f19443c835e5310f20d754c43c839d4310f209f98e51c827d6394720dd98651c83773194720ddc8651c837421947209fd8251c827e60947209f58251c827c6094720db88251c836c2094720ddc4251c837510947209fd9631c827e658c7209f59631c835e538c720d754e31c827f650c7209f99431c827d650c720d794c31c835d530c720bb98831c82ed620c720dd94431c8375510c720be983530827d6594c20d7d4e530827f6554c20d7d4d53082be6414c20af590530835e5314c20d754c53082f66114c20bd58453082fa6014c209fd96430827e6590c209f596430827c6590c20d794e430835d5390c20bb98a43082ed6290c209fd95430827e6550c209f595430827c6550c20d794d430835d5350c20bbd8943082ec6250c20bed8143082f86050c209fd94430827e6510c209f594430827c6510c20e750c43082ef6210c20db59432082ed650c8209b59432082ee640c820bb19032083ce630c820bb98c320836f530c820f394c32083cd530c820db54c32083ce430c820f350c32082ee610c820bbd8032083ea600c820fa58032082ed600c820fa940320836e500c8209f596510837751944209f98e510827d63944209fd8a510827e6294420dd4c651083772194420dd086510827f60944209f982510827d6094420dd84251082de6314420b758c51083755114420be980510827f658c4209f996310827d658c420d7d4e310835c538c420bb98a31082ed628c420f30ca3108376518c420dd546310827f650c4209f994310827d650c420d7d4c310835c530c420bbd8831083cc320c420db59421082ed65084209b59421082ee6308420bb18c21083e66108420bb984210836f5108420f994421083e55108420db54421083655108420bbd8021083ea6008420fa58021082ed6008420fa940210836e5008420f9840210827f658c0209f596300835e538c020d754e30082ee628c020bb58a30083cc328c0209fd94300827e650c0209f594300827c650c020af99030082bd640c020d794c300835d530c020bb98830082ed620c020f30c8300827f6590f109f99643c427d6590f109f19643c433e5490f10cf55243c435f5390f10d714e43c427f6550f109f99543c427d6550f109f19543c435f5350f10d714d43c42fb6050f10be18143c427f6510f109f99443c427d6510f109f19443c435e5310f10d754c43c439d4310f109f98e52c427d6394b10db98a52c436f3294b10db88652c436c2194b109fd8252c427e6094b109f58252c427c6094b10dbc8252c436d2094b10dd84252c43741094b109fd9632c427e658cb109f59632c427c658cb10d794e32c435d538cb109fd9
  | 2 => 0x3295030cf0ca540c33f6195030cf986540c33d6195030cf186540c33f3195030cf8c6540c33d3195030cf0c6540c33f2195030cf886540c33d2195030cfd82540c33e6095030cf582540c33c6095030cfcc2540c33e3095030cf4c2540c33c3095030cfc82540c33e2095030cf482540c33f1095030cf842540c33d1095030cfd8d540c33e6355030cf58d540c33c6355030c718d540c33f6255030cf989540c33d6255030cf189540c33f3255030cf8c9540c33d3255030cf0c9540c31c3255030cfd85540c33e6155030cf585540c33c6155030cfcc5540c33e3155030cf4c5540c33c3155030c70c5540c33f2155030cf885540c33d2155030cfd81540c33e6055030cf581540c33c6055030cfcc1540c31f3055030cf8c1540c33d3055030c74c1540c33c3055030cfc81540c33e2055030cf481540c33f1055030cf841540c33d1055030d7597430c2dd65d0c3097597430c39e64d0c30b7993430c35f54d0c30e7953430c39d54d0c30d7553430c31d54d0c30b798b430c2de61d0c30b7d83430c2dd60d0c30f6943430c35e50d0c30e7d03430c39d40d0c309f992520c27d64948309fd8e520c27e63948309f58e520c27c6394830db98a520c36f3294830db0ca520c27f61948309f986520c27d6194830d70c6520c36f2194830db486520c27e6094830db882520c27f65908309f996420c27d6590830cf952420c33d5490830b798e420c2dd6390830e7d0e420c27f65108309f994420c27d6510830cf950420c33d5410830b718c420c39f4310830d7596320c2dd658c830b7992320c2dc648c830d7d52320c39e548c830e7552320c35d548c830c7552320c3ce628c830b798a320c35f528c830d754a320c2de618c830b7d82320c2dd608c830f6942320c35e508c8309f992510c27d64944309fd8e510c27e63944309f58e510c27c63944309fd8a510c27e62944309f58a510c35e3294430d70ca510c3766194430ddcc6510c3743194430dd886510c37521944309f982510c37610944309fd96410c27e65904309f596410c33e5490430cf552410c2de6390430b758e410c39f43904309fd94410c27e65104309f594410c33e5410430cf550410c2dc6310430e7d0c410c35d658c430b7596310c2de648c430b7192310c35f548c430e7952310c39d548c430d7552310c31d548c430b798a310c35e528c430f5986310c2de618c430d7d46310c35d518c430b7d82310c2dd608c430f6942310c35e508c4309fd94210c27e65084309f594210c33e5408430cf550210c2df6308430b718c210c3e521084309fd96400c27d6590030cf952400c33d5490030b798e400c2dd6390030e710e400c27e65100309f594400c27c6510030b798c400c2dd6310030e710c400c27f6590f209f99643c827d6590f209f19643c833e5490f20cf55243c
  | 3 => 0x130cfc40544c33e1015130cf440544c33c1015130d7996434c2de6590d3097996434c39d6490d30b7592434c39f5490d30d7952434c39c5490d30d7152434c31c5490d30f3d4a434c3cc5290d30f5d46434c3d45190d30b7982434c2dc6090d30f6d42434c35f5090d30e7902434c27e64149309f590524c27e63149309f18c524c35e4314930d750c524c36e62149309f988524c36f4214930db508524c36e3214930db4c8524c27f61149309f984524c27d6114930dbc84524c36e2114930db484524c27d6014930d78c0524c35c3014930dbc80524c36d2014930dbd90524c36e6414930db590524c36c6414930dbd8c524c36e6314930db58c524c36f4314930db90c524c34e4314930db50c524c34d4314930db10c524c36f6114930db984524c36d6114930db184524c36f4114930db504524c36f3114930db8c4524c36d3114930db0c4524c36f6014930db980524c36d6014930dbd00524c36e4014930db500524c36c4014930dbcc0524c36e3014930d38c0524c36d3014930db0c0524c34c3014930dbc40524c36e1014930db440524c36c10149309f996424c27d65909309f196424c33f5490930cf152424c39d4390930dbd4a424c36c5290930ddd46424c27e65109309f594424c27c6510930cfd50424c33c5410930b798c424c2dd6310930e750c424c36f5210930db148424c37751109309f990514c27d64145309f98c514c27c6314530d790c514c35d43145309fd88514c27e62145309f588514c37661145309f984514c3774114530dd504514c3763114530dd4c4514c3772114530dd884514c37521145309f580514c35e3014530d70c0514c3771014530dd440514c3776414530dd990514c3756414530dd190514c3776314530dd98c514c3756314530ddd0c514c3764314530d590c514c3754314530d550c514c3744314530ddd88514c3766214530dd588514c3746214530ddd08514c3764214530dd508514c3744214530ddcc8514c3763214530dd4c8514c3743214530ddd80514c3766014530dd580514c3774014530dd900514c3754014530dd100514c3773014530dd8c0514c3563014530dd4c0514c3743014530d50c0514c3772014530dd880514c3752014530dd080514c27e65905309f596414c27c6590530cfd52414c33c5490530e750e414c36f5290530db14a414c3775190530dd146414c27e65105309f594414c27c6510530cfd50414c33c5410530b798c414c2dd6310530e750c414c36f5210530db148414c3775110530dd144414c27e65085309f594214c27c6508530cfd50214c33c5408530b798c214c2dd6308530dbd48214c36c5208530ddd44214c3745108530f9484214c33f6395030cf98e540c33d6395030cf18e540c33f6295030cf98a540c33d6295030cf18a540c33f3295030cf8ca540c33d
  | 4 => 0xd0c651cc37721947309f58251cc35e3094730d70c251cc3771094730dd44251cc27f65907309f99641cc27d6590730cf95241cc33d5490730e750e41cc27f65107309f99441cc27d6510730cf95041cc33d5410730b798c41cc2dd6310730e750c41cc3765110730dd54441cc27f65087309f99421cc27d6508730b798c21cc2dd6308730db94821cc36d5208730dd94421cc3755108730f948421cc35d6510e30b7594438c39e6410e30e7d50438c35f5410e30c7d50438c35d5410e30e7150438c2de6210e30b7984438c2df6010e30b7580438c3da5010e309f992528c27d6494a309f58e528c36e6294a30db8ca528c36d3294a309fd86528c27e6194a309f586528c35e3194a309f982528c36e2094a309fd96428c27e6590a309f596428c33f5490a30b798e428c2dd6390a30e7d0e428c27f6510a309f994428c27d6510a30cf150428c2df6310a30e7d0c428c35d650ca30b7594328c2de640ca30b7190328c35f540ca30d7550328c3ce620ca30f3d48328c35f520ca30d7548328c3cc520ca30b7984328c2df600ca30b7580328c3da500ca30f3880328c27e64946309f592518c27d63946309fd8a518c27e62946309f58a518c35e3294630d70ca518c3766194630dd8c6518c37531946309f982518c37610946309fd96418c27e65906309f596418c33f5490630b798e418c2dd6390630e7d0e418c27f65106309f994418c27d6510630cf150418c2df6310630e7d0c418c35d650c630b7594318c2de640c630b7190318c35f540c630d7550318c2de620c630d7948318c3d6610c630f5d44318c35f510c630d7544318c3d4510c630b7d80318c2dd600c630f6940318c3d6100c6309fd94218c27e65086309f594218c2df6308630b718c218c3e521086309f596408c2de6390230b758e408c39c4390230cfd8f544c33e63d5130cf58f544c33c63d5130cfd8b544c33e62d5130cf58b544c33c62d5130cfccb544c33e32d5130cf4cb544c33c32d5130cfd87544c33e61d5130cf587544c33c61d5130cfcc7544c33e31d5130cf4c7544c33c31d5130cfc87544c33e21d5130cf487544c33f60d5130cf983544c33d60d5130cf183544c33f30d5130cf8c3544c33d30d5130cf0c3544c33f20d5130cf883544c33d20d5130cf083544c33f10d5130cf843544c33d10d5130cf043544c33f6315130cf98c544c33d6315130cf18c544c33f6215130cf988544c33d6215130cf188544c33f3215130cf8c8544c33d3215130cf0c8544c33f6115130cf984544c33d6115130cf184544c33f3115130cf8c4544c33d3115130cf0c4544c33f2115130cf884544c33d2115130cfd80544c33e6015130cf580544c33c6015130cfcc0544c33e3015130c78c0544c33d3015130cf0c0544c31c3015130cfc80544c33e2015130cf480544c33c2015
  | 5 => 0x508c67e6194231ddcc6508c7743194231de982508c77a3094231de4c2508c77b1094231d7d95430c6df6550c31e7d91430c6df6450c31e7d51430c75e5450c31e7151430c75c5450c31c7151430c6dc6250c31b7d85430c6dd6150c31f5945430c75e5150c31e7905430c79c4150c31b7181430c75d5050c31f5841430c67e64948319f592520c67e63948319f18e520c75e4394831d750e520c76e6294831dbd0a520c76f3294831db0ca520c67e6194831db886520c67e60948319f582520c75c3094831db482520c77610948319fd96420c67e65908319f596420c73e5490831cf552420c6dc6390831e750e420c67f65108319f994420c67d6510831cf950420c73d5410831b798c420c6dd6310831e750c420c76e5210831db548420c6f66110831bd584420c75d658c831b7596320c6df648c831b7592320c75f548c831d7552320c7ce628c831b798a320c75f528c831d754a320c6df618c831b7586320c7d6518c831d7946320c6de608c831f5842320c67e64940319f592500c67f63940319f98e500c67d63940319fd8a500c67e62940319f58a500c75e3294031d70ca500c67e6194031de982500c77b3094031de0c2500c77b10940319f99753086be64d4c21af59353086ee62d4c21bd98753087e521d4c219f59653086be6494c21af592530875f5394c21f9486530867f6554c21d7d4d53087e52154c219f994530875e5314c21d754c53086ee6214c21bd98453087e52114c219fd96430867e6590c219f596430867c6590c21cf952430873d5490c21d7d4e430875c5390c21f9486430867f6550c219f995430867d6550c219f195430875f5350c21d714d43086ef6250c21bb18943086f76150c21bd18543087e52150c219fd94430867e6510c219f594430867c6510c21d794c430875d5310c21e750c43087e52110c21f9487500867d6594021f9486500877b50940219f98e500867d63940219f98a500867e6194021dec82500877b1094021b7d8d50086dc6354021f9485500877b5054021b798c50086dd6314021f948450087795014021d7d9543cc2df6550f30e7d9143cc39f5450f30d795143cc39c5450f30d715143cc31c5450f30b798143cc2dc6050f30f654143cc39f4050f30e750143cc27e6494b309f59252cc35e4394b30d750e52cc36e6294b30dbd0a52cc36f3294b30db0ca52cc27f6194b309f98652cc27d6194b30db88652cc27d6094b30d78c252cc35c3094b30dbc8252cc36d2094b309fd9642cc27e6590b309f59642cc33e5490b30cf55242cc39d4390b309fd9442cc27e6510b309f59442cc33e5410b30cf55042cc2de6310b30b758c42cc39d4310b30db94842cc36d5210b309f99251cc27d6494730d790e51cc35d43947309fd8a51cc27e62947309f58a51cc3766194730ddd0651cc3773194730d
  | 6 => 0xf9d5150c43e71454310f9f2150c43e78854310f9d2150c43e7d814310f9e6050c43e75814310f9c6050c43a71814310f9f5050c43e79414310f9d5050c43c75414310f9c5050c43e78814310f9d2050c43e78414310f9d1050c439f98e5210e7c6394843d790e5210f3d4394843c750e5210f6e62948439f98a5210f6f3294843db0ca5210e7f61948439f9865210e7d61948439f9825210e7d6094843d70c25210e7e63944439f18e5110f5e4394443cf50e5110f1d43944439fd8a5110e7e62944439f58a5110f7661944439f9865110f773194443dd0c65110e7e60944439f5825110f5c30944439f98e5010e7f62940439f98a5010e7d62940439fd865010e7e61940439f5865010f7a6094043decc25010f783094043d7596438cadd6590e32e7592438cb5e5490e32d7152438cadf6290e32b758a438cbce5290e32b7986438cade6090e32d7542438ca7e64946329f592518ca7f63946329f58e518cb5e4394632d750e518ca7e6294632dd986518cb754194632dd8c6518cb753194632ddc86518ca7e60946329f582518cb5e3094632dd842518ca7e64942329f592508ca7d63942329f98a508cb6f3294232db0ca508ca7f61942329f986508ca7d6194232d78c6508cb7a6094232de8c2508cb793094232dec82508cb5f6550c32b7d95430cb9f6450c32b7d91430cb9f5450c32d7951430cb9c5450c32d7151430cb1c5450c32b7d89430cadd6250c32f3949430cb5e5250c32e7909430cb9c4250c32b7185430cadc6050c32d7541430cbce2050c329f992510ca7d64944329f98e510ca7c6394432d790e510cb5d43944329f98a510cb766194432ddd06510cb773194432dd0c6510cb7721944329f982510ca7d6094432d70c2510cb6e2094432dd442510ca7e64940329f592500ca7e63940329f98a500ca7f61940329f986500ca7d6194032d70c6500cb7a6094032decc2500cb783094032dec82500cb5d6590e31b7596438c79d6490e31d7952438c75c5490e31b798a438c6df6190e31b7586438c7d65190e31b7982438c75d5090e319f992528c67d6494a319fd8e528c67d6394a31d790e528c75d4394a31db98a528c76d4294a31db8ca528c76d3294a319f986528c76e2194a319f982528c67d6094a31d78c2528c76e2094a319fd96428c67e6590a319f596428c73f5490a31b7d8e428c79d4390a31db94a428c76d5290a31bd986428c6f56190a319fd94428c67e6510a319f594428c73c5410a31b798c428c6dd6310a31e750c428c75d650ca31b7594328c6df640ca31b7590328c75f540ca31d7550328c7ce620ca31d7d48328c75d520ca31b7d84328c6dd610ca31f5944328c6de600ca31f3880328c67e64942319f592508c67e63942319f58e508c67c63942319fd8a508c67e62942319f58a508c75e3294231d70ca
  | 7 => 0x961121121ce1872844844104cc7cc7cc4cc41321f21f2132104cb3ca19611e1844861121ce18728451001041041161c00010441618461c30430444c4080084cb24d31c40061c41401840061c45851161441049c01130c30010441461c20420430030041121334924871001871050061001871161445851041270000044820810441401000001444851461c41641051041641010011878610011418610401010011050041414928c10410410410450401051010041400c00801401050001000120040001041400c01450041430010040001000d40415940c35140145000015140430c24841420524a30520520004801400051000c00021000051035020415140d20804820810000430d20c31050030031438c00041400d41010011878610011418610401010011050041414e28810410410410450400441440400441400c00800410410c14c00828a20050041400040004c01000041050020051401050800401000040020d31054c20420628810814c00130001040051404c08800050001451000c00840001051025010565020945005140000140545010820c10545020830130c30400010824c20841400800850a20001050025010130c30410810418808930830a20030020010620820410c04c34c00808820418808a24e2027d6494a439f98e5290f3f4394a43cf50e5290f6e6294a43db90a5290f6d4294a43dbcca5290f6c3294a439fd865290e7e6194a439f5865290f5c3194a43dbc865290f6d2194a439f9825290e7d6094a43cf9025290f6e2094a439f5925190e7e6394643cfd0e5190f3d43946439fd8a5190e7e62946439f58a5190f5c3294643dd9865190f764194643dd5065190f773194643dd0c65190f762194643dd4865190e7e60946439f5825190f3e4094643dd8425190e7d64942439f98e5090e5e6394243d7d0e5090f5c43942439fd8a5090e7e62942439f58a5090f5c32942439fd865090e7e61942439f5865090f5c3194243de9825090f7a4094243de5025090f7b3094243d7cc25090f7830942439f58c5250f6e62149439f9885250f6e3214943db4c85250e7f61149439f9845250e7d6114943d78c45250f6e21149439f9805250e7d6014943db8805250e7d63145439fd885150e7e62145439f5885150f5e3214543dd9845150e7e6114543dd8c45150f753114543ddc845150e7e60145439f5805150f7610145439f58c5050e5d6314143cf90c5050f3c43141439fd885050e7e62141439f5885050f5e32141439fd845050e7e61141439f5845050f5e3114143de9805050f7a3014143de4c05050f5d3014143e7d954310f1f6550c43a7d954310f9f6250c43e79894310f9d6250c43e71894310f9f5250c43e79494310f9d5250c43e71494310f9f6150c43e79854310f9d6150c43e71854310f9f5150c43e79454310
  | 8 => 0x8301900000000214100200004001b0240030520880390a800500000100000a00500200f00200004428e0070200070160ba04605300500000900802400002004300000004f00704500100100200f00300300205907f00203100d01500704c01b01200000903201e0000a300508c00103700f01c02800000914900701600003200501c00000a00900000700300600401d0870a200a09b0d905e0330263ab01f02300c02e00a0030160020000e900205301000018c07a03e00309100300a01a0cc0020c00210000bb0030190200020000000320000000000020000230290ab00602a03301307f01b00303501002b00500200126102300000502505100000400202f01b00000000602506e00006d01700300100500e0091174d31041074d3102002132c800474d24841030031041d2484cd20011d21441261030031020021041c71111131531530800854c0053483003145485492001485164903003142002145145444144cc5cc5cc4cc4c85c85c84c84cb3c85145140104121133cf2c931041001134c40800800444841040030031124840011040c00c20021041041441850c31000211870d20054854854920011521870e38e40800851451631441041061041030c48e38c00218c61d20c40121124844800448d21870e30800841041231051061400821008461c20801454c54e28800454c71409459400c00861409441651051171671030c20840131870420430031408a29051458851041041841040020848a28808621870821001134c48a20011138871001871171840061c41400030021441571271130c30821220221870420430030048841048840000008850000221058851000008840001061c51220051401440c00808840001041408a20620041428a38800220400220058448468618618618611871000534c40800930410410470401875c60401871050000c61c40030030524844810410411c10061d71810061c41400020010041400c00921051051455850000411061c11454c20021534c71409441651850251651055841671130c31400411131870430031401454924871409441651850251651055841670001120821410444801401444841050059059331f31f31739321f21f2172932cf2041041041041041041041041164164cc6cc6cc5ce4c86c86c85ca4cb3c810410410410410410410410410448401058618461a18618618618611870c30050414d31530800b24f20410410400000054c5164005164c80c80cb2c85ca40410410410410410410410410400471c69430220011871841650c08861c20801430030414921524b34810410410000001521459001459330330330330331739010410410410410410410410410011c71a58c00800011871841658c0080001000004143002012104121cc6cc6cc4cc4c86c86c84c84cb3ca11a1
  | 9 => 0xb0a5aec7c47c72a843fca7af26d74d94a37ae3c87f622810c0d43645f4c9ab9f6fcbb681b4729a2b0026559017843e6c717b3dd6de91e9c86a1b68c2f84b0ac7ee08499381e79faa593585f4f67063ee15f3ab3544ae56f61f50dab03078026f80326cd26699c4634fac10b0ac44b09340754aa4b4fa7460e5afa55521a0cbbeaac385918aea9bc8a39ba45a763b5380544b52f5d3a3c33273eae48923d010833072fcacc461964094b6775198c885ef8fc45b4cd5cb152c9545f1e625bb26860a770cb4508360a630891a55a07b02204202205a3fc2f70101800420160c101321c75c1f40874745221670200a02a52c83a801f05f14509446165205101a0001fb0f457709725c012357010000b2a1c201c08f00c02602c36a18203400605f04b0900127500b300d2ab6df00100007e2070e700124c1788f800e02a0070170980532e801101200106801100d0ce2cc14b18f3092c367903c16915300649801900b0d504a07223411c0122ac00103729501a0b801f06d08513804b38301500b12d44522206301802b3d00501d802a06001900205116e1d514200007706805502606f0050020f115c0180060041210061a70cf0e418c00225b0dd5550001d900434d0290010010180071b20d105000206004134407d00d00005b17d00002b0e60860ad0010031831b201600f0130790bb02401400509f00014900000b09403800206801420c10b03505809f00505b1560040010000e600200100728600900200200c00008500019d00300200200104d07200002300000202d0120c40060092ee10000b22204300d00a0740000020001d001200b4f70040920930210c503306d2050a100000601700000108713804701201261105709c01701103d01b07100501704436a00002a00700000b00f02c03e2510000210b100704b04252e72102e0ed01002a0022be00400304701421b00600e00000900f00d0000150981510950360280f80010150121a20230560c101904100106c00000902000411200000105e0bb0aa00830214f0020bd0d91090980841eb0002e001c0200030e10bc1e900e0060620000360653332590020140001ec00e00404700000009e0440522200245260e000302700300d0100f20000100311a00c100905320e02700018000e00713e02501400000408b0f900103e00600013402316d00001d00004806218906600900200000702e00e0040cb01902505300c0020a300001a0020033590e431600301e01400600100500705309b00305b07a01d02701400a0000df03300000200003f06e05d00200000505507d01c20400000100c0030f603e00001400402b1041130230532b30230e90010070800060c502d08804207f0390020010240590300050a700000301500206601c00801901a02c00f08110f0cb04201400e01e11402d0330050
  | 10 => 0x68736a7a6a9680324a3760248eb9f354419039a998a2dc9f31397520d3513e977a8009d06175ceaed62c6b4968890aa32d8be22fea5c7e77b4acec59b908b6506065acfa9d2ed9050d2b1c76d4f138d4d8af4085ab92f11ff4601a620b102247a3f4f26419e44997b61a9c79ca8a0470081da9fc6e73c9da23a57d6ec50c4db39520a8b197784f0f286b47f26bb72179574464469b6f73272a8b3ba4ba15a1cb21bb177b327f026296e6e74d325f00e3dc9941601a33365878746349e01ba6d34cfc50301cb24f947a3cfb0f3d771e3fb37bc426443f082f7e4bfacb2bd46aca61694b45471b9401406a5654b98976fd68b96d52c9420d6169c6f9b0c7b5b426f98540aa180e19a0a736922c25c3cb2cb28109286737593f686942901db8e4dd5fb9047e56393f722c2c0a894b8c5539435b8721926f06350b2142298c943fc8f78e98e82b621444dc83448b545e0b7f877401c6b829ac09905914968a27022df988697b84c516608f6b62b4a5bdca93f982a596afc861a0e629a8553260b3cb0c754a79916f8feaeb837b7685a0a0a31885cb297c8c297313065e5d1c8c855826ad810b5a874d8869161f7271b67abfa7d18850970a16aa43ae2bd63d5474add884122b2b8aa2a282d3413a7148c91304bee776a795ba92e8d178c5804d53dfca65a706e6a028abf84fc36765a58a54034f3447c0a2c46dc687e3170131a14aee1060642610e91b13a44c71045928a96562e35017343b41b9c8a55660935c9f74351bc92f1543ff9803901a7c2a4c07b85ea96f753c140c69b62b277f5c977e52a7c30cf0dd8a12f43c95fec807d94134fd62693796c4289fc3c33c475a6963636e555f29d7efb4770c42f98c9a34269530db95eaa65be29686dadbb710627970524a25a3a370be69985237f8270d9725765a805ca9ad026a8f71a9b9412655217c6552e22a1c21ebac66e0b557278ba4848965a64cb65948d5ab3ac05e0dc0446be3eaca2b025857582034de0cd4a598b52542b41d6a64d4cab6d17fc1ce42071354c0ba0f51182564499d43fd25a17a5b9667b4c6656ffa38bf194d18bc5c2706197710bf8ec4427c64c367bba8623083a622d3a7f6133880ce29237721f68d0fc84d80acb2aa17052a72e607113eacc8eabd2cb22ab7e14197418e17679305ad89856452769b3a57886771d7ade4eeb15568528a634b44173347e65156032224bd24cc5481a20743951e75d5ee88e3ca9865f05114772f8cb290a559a98caecb249d651c1a63f67e3249637f839bcb2a11430b5a63b2b087d66c8cf4a1a0586c52233f49389e6a3467669bc6433a92970ab63846b259d768c04c4f186be630f01843c44399b80658fbae9005b63e26fa69ab081bec0226e82106d662a5a5f54ebba007e7853c69d7946c1d8da2518cc632ba32b894401b25e3a9b077b58a
  | 11 => 0x162e43deb8231806931c30300a99d1715aca7e10f2f0631ad483e4477fd3b146b38c9a83d4747a816ee310bf63b2abb616b436e48713c09f55e48078338768d3847a594f3726af656e17226479c549b60c64c5bb17a2a1821a1551b4ba494c99b38c885996282cc0a7f92aac4c93604e46692dbc446a924a947122828ca86a27a27c553608c84c45804b8ca687beb2031da1e41a5954f884c8e60ed2486895f94ab57ec1c63c6d08534237692745425fcc633176d4368465ca57eb9ce8957b34da6b85ffb3d6b32842ec7c15488a05d5abc6577111ca05683139398fc08602060c386aa7525bf5885e88a89c7a6ec995465c18d2312490ba6be09e228f2a59129489a6bda999a42aba45e902a305ae48b9af543782c698c101a14e5557e8625b4ec7eaa27865b53fe1d14b758da9c2977380fb83b88abdc7934560a245273da886b0c98aaec127150f0c3a6471de9b88286cc3e04dcb0b27842a6837b7194518b4863a49259aa0a45926939f8d974280ea0157a51f3eba225308205355e6934c82748b44668a6f52471c3f21ab6203b59fe7d7a479d3c3909431a9a73896a82bc77839156b4bfb8a8231d81e42e28bec711646dc1616079411ac69ec9baf77909667a04950b67619382790e7795c261e856253a30e486537a3d151ad35ddb334803be1f93ad88c7191ec5544be2869bb866b647e2b58a58a8e95995dad778339759cc564f02fb0026ea3fa4b21b46ba5f128caf9aa879a61eadf2a336e1244ef1f480fb962d60bcc438ce5bc718a3418d5eb621beca009925f323e0c019c6109321b5584c782503bbae9a869ee25263d7b2c05aef287c57824703473737945c5e2f336db2d4bcabe95b5d72eb61299ea2f7572598f531559737c6848c44077cdae328894337964908a24061bc72b345c864da1a44f13669557741fafd1ed36230a8bfa20a1d29a39c5b88d49c5ad11c6483972c5f508547b4006796988054b0c567c7d48549b12af91087a8345dc5db4b120c39db4da678393386e89224e8cb2b508677a2a82a092947310b1427b397aa1d42da07c8d6b2f6ad8e49f404a9872fc55b60578b09eb35611a91c7017c44650355d9e8ae085667407b851a4d6765454403ae0706754d075e3bd48f62a512b2a0389279ac05c9aec0b0ccbf26337168089717ca38a35dbd07569cf60abcaa4f4081ae7bd08c7e017540b9d80b9c3021644c30bb5626cb06529211a4c67a1581f68b574586f3bf615b9d11e12c1fc08269d64ebe878a7bc0667504a74a81c08c3223541576b705b04e5940849ca11d6ae7960b3c21d5e93ec88242d6d97db6b614a46291c7294e913c4c8773218220c93a783618a766fc18b11253844b780f98e0b6c8a5a4a64cbfd432202a7cb225d057b9c24888fa6c1156c5383a0774fb809caa8f06f3342414c876eb60d6ca45c
  | 12 => 0xa82b5a46860003c7a5f5899b56c0c5a8627d32ff66b134a8d3a6404350664830bbc58c29cbcec9c5b12efc0664f04d73587eaf363007291d66669fb5272000d9e794c81992a09043b44552ba27a4e94aa4597dc7f893a168c97a155e2a072830dac751744451058e8cbc7a9f00ef8163a115c4d6601a48ca468c4b3c76b955a25d635eae6c5dbef92685c2f2b0e60f5d293bb866407d2257a1cb6a4eac8985b18e21c03a9790bd0788deaf052da358a645865d09abd842c5e172c21e0e29b72215c46c56242e70c170498295561aa06ae84570f87330a81127ad8ae30511bb1a4703bc02aa6d70e2ea4afac546c0a42ae11c1a26fbb8728e83f14c62d550a7b219ad061cac853d37d5946cbb1b31106b89da2156a4d294b3e16f4a02c978224c24b05a9c8f2ac9f8a6b081a0b4e60929c05833a2a403d93f364603e3edc8e71f8325cd19f7a84781359dcafb1dd6ce5141f0b12aab64b2dc28d46f5c23f8a52482557aaa381a1f93a83c76456dc3ea133e332c5d81ada8b9dfa037469d6c615e7858adaaf559e4e463e74e3e64c453913a61848c1fd10e73b71d6db9a18632e81eec0701c1767b17fb2367a517d06fa153ccbde15b8d0c2870117f8eeb9812ea0f2f66a43d11a89e11fac8b9d54a43efbf52385608f4058b057cf0da5c70b7a9a89f99687047cc58845707b1f280272a366bf62b0423463865672e12a96ab96aa8a79e9d974f7c99c94342baaad8888430c33c229eaa780d62f5780e014027e4ecc9e1131da2773a0020b852492cc6ef0af736b276c465ca324cc6384c5743bfc679a640f4ac989a79b47599749cc2c3cd67d29fb801107f1c6a437098c777cc96451d721c4d2ddbf49f14155077abc3451b5d91a478f561b3b87fa502ad3809959fdac4cb173a1f27708bb2d279dc0c6984a085d628319772a9bae15a548532e43849488319a49bb936c941ca3377477d9513e7be478d74b43a9fa44a84e0c92d17092a48ad681ab20f37c22639e53788732b4a835f284258119e2dea698461b20367d6076762887a08c326c6b46739671a846704d7b69c498657ce8173b99e94d1b313874f53ba7f330988939924e6270f72d04187ea5e3b3f73f49a53e8f2a9e26d88d6936c868534aabd22698e6d24512c81689be6fe0d39cab1006c2c4a5b25850f08e5385361c40c802e9784ba4e1ab1c818af1dc5983f53396f93b397eab466e416acdb3e21ac2e31fbed9e650a476a532f75823e57d52c68d79c637a0f616607379152333e49838e500a3ea1b90796ba178813b0bb08bc7d0b38ab570f5a0aaf571a6a3287400eb75fa667302ce51a68ab2916da29402b0305a6bd6f64ce54fab82a6ad52247945d46e3306749958096479c3c5c5ad9c1ec8634e9a4aca396722bb436fb5e6a2b23838c7ccadca35725706d68d88d529b8c76c395f5
  | 13 => 0x976aa0b1e9566459bd2e066d08048ab927df2b79c1c6db24267ac3b9aa6500b7d87f27dc49fa122be0d86ae3a3b251209dd1326dd36934ca191c80fe8c004c1149debc210a7af3700d778716e981a516614036bc1a0a2e99a47d58647e78156338204030293fab36805b76829eb3580f131bc0020625ca560a777bc6c26a64a012b2e4c1a5e2fd74c43d0167231336bba4b5daa907a9006ca0c90c625b3a108788db4249ff9505527b05c61fb3ce29037211936c54d2426da09c65035a1621169087cb0fa40e76649e9d110d80b8e295a593b812088b47a7899b2887525d812b6675187baff3db3d8a3aa5490c2bb98430c81468e7f59f9bf0461825c731e016b67f672b2c0549d261d1b816c0df3c5c604419f26887928185faa7623cc4067896707a57987c78e5bbc85497929b413b603cc7414640058b13839eb0c56cb7eb7cc522e5c67a284df2050ae9db2299aaa990e6b491809547f41eabcc7840e33b8a4194f41b07f12602817300c5664256360b830060c3e8c361657bb2f5906a75b6e7deb1945407983550b1b7c4a6536e6a5d8dca398480b51d07ac23446ec92599348891a70c3789c8792e931e11169186e9149e31747feb5112872e2324e79a51e240d1b6c156e18a45c08941815b27d14313f47eda7a7bfb3680176b93c65b5f797b648ad638f5208b892c326aa99cd2ca260b0d9a96d57c5b1415ec224534c642153c20ec0e2b1b57a6c1d268f50276c15a9ec66a1d520922e2d466374a4fe63749136642eb3a0aa7b902293e65fc96513b880465cf163ba21b362e6a76008e37171afb7a52691b88b04b07d32a4ca9913af8ac0bbb3048e1cc98a98983d9ef7ba2100040d081c6f585771b26874453347b4ac3b798d7605fd4edb160e42b564376f4065055cc4a6c472b9bba2fa798a23295255710bc8422c665df50e6b50b41fe4aa4ad51c0b09313744555755040ea96553f17e75c40c1aa398b74074200afa360a877141b08b0c7d35f44ea46c487dd4684113c141e048a259b4983c4ec16244947c750860e593d7da008caf8c62ee38b19d72d3200ec7967c884a9579492155f6a934875ed62285e6b7c9d1f84ffa240c24f40e86546a98f829961459f9749abc25b0470b150b01a7297fb42050b1d030bfeaf87897ec88f6f21007fa53b0ca010c3f8bda2b9394a93149ea4e31672764b56f794e90e6e29526525aa0752a1933acb77c0d576a6423a85732303d681399f6af22501e72b7e937e3656cf3f17f755897a20fbc059b436604bac2134e05ecb1833b40f2f956906845da4411a92b9c40b35344897809203166f1b9e7778155e25de8b9b139c38505f81a5c4b658088afe4f720489b37569c8b295c109bea76ebaa6b18b770d3567ffa9521b841ac1a57bb2ab715dc416e9a07864481c2418c60680c6d8b37bb8a8c0ee18
  | 14 => 0x8400870c4a262011443da3d2254c1718482e7a4b9c3e47246df708cb0961c209cc57fa0d405410b83ad2adc9cb4bb3aa392ac2b213d357c519c8d8680de6c2a3b352c0953169014f4e222712a7a30341db322a7121202c54e24633a5e58116a59bf33c6b99b2a97a609f6335b5c7796ed55c
  | _ => 0

def minorK6 : Nat → Nat
  | 0 => 0x261fd324c3f864987fd4530fba8a617f514c2eea2987f94530fea8a617d514c3f8a2987d14530be28a6174514c3fe82987f90530fea0a61fc414c3fe62987f8c530fe98a61fc314c3fe42987f88530fe90a61fc214c3fe80987f90130fea0261ff304c3f660987f8c130ef18261fe204c3fa40987f84130fe88261ff540c2fea8187f95030df2a0617e540c27ca8187f55030deaa0617d540c27aa8187f15030be2a0617e530c3fe861877d0c30ff21861fd430c3f886187710c30ffa90617f520c3fca4185f94830fea90617d520c3f8a4187fd0830ff21061fd420c3f884187fcc830ff19061de320c3fa64187f0c830ee19061ff510c2fea2187f94430bf28861fd510c2faa2187f14430ffa0861fe410c3fa82187f10430ff98861fe310c3bc62187f4c430fe18861dc310c3fe42187f88430fe90861fc210c2fca0187fd0030ff20061fd400c3f880187fcc030ef98061fe300c3f460187f4c030fc98061dd300c3fc40187f48030ff08061fd100c3fea7905fd4f20ff29e417e53c83faa7905f54f20fe29e417c53c83fc87907f50f20fe21e417e52c83fe65907f8cb20fe99641fc32c83fea3905fd4720ff28e417e51c83faa3905f54720fe28e41ff31c83fc63907f4c720fe18e41ff21c83fc43907f48720fe10e417d50c83fe61907f8c320fe98641fc30c83fc41907e88320f710641fd20c83f241907f84320fe88641ff53082fea6107f94c20bf29841fd53082faa6107f14c20be29841fe43083fa86107f10c20bf29041ff32083de64107f8c820fe99041fc32083d864107fd4420bfa8841fe51082fca2107f54420bea8841fc51083fe62107f8c420fe98841fc31083fe42107f88420f710841fd21083f842107b08420bf28041ff30083fc60107f4c020fe18041ff20083de40107f88020fd10041fd20083f240107b48020ff08041fd10083fea7885fd4f10ff29e217e53c43faa7885f54f10fe29e217c53c43fc87887f50f10fe21e21ff52c42fea5887f94b10bf29621fd52c42faa5887f14b10be29621ff32c43fc65887f4cb10fe196217e51c43fe63887f8c710fe98e21fc31c43fe43887f88710fe90e21fc21c42faa1887fcc310ff18621fd30c43f861887fc8310fd90621fe20c43fa41887f08310fc10621fe10c43f421887d84310fe88621f910c43fea6085fd4c10ff298217e53043faa6085f54c10fe298217c53043fc86087f50c10fe21821ff52042fea4087f94810bf29021fd52042faa4087f14810be29021ff32043fc64087f4c810fe190217e51043fe62087dcc410ff18821fd31043f862087d0c410ff90821f721043fc42087f48410fe10821f421042fca0087fcc010ff18021fd30043f860087fc8010fd90021fe20043fa40087f08010fc10021ff10043ee20087f84010fd08021fd10043f220087d44010
  | 1 => 0xd200cbfc20197f44032ffaa4637f548c7fca918df95231feaa4637d548c7f8a918df54e31ffa1c63fe438c7bc8718ff50e31eea1c63fc438c7fea518dfd4a31ff294637e528c7faa518df54a31fe29463ff428c7fc8518ff50a31fe21463ff328c7fc6518f78ca31fe99463fc328c7b86518df94631ffa0c63fe418c7fa8318ffcc631fb98c63df318c7fa6318f74c631ff90c63fe218c7fa4318ffd4231ff284637e508c7faa118df54231fe28463fe208c7fa4118ff84231fe88463ff540c6fea818ff95031bf2a063fd540c6faa818ff15031be2a0637e530c7fe8618ff90c31ef21863fd430c7ba8618ff10c31ffa90637f520c7fca418df94831fea90637d520c7f8a418ffd0831ff21063fd420c7f88418ffcc831ff19063de320c7fa6418ff0c831ee190637e510c7fe8218ff90431fea0863fc410c7fe6218f7cc431ff18863f6310c7fa6218fd4c431ee98863ff210c7fc4218ff48431ffa8063fe500c6fca018ff54031bea8063fc500c7fc4018ff48031ff08063f6100c7fa2018ffd4c21bfa9843fe53086fca610ff54c21bea9843fc53086f8a610ff90c21fea1843fc43086fca410ffcc821ff19043fd32087f86410df94421ff98843fe31087fa6210ff0c421ff90843ef21087fc4210fd88421fe90843f521087da4210f948421ffa8043fe50086fca010ff54021bea8043fc50087fc4010fb88021fe90043fe10087ec2010ff44021ffaa661fe54cc2fca9987f55330beaa661fc54cc2f8a9987fd0f30ff21e61de43cc3fa87987750f30fe21e61ff52cc2fea5987f94b30bf29661fd52cc2faa5987f14b30ffa1661fe42cc3fa85987f10b30ff99661fe32cc3fa65987f0cb30ffa8e617f51cc3fca3985f94730fea8e617d51cc3f8a3987fd0730ff20e61fd41cc3f883987fcc730ff18e61fd31cc3f863987fc8730ff10e61fd21cc3f843987fd0330ff10661fd20cc3fc21987f44330ffaa4617f548c3fca9185f95230feaa4617d548c3f8a9185f54e30ffa1c61df438c3fc87187f50e30fe21c61dc438c3fea5185fd4a30ff294617e528c3faa5185f54a30fe29461ff428c3fc85187f50a30fe21461ff328c3fc6518778ca30fe99461fc328c3b865187fd4630bfa8c61fe518c2fca3187f54630bea8c61fc518c3fe83187f90630fea0c61fc418c3fe63187f8c630ef18c61fd318c3f86318770c630ff90c61fe218c3fa43187f08630bf28461ff408c3fc81187fcc230fd98461df308c3fc41187f48230ff08461fd108c3fea8986fd5130bfaa2613f544c3fca8985f95130feaa2617d544c3f8a8986f15130be2a2613c544c3fe86987f90d30ef21a61fd434c3ba86987f10d30ffa9261ef524c2fea4985bd4930ff29261fd524c2faa4987f14930f6292617c524c2d8a4987fd0930ff21261fd424c3f884987fcc930ff19
  | 2 => 0xc9304c13202642084210842110421084221004092731084028080280800004318c62108421084310842000000806318842084c1384242108020421004619826099264084200883204812248929c80108421294a629ca12948520263282632cc1304ca5990121141211640902452c88094e402040120661904213802108421300a4014a408463084210801304c132cc810884108421002409024591253900210842108421090842180421c04204802108498c8098c9304c13202642484404844902409101221253900a100401090812066190421090250840000c6318c21080220c81204872184210842308421080a0200a02000008c6318c121001210240902431c86018401004231846190421090250840000421004610cc1300842108421082108421084210044108405010050100004c6004c6004c13004421084010842100410040104c200042210441beaa4877e5390ffe8721efd0e43ffa94877f5290ffca521df94a43fea94877d5290ff8a521ffd0a43fea1487ff3290ffa6521ffd4643bfa8c87fe5190efca321ff54643bea8c87fc5190ffe8321ff50643ff98c87fd3190ffe4321ff88643fe90c87ff5090ffca121df94243fea84877d5090ff8a121ff88243fe90487fe1090ffa2121ff90d43df21a87ff5250efea4a1ff94943fea92877d5250ff8a4a1df14943ff99287fd3250ffea2a1dfd4543ff28a87fd5150efaa2a1ff14543be28a87ff3150ffa62a1ffc8543ff10a87fd2150ffea0a1dfd4143ff28287fd5050ff8a0a1df14143ff10287fd2050ffc20a1ff44143bf29887fe4310fbc8621ff50c43dea18879d4310ffea421dfd4843ff290877e5210ffaa421df54843fe29087ff3210ffa6421ffd4443bfa8887fe5110efca221ff54443bea8887fc5110ffe6221ff4c443ff90887fe2110ffa4221ffd4043ff280877e5010ffaa021df54043fe28087fe2010ffa4021ff84043fe88087ff548cafea9197f95232bf2a465fd548cafaa9197f15232bea9c65ff438cbfc87197790e32fea1c65dd438cbf887195f94a32ffa1465fe428cbfa85197fcca32f799465df328cbfa6519774ca32ffa8c657f518cbfca3195f94632fea8c657d518cbf8a3197fd0632fea0c65ff318cbfa63197fc8632ff10c65fd218cbfea1197f94232bf28465fd508cafaa1197f14232ff10465fd208cbfc21197f44232ffaa0657f540cbfca8195f95032feaa0657d540cbf8a8195f15032bf29865ff430cbfc86197790c32fea1865dd430cbf886195f94832ffa1065fe420cbfa84197f10832ff99065df320cbfc64197b8c832fe99065ed320cbba64197fd4432bfa8865fe510cafca2197f54432bea8865fc510cbfe82197f50432ff98865fd310cbfe42197f88432fe90865ff500cbfca0195f94032fea80657d500cbf8a0197f88032f710065f
  | 3 => 0x9c09920a79a9c40e179a7c996a08f290a74638a3a52094c6825a71e586600c272562b7031306a72574875d430576629a5520ecb0a1e4e11625a61452b230ccce677cf138d1e5e12c05de075e7560cb0474cacca6b91a9fe141bcb7c28706c8f6d794d2c3adf2c6b329059c99cbdb7453069f2c2b7c7e4f940ab90543965e5d03b4bad63abf600d58d0acaa5031b08926a9c90462a5a9da1619fc4e6b408230a5841961a6ca1446d7398c63783583d166587b51922eca1c408c8c260755e7553881ba3e1e24b022719701b8a881ad09d50b065996511a28f83b1218ce08664b72ec6275ea2d2501532fb508f6e4e2706053323168d4960acc61002800b0636684d0cc4e133a9810538e0c0f855f4260a1960a04ea4dedf252bd48011330bdb0bf4db57264fa9194a5da0f56c2b0d6b6130499212a508de16d5c48eb697311594850ab78b3d0f5415b9bd3279e8c7ee283996c436671e1199361ba96b7e34a84da420f94059b8211334706780d2d845e2c91525e1063fa88372008080c303e0ed55b636a401099863002b78021bd7a60061f8033942e4330be2180f80006d0a80204480310c11c362440040100003322a004000ba096099a180b2da7641781b0040241e80103e0408f52400a1b8689dd1364dc4680e08c0c43b81709600c1e0090a82d40c8050248342c81302a2c09d80b5020009380400a140ab00c53600c090130760bc0d1710f4428388960720441813302e01c048000022480c01e25a0a00e00502c0000680400c19c498270000142d8032f0004001610000340591e01007c2e83e06000c459020420000280a01205c0e00715e07c0001a044000030034aa014020160040100705c05a0541c81b00602c0188a032000000c201200806078036024078190200200101d01e0bc0001100e0cc330ac002258040002fa1500101002e1d4030000060a80101e09c0043901200009c858100020040100300403c0182e07c0140501502c454048b9022010028140040100580600218c1f8d2020018b802400a000038700060003f8060060001580f0043b80000b0000000500701a0100d8000200104c00a0200b40000201060c000050000a4038000ba008038020100002080005a02c1e07d0560e8060020022b01d8310040101c82b000188028000060b4080e80020081f0b701e05c008132908498c8098c939ce72110121125294a5391080204939ca4424c6598ca09ce422c84504a529c8a1294a09ce5221084202632026324e72110121125294e442008124e72914a5314e5194802948318c6318c63908a0908b294a521c8a50142518e522108621c84190842008318c6318c6418c72110121125294a43910802048318e52294a629ca22900529263282632cc1304ca599002108421084210845280a12ce6211084310e4208842100498c8098
  | 4 => 0x59dc3f8c28ec2bd931858ecde8a32a8c6e0283d118e292c84a555246d576562f47ab854053701a90c0a8d44e6beccb08c1e60eab34c24bbd1d48d1371e64cc3cde1ec8fb3e35e00053ca4739d7c46bcb102631128710326e3bd65bf0806d16692821a9784835cfe8ea436cb095a1983ac5061d954293604472c34a2043a2a190a13f4f970c7709c8a59412b326bf0c6d30bc936abd5043c0554d941f4172ddf3414cb11c86fc455d24517bd995ed8be6ec7080643cf84680e4c2eada2f9d20f81e4663fac225ee1b9373b129b5910f7f1669a9ae09e4bc565a5a222cb62e248a2a9ea9d562f8ce93151ec1d80c5ea2dd58def1223ba6191513abfca4616d7777d9108929746e92a603647fe0ce1bccb97258243c22aeb631c93dc40a3d15a0dea2809b2c3b52656809b5dc2e4917112439676e9b49b78ce44e3e6485592467950a68b961e5b60907961ac1529c5049e43906ca9ce36cd5cb0c830f974a4f0c6b4afe7692fa9c04346b40b2c084bc702220d5c62ec38f521e4075162fe58cb10c8c5834183961c19b5ae411109325cb13c270561ada33972d504eed2c20bea9597b8fda243bea2cb988a7fd0298993f37c80645658c7cc06649704726392fda620c98d021f486b56152e4bb788b5fc4c888d6b18187aab4438de97e56a7ce422940c48ce42c73c18114ad42481e52b129e74c5221f14607e685acddab05c19c1954b9a0629d5348549161eed4ac571280d52c66a700fc3d17010e31ad561850f2f93e47154184be247db45c4722338b4e8fb1d67024420b296322f1a4060424668e86269bc0e10c93ef285901b3a5d68374a9bd90abc7c8011b4b319092cc30c3278eb45b60bf33c4f4d379359e2048c6fd962d6e0647e821ec0085dd28a8a838b850adc118c6211447ce58394beb209cf3d996008180134a7ec045e69d3aefb495286cf06c1f5a448a149ab28e30e4e133147a800525b2692672fab683f54c711b24cb17596091e6669130ec23a9a1a1582618a0d32668d2238d88a20f85e216a3b3ee8596fcd41e62f59623742a49796294bd2c5afca1a11849810273489a895adc3e5885e7dd7163924eaa6b20143443c01dcaf93f852f103112aaa12463b9b6d8f2c4f540d6f9fec42a2c24aa963a6aa2090c9963d2ce0b10c01197dc29024cb0d9a3f1c7058b4ed55c49993fdade58434f6e4f35f1c2665273967d0b9d6a2f98b6d4e8c220a5caef1547879a31c90d8aa80df70e3bb1dd96253be09f028e7bafb9460da484114ed39632976c5315654c57b956b962e106aedfc1bcb445c59526c3acb04bb24a6551b2e0418fe1518f6bee5859e28719bd57ce6829b651362a0c6552667722f2811a2b92c821602b868e99ec74a8f9632c6430ac8fa544545375b19d1d12f35e6c2215be96791de1a87aa332c658ad4b69dbda47ef1243a5
  | 5 => 0x151200d357910874d29a6f92061a2d98dcc25da96daeb2234ae6ae34c4398ef581398a3584e0bc5c312185fdb79bbc550c82f09f6174722091c1544cf8c86de9a085aec72931527a78a6a03282a86c138c1e7a5181cd01db1ce392e8a05a5495cc785c2a737f9185d1649acf5d0da0d4fe95cf715ea9ef28512895e735d400982d871249d139d0497239db6a401a9d85cc94b8e0988543e7bd41541311639490e3431689705732d4dc295a2598eb10821af3295556114fa067896327a5b7885b5ad607f11d3657c5bac695718f982bd23eabc89f42574004444e193e9eb7d362165d92a41034a31bc7eccbdf860a85c72e2194c34d06e036129faee98b2174fd8e286bb1608dce34ad7492eb94ce3264c9705557e7ea9b8594d2a205d65fc86a0e9556ccab508cfaf31bbae9950dd3545a4a98b48b0176039bb06a1210a094d3fc2b00832b441a8a79384fc1c5934d609c0e09a908b43bd8db9df8be36c55a5806927a3993e39e8034e53ac9a5aab24c1a478438b1bbbc0556cd996da89ed608e1bacc62a88bf81fa011127d1abaa63b02548f8977e20621c55a2ff002263a11b068046aec6783f5c83af30d73532abec3d6c115c168e0092132789026881c5a32b70c4197a13bb2b43e32f44865c5a6586ccf28f760e540e451b29d37aa31b880e9b64ec0476497a6a4928214cdd03c1a92f1188b9c778bfde98fc76074db654c1f4fe4d227b9fcfd21d8648389ac35be59026aa841fe65c2268f658187164fcc7a749960ac3ebc1c7049536a3c9078b42d0ba888629aea178aaa2b11f8fec50ef34268edcaaca1003c3c8be3df618c4a5d12c7702b97e930c8b8da9a49701589aed524ae21ba0c32137266a8
  | _ => 0

def minorK7 : Nat → Nat
  | 0 => 0x14c36db65a29159694f2ac0b17d8cd2040421cdb599a1a7b52d82b8ea11798beada1da328d457206002a25140cc88b8003c28fe43fd43fc43ff32fe32fd32fc32ff31fe31fd31fc31ff21fe21fd21fc21ff30fe30fd30fc30ff20fe20fd20fc20ff10fe10fd10fc10
  | _ => 0

def minorK8 : Nat → Nat
  | 0 => 0x21f
  | _ => 0

def minorN (k : Nat) : Nat :=
  match k with
  | 2 => 2
  | 3 => 11
  | 4 => 315
  | 5 => 1625
  | 6 => 812
  | 7 => 27
  | 8 => 1
  | _ => 0

def minorR (k i : Nat) : Nat :=
  match k with
  | 2 => packedAt minorK2 (i*71) 71
  | 3 => packedAt minorK3 (i*60) 60
  | 4 => packedAt minorK4 (i*49) 49
  | 5 => packedAt minorK5 (i*38) 38
  | 6 => packedAt minorK6 (i*27) 27
  | 7 => packedAt minorK7 (i*16) 16
  | 8 => packedAt minorK8 (i*5) 5
  | _ => 0

def minorH (k i : Nat) : Nat :=
  match k with
  | 2 => packedAt minorK2 (142+i*7) 7
  | 3 => packedAt minorK3 (660+i*8) 8
  | 4 => packedAt minorK4 (15435+i*7) 7
  | 5 => packedAt minorK5 (61750+i*6) 6
  | 6 => packedAt minorK6 (21924+i*5) 5
  | 7 => packedAt minorK7 (432+i*2) 2
  | _ => 0

def minorI (k h : Nat) : Nat :=
  match k with
  | 2 => packedAt minorK2 (158+((h/1+packedAt minorK2 (156+(h % 1)*2) 2) % 3)*3) 3
  | 3 => packedAt minorK3 (758+((h/2+packedAt minorK3 (748+(h % 2)*5) 5) % 21)*5) 5
  | 4 => packedAt minorK4 (18990+((h/135+packedAt minorK4 (17640+(h % 135)*10) 10) % 589)*10) 10
  | 5 => packedAt minorK5 (80284+((h/732+packedAt minorK5 (71500+(h % 732)*12) 12) % 2943)*12) 12
  | 6 => packedAt minorK6 (29878+((h/354+packedAt minorK6 (25984+(h % 354)*11) 11) % 1459)*11) 11
  | 7 => packedAt minorK7 (546+((h/10+packedAt minorK7 (486+(h % 10)*6) 6) % 48)*6) 6
  | 8 => packedAt minorK8 (6+((h/1+packedAt minorK8 (5+(h % 1)*1) 1) % 2)*2) 2
  | _ => 2

def minorPos : Nat → Bits
  | 0 => 0xf3d7bdfffffebbefff6df9ebdeffffff
  | 1 => 0x5eeeeed8bfd76ebacf9eaf77776c5feb
  | 2 => 0xaf79772fe26bd75d79f357bcbb97f135
  | 3 => 0x3c2c7bf5548dfc1f92db9e163dfaaa46
  | 4 => 0xcfbfc2861931fff024ffe7dfe1430c98
  | _ => 0

def minorNeg : Nat → Bits
  | 0 => 0xf00180379e3e1861bf03f800c01bcf1f
  | 1 => 0x7ce7cc81fc0669a471c03e73e640fe0
  | 2 => 0x7f07f0fe001871c78e003f83f87f000
  | 3 => 0xf8007ff00001f81f80fffc003ff80000
  | 4 => 0xffff80000001ffe000ffffffc0000000
  | _ => 0

def minorAtlas : Atlas := ⟨8, rawDecor 31 minorPos minorNeg, 0xe8a8a880e8a8a880, minorN, minorR, minorH, minorI, [((inputs.getD 0 zero), 5), ((inputs.getD 1 zero), 6), ((inputs.getD 2 zero), 6), (neg (inputs.getD 3 zero), 5), ((inputs.getD 3 zero), 5), (neg (inputs.getD 4 zero), 5), ((inputs.getD 4 zero), 5)], [swapRows 67]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut0p2_0 : Interval cut0Atlas 2 0 1 := block_range (n:=1) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut0p3_0 : Interval cut0Atlas 3 0 5 := block_range (n:=5) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut0p4_0 : Interval cut0Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem cut0Complete : Complete cut0Atlas := by
  intro k hk i hi
  change k ≤ 4 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact cut0p2_0 i (Nat.zero_le i) hi
  · exact cut0p3_0 i (Nat.zero_le i) hi
  · exact cut0p4_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut0Pair : properPairs (target cut0Atlas) (asRow cut0Pos) (asRow cut0Neg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut0Lower :
    Lower true (roots cut0Atlas) (target cut0Atlas) 5 := by
  have ready : Ready cut0Atlas (asRow cut0Pos) (asRow cut0Neg) := by
    refine ⟨cut0Pair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact False.elim (Nat.not_lt_zero _ ht)
  exact frozen ready cut0Complete (by decide +kernel) (by decide) [(inputs.getD 1 zero, 4, 6), (inputs.getD 2 zero, 2, 6), (inputs.getD 3 zero, 2, 10), (inputs.getD 4 zero, 2, 18)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1p3_0 : Interval cut1Atlas 3 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1p3_16 : Interval cut1Atlas 3 16 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1p3_32 : Interval cut1Atlas 3 32 7 := block_range (n:=7) (by decide +kernel)
theorem cut1q3_0_32 : Interval cut1Atlas 3 0 32 := concat cut1p3_0 cut1p3_16
theorem cut1q3_0_39 : Interval cut1Atlas 3 0 39 := concat cut1q3_0_32 cut1p3_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1p4_0 : Interval cut1Atlas 4 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1p4_16 : Interval cut1Atlas 4 16 8 := block_range (n:=8) (by decide +kernel)
theorem cut1q4_0_24 : Interval cut1Atlas 4 0 24 := concat cut1p4_0 cut1p4_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1p5_0 : Interval cut1Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem cut1Complete : Complete cut1Atlas := by
  intro k hk i hi
  change k ≤ 5 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact cut1q3_0_39 i (Nat.zero_le i) hi
  · exact cut1q4_0_24 i (Nat.zero_le i) hi
  · exact cut1p5_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1Pair : properPairs (target cut1Atlas) (asRow cut1Pos) (asRow cut1Neg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut1Lower :
    Lower true (roots cut1Atlas) (target cut1Atlas) 6 := by
  have ready : Ready cut1Atlas (asRow cut1Pos) (asRow cut1Neg) := by
    refine ⟨cut1Pair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact False.elim (Nat.not_lt_zero _ ht)
  exact frozen ready cut1Complete (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5), (inputs.getD 2 zero, 1, 5), (inputs.getD 3 zero, 1, 9), (inputs.getD 4 zero, 1, 17)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2p3_0 : Interval cut2Atlas 3 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2p3_16 : Interval cut2Atlas 3 16 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2p3_32 : Interval cut2Atlas 3 32 7 := block_range (n:=7) (by decide +kernel)
theorem cut2q3_0_32 : Interval cut2Atlas 3 0 32 := concat cut2p3_0 cut2p3_16
theorem cut2q3_0_39 : Interval cut2Atlas 3 0 39 := concat cut2q3_0_32 cut2p3_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2p4_0 : Interval cut2Atlas 4 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2p4_16 : Interval cut2Atlas 4 16 8 := block_range (n:=8) (by decide +kernel)
theorem cut2q4_0_24 : Interval cut2Atlas 4 0 24 := concat cut2p4_0 cut2p4_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2p5_0 : Interval cut2Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem cut2Complete : Complete cut2Atlas := by
  intro k hk i hi
  change k ≤ 5 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact cut2q3_0_39 i (Nat.zero_le i) hi
  · exact cut2q4_0_24 i (Nat.zero_le i) hi
  · exact cut2p5_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2Pair : properPairs (target cut2Atlas) (asRow cut2Pos) (asRow cut2Neg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2Lower :
    Lower true (roots cut2Atlas) (target cut2Atlas) 6 := by
  have ready : Ready cut2Atlas (asRow cut2Pos) (asRow cut2Neg) := by
    refine ⟨cut2Pair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact False.elim (Nat.not_lt_zero _ ht)
  exact frozen ready cut2Complete (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3), (inputs.getD 1 zero, 1, 3), (inputs.getD 3 zero, 1, 9), (inputs.getD 4 zero, 1, 17)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut3p2_0 : Interval cut3Atlas 2 0 3 := block_range (n:=3) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut3p3_0 : Interval cut3Atlas 3 0 6 := block_range (n:=6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut3p4_0 : Interval cut3Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem cut3Complete : Complete cut3Atlas := by
  intro k hk i hi
  change k ≤ 4 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact cut3p2_0 i (Nat.zero_le i) hi
  · exact cut3p3_0 i (Nat.zero_le i) hi
  · exact cut3p4_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut3Pair : properPairs (target cut3Atlas) (asRow cut3Pos) (asRow cut3Neg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut3Lower :
    Lower true (roots cut3Atlas) (target cut3Atlas) 5 := by
  have ready : Ready cut3Atlas (asRow cut3Pos) (asRow cut3Neg) := by
    refine ⟨cut3Pair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact False.elim (Nat.not_lt_zero _ ht)
  exact frozen ready cut3Complete (by decide +kernel) (by decide) [(inputs.getD 0 zero, 6, 7), (inputs.getD 1 zero, 5, 7), (inputs.getD 2 zero, 3, 7), (inputs.getD 4 zero, 3, 19)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut4p2_0 : Interval cut4Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut4p3_0 : Interval cut4Atlas 3 0 6 := block_range (n:=6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut4p4_0 : Interval cut4Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem cut4Complete : Complete cut4Atlas := by
  intro k hk i hi
  change k ≤ 4 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact cut4p2_0 i (Nat.zero_le i) hi
  · exact cut4p3_0 i (Nat.zero_le i) hi
  · exact cut4p4_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut4Pair : properPairs (target cut4Atlas) (asRow cut4Pos) (asRow cut4Neg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut4Lower :
    Lower true (roots cut4Atlas) (target cut4Atlas) 5 := by
  have ready : Ready cut4Atlas (asRow cut4Pos) (asRow cut4Neg) := by
    refine ⟨cut4Pair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact False.elim (Nat.not_lt_zero _ ht)
  exact frozen ready cut4Complete (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3), (inputs.getD 1 zero, 1, 3), (inputs.getD 2 zero, 1, 5), (inputs.getD 4 zero, 6, 22)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut5p2_0 : Interval cut5Atlas 2 0 3 := block_range (n:=3) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut5p3_0 : Interval cut5Atlas 3 0 6 := block_range (n:=6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut5p4_0 : Interval cut5Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem cut5Complete : Complete cut5Atlas := by
  intro k hk i hi
  change k ≤ 4 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact cut5p2_0 i (Nat.zero_le i) hi
  · exact cut5p3_0 i (Nat.zero_le i) hi
  · exact cut5p4_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut5Pair : properPairs (target cut5Atlas) (asRow cut5Pos) (asRow cut5Neg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut5Lower :
    Lower true (roots cut5Atlas) (target cut5Atlas) 5 := by
  have ready : Ready cut5Atlas (asRow cut5Pos) (asRow cut5Neg) := by
    refine ⟨cut5Pair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact False.elim (Nat.not_lt_zero _ ht)
  exact frozen ready cut5Complete (by decide +kernel) (by decide) [(inputs.getD 0 zero, 6, 7), (inputs.getD 1 zero, 5, 7), (inputs.getD 2 zero, 3, 7), (inputs.getD 3 zero, 3, 11)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut6p2_0 : Interval cut6Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut6p3_0 : Interval cut6Atlas 3 0 6 := block_range (n:=6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut6p4_0 : Interval cut6Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem cut6Complete : Complete cut6Atlas := by
  intro k hk i hi
  change k ≤ 4 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact cut6p2_0 i (Nat.zero_le i) hi
  · exact cut6p3_0 i (Nat.zero_le i) hi
  · exact cut6p4_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut6Pair : properPairs (target cut6Atlas) (asRow cut6Pos) (asRow cut6Neg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut6Lower :
    Lower true (roots cut6Atlas) (target cut6Atlas) 5 := by
  have ready : Ready cut6Atlas (asRow cut6Pos) (asRow cut6Neg) := by
    refine ⟨cut6Pair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact False.elim (Nat.not_lt_zero _ ht)
  exact frozen ready cut6Complete (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3), (inputs.getD 1 zero, 1, 3), (inputs.getD 2 zero, 1, 5), (inputs.getD 3 zero, 6, 14)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp2_0 : Interval minorAtlas 2 0 2 := block_range (n:=2) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp3_0 : Interval minorAtlas 3 0 11 := block_range (n:=11) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_0 : Interval minorAtlas 4 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_16 : Interval minorAtlas 4 16 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_32 : Interval minorAtlas 4 32 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_48 : Interval minorAtlas 4 48 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_64 : Interval minorAtlas 4 64 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_80 : Interval minorAtlas 4 80 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_96 : Interval minorAtlas 4 96 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_112 : Interval minorAtlas 4 112 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_128 : Interval minorAtlas 4 128 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_144 : Interval minorAtlas 4 144 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_160 : Interval minorAtlas 4 160 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_176 : Interval minorAtlas 4 176 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_192 : Interval minorAtlas 4 192 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_208 : Interval minorAtlas 4 208 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_224 : Interval minorAtlas 4 224 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_240 : Interval minorAtlas 4 240 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_256 : Interval minorAtlas 4 256 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_272 : Interval minorAtlas 4 272 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_288 : Interval minorAtlas 4 288 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp4_304 : Interval minorAtlas 4 304 11 := block_range (n:=11) (by decide +kernel)
theorem minorq4_0_32 : Interval minorAtlas 4 0 32 := concat minorp4_0 minorp4_16
theorem minorq4_32_32 : Interval minorAtlas 4 32 32 := concat minorp4_32 minorp4_48
theorem minorq4_64_32 : Interval minorAtlas 4 64 32 := concat minorp4_64 minorp4_80
theorem minorq4_96_32 : Interval minorAtlas 4 96 32 := concat minorp4_96 minorp4_112
theorem minorq4_128_32 : Interval minorAtlas 4 128 32 := concat minorp4_128 minorp4_144
theorem minorq4_160_32 : Interval minorAtlas 4 160 32 := concat minorp4_160 minorp4_176
theorem minorq4_192_32 : Interval minorAtlas 4 192 32 := concat minorp4_192 minorp4_208
theorem minorq4_224_32 : Interval minorAtlas 4 224 32 := concat minorp4_224 minorp4_240
theorem minorq4_256_32 : Interval minorAtlas 4 256 32 := concat minorp4_256 minorp4_272
theorem minorq4_288_27 : Interval minorAtlas 4 288 27 := concat minorp4_288 minorp4_304
theorem minorq4_0_64 : Interval minorAtlas 4 0 64 := concat minorq4_0_32 minorq4_32_32
theorem minorq4_64_64 : Interval minorAtlas 4 64 64 := concat minorq4_64_32 minorq4_96_32
theorem minorq4_128_64 : Interval minorAtlas 4 128 64 := concat minorq4_128_32 minorq4_160_32
theorem minorq4_192_64 : Interval minorAtlas 4 192 64 := concat minorq4_192_32 minorq4_224_32
theorem minorq4_256_59 : Interval minorAtlas 4 256 59 := concat minorq4_256_32 minorq4_288_27
theorem minorq4_0_128 : Interval minorAtlas 4 0 128 := concat minorq4_0_64 minorq4_64_64
theorem minorq4_128_128 : Interval minorAtlas 4 128 128 := concat minorq4_128_64 minorq4_192_64
theorem minorq4_0_256 : Interval minorAtlas 4 0 256 := concat minorq4_0_128 minorq4_128_128
theorem minorq4_0_315 : Interval minorAtlas 4 0 315 := concat minorq4_0_256 minorq4_256_59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_0 : Interval minorAtlas 5 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_16 : Interval minorAtlas 5 16 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_32 : Interval minorAtlas 5 32 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_48 : Interval minorAtlas 5 48 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_64 : Interval minorAtlas 5 64 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_80 : Interval minorAtlas 5 80 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_96 : Interval minorAtlas 5 96 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_112 : Interval minorAtlas 5 112 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_128 : Interval minorAtlas 5 128 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_144 : Interval minorAtlas 5 144 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_160 : Interval minorAtlas 5 160 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_176 : Interval minorAtlas 5 176 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_192 : Interval minorAtlas 5 192 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_208 : Interval minorAtlas 5 208 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_224 : Interval minorAtlas 5 224 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_240 : Interval minorAtlas 5 240 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_256 : Interval minorAtlas 5 256 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_272 : Interval minorAtlas 5 272 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_288 : Interval minorAtlas 5 288 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_304 : Interval minorAtlas 5 304 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_320 : Interval minorAtlas 5 320 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_336 : Interval minorAtlas 5 336 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_352 : Interval minorAtlas 5 352 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_368 : Interval minorAtlas 5 368 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_384 : Interval minorAtlas 5 384 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_400 : Interval minorAtlas 5 400 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_416 : Interval minorAtlas 5 416 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_432 : Interval minorAtlas 5 432 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_448 : Interval minorAtlas 5 448 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_464 : Interval minorAtlas 5 464 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_480 : Interval minorAtlas 5 480 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_496 : Interval minorAtlas 5 496 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_512 : Interval minorAtlas 5 512 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_528 : Interval minorAtlas 5 528 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_544 : Interval minorAtlas 5 544 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_560 : Interval minorAtlas 5 560 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_576 : Interval minorAtlas 5 576 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_592 : Interval minorAtlas 5 592 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_608 : Interval minorAtlas 5 608 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_624 : Interval minorAtlas 5 624 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_640 : Interval minorAtlas 5 640 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_656 : Interval minorAtlas 5 656 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_672 : Interval minorAtlas 5 672 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_688 : Interval minorAtlas 5 688 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_704 : Interval minorAtlas 5 704 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_720 : Interval minorAtlas 5 720 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_736 : Interval minorAtlas 5 736 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_752 : Interval minorAtlas 5 752 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_768 : Interval minorAtlas 5 768 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_784 : Interval minorAtlas 5 784 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_800 : Interval minorAtlas 5 800 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_816 : Interval minorAtlas 5 816 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_832 : Interval minorAtlas 5 832 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_848 : Interval minorAtlas 5 848 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_864 : Interval minorAtlas 5 864 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_880 : Interval minorAtlas 5 880 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_896 : Interval minorAtlas 5 896 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_912 : Interval minorAtlas 5 912 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_928 : Interval minorAtlas 5 928 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_944 : Interval minorAtlas 5 944 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_960 : Interval minorAtlas 5 960 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_976 : Interval minorAtlas 5 976 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_992 : Interval minorAtlas 5 992 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1008 : Interval minorAtlas 5 1008 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1024 : Interval minorAtlas 5 1024 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1040 : Interval minorAtlas 5 1040 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1056 : Interval minorAtlas 5 1056 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1072 : Interval minorAtlas 5 1072 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1088 : Interval minorAtlas 5 1088 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1104 : Interval minorAtlas 5 1104 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1120 : Interval minorAtlas 5 1120 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1136 : Interval minorAtlas 5 1136 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1152 : Interval minorAtlas 5 1152 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1168 : Interval minorAtlas 5 1168 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1184 : Interval minorAtlas 5 1184 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1200 : Interval minorAtlas 5 1200 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1216 : Interval minorAtlas 5 1216 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1232 : Interval minorAtlas 5 1232 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1248 : Interval minorAtlas 5 1248 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1264 : Interval minorAtlas 5 1264 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1280 : Interval minorAtlas 5 1280 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1296 : Interval minorAtlas 5 1296 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1312 : Interval minorAtlas 5 1312 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1328 : Interval minorAtlas 5 1328 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1344 : Interval minorAtlas 5 1344 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1360 : Interval minorAtlas 5 1360 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1376 : Interval minorAtlas 5 1376 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1392 : Interval minorAtlas 5 1392 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1408 : Interval minorAtlas 5 1408 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1424 : Interval minorAtlas 5 1424 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1440 : Interval minorAtlas 5 1440 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1456 : Interval minorAtlas 5 1456 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1472 : Interval minorAtlas 5 1472 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1488 : Interval minorAtlas 5 1488 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1504 : Interval minorAtlas 5 1504 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1520 : Interval minorAtlas 5 1520 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1536 : Interval minorAtlas 5 1536 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1552 : Interval minorAtlas 5 1552 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1568 : Interval minorAtlas 5 1568 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1584 : Interval minorAtlas 5 1584 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1600 : Interval minorAtlas 5 1600 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp5_1616 : Interval minorAtlas 5 1616 9 := block_range (n:=9) (by decide +kernel)
theorem minorq5_0_32 : Interval minorAtlas 5 0 32 := concat minorp5_0 minorp5_16
theorem minorq5_32_32 : Interval minorAtlas 5 32 32 := concat minorp5_32 minorp5_48
theorem minorq5_64_32 : Interval minorAtlas 5 64 32 := concat minorp5_64 minorp5_80
theorem minorq5_96_32 : Interval minorAtlas 5 96 32 := concat minorp5_96 minorp5_112
theorem minorq5_128_32 : Interval minorAtlas 5 128 32 := concat minorp5_128 minorp5_144
theorem minorq5_160_32 : Interval minorAtlas 5 160 32 := concat minorp5_160 minorp5_176
theorem minorq5_192_32 : Interval minorAtlas 5 192 32 := concat minorp5_192 minorp5_208
theorem minorq5_224_32 : Interval minorAtlas 5 224 32 := concat minorp5_224 minorp5_240
theorem minorq5_256_32 : Interval minorAtlas 5 256 32 := concat minorp5_256 minorp5_272
theorem minorq5_288_32 : Interval minorAtlas 5 288 32 := concat minorp5_288 minorp5_304
theorem minorq5_320_32 : Interval minorAtlas 5 320 32 := concat minorp5_320 minorp5_336
theorem minorq5_352_32 : Interval minorAtlas 5 352 32 := concat minorp5_352 minorp5_368
theorem minorq5_384_32 : Interval minorAtlas 5 384 32 := concat minorp5_384 minorp5_400
theorem minorq5_416_32 : Interval minorAtlas 5 416 32 := concat minorp5_416 minorp5_432
theorem minorq5_448_32 : Interval minorAtlas 5 448 32 := concat minorp5_448 minorp5_464
theorem minorq5_480_32 : Interval minorAtlas 5 480 32 := concat minorp5_480 minorp5_496
theorem minorq5_512_32 : Interval minorAtlas 5 512 32 := concat minorp5_512 minorp5_528
theorem minorq5_544_32 : Interval minorAtlas 5 544 32 := concat minorp5_544 minorp5_560
theorem minorq5_576_32 : Interval minorAtlas 5 576 32 := concat minorp5_576 minorp5_592
theorem minorq5_608_32 : Interval minorAtlas 5 608 32 := concat minorp5_608 minorp5_624
theorem minorq5_640_32 : Interval minorAtlas 5 640 32 := concat minorp5_640 minorp5_656
theorem minorq5_672_32 : Interval minorAtlas 5 672 32 := concat minorp5_672 minorp5_688
theorem minorq5_704_32 : Interval minorAtlas 5 704 32 := concat minorp5_704 minorp5_720
theorem minorq5_736_32 : Interval minorAtlas 5 736 32 := concat minorp5_736 minorp5_752
theorem minorq5_768_32 : Interval minorAtlas 5 768 32 := concat minorp5_768 minorp5_784
theorem minorq5_800_32 : Interval minorAtlas 5 800 32 := concat minorp5_800 minorp5_816
theorem minorq5_832_32 : Interval minorAtlas 5 832 32 := concat minorp5_832 minorp5_848
theorem minorq5_864_32 : Interval minorAtlas 5 864 32 := concat minorp5_864 minorp5_880
theorem minorq5_896_32 : Interval minorAtlas 5 896 32 := concat minorp5_896 minorp5_912
theorem minorq5_928_32 : Interval minorAtlas 5 928 32 := concat minorp5_928 minorp5_944
theorem minorq5_960_32 : Interval minorAtlas 5 960 32 := concat minorp5_960 minorp5_976
theorem minorq5_992_32 : Interval minorAtlas 5 992 32 := concat minorp5_992 minorp5_1008
theorem minorq5_1024_32 : Interval minorAtlas 5 1024 32 := concat minorp5_1024 minorp5_1040
theorem minorq5_1056_32 : Interval minorAtlas 5 1056 32 := concat minorp5_1056 minorp5_1072
theorem minorq5_1088_32 : Interval minorAtlas 5 1088 32 := concat minorp5_1088 minorp5_1104
theorem minorq5_1120_32 : Interval minorAtlas 5 1120 32 := concat minorp5_1120 minorp5_1136
theorem minorq5_1152_32 : Interval minorAtlas 5 1152 32 := concat minorp5_1152 minorp5_1168
theorem minorq5_1184_32 : Interval minorAtlas 5 1184 32 := concat minorp5_1184 minorp5_1200
theorem minorq5_1216_32 : Interval minorAtlas 5 1216 32 := concat minorp5_1216 minorp5_1232
theorem minorq5_1248_32 : Interval minorAtlas 5 1248 32 := concat minorp5_1248 minorp5_1264
theorem minorq5_1280_32 : Interval minorAtlas 5 1280 32 := concat minorp5_1280 minorp5_1296
theorem minorq5_1312_32 : Interval minorAtlas 5 1312 32 := concat minorp5_1312 minorp5_1328
theorem minorq5_1344_32 : Interval minorAtlas 5 1344 32 := concat minorp5_1344 minorp5_1360
theorem minorq5_1376_32 : Interval minorAtlas 5 1376 32 := concat minorp5_1376 minorp5_1392
theorem minorq5_1408_32 : Interval minorAtlas 5 1408 32 := concat minorp5_1408 minorp5_1424
theorem minorq5_1440_32 : Interval minorAtlas 5 1440 32 := concat minorp5_1440 minorp5_1456
theorem minorq5_1472_32 : Interval minorAtlas 5 1472 32 := concat minorp5_1472 minorp5_1488
theorem minorq5_1504_32 : Interval minorAtlas 5 1504 32 := concat minorp5_1504 minorp5_1520
theorem minorq5_1536_32 : Interval minorAtlas 5 1536 32 := concat minorp5_1536 minorp5_1552
theorem minorq5_1568_32 : Interval minorAtlas 5 1568 32 := concat minorp5_1568 minorp5_1584
theorem minorq5_1600_25 : Interval minorAtlas 5 1600 25 := concat minorp5_1600 minorp5_1616
theorem minorq5_0_64 : Interval minorAtlas 5 0 64 := concat minorq5_0_32 minorq5_32_32
theorem minorq5_64_64 : Interval minorAtlas 5 64 64 := concat minorq5_64_32 minorq5_96_32
theorem minorq5_128_64 : Interval minorAtlas 5 128 64 := concat minorq5_128_32 minorq5_160_32
theorem minorq5_192_64 : Interval minorAtlas 5 192 64 := concat minorq5_192_32 minorq5_224_32
theorem minorq5_256_64 : Interval minorAtlas 5 256 64 := concat minorq5_256_32 minorq5_288_32
theorem minorq5_320_64 : Interval minorAtlas 5 320 64 := concat minorq5_320_32 minorq5_352_32
theorem minorq5_384_64 : Interval minorAtlas 5 384 64 := concat minorq5_384_32 minorq5_416_32
theorem minorq5_448_64 : Interval minorAtlas 5 448 64 := concat minorq5_448_32 minorq5_480_32
theorem minorq5_512_64 : Interval minorAtlas 5 512 64 := concat minorq5_512_32 minorq5_544_32
theorem minorq5_576_64 : Interval minorAtlas 5 576 64 := concat minorq5_576_32 minorq5_608_32
theorem minorq5_640_64 : Interval minorAtlas 5 640 64 := concat minorq5_640_32 minorq5_672_32
theorem minorq5_704_64 : Interval minorAtlas 5 704 64 := concat minorq5_704_32 minorq5_736_32
theorem minorq5_768_64 : Interval minorAtlas 5 768 64 := concat minorq5_768_32 minorq5_800_32
theorem minorq5_832_64 : Interval minorAtlas 5 832 64 := concat minorq5_832_32 minorq5_864_32
theorem minorq5_896_64 : Interval minorAtlas 5 896 64 := concat minorq5_896_32 minorq5_928_32
theorem minorq5_960_64 : Interval minorAtlas 5 960 64 := concat minorq5_960_32 minorq5_992_32
theorem minorq5_1024_64 : Interval minorAtlas 5 1024 64 := concat minorq5_1024_32 minorq5_1056_32
theorem minorq5_1088_64 : Interval minorAtlas 5 1088 64 := concat minorq5_1088_32 minorq5_1120_32
theorem minorq5_1152_64 : Interval minorAtlas 5 1152 64 := concat minorq5_1152_32 minorq5_1184_32
theorem minorq5_1216_64 : Interval minorAtlas 5 1216 64 := concat minorq5_1216_32 minorq5_1248_32
theorem minorq5_1280_64 : Interval minorAtlas 5 1280 64 := concat minorq5_1280_32 minorq5_1312_32
theorem minorq5_1344_64 : Interval minorAtlas 5 1344 64 := concat minorq5_1344_32 minorq5_1376_32
theorem minorq5_1408_64 : Interval minorAtlas 5 1408 64 := concat minorq5_1408_32 minorq5_1440_32
theorem minorq5_1472_64 : Interval minorAtlas 5 1472 64 := concat minorq5_1472_32 minorq5_1504_32
theorem minorq5_1536_64 : Interval minorAtlas 5 1536 64 := concat minorq5_1536_32 minorq5_1568_32
theorem minorq5_0_128 : Interval minorAtlas 5 0 128 := concat minorq5_0_64 minorq5_64_64
theorem minorq5_128_128 : Interval minorAtlas 5 128 128 := concat minorq5_128_64 minorq5_192_64
theorem minorq5_256_128 : Interval minorAtlas 5 256 128 := concat minorq5_256_64 minorq5_320_64
theorem minorq5_384_128 : Interval minorAtlas 5 384 128 := concat minorq5_384_64 minorq5_448_64
theorem minorq5_512_128 : Interval minorAtlas 5 512 128 := concat minorq5_512_64 minorq5_576_64
theorem minorq5_640_128 : Interval minorAtlas 5 640 128 := concat minorq5_640_64 minorq5_704_64
theorem minorq5_768_128 : Interval minorAtlas 5 768 128 := concat minorq5_768_64 minorq5_832_64
theorem minorq5_896_128 : Interval minorAtlas 5 896 128 := concat minorq5_896_64 minorq5_960_64
theorem minorq5_1024_128 : Interval minorAtlas 5 1024 128 := concat minorq5_1024_64 minorq5_1088_64
theorem minorq5_1152_128 : Interval minorAtlas 5 1152 128 := concat minorq5_1152_64 minorq5_1216_64
theorem minorq5_1280_128 : Interval minorAtlas 5 1280 128 := concat minorq5_1280_64 minorq5_1344_64
theorem minorq5_1408_128 : Interval minorAtlas 5 1408 128 := concat minorq5_1408_64 minorq5_1472_64
theorem minorq5_1536_89 : Interval minorAtlas 5 1536 89 := concat minorq5_1536_64 minorq5_1600_25
theorem minorq5_0_256 : Interval minorAtlas 5 0 256 := concat minorq5_0_128 minorq5_128_128
theorem minorq5_256_256 : Interval minorAtlas 5 256 256 := concat minorq5_256_128 minorq5_384_128
theorem minorq5_512_256 : Interval minorAtlas 5 512 256 := concat minorq5_512_128 minorq5_640_128
theorem minorq5_768_256 : Interval minorAtlas 5 768 256 := concat minorq5_768_128 minorq5_896_128
theorem minorq5_1024_256 : Interval minorAtlas 5 1024 256 := concat minorq5_1024_128 minorq5_1152_128
theorem minorq5_1280_256 : Interval minorAtlas 5 1280 256 := concat minorq5_1280_128 minorq5_1408_128
theorem minorq5_0_512 : Interval minorAtlas 5 0 512 := concat minorq5_0_256 minorq5_256_256
theorem minorq5_512_512 : Interval minorAtlas 5 512 512 := concat minorq5_512_256 minorq5_768_256
theorem minorq5_1024_512 : Interval minorAtlas 5 1024 512 := concat minorq5_1024_256 minorq5_1280_256
theorem minorq5_0_1024 : Interval minorAtlas 5 0 1024 := concat minorq5_0_512 minorq5_512_512
theorem minorq5_1024_601 : Interval minorAtlas 5 1024 601 := concat minorq5_1024_512 minorq5_1536_89
theorem minorq5_0_1625 : Interval minorAtlas 5 0 1625 := concat minorq5_0_1024 minorq5_1024_601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_0 : Interval minorAtlas 6 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_16 : Interval minorAtlas 6 16 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_32 : Interval minorAtlas 6 32 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_48 : Interval minorAtlas 6 48 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_64 : Interval minorAtlas 6 64 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_80 : Interval minorAtlas 6 80 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_96 : Interval minorAtlas 6 96 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_112 : Interval minorAtlas 6 112 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_128 : Interval minorAtlas 6 128 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_144 : Interval minorAtlas 6 144 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_160 : Interval minorAtlas 6 160 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_176 : Interval minorAtlas 6 176 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_192 : Interval minorAtlas 6 192 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_208 : Interval minorAtlas 6 208 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_224 : Interval minorAtlas 6 224 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_240 : Interval minorAtlas 6 240 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_256 : Interval minorAtlas 6 256 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_272 : Interval minorAtlas 6 272 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_288 : Interval minorAtlas 6 288 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_304 : Interval minorAtlas 6 304 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_320 : Interval minorAtlas 6 320 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_336 : Interval minorAtlas 6 336 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_352 : Interval minorAtlas 6 352 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_368 : Interval minorAtlas 6 368 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_384 : Interval minorAtlas 6 384 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_400 : Interval minorAtlas 6 400 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_416 : Interval minorAtlas 6 416 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_432 : Interval minorAtlas 6 432 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_448 : Interval minorAtlas 6 448 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_464 : Interval minorAtlas 6 464 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_480 : Interval minorAtlas 6 480 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_496 : Interval minorAtlas 6 496 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_512 : Interval minorAtlas 6 512 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_528 : Interval minorAtlas 6 528 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_544 : Interval minorAtlas 6 544 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_560 : Interval minorAtlas 6 560 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_576 : Interval minorAtlas 6 576 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_592 : Interval minorAtlas 6 592 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_608 : Interval minorAtlas 6 608 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_624 : Interval minorAtlas 6 624 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_640 : Interval minorAtlas 6 640 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_656 : Interval minorAtlas 6 656 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_672 : Interval minorAtlas 6 672 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_688 : Interval minorAtlas 6 688 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_704 : Interval minorAtlas 6 704 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_720 : Interval minorAtlas 6 720 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_736 : Interval minorAtlas 6 736 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_752 : Interval minorAtlas 6 752 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_768 : Interval minorAtlas 6 768 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_784 : Interval minorAtlas 6 784 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp6_800 : Interval minorAtlas 6 800 12 := block_range (n:=12) (by decide +kernel)
theorem minorq6_0_32 : Interval minorAtlas 6 0 32 := concat minorp6_0 minorp6_16
theorem minorq6_32_32 : Interval minorAtlas 6 32 32 := concat minorp6_32 minorp6_48
theorem minorq6_64_32 : Interval minorAtlas 6 64 32 := concat minorp6_64 minorp6_80
theorem minorq6_96_32 : Interval minorAtlas 6 96 32 := concat minorp6_96 minorp6_112
theorem minorq6_128_32 : Interval minorAtlas 6 128 32 := concat minorp6_128 minorp6_144
theorem minorq6_160_32 : Interval minorAtlas 6 160 32 := concat minorp6_160 minorp6_176
theorem minorq6_192_32 : Interval minorAtlas 6 192 32 := concat minorp6_192 minorp6_208
theorem minorq6_224_32 : Interval minorAtlas 6 224 32 := concat minorp6_224 minorp6_240
theorem minorq6_256_32 : Interval minorAtlas 6 256 32 := concat minorp6_256 minorp6_272
theorem minorq6_288_32 : Interval minorAtlas 6 288 32 := concat minorp6_288 minorp6_304
theorem minorq6_320_32 : Interval minorAtlas 6 320 32 := concat minorp6_320 minorp6_336
theorem minorq6_352_32 : Interval minorAtlas 6 352 32 := concat minorp6_352 minorp6_368
theorem minorq6_384_32 : Interval minorAtlas 6 384 32 := concat minorp6_384 minorp6_400
theorem minorq6_416_32 : Interval minorAtlas 6 416 32 := concat minorp6_416 minorp6_432
theorem minorq6_448_32 : Interval minorAtlas 6 448 32 := concat minorp6_448 minorp6_464
theorem minorq6_480_32 : Interval minorAtlas 6 480 32 := concat minorp6_480 minorp6_496
theorem minorq6_512_32 : Interval minorAtlas 6 512 32 := concat minorp6_512 minorp6_528
theorem minorq6_544_32 : Interval minorAtlas 6 544 32 := concat minorp6_544 minorp6_560
theorem minorq6_576_32 : Interval minorAtlas 6 576 32 := concat minorp6_576 minorp6_592
theorem minorq6_608_32 : Interval minorAtlas 6 608 32 := concat minorp6_608 minorp6_624
theorem minorq6_640_32 : Interval minorAtlas 6 640 32 := concat minorp6_640 minorp6_656
theorem minorq6_672_32 : Interval minorAtlas 6 672 32 := concat minorp6_672 minorp6_688
theorem minorq6_704_32 : Interval minorAtlas 6 704 32 := concat minorp6_704 minorp6_720
theorem minorq6_736_32 : Interval minorAtlas 6 736 32 := concat minorp6_736 minorp6_752
theorem minorq6_768_32 : Interval minorAtlas 6 768 32 := concat minorp6_768 minorp6_784
theorem minorq6_0_64 : Interval minorAtlas 6 0 64 := concat minorq6_0_32 minorq6_32_32
theorem minorq6_64_64 : Interval minorAtlas 6 64 64 := concat minorq6_64_32 minorq6_96_32
theorem minorq6_128_64 : Interval minorAtlas 6 128 64 := concat minorq6_128_32 minorq6_160_32
theorem minorq6_192_64 : Interval minorAtlas 6 192 64 := concat minorq6_192_32 minorq6_224_32
theorem minorq6_256_64 : Interval minorAtlas 6 256 64 := concat minorq6_256_32 minorq6_288_32
theorem minorq6_320_64 : Interval minorAtlas 6 320 64 := concat minorq6_320_32 minorq6_352_32
theorem minorq6_384_64 : Interval minorAtlas 6 384 64 := concat minorq6_384_32 minorq6_416_32
theorem minorq6_448_64 : Interval minorAtlas 6 448 64 := concat minorq6_448_32 minorq6_480_32
theorem minorq6_512_64 : Interval minorAtlas 6 512 64 := concat minorq6_512_32 minorq6_544_32
theorem minorq6_576_64 : Interval minorAtlas 6 576 64 := concat minorq6_576_32 minorq6_608_32
theorem minorq6_640_64 : Interval minorAtlas 6 640 64 := concat minorq6_640_32 minorq6_672_32
theorem minorq6_704_64 : Interval minorAtlas 6 704 64 := concat minorq6_704_32 minorq6_736_32
theorem minorq6_768_44 : Interval minorAtlas 6 768 44 := concat minorq6_768_32 minorp6_800
theorem minorq6_0_128 : Interval minorAtlas 6 0 128 := concat minorq6_0_64 minorq6_64_64
theorem minorq6_128_128 : Interval minorAtlas 6 128 128 := concat minorq6_128_64 minorq6_192_64
theorem minorq6_256_128 : Interval minorAtlas 6 256 128 := concat minorq6_256_64 minorq6_320_64
theorem minorq6_384_128 : Interval minorAtlas 6 384 128 := concat minorq6_384_64 minorq6_448_64
theorem minorq6_512_128 : Interval minorAtlas 6 512 128 := concat minorq6_512_64 minorq6_576_64
theorem minorq6_640_128 : Interval minorAtlas 6 640 128 := concat minorq6_640_64 minorq6_704_64
theorem minorq6_0_256 : Interval minorAtlas 6 0 256 := concat minorq6_0_128 minorq6_128_128
theorem minorq6_256_256 : Interval minorAtlas 6 256 256 := concat minorq6_256_128 minorq6_384_128
theorem minorq6_512_256 : Interval minorAtlas 6 512 256 := concat minorq6_512_128 minorq6_640_128
theorem minorq6_0_512 : Interval minorAtlas 6 0 512 := concat minorq6_0_256 minorq6_256_256
theorem minorq6_512_300 : Interval minorAtlas 6 512 300 := concat minorq6_512_256 minorq6_768_44
theorem minorq6_0_812 : Interval minorAtlas 6 0 812 := concat minorq6_0_512 minorq6_512_300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp7_0 : Interval minorAtlas 7 0 16 := block_range (n:=16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp7_16 : Interval minorAtlas 7 16 11 := block_range (n:=11) (by decide +kernel)
theorem minorq7_0_27 : Interval minorAtlas 7 0 27 := concat minorp7_0 minorp7_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorp8_0 : Interval minorAtlas 8 0 1 := block_range (n:=1) (by decide +kernel)
theorem minorComplete : Complete minorAtlas := by
  intro k hk i hi
  change k ≤ 8 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact minorp2_0 i (Nat.zero_le i) hi
  · exact minorp3_0 i (Nat.zero_le i) hi
  · exact minorq4_0_315 i (Nat.zero_le i) hi
  · exact minorq5_0_1625 i (Nat.zero_le i) hi
  · exact minorq6_0_812 i (Nat.zero_le i) hi
  · exact minorq7_0_27 i (Nat.zero_le i) hi
  · exact minorp8_0 i (Nat.zero_le i) hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorPair : properPairs (target minorAtlas) (asRow minorPos) (asRow minorNeg) := by
  unfold properPairs
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minorLower (allSlice : ∀ j : Fin 7, Slice true (roots minorAtlas) (target minorAtlas) (sliceDomain minorAtlas j.val) (sliceBound minorAtlas j.val)) :
    Lower true (roots minorAtlas) (target minorAtlas) 9 := by
  have ready : Ready minorAtlas (asRow minorPos) (asRow minorNeg) := by
    refine ⟨minorPair, raw_faithful _ _ _, by decide +kernel, ?_⟩
    · intro k i hi hn ht
      exact allSlice ⟨tip minorAtlas k i % 16 - 1, ht⟩
  exact frozen ready minorComplete (by decide +kernel) (by decide) [(inputs.getD 0 zero, 6, 7), (inputs.getD 1 zero, 5, 7), (inputs.getD 2 zero, 3, 7), (inputs.getD 3 zero, 3, 11), (inputs.getD 4 zero, 3, 19)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

theorem minorSlices : ∀ j : Fin 7,
    Slice true (roots minorAtlas) (target minorAtlas) (sliceDomain minorAtlas j.val) (sliceBound minorAtlas j.val) := by
  intro j
  fin_cases j
  · exact slice_correct (ms := fixRows 32 1) (base := roots cut0Atlas)
      (G := target cut0Atlas) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) cut0Lower
  · exact slice_correct (ms := fixRows 32 2) (base := roots cut1Atlas)
      (G := target cut1Atlas) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) cut1Lower
  · exact slice_correct (ms := fixRows 32 4) (base := roots cut2Atlas)
      (G := target cut2Atlas) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) cut2Lower
  · exact slice_correct (ms := fixRows 40 0) (base := roots cut3Atlas)
      (G := target cut3Atlas) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) cut3Lower
  · exact slice_correct (ms := fixRows 32 8) (base := roots cut4Atlas)
      (G := target cut4Atlas) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) cut4Lower
  · exact slice_correct (ms := fixRows 48 0) (base := roots cut5Atlas)
      (G := target cut5Atlas) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) cut5Lower
  · exact slice_correct (ms := fixRows 32 16) (base := roots cut6Atlas)
      (G := target cut6Atlas) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) cut6Lower

def fullRoots : List Sig := [inputs.getD 0 zero, inputs.getD 1 zero, inputs.getD 2 zero,
  inputs.getD 5 zero, inputs.getD 3 zero, inputs.getD 4 zero]

def fullWord : Sig := 0xe8e8e8e8e8a8a880

theorem fullBound (low : Lower true (roots minorAtlas) (target minorAtlas) 9) :
    Lower true fullRoots fullWord 10 := by
  have lifted := lift_ok (u := true) (ms := fixRows 32 0) (raw := fullRoots) (T := fullWord)
    (xs := [(inputs.getD 5 zero, 3, 35)]) (by decide +kernel)
    (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have debit : ((([(inputs.getD 5 zero, 3, 35)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 1 := by
    decide +kernel
  rw [debit] at lifted
  exact lifted

def posted (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3907578024 * 2 ^ 32 + 3903383680) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def sample7 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
theorem table7 : ∀ r, posted (sample7 r) = bit r fullWord := by decide +kernel
theorem raw7 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval7 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample7 r) = fullRoots.map (bit r) := by rw [←raw7,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample7 r)).trans (table7 r)
theorem binaryLower (low : Lower true fullRoots fullWord 10)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 10 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval7 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_91602.Model.Repr at out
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

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem witness_shape : Monotone2 witness := by
  simp [Monotone2, witness]

theorem witness_eval : ∀ x, witness.eval (List.ofFn x) = posted x := by
  decide +kernel

end PEqualNP.Outside.L_meta_91602

open PEqualNP.Outside.L_meta_91602 PEqualNP.Outside.L_meta_91602.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_91602 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3907578024 * 2 ^ 32 + 3903383680) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3907578024 * 2 ^ 32 + 3903383680) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s ⟨C, hfan, hsize, heval⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have cut : C.gates.countP (fun g => !isNot g) < C.gates.length := by
      rw [List.countP_eq_length_filter]
      exact (List.length_filter_lt_length_iff_exists (p := fun g => !isNot g)).mpr
        ⟨g, mem, by simp [isNot, op]⟩
    have hb := binaryLower (fullBound (minorLower minorSlices)) C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    have hw : witness.size = 11 := rfl
    exact ⟨witness, witness_shape, by omega, witness_eval⟩
  · refine ⟨C, ?_, hsize, heval⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim
