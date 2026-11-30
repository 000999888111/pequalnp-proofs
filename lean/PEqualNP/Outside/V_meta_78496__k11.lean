import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78496__k11
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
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

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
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
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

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

private lemma extract {u target} (gs : List Gate) (w : List Sig)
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

private lemma b_read (i) (w : List Sig) (j : Nat) :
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
  simp only [b_read]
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

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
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

abbrev Row := Fin 128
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

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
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
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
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
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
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
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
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
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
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

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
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
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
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
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def symOK (T : Nat) (l : List Nat) : Bool := l.all fun i => Nat.blt i 5 && Nat.beq (swapN i T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  induction l generalizing s with
  | nil =>
    simpa [show (permN [] : Nat → Nat) = id from rfl] using h
  | cons i l ih =>
    simp only [symOK,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hT
    obtain ⟨⟨hi,hs⟩,hl⟩ := hT
    have h' : Impossible u (W T) k ((s.map (swapN i)).map W).toFinset := by
      apply ih hl
      have : (s.map (swapN i)).map (permN l) = s.map (permN (i::l)) := by
        rw [List.map_map]
        rfl
      rw [this]
      exact h
    intro k' hk run
    have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
    have r2 := live_rename run (sig i) onto
    rw [←swap_ok i hi T,Nat.eq_of_beq_eq_true hs] at r2
    apply h' k' hk
    have : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
      ext v
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
    rw [this]
    exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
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

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 10000 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 20000 then (match t.seps[i-10000]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 30000 then (match t.kws[i-20000]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-30000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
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
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 10000
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 20000
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-30000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-20000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-10000]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def sw0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def sw1 : Nat := 0xcccccccccccccccccccccccccccccccc
def sw2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def sw3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def sw4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def sw5 : Nat := 0x70707070707070707070707070707070
def sw6 : Nat := 0x77007700770077007700770077007700
def sw7 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def sw8 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def sw9 : Nat := 0x88888888888888888888888888888888
def sw10 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def sw11 : Nat := 0x22222222222222222222222222222222
def sw12 : Nat := 0x44444444444444444444444444444444
def sw13 : Nat := 0xffff8888ffff8888ffff8888ffff8888
def sw14 : Nat := 0x77770000777700007777000077770000
def sw15 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def sw16 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def sw17 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def sw18 : Nat := 0xeeee0000eeee0000eeee0000eeee
def sw19 : Nat := 0xcececececececececececececececece
def sw20 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def sw21 : Nat := 0xffff0a0affff0a0affff0a0affff0a0a
def sw22 : Nat := 0xf5f50000f5f50000f5f50000f5f50000
def sw23 : Nat := 0xff50ff50ff50ff50ff50ff50ff50ff50
def sw24 : Nat := 0xaf00af00af00af00af00af00af00af00
def sw25 : Nat := 0xffff5050ffff5050ffff5050ffff5050
def sw26 : Nat := 0xafaf0000afaf0000afaf0000afaf0000
def sw27 : Nat := 0xeecceecceecceecceecceecceecceecc
def sw28 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def sw29 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def sw30 : Nat := 0x50f050f050f050f050f050f050f050f0
def sw31 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def sw32 : Nat := 0x55ff000055ff000055ff000055ff0000
def sw33 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def sw34 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa
def sw35 : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def sw36 : Nat := 0x4444cccc4444cccc4444cccc4444cccc
def sw37 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def sw38 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa
def sw39 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def sw40 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def sw41 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def sw42 : Nat := 0x3f003f003f003f003f003f003f003f00
def sw43 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def sw44 : Nat := 0x3f3f00003f3f00003f3f00003f3f0000
def sw45 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def sw46 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def sw47 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def sw48 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def sw49 : Nat := 0xffff00ccffff00ccffff00ccffff00cc
def sw50 : Nat := 0xff330000ff330000ff330000ff330000
def sw51 : Nat := 0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def sw52 : Nat := 0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def sw53 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def sw54 : Nat := 0xccff0000ccff0000ccff0000ccff0000
def sw55 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def sw56 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def sw57 : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def sw58 : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def sw59 : Nat := 0xfffff000fffff000fffff000fffff000
def sw60 : Nat := 0xfff00000fff00000fff00000fff0000
def sw61 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def sw62 : Nat := 0x55505550555055505550555055505550
def sw63 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def sw64 : Nat := 0x33303330333033303330333033303330
def sw65 : Nat := 0xfff00000fff00000fff00000fff00000
def sw66 : Nat := 0xfff00000fff00000fff00000fff0
def sw67 : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def sw68 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def sw69 : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def sw70 : Nat := 0x33333030333330303333303033333030
def sw71 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def sw72 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def sw73 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def sw74 : Nat := 0x55555500555555005555550055555500
def sw75 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def sw76 : Nat := 0xfafafafafafafafafafafafafafafafa
def sw77 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def sw78 : Nat := 0x50505050505050505050505050505050
def sw79 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def sw80 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def sw81 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def sw82 : Nat := 0x55005500550055005500550055005500
def sw83 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def sw84 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def sw85 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def sw86 : Nat := 0x55550000555500005555000055550000
def sw87 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def sw88 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def sw89 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def sw90 : Nat := 0x30303030303030303030303030303030
def sw91 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def sw92 : Nat := 0xffccffccffccffccffccffccffccffcc
def sw93 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def sw94 : Nat := 0x33003300330033003300330033003300
def sw95 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def sw96 : Nat := 0xffffccccffffccccffffccccffffcccc
def sw97 : Nat := 0xcccc0000cccc0000cccc0000cccc
def sw98 : Nat := 0x33330000333300003333000033330000
def sw99 : Nat := 0xf000f000f000f000f000f000f000f000
def sw100 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def sw101 : Nat := 0xf000f000f000f000f000f000f000f0
def sw102 : Nat := 0xf000f000f000f000f000f000f000f00
def sw103 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def sw104 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def sw105 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def sw106 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def sw107 : Nat := 0xff000000ff000000ff000000ff000000
def sw108 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def sw109 : Nat := 0xff000000ff000000ff000000ff00
def sw110 : Nat := 0xff000000ff000000ff000000ff0000
def sw111 : Nat := 0x40f040f0f0f0f0f040f040f0f0f0f0f0
def sw112 : Nat := 0xffffffff00000000ffffffff00000000
def sw113 : Nat := 0x5fa05fa05fa05fa05fa05fa05fa05fa0
def sw114 : Nat := 0x5fff5fff000000005fff5fff00000000
def sw115 : Nat := 0xa000a000a000a000a000a000a000a000
def sw116 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def sw117 : Nat := 0xff00ff0000000000ff00ff0000000000
def sw118 : Nat := 0x5f5f5f5f000000005f5f5f5f00000000
def sw119 : Nat := 0xffa0ffa0ff00ff00ffa0ffa0ff00ff00
def sw120 : Nat := 0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def sw121 : Nat := 0x50505050f0f0f0f050505050f0f0f0f0
def sw122 : Nat := 0xf5a0f5a055005500f5a0f5a055005500
def sw123 : Nat := 0xff00ff0000000000ff00ff00000000
def sw124 : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def sw125 : Nat := 0x55ff55ff0000000055ff55ff00000000
def sw126 : Nat := 0xfaf0faf0aa00aa00faf0faf0aa00aa00
def sw127 : Nat := 0xffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
def sw128 : Nat := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def sw129 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def sw130 : Nat := 0xf000f0f0f0f0f000f000f0f0f0f0f0
def sw131 : Nat := 0xfa50fa5050505050fa50fa5050505050
def sw132 : Nat := 0xf500f500f500f500f500f500f500f500
def sw133 : Nat := 0x5af05af05af05af05af05af05af05af0
def sw134 : Nat := 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f0
def sw135 : Nat := 0x55005500ff00ff0055005500ff00ff00
def sw136 : Nat := 0xf000f00ff00ff000f000f00ff00ff00
def sw137 : Nat := 0xf050f050f050f050f050f050f050f050
def sw138 : Nat := 0x5f000f00ff00ff005f000f00ff00ff00
def sw139 : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def sw140 : Nat := 0x5a5a5a5af0f0f0f05a5a5a5af0f0f0f0
def sw141 : Nat := 0xfff0fff000000000fff0fff000000000
def sw142 : Nat := 0xffaaffaaff00ff00ffaaffaaff00ff00
def sw143 : Nat := 0x55aa55aaff00ff0055aa55aaff00ff00
def sw144 : Nat := 0x8aa08aaaaaaaaaa08aa08aaaaaaaaaa
def sw145 : Nat := 0x5aaa5aaa5aaa5aaa5aaa5aaa5aaa5aaa
def sw146 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def sw147 : Nat := 0xfff0fff000000000fff0fff00000000
def sw148 : Nat := 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa
def sw149 : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def sw150 : Nat := 0x5a5a5a5aaaaaaaaa5a5a5a5aaaaaaaaa
def sw151 : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def sw152 : Nat := 0xff00ff0ff00ff000ff00ff0ff00ff00
def sw153 : Nat := 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00
def sw154 : Nat := 0xaaa0a0aaaaaaaaa0aaa0a0aaaaaaaaa
def sw155 : Nat := 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0
def sw156 : Nat := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def sw157 : Nat := 0x55aa55aaaaaaaaaa55aa55aaaaaaaaaa
def sw158 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def sw159 : Nat := 0xff00ff0f0f0f0f00ff00ff0f0f0f0f0
def sw160 : Nat := 0xbb00bb0000000000bb00bb0000000000
def sw161 : Nat := 0x44ff44ff0000000044ff44ff00000000
def sw162 : Nat := 0xbb00bb00bb00bb00bb00bb00bb00bb00
def sw163 : Nat := 0x44004400ff00ff0044004400ff00ff00
def sw164 : Nat := 0xff44ff4444444444ff44ff4444444444
def sw165 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def sw166 : Nat := 0x5f005f005f005f005f005f005f005f00
def sw167 : Nat := 0xa000a00000000000a000a00000000000
def sw168 : Nat := 0xffffffffa000a000ffffffffa000a000
def sw169 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def sw170 : Nat := 0x55555555000000005555555500000000
def sw171 : Nat := 0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def sw172 : Nat := 0xa000a000a000a000a000a000a000a0
def sw173 : Nat := 0x5f005f00000000005f005f0000000000
def sw174 : Nat := 0xa0ffa0ff00000000a0ffa0ff00000000
def sw175 : Nat := 0x5f005f00ff00ff005f005f00ff00ff00
def sw176 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def sw177 : Nat := 0xa000a000ff00ff00a000a000ff00ff00
def sw178 : Nat := 0xaa00aa0000000000aa00aa0000000000
def sw179 : Nat := 0xf5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0
def sw180 : Nat := 0xaaffaaff00000000aaffaaff00000000
def sw181 : Nat := 0xf5f5f5f5a0a0a0a0f5f5f5f5a0a0a0a0
def sw182 : Nat := 0xaa00aa00ff00ff00aa00aa00ff00ff00
def sw183 : Nat := 0xafafafafa0a0a0a0afafafafa0a0a0a0
def sw184 : Nat := 0xa000a0a0a0a0a000a000a0a0a0a0a0
def sw185 : Nat := 0xa0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0
def sw186 : Nat := 0xa000a000a0a0a0a0a000a000a0a0a0a0
def sw187 : Nat := 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa
def sw188 : Nat := 0xfa00fa0000000000fa00fa0000000000
def sw189 : Nat := 0x5ff05ff0000000005ff05ff00000000
def sw190 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def sw191 : Nat := 0x5000500ff00ff0005000500ff00ff00
def sw192 : Nat := 0xfafafafa00000000fafafafa00000000
def sw193 : Nat := 0xfa00fafafafafa00fa00fafafafafa
def sw194 : Nat := 0xfa00fa00fafafafafa00fa00fafafafa
def sw195 : Nat := 0xf500f50000000000f500f50000000000
def sw196 : Nat := 0xaff0aff000000000aff0aff00000000
def sw197 : Nat := 0xf5f5f5f500000000f5f5f5f500000000
def sw198 : Nat := 0xa000a00ff00ff000a000a00ff00ff00
def sw199 : Nat := 0xff0aff0a0a0a0a0aff0aff0a0a0a0a0a
def sw200 : Nat := 0xaff0aff0a0a0a0a0aff0aff0a0a0a0a
def sw201 : Nat := 0xaf00af0000000000af00af0000000000
def sw202 : Nat := 0x50ff50ff0000000050ff50ff00000000
def sw203 : Nat := 0xafafafaf00000000afafafaf00000000
def sw204 : Nat := 0x50005000ff00ff0050005000ff00ff00
def sw205 : Nat := 0xfa50fa50fa50fa50fa50fa50fa50fa50
def sw206 : Nat := 0xff50ff5050505050ff50ff5050505050
def sw207 : Nat := 0x50ff50ff5050505050ff50ff50505050
def sw208 : Nat := 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def sw209 : Nat := 0xa000a000a000a000a000a000a000a00
def sw210 : Nat := 0x50f050f00000000050f050f000000000
def sw211 : Nat := 0xaf0faf0f00000000af0faf0f00000000
def sw212 : Nat := 0x50f050f0f0f0f0f050f050f0f0f0f0f0
def sw213 : Nat := 0xa000a000f0f0f0f0a000a000f0f0f0f0
def sw214 : Nat := 0xff55ff55aa00aa00ff55ff55aa00aa00
def sw215 : Nat := 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
def sw216 : Nat := 0xa000a00aa00aa000a000a00aa00aa00
def sw217 : Nat := 0xaf0faf0faa00aa00af0faf0faa00aa00
def sw218 : Nat := 0xa000a000aa00aa00a000a000aa00aa00
def sw219 : Nat := 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def sw220 : Nat := 0xaaffaaffaa00aa00aaffaaffaa00aa00
def sw221 : Nat := 0xf0a0f0a000000000f0a0f0a000000000
def sw222 : Nat := 0xf5f0f5f000000000f5f0f5f00000000
def sw223 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def sw224 : Nat := 0xf0a0f0affaaffaa0f0a0f0affaaffaa
def sw225 : Nat := 0xffaaffaa00000000ffaaffaa00000000
def sw226 : Nat := 0xf0a0f0a0ffaaffaaf0a0f0a0ffaaffaa
def sw227 : Nat := 0x500050f0f0f0f000500050f0f0f0f0
def sw228 : Nat := 0xf050f05000000000f050f05000000000
def sw229 : Nat := 0xfaf0faf000000000faf0faf00000000
def sw230 : Nat := 0xff55ff5500000000ff55ff5500000000
def sw231 : Nat := 0xa000a0f0f0f0f000a000a0f0f0f0f0
def sw232 : Nat := 0xf0faf0fa00aa00aaf0faf0fa00aa00aa
def sw233 : Nat := 0xfaf0faf00aa00aa0faf0faf00aa00aa
def sw234 : Nat := 0xa0f0a0f000000000a0f0a0f000000000
def sw235 : Nat := 0x5f0f5f0f000000005f0f5f0f00000000
def sw236 : Nat := 0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def sw237 : Nat := 0x50005000f0f0f0f050005000f0f0f0f0
def sw238 : Nat := 0xf5f0f5f055005500f5f0f5f055005500
def sw239 : Nat := 0x5f0f5f0f550055005f0f5f0f55005500
def sw240 : Nat := 0xa0a0f0f000000000a0a0f0f000000000
def sw241 : Nat := 0x5f5f0f0f000000005f5f0f0f00000000
def sw242 : Nat := 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def sw243 : Nat := 0x50500000f0f0f0f050500000f0f0f0f0
def sw244 : Nat := 0xf5f5f0f055550000f5f5f0f055550000
def sw245 : Nat := 0xa0a0a0a000000000a0a0a0a00000000
def sw246 : Nat := 0x50005000f000f00050005000f000f000
def sw247 : Nat := 0xaf00af000f000f00af00af000f000f00
def sw248 : Nat := 0xaa00aa0000000000aa00aa00000000
def sw249 : Nat := 0xa0f0a0f000f000f0a0f0a0f000f000f0
def sw250 : Nat := 0xfaaafaaaf000f000faaafaaaf000f000
def sw251 : Nat := 0xaaa0aaa000000000aaa0aaa00000000
def sw252 : Nat := 0xaaa0aaa000000000aaa0aaa000000000
def sw253 : Nat := 0x55505550fff0fff055505550fff0fff0
def sw254 : Nat := 0xaafaaafa00f000f0aafaaafa00f000f0
def sw255 : Nat := 0xaa0aaa0a00000000aa0aaa0a00000000
def sw256 : Nat := 0xafaaafaa0f000f00afaaafaa0f000f00
def sw257 : Nat := 0xa0aaa0aa00000000a0aaa0aa00000000
def sw258 : Nat := 0xa000a000f000f000a000a000f000f000
def sw259 : Nat := 0x5f005f000f000f005f005f000f000f00
def sw260 : Nat := 0x50f050f000f000f050f050f000f000f0
def sw261 : Nat := 0xf555f555f000f000f555f555f000f000
def sw262 : Nat := 0xaaa0aaa0fff0fff0aaa0aaa0fff0fff0
def sw263 : Nat := 0x55f555f500f000f055f555f500f000f0
def sw264 : Nat := 0x5f555f550f000f005f555f550f000f00
def sw265 : Nat := 0x3f003f00000000003f003f0000000000
def sw266 : Nat := 0xc0ffc0ff00000000c0ffc0ff00000000
def sw267 : Nat := 0xc000c000ff00ff00c000c000ff00ff00
def sw268 : Nat := 0xffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0
def sw269 : Nat := 0xf300f30000000000f300f30000000000
def sw270 : Nat := 0xcff0cff000000000cff0cff00000000
def sw271 : Nat := 0xf300f300f300f300f300f300f300f300
def sw272 : Nat := 0xc000c00ff00ff000c000c00ff00ff00
def sw273 : Nat := 0xf3f3f3f300000000f3f3f3f300000000
def sw274 : Nat := 0xff0cff0c0c0c0c0cff0cff0c0c0c0c0c
def sw275 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def sw276 : Nat := 0x50005000500050005000500050005000
def sw277 : Nat := 0xf555f55500000000f555f55500000000
def sw278 : Nat := 0xaaa0aaaaaaaaaaa0aaa0aaaaaaaaaaa
def sw279 : Nat := 0xf000f00000000000f000f00000000000
def sw280 : Nat := 0xa000a000aaaaaaaaa000a000aaaaaaaa
def sw281 : Nat := 0xff0fff0ff000f000ff0fff0ff000f000
def sw282 : Nat := 0xf0fff0fff000f000f0fff0fff000f000
def sw283 : Nat := 0x555f555f00000000555f555f00000000
def sw284 : Nat := 0xa000aaaaaaaaa000a000aaaaaaaaa
def sw285 : Nat := 0xfffafffaaaaaaaaafffafffaaaaaaaaa
def sw286 : Nat := 0x55505550000000005550555000000000
def sw287 : Nat := 0x55f555f50000000055f555f500000000
def sw288 : Nat := 0xa000a0aaaaaaaa00a000a0aaaaaaaa
def sw289 : Nat := 0xff0fff0f00000000ff0fff0f00000000
def sw290 : Nat := 0x5f555f55000000005f555f5500000000
def sw291 : Nat := 0xa000a00aaaaaaaa0a000a00aaaaaaaa
def sw292 : Nat := 0xf0fff0ff00000000f0fff0ff00000000
def sw293 : Nat := 0x50505050000000005050505000000000
def sw294 : Nat := 0xf500f50055005500f500f50055005500
def sw295 : Nat := 0x55505550550055005550555055005500
def sw296 : Nat := 0xfff00000ff000000fff00000ff000000
def sw297 : Nat := 0xf000f00000000000f000f000000000
def sw298 : Nat := 0xa0aaa0aa00aa00aaa0aaa0aa00aa00aa
def sw299 : Nat := 0xfff0f0f0ff000000fff0f0f0ff000000
def sw300 : Nat := 0xf0f0f00000000000f0f0f000000000
def sw301 : Nat := 0xf0fff0f000ff0000f0fff0f000ff0000
def sw302 : Nat := 0xf000f0f000000000f000f0f000000000
def sw303 : Nat := 0xf000f0f0f000f0f0f000f0f0f000f0f0
def sw304 : Nat := 0xff00ffff00000000ff00ffff00000000
def sw305 : Nat := 0x5f005f00550055005f005f0055005500
def sw306 : Nat := 0xaaa0aaa00aa00aa0aaa0aaa00aa00aa
def sw307 : Nat := 0xff0f0f0f00000000ff0f0f0f00000000
def sw308 : Nat := 0xf0000000f0f0f0f0f0000000f0f0f0f0
def sw309 : Nat := 0xfff0f0f000000000fff0f0f00000000
def sw310 : Nat := 0xf00000f0f0f0f000f00000f0f0f0f0
def sw311 : Nat := 0x55005500000000005500550000000000
def sw312 : Nat := 0xf050f05050505050f050f05050505050
def sw313 : Nat := 0x55505550505050505550555050505050
def sw314 : Nat := 0xccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0
def sw315 : Nat := 0xf000f00000000000f000f0000000000
def sw316 : Nat := 0xaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0a
def sw317 : Nat := 0x50f050f05050505050f050f050505050
def sw318 : Nat := 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a
def sw319 : Nat := 0xbbbbbbbb00000000bbbbbbbb00000000
def sw320 : Nat := 0xaaaaffff00000000aaaaffff00000000
def sw321 : Nat := 0x3f3f3f3f000000003f3f3f3f00000000
def sw322 : Nat := 0xff33ff3300000000ff33ff3300000000
def sw323 : Nat := 0x33003300ff00ff0033003300ff00ff00
def sw324 : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def sw325 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def sw326 : Nat := 0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def sw327 : Nat := 0xf0f0ffff00000000f0f0ffff00000000
def sw328 : Nat := 0xf0f0000000000000f0f0000000000000
def sw329 : Nat := 0xf0f0000ffff00000f0f0000ffff0000
def sw330 : Nat := 0xf000f000ff00ff00f000f000ff00ff00
def sw331 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def sw332 : Nat := 0xffffff0000000000ffffff00000000
def sw333 : Nat := 0xcc00cc0000000000cc00cc0000000000
def sw334 : Nat := 0xcc00cccccccccc00cc00cccccccccc
def sw335 : Nat := 0xf000f000f0f0f0f0f000f000f0f0f0f0
def sw336 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0
def sw337 : Nat := 0xcccccccc00000000cccccccc00000000
def sw338 : Nat := 0xffff000000000000ffff000000000000
def s0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s0_R : List Nat := [0, 1, 2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Y : ∀ s ∈ s0_Z, SliceN true s0_R s0_T s := by simp [s0_Z]
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[(6,4),(5,4),(3,1),(3,2),(3,0),(6,2),(5,1),(5,0),(6,0)],[],[])
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGood s0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s0_D2 : List StD := []
theorem s0_I2 : LevelN true s0_T 2 s0_D2 := by intro s h; cases h
noncomputable def s0_D3 : List StD := [
([sw0,sw1,sw2],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[10006,10002,10005,10000,10008]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s0_C3x0 : levelOK true s0_T s0_t 2 (s0_D2.map Prod.fst) ((s0_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem s0_I3 : LevelN true s0_T 3 s0_D3 := levelStep s0_B s0_W s0_I2 (chunks 16 s0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s0_C3x0
  ))
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_I3 (by decide +kernel)
def s1_T : Nat := 0xa880a880a880a880a880a880a880a880
def s1_R : List Nat := [0, 1, 2, 3]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_S0,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[(13,12),(7,5),(7,6),(7,4),(11,10),(7,3),(7,2),(11,3),(11,2),(13,9),(11,9),(7,1),(13,5),(11,1),(13,1)],[],[])
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGood s1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s1_D3 : List StD := []
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := by intro s h; cases h
noncomputable def s1_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[0,10000,10001,10002,10003],[0,10004,10005,10002,10006],[0,10002,10007,10004,10008],[10009,10010,10005,10001,10011],[10012,10001,10007,10010,10013],[10007,10005,10012,10009,10014]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s1_C4x0 : levelOK true s1_T s1_t 3 (s1_D3.map Prod.fst) ((s1_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s1_I4 : LevelN true s1_T 4 s1_D4 := levelStep s1_B s1_W s1_I3 (chunks 16 s1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C4x0
  ))
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_I4 (by decide +kernel)
def s2_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_S0,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[(6,4),(5,4),(3,1),(3,2),(3,0),(6,2),(5,1),(5,0),(9,1),(9,8),(9,0),(6,0),(14,12),(6,12),(14,10),(6,10)],[],[])
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGood s2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s2_D3 : List StD := []
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := by intro s h; cases h
noncomputable def s2_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[0,10003,10008,10009,10010],[10006,10002,10005,10000,10011],[10008,10002,0,10012,10013],[10008,10006,0,10014,10015]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s2_C4x0 : levelOK true s2_T s2_t 3 (s2_D3.map Prod.fst) ((s2_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s2_I4 : LevelN true s2_T 4 s2_D4 := levelStep s2_B s2_W s2_I3 (chunks 16 s2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C4x0
  ))
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_I4 (by decide +kernel)
def s3_T : Nat := 0xe888e888e888e888e888e888e888e888
def s3_R : List Nat := [0, 1, 2, 3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_S0 : SliceN true s3_R s3_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_S0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[(14,12),(13,12),(3,1),(3,2),(3,0),(14,10),(13,9),(7,6),(3,6),(7,2),(14,6),(13,5),(11,10),(11,2),(7,5),(3,5),(7,1),(11,9),(11,1),(13,1)],[],[])
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGood s3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s3_D3 : List StD := []
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := by intro s h; cases h
noncomputable def s3_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,10002,10003,10004],[10005,10003,10006,10007,10008,10009],[10010,10003,10011,10012,10013],[10006,10002,10005,10014,10015,10016],[10011,10002,10010,10017,10018],[0,10011,10006,10019]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s3_C4x0 : levelOK true s3_T s3_t 3 (s3_D3.map Prod.fst) ((s3_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep s3_B s3_W s3_I3 (chunks 16 s3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C4x0
  ))
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_I4 (by decide +kernel)
def s4_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s4_R : List Nat := [0, 1, 2, 3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_S0 : SliceN true s4_R s4_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_S0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[(14,12),(5,4),(3,1),(3,2),(3,0),(14,10),(5,1),(5,0),(14,6),(11,10),(3,10),(11,2),(11,9),(11,1),(13,9),(13,1)],[],[])
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGood s4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s4_D3 : List StD := []
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := by intro s h; cases h
noncomputable def s4_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[10008,10003,0,10009,10010,10011],[10006,10002,10005,10000],[0,10002,10008,10012,10013],[0,10006,10008,10014,10015]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s4_C4x0 : levelOK true s4_T s4_t 3 (s4_D3.map Prod.fst) ((s4_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep s4_B s4_W s4_I3 (chunks 16 s4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C4x0
  ))
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_I4 (by decide +kernel)
def s5_T : Nat := 0xe8e8e800e8e8e800e8e8e800e8e8e800
def s5_R : List Nat := [0, 1, 2, 3, 4]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_S0 : SliceN true s5_R s5_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[4, 0, 1, 2]) := mkSlice (w:=0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[4, 0, 1, 2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_S0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[(14,12),(13,12),(11,9),(11,10),(11,8),(14,10),(13,9),(13,8),(14,6),(19,18),(11,3),(11,2),(22,6),(19,3),(19,2),(14,8),(13,5),(19,17),(11,1),(21,5),(19,1),(21,17),(13,1),(21,1)],[],[])
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGood s5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s5_D4 : List StD := []
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := by intro s h; cases h
noncomputable def s5_D5 : List StD := [
([sw0,sw1,sw2,sw3,sw4],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[10008,10009,10010,10003,10011],[10012,10003,10013,10009,10014],[10006,10002,10005,10000,10015],[10016,10017,10010,10002,10018],[10019,10002,10013,10017,10020],[10010,10021,10016,10006,10022],[10013,10006,10019,10021,10023],[10013,10010,0]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s5_C5x0 : levelOK true s5_T s5_t 4 (s5_D4.map Prod.fst) ((s5_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep s5_B s5_W s5_I4 (chunks 16 s5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C5x0
  ))
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_I5 (by decide +kernel)
def s6_T : Nat := 0xa8808080a8808080a8808080a8808080
def s6_R : List Nat := [0, 1, 2, 3, 4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,11,27)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_S0 : SliceN true s6_R s6_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_S0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[(29,28),(7,5),(7,6),(7,4),(27,26),(7,3),(7,2),(27,19),(15,14),(7,14),(15,6),(27,11),(23,22),(23,6),(29,25),(27,25),(7,1),(29,21),(15,13),(7,13),(15,5),(29,13),(23,21),(23,5),(15,11),(7,11),(15,3),(23,19),(23,3),(27,3)],[],[])
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGood s6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s6_D4 : List StD := []
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := by intro s h; cases h
noncomputable def s6_D5 : List StD := [
([sw0,sw1,sw2,sw3,sw4],[[0,10000,10001,10002,10003],[0,10004,10005,10002,10006],[0,10002,10007,10008,10009,10010],[0,10002,10011,10012,10013],[10014,10015,10005,10001,10016],[10017,10001,10007,10018,10019,10020],[10021,10001,10011,10022,10023],[10007,10005,10017,10024,10025,10026],[10011,10005,10021,10027,10028],[0,10011,10007,10029]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s6_C5x0 : levelOK true s6_T s6_t 4 (s6_D4.map Prod.fst) ((s6_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s6_I5 : LevelN true s6_T 5 s6_D5 := levelStep s6_B s6_W s6_I4 (chunks 16 s6_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C5x0
  ))
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_I5 (by decide +kernel)
def s7_T : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888
def s7_R : List Nat := [0, 1, 2, 3, 4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_S0 : SliceN true s7_R s7_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s7_B s2_B s2_L (by decide +kernel)
theorem s7_S1 : SliceN true s7_R s7_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) s7_B s3_B s3_L (by decide +kernel)
theorem s7_S2 : SliceN true s7_R s7_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s7_B s4_B s4_L (by decide +kernel)
theorem s7_S3 : SliceN true s7_R s7_T (0xff000000ff000000ff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]),(0xff000000ff000000ff000000ff00,4,[0, 1, 2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_S0,s7_S1,s7_S2,s7_S3,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[(3,2),(3,1),(13,9),(3,6),(13,8),(3,5),(14,8),(21,17),(13,5),(13,1),(21,5),(21,1),(13,12),(3,0),(11,2),(19,2),(14,6),(11,1),(3,17),(19,1),(14,22),(13,4),(14,4),(7,2),(7,1),(21,22),(14,12),(14,10),(21,4),(14,28),(21,20),(7,6),(11,10),(19,18),(7,5),(11,9),(19,17),(30,22)],[],[[]])
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGood s7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s7_D3 : List StD := []
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := by intro s h; cases h
noncomputable def s7_D4 : List StD := [
([sw5,sw0,sw1,sw3,sw4],[[10000,10003,10004],[10001,10005,10006],[10007,10008,10009],[10002,10010,10011],[10012,10001,10013],[10000,10008,10014],[10000,10010,10015],[10001,10016,10017],[10001,10018,10019],[10008,10020,10010]]),
([sw6,sw0,sw1,sw2,sw4],[[10000,10008,10021],[10001,10016,10022],[10007,10008,10009],[10008,10020,10010],[10012,10001,10013],[10000,10003,10023],[10000,10010,10015],[10001,10005,10024],[10001,10018,10019],[10002,10010,10011]]),
([sw0,sw1,sw7,sw3,sw4],[[10025,10001,10013],[10000,10003,10023],[10000,10008,10014],[10000,10010,10015],[10001,10005,10024],[10001,10016,10017],[10001,10018,10019],[10007,10008,10009],[10002,10010,10011],[10008,10020,10010]]),
([sw0,sw1,sw8,sw2,sw4],[[10030,10001,10013],[10000,10008,10014],[10000,10003,10023],[10000,10010,10015],[10001,10016,10017],[10001,10005,10024],[10001,10018,10019],[10007,10008,10009],[10008,10020,10010],[10002,10010,10011]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s7_C4x0 : levelOK true s7_T s7_t 3 (s7_D3.map Prod.fst) ((s7_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep s7_B s7_W s7_I3 (chunks 16 s7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C4x0
  ))
noncomputable def s7_D5 : List StD := [
([sw9,sw0,sw1,sw2,sw3,sw4],[[10000],[10001],[10002,0,30000],[10008,3,30000],[10010,2,1],[10025,10026,10012],[10027,10002,10004],[10016,10008,10021],[10012,10010,10028],[10002,10027,10006],[10008,10016,10022],[10010,10029,10026],[10007,10008,10009],[10002,10010,10011],[10008,10020,10010]]),
([sw0,sw1,sw10,sw2,sw3,sw4],[[10025,10000,10001],[10012],[10000,10003,10023],[10000,10008,10014],[10000,10010,10015],[10026],[10001,10005,10024],[10001,10016,10017],[10001,10018,10019],[30000,10002,0],[30000,10008,3],[1,10010,2],[10007,10008,10009],[10002,10010,10011],[10008,10020,10010]]),
([sw11,sw0,sw1,sw2,sw3,sw4],[[10012],[10001],[10027,10002],[10016,10008],[1,10010,2],[10026,10000,10013],[10000,10003,10023],[10000,10008,10014],[10000,10010,10015],[10002,10027,10006],[10008,10016,10022],[10010,10029,10026],[10007,10008,10009],[10002,10010,10011],[10008,10020,10010]]),
([sw12,sw0,sw1,sw2,sw3,sw4],[[10000],[10026],[10002,10027],[10008,10016],[10010,2,1],[10012,10001,10013],[10027,10002,10004],[10016,10008,10021],[10012,10010,10028],[10001,10005,10024],[10001,10016,10017],[10001,10018,10019],[10007,10008,10009],[10002,10010,10011],[10008,10020,10010]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s7_C5x0 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := levelStep s7_B s7_W s7_I4 (chunks 16 s7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C5x0
  ))
noncomputable def s7_D6 : List StD := [
([sw0,sw1,sw2,sw3,sw4],[[30000,10026,10012,10001,10000,10013],[0,10027,10000,10002,10031,10003,10023],[3,10016,10000,10008,10032,10014],[1,10000,10010,10033,2,10015],[0,10002,10001,10027,10034,10005,10024],[3,10008,10001,10016,10035,10017],[1,10010,10001,2,10036,10018,10019],[0,10007,10008,10002,10009],[0,10002,10010,10007,10011],[1,10010,10008,2,10037,10020]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s7_C6x0 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem s7_I6 : LevelN true s7_T 6 s7_D6 := levelStep s7_B s7_W s7_I5 (chunks 16 s7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C6x0
  ))
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_I6 (by decide +kernel)
def s8_T : Nat := 0xeae8ea00eae8ea00eae8ea00eae8ea00
def s8_R : List Nat := [0, 1, 2, 3, 4]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_S0 : SliceN true s8_R s8_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[4, 0, 1, 2]) := mkSlice (w:=0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[4, 0, 1, 2])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_S0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[(14,12),(9,8),(19,17),(11,10),(9,10),(11,8),(14,10),(21,17),(13,12),(9,12),(13,8),(14,6),(19,18),(9,1),(9,0),(22,6),(19,3),(19,2),(14,8),(11,3),(9,3),(11,1),(21,5),(19,1),(13,5),(9,5),(13,1),(21,1),(25,17),(9,17),(25,1)],[],[])
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGood s8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s8_D4 : List StD := []
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := by intro s h; cases h
noncomputable def s8_D5 : List StD := [
([sw0,sw1,sw2,sw3,sw4],[[10000,10001,10002,10003,10004,10005],[10006,10001,10007,10008,10009,10010],[10011,10012,10013,10001,10014],[10015,10001,10016,10012,10017],[10007,10002,10006,10000,10018],[10013,10002,10019,10000,10020,10021],[10022,10000,10016,10002,10023],[10013,10007,10024,10006,10025,10026],[10016,10006,10022,10007,10027],[10016,10013,0,10028,10029,10030]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s8_C5x0 : levelOK true s8_T s8_t 4 (s8_D4.map Prod.fst) ((s8_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s8_I5 : LevelN true s8_T 5 s8_D5 := levelStep s8_B s8_W s8_I4 (chunks 16 s8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C5x0
  ))
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_I5 (by decide +kernel)
def s9_T : Nat := 0xeee0eac0eee0eac0eee0eac0eee0eac0
def s9_R : List Nat := [0, 1, 2, 3, 4]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by simp [s9_Z]
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[(11,10),(7,5),(6,2),(7,3),(9,1),(11,3),(21,5),(6,4),(6,5),(9,8),(26,3),(9,0),(21,4),(21,3),(6,0),(26,10),(22,4),(9,5),(13,1),(21,1),(25,1),(7,4),(6,3),(7,2),(26,18),(21,17),(9,3),(11,1),(11,2),(7,1),(11,8),(25,8),(7,0),(21,16),(13,0),(13,8),(21,0),(14,0),(22,0),(11,0),(25,0),(26,16),(14,4),(26,0),(26,8),(13,12),(13,5),(26,24),(22,2),(13,4),(6,1),(26,17),(9,2),(9,10),(23,1),(9,12),(6,12),(26,2),(9,4),(29,4),(26,12),(6,10),(14,2),(9,17),(9,16),(26,19),(21,20),(14,12),(14,10),(9,24),(25,10),(7,17),(25,17),(25,16),(22,20),(6,20),(22,18),(6,8),(6,18),(6,16),(21,19),(14,8),(21,12),(22,16),(13,20),(26,20),(22,10),(25,24)],[],[[]])
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGood s9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s9_D3 : List StD := []
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := by intro s h; cases h
noncomputable def s9_D4 : List StD := [
([sw0,sw1,sw2,sw3,sw13],[[10007,10008,10009],[10002,10003],[10010,10004,10011],[10009,10006,10012],[10013,10002,10014],[10004,10005],[10007,10015,10016],[10004,10017,10018],[10002,10003,10019],[10004,10005,10020]]),
([sw14,sw0,sw1,sw2,sw3],[[10009,10006,10012],[10007,10015,10016],[10002,10006,10019],[10004,10015,10020],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10025,10002,10014],[10004,10026,10027],[10004,10017,10018]]),
([sw0,sw1,sw7,sw3,sw4],[[10008,10030,10001],[10002,10022,10023],[10024,10004,10011],[10009,10006,10031],[10025,10002,10014],[10004,10026,10027],[10001,10015,10006],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw15,sw0,sw1,sw3,sw4],[[10002,10023,10022],[10014,10029,10025],[10018,10004,10017],[10019,10006,10002],[10014,10008,10032],[10033,10004,10034],[10035,10006,10036],[10014,10026,10037],[10014,10015,10038],[10004,10015,10020]]),
([sw0,sw1,sw8,sw2,sw4],[[10007,10008,10021],[10024,10004,10011],[10002,10022,10023],[10000,10006,10012],[10004,10026,10027],[10025,10002,10014],[10007,10015,10016],[10004,10017,10018],[10004,10015,10020],[10002,10006,10019]]),
([sw16,sw0,sw1,sw2,sw4],[[10011,10004,10024],[10004,10027,10026],[10004,10018,10017],[10004,10020,10015],[10011,10008,10039],[10011,10022,10034],[10011,10006,10040],[10041,10002,10037],[10042,10015,10043],[10002,10006,10019]]),
([sw0,sw1,sw17,sw2,sw3],[[10007,10008,10021],[10009,10006,10012],[10002,10022,10023],[10024,10004,10011],[10007,10015,10016],[10025,10002,10014],[10004,10026,10027],[10002,10006,10019],[10004,10015,10020],[10004,10017,10018]]),
([sw18,sw0,sw1,sw2,sw3],[[10012,10006,10009],[10016,10001,10007],[10019,10006,10002],[10020,10004,10015],[10012,10008,10016],[10002,10022,10036],[10012,10004,10040],[10044,10002,10038],[10004,10026,10043],[10004,10017,10018]]),
([sw0,sw19,sw2,sw3,sw4],[[10007,10008,10021],[10050,10002,10029],[10051,10004,10052],[10053,10006,10012],[10025,10029,10014],[10007,10004,10042],[10007,10015,10016],[10029,10046,10004],[10029,10006,10054],[10004,10015,10020]]),
([sw0,sw20,sw2,sw3,sw4],[[10007,10008,10021],[10002,10055,10023],[10024,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10056,10007],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw2,sw3,sw21],[[10007,10008,10021],[10002,10019],[10010,10004,10049],[10015,10006,10012],[10019,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10046,10019],[10002,10019],[10046,10004,10057]]),
([sw0,sw1,sw2,sw22,sw3],[[10007,10008,10021],[10002,10022,10023],[10009,10006,10012],[10024,10004,10011],[10047,10002,10014],[10007,10015,10016],[10004,10026,10027],[10002,10006,10019],[10004,10017,10018],[10004,10015,10057]]),
([sw0,sw1,sw2,sw23,sw4],[[10007,10001,10049],[10058,10003,10023],[10024,10004,10011],[10049,10006,10059],[10025,10003,10029],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10003,10006,10019],[10004,10015,10020]]),
([sw0,sw24,sw1,sw2,sw4],[[10024,10004,10011],[10007,10008,10021],[10002,10022,10023],[10009,10006,10012],[10004,10026,10027],[10004,10017,10018],[10004,10015,10020],[10025,10002,10014],[10007,10015,10016],[10002,10006,10019]]),
([sw0,sw1,sw2,sw3,sw25],[[10007,10001,10012],[10009,10003,10023],[10012,10004,10011],[10009,10012,10006],[10060,10003,10029],[10004,10026,10027],[10001,10007],[10004,10017,10018],[10003,10006,10019],[10004,10015,10020]]),
([sw0,sw26,sw1,sw2,sw3],[[10009,10006,10012],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10007,10015,10006],[10002,10006,10019],[10004,10015,10020],[10025,10002,10014],[10004,10026,10027],[10004,10017,10018]]),
([sw0,sw27,sw2,sw3,sw4],[[10007,10008,10021],[10002,10022,10023],[10024,10026,10052],[10053,10006,10012],[10025,10002,10014],[10007,10026,10004],[10007,10015,10016],[10002,10061,10062],[10002,10006,10019],[10026,10015,10057]]),
([sw28,sw0,sw2,sw3,sw4],[[10007,10008,10021],[10025,10002,10014],[10004,10026,10007],[10007,10015,10016],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw29,sw3,sw4],[[10007,10008,10021],[10002,10022,10023],[10024,10017,10058],[10015,10006,10012],[10025,10002,10014],[10007,10056,10042],[10007,10015,10016],[10002,10017,10004],[10002,10006,10019],[10017,10015,10057]]),
([sw30,sw0,sw1,sw3,sw4],[[10002,10022,10023],[10025,10002,10014],[10004,10017,10002],[10002,10006,10019],[10007,10008,10021],[10024,10004,10011],[10009,10006,10012],[10004,10026,10027],[10007,10015,10016],[10004,10015,10020]]),
([sw0,sw1,sw2,sw3,sw31],[[10007,10008,10021],[10002,10022,10023],[10024,10063,10064],[10015,10006,10012],[10025,10002,10014],[10007,10056,10042],[10007,10015,10016],[10002,10061,10062],[10002,10006,10019],[10006,10015,10004]]),
([sw32,sw0,sw1,sw2,sw3],[[10009,10006,10012],[10007,10015,10016],[10002,10006,10019],[10004,10015,10057],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10025,10002,10014],[10004,10026,10027],[10004,10017,10018]]),
([sw0,sw1,sw2,sw3,sw33],[[10007,10008,10021],[10002,10022,10023],[10065,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10026,10027],[10007,10015,10006],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw34,sw0,sw1,sw2,sw3],[[10012,10006,10009],[10007,10001],[10019,10002,10003],[10020,10004,10057],[10007,10001,10012],[10002,10003,10036],[10057,10004,10040],[10025,10002,10014],[10004,10057,10043],[10004,10017,10018]]),
([sw0,sw35,sw2,sw3,sw4],[[10007,10008,10021],[10002,10022,10023],[10051,10004,10011],[10009,10069,10070],[10047,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10071,10048],[10004,10015,10057]]),
([sw36,sw0,sw2,sw3,sw4],[[10007,10008,10021],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw2,sw37,sw4],[[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10069,10006,10012],[10025,10002,10014],[10004,10026,10027],[10007,10075,10016],[10004,10017,10018],[10002,10006,10019],[10004,10063,10020]]),
([sw38,sw0,sw1,sw2,sw4],[[10011,10004,10024],[10004,10027,10026],[10004,10018,10002],[10004,10020,10057],[10011,10052,10039],[10011,10003,10034],[10011,10006,10040],[10025,10002,10014],[10007,10057,10043],[10002,10006,10019]]),
([sw1,sw39,sw2,sw3,sw4],[[10009,10008,10007],[10025,10022,10050],[10004,10026,10027],[10008,10015,10006],[10009,10022,10002],[10024,10004,10011],[10009,10006,10012],[10004,10017,10018],[10022,10006,10019],[10004,10015,10020]]),
([sw40,sw1,sw2,sw3,sw4],[[10007,10008,10009],[10002,10022,10009],[10024,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw2,sw41,sw4],[[10009,10053,10030],[10009,10055,10035],[10024,10004,10011],[10009,10006,10012],[10025,10061,10077],[10004,10026,10027],[10006,10015,10044],[10004,10017,10018],[10061,10006,10019],[10004,10015,10020]]),
([sw42,sw0,sw1,sw2,sw4],[[10024,10004,10011],[10004,10026,10027],[10004,10017,10018],[10004,10015,10020],[10007,10008,10021],[10002,10022,10023],[10009,10006,10012],[10025,10002,10014],[10007,10015,10016],[10002,10006,10019]]),
([sw0,sw1,sw2,sw3,sw43],[[10009,10053,10030],[10009,10055,10035],[10024,10004,10011],[10009,10006,10012],[10025,10078,10079],[10004,10026,10027],[10006,10015,10007],[10004,10017,10018],[10015,10006,10019],[10004,10015,10020]]),
([sw44,sw0,sw1,sw2,sw3],[[10009,10006,10012],[10007,10015,10006],[10002,10006,10019],[10004,10015,10020],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10025,10002,10014],[10004,10026,10027],[10004,10017,10018]]),
([sw0,sw1,sw2,sw45,sw3],[[10007,10008,10021],[10002,10022,10023],[10009,10006,10012],[10024,10004,10011],[10080,10002,10014],[10007,10015,10016],[10004,10026,10027],[10002,10006,10019],[10004,10017,10018],[10004,10015,10057]]),
([sw46,sw0,sw1,sw2,sw3],[[10012,10006,10000],[10016,10007,10044],[10019,10002],[10004,10057,10005],[10007,10008,10021],[10002,10019,10036],[10024,10004,10011],[10019,10002,10038],[10004,10005,10043],[10004,10046,10019]]),
([sw47,sw1,sw2,sw3,sw4],[[10009,10008,10007],[10009,10002,10035],[10024,10004,10011],[10009,10006,10012],[10025,10002,10050],[10004,10052,10027],[10008,10015,10006],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw48,sw1,sw2,sw3,sw4],[[10007,10008,10009],[10002,10055,10009],[10024,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10056,10027],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw2,sw3,sw49],[[10009,10053,10030],[10002,10022,10023],[10057,10004,10011],[10009,10006,10012],[10013,10002,10081],[10004,10057,10027],[10006,10015,10007],[10004,10017,10018],[10068,10002,10019],[10004,10057,10020]]),
([sw0,sw1,sw2,sw3,sw50],[[10007,10008,10021],[10002,10022,10023],[10066,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10026,10027],[10007,10015,10006],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw51,sw3,sw4],[[10007,10008,10021],[10002,10022,10023],[10024,10005,10028],[10009,10006,10012],[10025,10002,10014],[10007,10005,10027],[10007,10015,10016],[10002,10017,10004],[10002,10006,10019],[10005,10015,10057]]),
([sw0,sw52,sw1,sw3,sw4],[[10002,10022,10023],[10007,10008,10021],[10024,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10017,10002],[10002,10006,10019],[10004,10026,10027],[10007,10015,10016],[10004,10015,10020]]),
([sw0,sw1,sw2,sw3,sw53],[[10007,10008,10021],[10002,10022,10023],[10082,10005,10028],[10000,10006,10012],[10044,10002,10014],[10007,10005,10027],[10007,10044,10016],[10002,10061,10062],[10002,10006,10019],[10005,10015,10004]]),
([sw0,sw1,sw54,sw2,sw3],[[10007,10008,10021],[10009,10006,10012],[10002,10022,10023],[10024,10004,10011],[10007,10015,10016],[10025,10002,10014],[10004,10026,10027],[10002,10006,10019],[10004,10015,10057],[10004,10017,10018]]),
([sw1,sw55,sw2,sw3,sw4],[[10007,10008,10021],[10025,10002,10014],[10004,10026,10027],[10007,10075,10006],[10002,10022,10023],[10066,10004,10011],[10009,10006,10012],[10004,10017,10018],[10002,10006,10019],[10004,10063,10020]]),
([sw56,sw1,sw2,sw3,sw4],[[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw57,sw3,sw4],[[10009,10053,10030],[10002,10022,10023],[10024,10004,10011],[10009,10066,10031],[10025,10002,10014],[10004,10026,10027],[10075,10015,10044],[10004,10061,10002],[10002,10025,10019],[10004,10015,10020]]),
([sw58,sw0,sw1,sw3,sw4],[[10002,10023,10022],[10014,10002,10025],[10004,10062,10002],[10019,10048,10002],[10014,10050,10032],[10024,10004,10011],[10009,10019,10036],[10014,10005,10037],[10014,10015,10038],[10004,10015,10019]]),
([sw0,sw1,sw2,sw3,sw59],[[10007,10008,10021],[10002,10022,10023],[10082,10004,10011],[10009,10006,10012],[10060,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10002],[10002,10006,10019],[10004,10015,10020]]),
([sw60,sw0,sw1,sw2,sw3],[[10009,10006,10012],[10007,10015,10016],[10002,10006,10019],[10004,10015,10020],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10025,10002,10014],[10004,10026,10027],[10004,10017,10018]]),
([sw61,sw1,sw2,sw3,sw4],[[10007,10008,10021],[10002,10055,10023],[10024,10046,10011],[10009,10006,10012],[10047,10002,10014],[10007,10056,10042],[10007,10015,10016],[10002,10017,10062],[10002,10006,10048],[10046,10015,10057]]),
([sw62,sw1,sw2,sw3,sw4],[[10021,10007,10008],[10023,10035,10002],[10011,10049,10024],[10012,10006,10009],[10033,10023,10032],[10011,10052,10039],[10007,10015,10016],[10011,10017,10034],[10023,10006,10036],[10011,10015,10040]]),
([sw0,sw63,sw2,sw3,sw4],[[10007,10008,10021],[10009,10055,10035],[10066,10004,10011],[10009,10006,10012],[10025,10007,10014],[10004,10056,10027],[10007,10015,10016],[10004,10017,10018],[10068,10006,10019],[10004,10015,10020]]),
([sw64,sw0,sw2,sw3,sw4],[[10007,10021,10008],[10014,10007,10025],[10027,10042,10004],[10007,10016,10015],[10014,10050,10032],[10041,10027,10039],[10009,10006,10012],[10014,10017,10037],[10014,10006,10038],[10027,10015,10043]]),
([sw0,sw1,sw2,sw3,sw65],[[10007,10008,10021],[10002,10022,10023],[10066,10004,10011],[10009,10006,10012],[10047,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw66,sw0,sw1,sw2,sw3],[[10012,10006,10009],[10016,10007,10015],[10019,10006,10002],[10020,10046,10004],[10007,10008,10021],[10048,10019,10036],[10057,10020,10040],[10019,10048,10038],[10020,10057,10043],[10019,10017,10020]]),
([sw0,sw1,sw2,sw67,sw4],[[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10009,10084,10031],[10085,10002,10014],[10004,10026,10027],[10007,10015,10044],[10004,10017,10018],[10002,10078,10086],[10004,10015,10020]]),
([sw68,sw0,sw1,sw2,sw4],[[10024,10004,10011],[10004,10026,10027],[10004,10017,10018],[10004,10015,10020],[10007,10008,10021],[10002,10022,10023],[10009,10006,10012],[10025,10002,10014],[10007,10015,10016],[10002,10006,10019]]),
([sw0,sw69,sw2,sw3,sw4],[[10007,10008,10021],[10009,10055,10035],[10024,10004,10011],[10009,10006,10012],[10025,10007,10014],[10004,10056,10007],[10007,10075,10016],[10004,10017,10018],[10078,10006,10019],[10004,10063,10020]]),
([sw70,sw0,sw2,sw3,sw4],[[10007,10021,10008],[10014,10007,10025],[10004,10042,10007],[10007,10016,10044],[10014,10050,10032],[10024,10004,10011],[10009,10006,10012],[10014,10046,10037],[10014,10006,10038],[10004,10044,10043]]),
([sw0,sw1,sw3,sw71,sw4],[[10007,10008,10021],[10066,10004,10011],[10002,10022,10023],[10009,10006,10012],[10004,10026,10027],[10025,10002,10014],[10007,10075,10016],[10004,10017,10018],[10004,10063,10006],[10002,10006,10019]]),
([sw72,sw0,sw1,sw3,sw4],[[10002,10022,10023],[10025,10002,10014],[10004,10017,10018],[10002,10006,10019],[10007,10008,10021],[10024,10004,10011],[10009,10006,10012],[10004,10026,10027],[10007,10015,10016],[10004,10015,10020]]),
([sw73,sw1,sw2,sw3,sw4],[[10007,10053,10009],[10002,10055,10009],[10024,10009,10011],[10009,10066,10012],[10025,10002,10014],[10007,10056,10042],[10007,10015,10016],[10002,10061,10062],[10002,10025,10048],[10063,10015,10057]]),
([sw74,sw1,sw2,sw3,sw4],[[10007,10030,10009],[10002,10035,10009],[10011,10009,10024],[10012,10031,10009],[10025,10002,10014],[10011,10052,10039],[10007,10015,10012],[10011,10058,10034],[10002,10012,10036],[10011,10015,10040]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C4x0 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C4x1 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C4x2 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C4x3 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (3*16)).take 16) = true := by decide +kernel
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep s9_B s9_W s9_I3 (chunks 16 s9_D4 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C4x0
  · exact s9_C4x1
  · exact s9_C4x2
  · exact s9_C4x3
  ))
noncomputable def s9_D5 : List StD := [
([sw9,sw0,sw1,sw2,sw3,sw4],[[10000],[10001],[10002,10003],[10004,10005],[10006,30000],[10008,10007,10009],[10002,10003],[10024,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10005],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw10,sw2,sw3,sw4],[[10008,10000,10001],[10009],[10002,10022,10023],[10024,10004,10028],[10000,10006,10015],[10007],[10025,10002,10029],[10004,10026,10027],[10001,10015,10006],[30000,10002],[30000,10004],[30000,10006],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw11,sw0,sw1,sw2,sw3,sw4],[[10009],[10001],[10002,10025],[10005,10004],[10015,10006],[10007,10000,10021],[10002,10022,10023],[10024,10004,10028],[10000,10006,10015],[10025,10002,10014],[10004,10005],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw12,sw0,sw1,sw2,sw3,sw4],[[10000],[10007],[10003,10002],[10004,10024],[10006,10015],[10009,10001,10021],[10002,10003],[10024,10004,10011],[10009,10006,10012],[10025,10002,10029],[10004,10026,10027],[10001,10015,10006],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw75,sw0,sw1,sw2,sw3,sw4],[[10045],[10007,10001],[10003],[10004,10046],[10015,10006],[10007,10001],[10022,10002,10009],[10024,10004,10011],[10009,10006,10031],[10047,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10046,10002],[10002,10006,10048],[10004,10015,10020]]),
([sw0,sw1,sw2,sw76,sw3,sw4],[[10007,10008,10021],[10022,10045,10003],[10009],[10024,10004,10049],[10015,10006,10012],[10025,10003,10029],[10047,10007],[10004,10026,10027],[10007,10015,10016],[10002],[10004,10017,10018],[10003,10006,10019],[10024,10004],[10015,10006],[10004,10015,10020]]),
([sw77,sw0,sw1,sw2,sw3,sw4],[[10009],[10007,30000],[10003],[10046,10004],[10006,30000],[10007,10008,10021],[10002,10045,10023],[10024,10004,10049],[10015,10006,10012],[10047,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10046,10002],[10002,10006,10048],[10004,10015,10020]]),
([sw78,sw0,sw1,sw2,sw3,sw4],[[10045],[10001,10007],[10002],[10004,30000],[10006,30000],[10007,10001],[10009,10003,10023],[10024,10004,10011],[10009,10006,10031],[10025,10003,10029],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10003,10006,10019],[10004,10015,10020]]),
([sw79,sw0,sw1,sw2,sw3,sw4],[[10009],[10007,30000],[10002,30000],[10004],[10006,30000],[10007,10008,10021],[10002,10022,10023],[10065,10024,10066],[10015,10006,10012],[10025,10002,10014],[10007,10056,10042],[10007,10015,10016],[10002,10061,10062],[10002,10006,10019],[10006,10015,10057]]),
([sw0,sw1,sw2,sw3,sw80,sw4],[[10007,10001],[10002,10003],[10065,10009,10004],[10066],[10009,10006,10031],[10025,10002,10014],[10004,10026,10027],[10007,10001],[10007,10015,10016],[10004,10017,10018],[10002,10003],[10002,10006,10019],[10024],[10004,10015,10020],[30000,10006]]),
([sw81,sw0,sw1,sw2,sw3,sw4],[[10066],[10007,10001],[10002,10003],[10004],[10015,10006],[10007,10001],[10002,10003],[10024,10009,10011],[10009,10006,10031],[10025,10002,10014],[10007,10056,10042],[10007,10015,10016],[10002,10061,10062],[10002,10006,10019],[10006,10015,10057]]),
([sw82,sw0,sw1,sw2,sw3,sw4],[[10009],[10007,10067],[10002,10068],[10024],[10006,10015],[10007,10008,10021],[10002,10022,10023],[10066,10004,10011],[10015,10006,10012],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw83,sw0,sw1,sw2,sw3,sw4],[[10066],[10007,30000],[10002,10025],[10004,10072],[10006],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10069,10015,10009],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10025,10048],[10004,10015,10057]]),
([sw0,sw1,sw2,sw3,sw4,sw84],[[10007,10001],[10002,10003],[10024,10004,10073],[10069,10066,10006],[10009],[10025,10002,10014],[10004,10026,10027],[10007,10074,10006],[10007,10001],[10004,10017,10018],[10002,10006,10019],[10002,10003],[10004,10063,10020],[30000,10004],[10015]]),
([sw85,sw0,sw1,sw2,sw3,sw4],[[10009],[10007,10001],[10002,10003],[10072,10004],[10006],[10007,10001],[10002,10003],[10024,10004,10073],[10015,10066,10012],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10025,10048],[10004,10015,10057]]),
([sw86,sw0,sw1,sw2,sw3,sw4],[[10066],[10007,10074],[10002,10076],[10004,10024],[10015],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10025,10002,10014],[10004,10026,10027],[10007,10074,10006],[10004,10017,10018],[10002,10006,10019],[10004,10063,10020]]),
([sw0,sw87,sw1,sw2,sw3,sw4],[[10009,30000],[10009,10053,10030],[10009,10055,10035],[10024,10004,10011],[10009,10006,10012],[10007],[10002],[10004,30000],[10006,30000],[10080,10025,10047],[10004,10026,10027],[10006,10015,10044],[10004,10017,10018],[10015,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw2,sw88,sw3,sw4],[[10007,10008,10021],[10002,10022,10023],[10009,10000],[10024,10004,10011],[10009,10006,10012],[10080,10007,10002],[10047],[10004,10005],[10007,10015,10016],[10025],[10004,10046,10002],[10002,10006,10048],[10004,10005],[30000,10006],[10004,10015,10020]]),
([sw89,sw0,sw1,sw2,sw3,sw4],[[10009,10000],[10047],[10002],[10004,10005],[10006,10015],[10007,10008,10021],[10009,10055,10035],[10024,10004,10011],[10009,10006,10012],[10025,10007,10014],[10004,10005],[10007,10015,10016],[10004,10017,10018],[10015,10006,10019],[10004,10015,10020]]),
([sw90,sw0,sw1,sw2,sw3,sw4],[[10009,10045],[10007],[10025],[10004,10046],[10015,10006],[10009,10053,10030],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10047,10002,10014],[10004,10026,10027],[10006,10015,10044],[10004,10046,10002],[10002,10006,10048],[10004,10015,10020]]),
([sw0,sw91,sw1,sw2,sw3,sw4],[[10009,10000],[10007,10008,10021],[10002,10022,10023],[10066,10004,10011],[10009,10006,10012],[10067],[10002,10068],[10005],[10006,10015],[10025,10002,10014],[10026,10004,10007],[10007,10015,10016],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw2,sw3,sw92,sw4],[[10009,10053,10030],[10002,10022,10023],[10024,10005,10028],[10066,10009],[10009,10006,10012],[10025,10002,10081],[10026,10067,10005],[10007],[10006,10015,10044],[10002,10061,10062],[10025,10002],[10002,10006,10019],[10004],[10005,10015,10057],[10006,10015]]),
([sw93,sw0,sw1,sw2,sw3,sw4],[[10009,30000],[10007],[10068,10002],[10005],[10006,30000],[10009,10053,10030],[10002,10022,10023],[10066,10004,10011],[10009,10006,10012],[10025,10002,10081],[10004,10067,10027],[10006,10015,10044],[10004,10017,10018],[10002,10006,10019],[10004,10015,10020]]),
([sw94,sw0,sw1,sw2,sw3,sw4],[[10000,10009],[10067],[10002,30000],[10004],[10006,30000],[10007,10008,10021],[10002,10022,10023],[10024,10005,10028],[10009,10006,10012],[10025,10002,10014],[10007,10005,10027],[10007,10015,10016],[10002,10061,10062],[10002,10006,10019],[10005,10015,10057]]),
([sw0,sw95,sw1,sw2,sw3,sw4],[[10009,30000],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10074],[10002,10076],[10004,10024],[10015],[10025,10002,10014],[10004,10026,10027],[10075,10006,10007],[10004,10017,10018],[10002,10006,10019],[10004,10063,10020]]),
([sw0,sw1,sw2,sw3,sw4,sw96],[[10009,10000],[10002,10022,10023],[10024,10004,10011],[10009,10066,10015],[10009,10000],[10025,10002,10083],[10004,10005],[10075,10074,10015],[10007],[10004,10017,10018],[10002,10025,10048],[30000,10002],[10004,10015,10057],[10004,10005],[10006]]),
([sw97,sw0,sw1,sw2,sw3,sw4],[[10009,10000],[10007],[10025,10002],[10004,10005],[10015],[10009,10000],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10025,10002,10083],[10004,10005],[10006,10074,10016],[10004,10017,10018],[10002,10006,10019],[10004,10063,10020]]),
([sw98,sw0,sw1,sw2,sw3,sw4],[[10009,10066],[10074],[10002,10025],[10004,10072],[10006],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10009,10066,10015],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10004,10017,10018],[10002,10025,10048],[10004,10015,10057]]),
([sw0,sw1,sw99,sw2,sw3,sw4],[[10007,10008,10021],[10009,10045],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10007,10067],[10025,10002,10014],[10004,10026,10027],[10007,10015,10016],[10068],[10046],[10006,30000],[10017,10004,10002],[10002,10006,10019],[10004,10015,10020]]),
([sw0,sw1,sw2,sw3,sw100,sw4],[[10007,10008,10021],[10009,10055,10035],[10066,10046,10049],[30000,10009],[10009,10006,10012],[10047,10007,10081],[10007,10056,10042],[30000,10007],[10007,10015,10016],[10017,10068,10046],[10002],[10068,10006,10015],[10004],[10046,10015,10006],[30000,10006]]),
([sw101,sw0,sw1,sw2,sw3,sw4],[[10009,10066],[10067,10007],[10002],[10046],[10015,10006],[10007,10008,10021],[10009,10055,10035],[10024,10004,10011],[10009,10006,10012],[10047,10007,10081],[10004,10026,10027],[10007,10015,10016],[10004,10068,10018],[10068,10006,10015],[10004,10015,10020]]),
([sw102,sw0,sw1,sw2,sw3,sw4],[[10045,10009],[10007,10047],[10068],[10004],[10006,10015],[10007,10008,10021],[10002,10022,10023],[10066,10046,10049],[10009,10006,10012],[10025,10002,10014],[10007,10056,10042],[10007,10015,10016],[10002,10046,10018],[10002,10006,10019],[10046,10015,10006]]),
([sw0,sw1,sw103,sw2,sw3,sw4],[[10007,10008,10021],[10009,10066],[10002,10022,10023],[10024,10004,10011],[10009,10066,10031],[10007,10074],[10047,10002,10014],[10004,10026,10027],[10007,10015,10044],[10025],[10004,30000],[10006],[10004,10017,10018],[10078,10015,10002],[10004,10015,10020]]),
([sw0,sw1,sw2,sw3,sw4,sw104],[[10007,10008,10021],[10009,10045],[10024,10004,10011],[10009,10006,10012],[10009,10045],[10025,10007,10083],[10004,10026,10027],[10007,10075,10016],[30000,10007],[10004,10046],[10078,10025,10006],[10002],[10004,10072,10006],[10004,10046],[10015]]),
([sw105,sw0,sw1,sw2,sw3,sw4],[[10009,10045],[10074,10007],[10002],[10004,10046],[10006],[10007,10008,10021],[10009,10045],[10024,10004,10011],[10009,10066,10031],[10025,10007,10083],[10004,10026,10027],[10007,10015,10044],[10004,10046],[10015,10025,10019],[10004,10015,10020]]),
([sw106,sw0,sw1,sw2,sw3,sw4],[[10009,10087],[10007,10047],[10025],[10004,10072],[10015],[10007,10008,10021],[10002,10022,10023],[10024,10004,10011],[10009,10006,10012],[10047,10002,10014],[10004,10026,10027],[10007,10075,10016],[10004,10017,10018],[10002,10006,10019],[10004,10072,10006]]),
([sw0,sw1,sw2,sw107,sw3,sw4],[[10007,10008,10021],[10002,10022,10023],[10009,10087],[10066,10004,10011],[10009,10006,10012],[10025,10002,10014],[10007,10047],[10004,10026,10027],[10007,10075,10016],[10002,30000],[10004,10017,10018],[10002,10006,10019],[10072],[10015],[10063,10006,10004]]),
([sw0,sw1,sw2,sw3,sw4,sw108],[[10007,10008,10021],[10002,10022,10023],[10024,10009,10073],[10009,10066,10031],[30000,10009],[10025,10002,10014],[10007,10067],[10007,10015,10044],[10007,10067],[10002,10068],[10002,10025,10015],[10002,10068],[10063,10072,10015],[10004],[10006]]),
([sw109,sw0,sw1,sw2,sw3,sw4],[[10066,10009],[10007,10067],[10002,10068],[10004],[10015],[10007,10008,10021],[10002,10022,10023],[10024,10009,10073],[10009,10006,10012],[10025,10002,10014],[10007,10067],[10007,10075,10016],[10002,10068],[10002,10006,10019],[10006,10072,10020]]),
([sw110,sw0,sw1,sw2,sw3,sw4],[[10009,10066],[10007,10074],[10002,10025],[10072],[10006],[10007,10008,10021],[10002,10022,10023],[10066,10004,10011],[10009,10066,10031],[10025,10002,10014],[10004,10026,10027],[10007,10015,10044],[10004,10017,10018],[10002,10025,10015],[10004,10015,10020]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C5x0 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C5x1 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C5x2 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (2*16)).take 16) = true := by decide +kernel
theorem s9_I5 : LevelN true s9_T 5 s9_D5 := levelStep s9_B s9_W s9_I4 (chunks 16 s9_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C5x0
  · exact s9_C5x1
  · exact s9_C5x2
  ))
noncomputable def s9_D6 : List StD := [
([sw0,sw1,sw2,sw3,sw4],[[30000,10007,10009,10001,10000,10008,10021],[30000,10002,10009,10003,10045,10022,10023],[30000,10024,10066,10004,10009,10011],[30000,10015,10009,10006,10066,10012],[30000,10025,10047,10002,10007,10014],[30000,10004,10007,10005,10067,10026,10027],[30000,10006,10007,10015,10074,10016],[30000,10004,10002,10046,10068,10017,10018],[30000,10015,10002,10006,10025,10019],[30000,10006,10004,10015,10072,10020]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C6x0 : levelOK true s9_T s9_t 5 (s9_D5.map Prod.fst) ((s9_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem s9_I6 : LevelN true s9_T 6 s9_D6 := levelStep s9_B s9_W s9_I5 (chunks 16 s9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C6x0
  ))
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_I6 (by decide +kernel)
def stop_T : Nat := 0xffe0c8c0a0008000ffe0c8c0a0008000
def stop_R : List Nat := [0, 1, 2, 3, 4, 5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,13,29),(5,6,38)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_S0 : SliceN true stop_R stop_T (0xcccccccccccccccccccccccccccccccc,7,[5, 2, 3, 0, 4]) := mkSlice (w:=2) stop_B s7_B s7_L (by decide +kernel)
theorem stop_S1 : SliceN true stop_R stop_T (0xffff0000ffff0000ffff0000ffff0000,7,[5, 3, 2, 0, 1]) := mkSlice (w:=16) stop_B s7_B s7_L (by decide +kernel)
theorem stop_S2 : SliceN true stop_R stop_T (0xffffffff00000000ffffffff00000000,7,[1, 4, 3, 2, 0]) := mkSlice (w:=32) stop_B s9_B s9_L (by decide +kernel)
theorem stop_S3 : SliceN true stop_R stop_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[2, 3, 5, 1, 4]) := mkSlice (w:=1) stop_B s5_B s5_L (by decide +kernel)
theorem stop_S4 : SliceN true stop_R stop_T (0x33333333333333333333333333333333,6,[4, 3, 5, 0, 2]) := mkSlice (w:=0) stop_B s6_B s6_L (by decide +kernel)
theorem stop_S5 : SliceN true stop_R stop_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[5, 0, 3, 1, 4]) := mkSlice (w:=4) stop_B s8_B s8_L (by decide +kernel)
theorem stop_S6 : SliceN true stop_R stop_T (0xff00ff00ff00ff00ff00ff00ff00ff00,6,[5, 0, 2, 4, 1]) := mkSlice (w:=8) stop_B s8_B s8_L (by decide +kernel)
theorem stop_S7 : SliceN true stop_R stop_T (0xffff0000ffff0000ffff0000ffff,6,[1, 2, 5, 0, 3]) := mkSlice (w:=0) stop_B s6_B s6_L (by decide +kernel)
theorem stop_S8 : SliceN true stop_R stop_T (0x22222222222222222222222222222222,5,[4, 2, 3, 5]) := mkSlice (w:=1) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S9 : SliceN true stop_R stop_T (0x30303030303030303030303030303030,5,[4, 0, 3, 5]) := mkSlice (w:=4) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S10 : SliceN true stop_R stop_T (0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[5, 0, 2, 4]) := mkSlice (w:=10) stop_B s2_B s2_L (by decide +kernel)
theorem stop_S11 : SliceN true stop_R stop_T (0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 2, 3, 5]) := mkSlice (w:=1) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S12 : SliceN true stop_R stop_T (0xcccc0000cccc0000cccc0000cccc,5,[2, 5, 0, 3]) := mkSlice (w:=2) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S13 : SliceN true stop_R stop_T (0xff000000ff000000ff000000ff00,5,[1, 0, 2, 5]) := mkSlice (w:=8) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S14 : SliceN true stop_R stop_T (0x33330000333300003333000033330000,5,[3, 5, 0, 2]) := mkSlice (w:=16) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S15 : SliceN true stop_R stop_T (0xcccc0000cccc0000cccc0000cccc0000,5,[5, 2, 3, 0]) := mkSlice (w:=18) stop_B s4_B s4_L (by decide +kernel)
theorem stop_S16 : SliceN true stop_R stop_T (0xf0f00000f0f00000f0f00000f0f00000,5,[5, 0, 3, 1]) := mkSlice (w:=20) stop_B s2_B s2_L (by decide +kernel)
theorem stop_S17 : SliceN true stop_R stop_T (0x8888000088880000888800008888,4,[2, 3, 5]) := mkSlice (w:=3) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S18 : SliceN true stop_R stop_T (0xcc000000cc000000cc000000cc00,4,[0, 2, 5]) := mkSlice (w:=10) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S19 : SliceN true stop_R stop_T (0x22220000222200002222000022220000,4,[2, 3, 5]) := mkSlice (w:=17) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S20 : SliceN true stop_R stop_T (0x30300000303000003030000030300000,4,[0, 3, 5]) := mkSlice (w:=20) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,7,[5, 2, 3, 0, 4]),(0xffff0000ffff0000ffff0000ffff0000,7,[5, 3, 2, 0, 1]),(0xffffffff00000000ffffffff00000000,7,[1, 4, 3, 2, 0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[2, 3, 5, 1, 4]),(0x33333333333333333333333333333333,6,[4, 3, 5, 0, 2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[5, 0, 3, 1, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[5, 0, 2, 4, 1]),(0xffff0000ffff0000ffff0000ffff,6,[1, 2, 5, 0, 3]),(0x22222222222222222222222222222222,5,[4, 2, 3, 5]),(0x30303030303030303030303030303030,5,[4, 0, 3, 5]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[5, 0, 2, 4]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 2, 3, 5]),(0xcccc0000cccc0000cccc0000cccc,5,[2, 5, 0, 3]),(0xff000000ff000000ff000000ff00,5,[1, 0, 2, 5]),(0x33330000333300003333000033330000,5,[3, 5, 0, 2]),(0xcccc0000cccc0000cccc0000cccc0000,5,[5, 2, 3, 0]),(0xf0f00000f0f00000f0f00000f0f00000,5,[5, 0, 3, 1]),(0x8888000088880000888800008888,4,[2, 3, 5]),(0xcc000000cc000000cc000000cc00,4,[0, 2, 5]),(0x22220000222200002222000022220000,4,[2, 3, 5]),(0x30300000303000003030000030300000,4,[0, 3, 5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_S0,stop_S1,stop_S2,stop_S3,stop_S4,stop_S5,stop_S6,stop_S7,stop_S8,stop_S9,stop_S10,stop_S11,stop_S12,stop_S13,stop_S14,stop_S15,stop_S16,stop_S17,stop_S18,stop_S19,stop_S20,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(1,[(0,0,1)]),(1,[(0,0,1),(3,5,3)]),(2,[(0,0,4)]),(2,[(2,0,4)]),(2,[(0,3,4)]),(2,[(0,3,4),(1,5,2)]),(2,[(0,3,4),(3,5,2)]),(2,[(0,2,3),(3,5,4)]),(2,[(0,2,4),(3,5,3)]),(2,[(3,3,4)]),(2,[(2,3,4)]),(2,[(1,3,4),(0,5,0)]),(2,[(1,3,4)]),(2,[(0,2,4)]),(2,[(0,2,4),(1,5,3)]),(2,[(3,2,4)]),(2,[(2,2,4)]),(2,[(1,2,4)]),(2,[(1,2,4),(0,5,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(3,5,3)]),(2,[(0,1,4)]),(2,[(2,1,4)]),(2,[(0,0,3),(3,5,2)]),(0,[(2,0,1)]),(1,[(0,0,1),(3,5,2)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(3,0,2)]),(2,[(0,2,3)]),(2,[(0,2,3),(1,5,4)]),(2,[(3,2,3)]),(2,[(2,2,3)]),(2,[(1,2,3),(0,5,4)]),(2,[(1,2,3)]),(0,[(0,0,1),(3,5,2)]),(2,[(3,1,3)]),(2,[(0,1,2),(3,5,3)]),(2,[(0,1,2)]),(1,[(2,0,1)]),(2,[(2,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[(15,14),(15,13),(29,25),(15,11),(29,21),(15,7),(29,13),(56,40),(29,28),(29,12),(54,52),(58,42),(56,42),(29,9),(53,37),(29,5),(38,6),(53,21),(53,5),(38,36),(15,12),(38,34),(43,42),(15,10),(56,48),(53,52),(15,6),(39,7),(38,7),(39,6),(43,41),(15,9),(15,5),(38,4),(43,35),(15,3),(43,11),(38,2),(43,3),(29,30),(29,24),(29,20),(46,44),(38,14),(46,6),(46,42),(58,50),(43,10),(43,9),(56,28),(56,24),(56,8),(58,34),(58,51),(46,36),(38,42),(46,34),(39,37),(39,35),(46,14),(43,34),(43,33),(56,32),(58,26),(54,22),(38,22),(54,6),(39,5),(38,35),(38,32),(54,34),(15,4),(15,2),(29,4),(29,17),(15,1),(29,1),(39,42),(60,37),(43,37),(43,7),(39,34),(53,36),(53,33),(38,37),(39,36),(60,52),(47,45),(61,45),(47,14),(47,13),(47,11),(47,7),(61,13),(39,4),(39,2),(43,2),(53,20),(53,4),(53,49),(38,3),(56,16),(38,0),(43,1),(46,2),(53,17),(53,1),(56,0),(38,10),(39,33),(39,3),(46,10),(56,49),(47,3),(47,35),(39,10),(39,11),(39,14),(46,4),(43,40),(56,41),(57,40),(43,8),(43,14),(57,24),(57,8),(38,18),(54,2),(15,8),(29,8),(54,50),(38,11),(56,21),(46,11),(46,7),(46,12),(56,25),(38,33),(54,35),(43,32),(57,32),(46,40),(57,52),(15,42),(56,13),(29,40),(56,44),(54,18),(38,52),(46,35),(57,41),(57,25),(57,9),(56,26),(57,33),(57,49),(57,17),(57,1),(60,36),(60,20),(60,4),(60,44),(60,28),(60,40),(47,42),(43,6),(39,32),(53,32),(56,33),(38,13),(15,36),(29,52),(29,36),(56,20),(46,37),(38,44),(39,1),(15,30),(54,36),(54,51),(56,52),(60,48),(54,23),(54,20),(53,48),(60,12),(29,27),(31,23),(31,7),(58,40),(58,30),(57,48),(58,10),(29,23),(38,5),(31,30),(31,27),(53,23),(29,16),(15,0),(29,0),(56,36),(38,40),(15,27),(38,23),(54,7),(47,6),(38,12),(38,30),(53,13),(15,23),(54,30),(43,13),(56,30),(56,12),(31,25)],[],[[]])
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGood stop_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def stop_D4 : List StD := []
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := by intro s h; cases h
noncomputable def stop_D5 : List StD := [
([sw111,sw0,sw1,sw3,sw4,sw112],[[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10008,10001,10020],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw113,sw0,sw1,sw2,sw4,sw112],[[10026,10005,10060],[10032,10005,10004],[10035,10005,10056],[10015,10006,10005],[10016,10027,10038],[10041,10026,10071],[10021,10035,10072],[10026,10006,10073],[10026,10027,10016],[10074,10035,10075],[10001,10012,10006],[10001,10016,10033],[10035,10006,10076],[10035,10016,10037],[10016,10017,10018]]),
([sw114,sw0,sw1,sw2,sw3,sw4],[[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,10036,10038],[10016,10017,10018],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw115,sw0,sw1,sw116,sw117,sw4],[[10072],[10074,10035,10075],[10037,2,10035],[10035,2,10038],[10035,10006,10076],[10019,10001],[10037,10100,10095],[10101,10038,10096],[10007,10006,10082],[10001,10037,10102],[10001,10038,10103],[10001,10012,10006],[10037,10055,10104],[10037,10105,10106],[10038,10101,10107]]),
([sw118,sw0,sw1,sw2,sw119,sw4],[[10016,10028,10047],[10001,10016,10033],[10003,10016,10037],[10016,10036,10038],[10016,10065,10066],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw120,sw1,sw2,sw119,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw121,sw0,sw1,sw119,sw4,sw112],[[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10008,10001,10020],[10024,10005,10026],[10000,10006,10009],[10016,10028,10115],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10116,10110],[10016,10065,10066]]),
([sw1,sw2,sw122,sw3,sw4,sw112],[[10002,10003,10031],[10020,10008,10001],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10023,10081,10003],[10021,10026,10072],[10003,10006,10013],[10003,10016,10037],[10026,10000,10024],[10009,10006,10000],[10016,10047,10029],[10026,10006,10073],[10026,10036,10096],[10016,10065,10066]]),
([sw123,sw118,sw79,sw1,sw2,sw4],[[10029,10024,10016],[10060],[10001,10029,10094],[10003,10029,10095],[10029,10097,10098],[10026,10036,10096],[10001,10044,10118],[10003,10044,10104],[10044,10101,10107],[10041,10026,10071],[10021,10026,10072],[10026,10006,10073],[10002,10003,10031],[10001,10012,10006],[10003,10006,10013]]),
([sw124,sw125,sw75,sw1,sw3,sw4],[[10037,10021,10047],[10081],[10001,10047,10122],[10005,10047,10096],[10047,10124,10125],[10037,10028,10095],[10001,10037,10102],[10037,10108,10104],[10037,10126,10127],[10040,10023,10128],[10024,10005,10072],[10023,10006,10129],[10004,10005,10032],[10001,10012,10006],[10005,10006,10015]]),
([sw75,sw1,sw126,sw3,sw4,sw112],[[10002,10003,10031],[10021,10003,10023],[10024,10003,10025],[10003,10006,10013],[10003,10025,10036],[8,10001,10069],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021,10055,10005],[10021,10006,10070],[10050,10036,10037],[10014,10006,10062],[10131,10101,10036],[10036,10050,10051]]),
([sw75,sw79,sw1,sw116,sw117,sw4],[[10022,10005,10072],[10002,10003,10031],[10037,10028,10095],[10003,10132,10036],[10003,10006,10013],[10004,10005,10032],[10037,10131,10005],[10005,10036,10096],[10005,10006,10015],[10001,10037,10102],[10001,10036,10048],[10001,10012,10006],[10037,10055,10104],[10037,10126,10127],[10036,10101,10107]]),
([sw79,sw1,sw2,sw127,sw4,sw112],[[10004,10005,10032],[10021,10005,10022],[10024,10005,10026],[10005,10006,10015],[10016,10022,10005],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10003],[10021,10006,10070],[10132,10016,10037],[11,10006,10062],[10016,10028,10029],[10016,10017,10018]]),
([sw0,sw1,sw116,sw3,sw127,sw4],[[10019,10001],[10037,10100,10027],[10132,10005,10143],[10050,10003,10023],[10144,10006,10145],[10001,10037,10102],[10004,10005,10032],[10050,10003,10031],[10001,10012,10006],[10037,10108,10005],[10037,10027,10110],[10037,10126,10127],[2,10005,10035],[10005,10006,10015],[10003,10006,10051]]),
([sw128,sw129,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10068,10003,10000],[10034,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10148,10006],[10001,10016,10033],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw130,sw0,sw129,sw3,sw4,sw112],[[10068,10003,10000],[10002,10003,10031],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10008,10001,10020],[10149,10005,10026],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10148,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw1,sw2,sw131,sw3,sw4,sw112],[[10040,10023,10128],[10020,10008,10001],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10023,10000,10021],[10081,10005,10072],[10023,10006,10129],[10023,10016,10095],[10026,10005,10060],[10009,10006,10000],[10029,10016,10028],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw0,sw1,sw116,sw132,sw117,sw4],[[10040,10023,10128],[10037,10100,10095],[10022,10035,10072],[10023,10038,10096],[10023,10006,10129],[10001,10037,10102],[10074,10035,10075],[10001,10038,10103],[10001,10012,10006],[10037,10108,10035],[10037,10045,10038],[10037,10105,10106],[10035,10050,10038],[10035,10006,10076],[10038,10156,10157]]),
([sw133,sw0,sw1,sw3,sw4,sw112],[[10023,10003,10021],[10031,10003,10002],[10035,10005,10021],[10013,10006,10003],[10003,10016,10037],[10040,10023,10128],[10024,10035,10072],[10023,10006,10129],[10016,10028,10029],[10074,10035,10075],[10001,10012,10006],[10001,10016,10033],[10035,10006,10076],[10035,10116,10113],[10016,10017,10018]]),
([sw125,sw0,sw1,sw134,sw3,sw4],[[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,10043,10044],[10016,10017,10018],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw128,sw1,sw134,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10165],[10016,10017,10018]]),
([sw135,sw0,sw1,sw134,sw4,sw112],[[10024,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10043,10044],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw0,sw1,sw2,sw126,sw117,sw4],[[10169,10001,10170],[10131,10003,10171],[10016,10005,10026],[10101,10036],[10007,10006,10172],[10002,10003,10031],[10004,10016,10033],[10001,10036,10048],[10001,10012,10006],[2,10016,10037],[10003,10173,10036],[10003,10006,10013],[10016,10036,10038],[10016,10006,10015],[10036,10101,10107]]),
([sw120,sw1,sw2,sw3,sw33,sw112],[[10008,10001,10020],[10021,10003,10023],[10112,10005,10026],[10000,10006,10009],[10016,10028,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10050,10098]]),
([sw136,sw0,sw1,sw2,sw33,sw112],[[10112,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10036,10038],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10160]]),
([sw0,sw1,sw137,sw116,sw117,sw4],[[10041,10026,10071],[10022,10035,10072],[10026,10110,10095],[10026,10038,10096],[10026,10006,10073],[10074,10035,10075],[10001,10110,10176],[10001,10038,10103],[10001,10012,10006],[10035,10016,10037],[10035,10173,10038],[10035,10006,10076],[10110,10086,10038],[10110,10105,10106],[10038,10101,10107]]),
([sw138,sw0,sw1,sw2,sw4,sw112],[[10024,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10036,10038],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw0,sw1,sw139,sw119,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10068,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw140,sw0,sw1,sw3,sw4,sw112],[[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10110,10016,10037],[10008,10001,10020],[10081,10005,10026],[10000,10006,10009],[10016,10110,10095],[10004,10005,10032],[10001,10012,10006],[10001,10110,10176],[10005,10006,10015],[10110,10116,10113],[10110,10105,10106]]),
([sw121,sw61,sw1,sw3,sw4,sw112],[[10021,10003,10023],[10002,10003,10031],[10021,10005,10003],[10003,10006,10013],[10027,10016,10037],[10008,10001,10020],[10081,10005,10026],[10000,10006,10009],[10016,10028,10095],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10116,10044],[10016,10065,10066]]),
([sw121,sw0,sw1,sw3,sw141,sw4],[[10022,10003,10023],[10002,10003,10031],[10055,10005,10035],[10110,10016,10037],[10003,10006,10013],[10008,10001,10020],[10077,10005,10026],[10016,10110,10095],[10000,10006,10009],[10004,10005,10032],[10001,10110,10176],[10001,10012,10006],[10110,10116,10038],[10005,10006,10015],[10110,10105,10106]]),
([sw0,sw1,sw134,sw142,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw143,sw0,sw1,sw2,sw4,sw112],[[10060,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10038,10036,10044],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10038,10096],[10002,10003,10031],[10001,10012,10006],[10001,10038,10103],[10003,10006,10013],[10038,10016,10037],[10038,10156,10157]]),
([sw135,sw61,sw1,sw2,sw4,sw112],[[10060,10005,10026],[10004,10005,10032],[10021,10005,10003],[10005,10006,10015],[10016,10036,10044],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10028,10096],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10080,10016,10037],[10016,10017,10018]]),
([sw135,sw0,sw1,sw2,sw141,sw4],[[10022,10005,10026],[10004,10005,10032],[10055,10005,10035],[10038,10036,10044],[10005,10006,10015],[10008,10001,10020],[10045,10003,10023],[10016,10038,10096],[10000,10006,10009],[10002,10003,10031],[10001,10038,10103],[10001,10012,10006],[10038,10016,10037],[10003,10006,10013],[10038,10156,10157]]),
([sw144,sw1,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw145,sw1,sw2,sw3,sw4,sw112],[[10020,10001,10008],[10023,10003,10081],[10026,10005,10060],[10009,10006,10000],[10016,10028,10029],[10040,10023,10128],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10021,10026,10072],[10023,10006,10129],[10023,10016,10037],[10026,10006,10073],[10026,10036,10038],[10016,10017,10018]]),
([sw146,sw0,sw1,sw116,sw117,sw4],[[10022],[10075,10035,10074],[10037,10110,10035],[10035,10038,10101],[10076,10006,10035],[10198,10072,10199],[10072,10110,10037],[10072,10038,10101],[10072,10006,10200],[10001,10037,10102],[10001,10038,10103],[10001,10012,10006],[10037,10055,10104],[10037,10105,10106],[10038,10101,10107]]),
([sw147,sw1,sw2,sw148,sw3,sw4],[[10001,10016,10033],[10003,10016,10037],[10016,10028,10029],[10016,10036,10038],[10016,10017,10018],[10002,10003,10031],[10008,10001,10020],[10004,10005,10032],[10001,10012,10006],[10021,10003,10023],[10021,10005,10035],[10003,10006,10013],[10024,10005,10026],[10000,10006,10009],[10005,10006,10015]]),
([sw130,sw1,sw148,sw3,sw4,sw112],[[10002,10003,10031],[10021,10003,10023],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10008,10001,10020],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw136,sw1,sw2,sw148,sw4,sw112],[[10004,10005,10032],[10021,10005,10035],[10024,10005,10026],[10005,10006,10015],[10016,10036,10038],[10002,10003,10031],[10008,10001,10020],[10001,10012,10006],[10001,10016,10033],[10021,10003,10023],[10003,10006,10013],[10003,10016,10037],[10000,10006,10009],[10016,10028,10029],[10016,10017,10018]]),
([sw1,sw2,sw149,sw119,sw4,sw112],[[10002,10003,10031],[10008,10001,10020],[10004,10005,10032],[10001,10012,10006],[10001,10028,10194],[10022,10003,10023],[10068,10005,10035],[10003,10006,10013],[10003,10028,10100],[10024,10005,10026],[10000,10006,10009],[10000,10028,10016],[10005,10006,10015],[10005,10036,10038],[10028,10204,10205]]),
([sw150,sw1,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10081,10003,10023],[10024,10005,10026],[10000,10006,10009],[10029,10028,10016],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10029,10094],[10081,10005,10035],[10003,10006,10013],[10003,10029,10095],[10005,10006,10015],[10029,10036,10038],[10029,10097,10098]]),
([sw1,sw2,sw148,sw151,sw4,sw112],[[10002,10003,10031],[10008,10001,10020],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10055,10003,10023],[10034,10005,10035],[10003,10006,10013],[10003,10043,10108],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw152,sw0,sw1,sw2,sw4,sw112],[[10024,10005,10026],[10004,10005,10032],[10056,10005,10035],[10005,10006,10015],[10044,10036,10038],[10008,10001,10020],[10056,10003,10023],[10000,10006,10009],[10044,10134,10206],[10002,10003,10031],[10001,10012,10006],[10001,10044,10118],[10003,10006,10013],[10003,10044,10104],[10044,10159,10160]]),
([sw153,sw1,sw116,sw2,sw117,sw4],[[10041,10026,10071],[10026,10171,10016],[10022,10026,10072],[10026,10036,10096],[10026,10006,10073],[10001,10016,10033],[10002,10003,10031],[10001,10036,10048],[10001,10012,10006],[10037],[10016,10086,10044],[10016,10065,10066],[10003,10173,10036],[10003,10006,10013],[10036,10101,10107]]),
([sw154,sw1,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw155,sw1,sw116,sw117,sw3,sw4],[[10040,10023,10128],[10037,10028,10095],[10023,10143,10047],[10025,10005,10072],[10023,10006,10129],[10001,10037,10102],[10001,10153,10212],[10004,10005,10032],[10001,10012,10006],[10037,10045,10111],[10037,10108,10005],[10037,10126,10127],[10080],[10006,10050,10051],[10005,10006,10015]]),
([sw1,sw134,sw3,sw156,sw4,sw112],[[10002,10003,10031],[10004,10005,10032],[10008,10001,10020],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10003,10023],[10003,10006,10013],[10003,10016,10037],[10025,10005,10026],[10005,10006,10015],[10016,10043,10005],[10000,10006,10009],[10016,10028,10029],[10016,10017,10018]]),
([sw157,sw1,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10060,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10047,10016,10037],[10005,10006,10015],[10016,10047,10096],[10016,10017,10018]]),
([sw1,sw148,sw3,sw158,sw4,sw112],[[10008,10001,10020],[10004,10005,10032],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10055,10005,10026],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10021,10005,10035],[10005,10006,10015],[10016,10043,10005],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw159,sw0,sw1,sw3,sw4,sw112],[[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10111,10016,10037],[10008,10001,10020],[10056,10005,10026],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10111,10104],[10016,10017,10018]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C5x0 : levelOK true stop_T stop_t 4 (stop_D4.map Prod.fst) ((stop_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C5x1 : levelOK true stop_T stop_t 4 (stop_D4.map Prod.fst) ((stop_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C5x2 : levelOK true stop_T stop_t 4 (stop_D4.map Prod.fst) ((stop_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C5x3 : levelOK true stop_T stop_t 4 (stop_D4.map Prod.fst) ((stop_D5.drop (3*16)).take 16) = true := by decide +kernel
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := levelStep stop_B stop_W stop_I4 (chunks 16 stop_D5 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C5x0
  · exact stop_C5x1
  · exact stop_C5x2
  · exact stop_C5x3
  ))
noncomputable def stop_D6 : List StD := [
([sw128,sw9,sw1,sw2,sw3,sw4,sw112],[[10008,0,10000],[10008,10039,10019],[10021,10003,10040],[10034,10005,10041],[10007,10006,10009],[10016,10027],[10001],[10002,10003],[10004,10005],[10006,22,10022],[10016,10027],[10002,10003],[10004,10005],[10006,10012,10019],[10017,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw0,sw160,sw1,sw2,sw3,sw4,sw112],[[10000,0,10022],[10008,10001,10020],[10021,10003,10023],[10046,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030],[10003,5,30000],[10034],[10006,10007],[10036],[10002,10003,10031],[10004,10005,10032],[10001,10011,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw161,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10003,10021],[10005,10034,10046],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10046,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10011,10006],[10001,10036,10048],[10021,10005,10035],[10003,10006,10013],[10003,10049,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw162,sw1,sw2,sw117,sw4,sw112],[[10025,10005,10026],[10008,10001,10020],[10021,10003,10040],[10008,10053,10046],[10007,10006,10009],[10016,10028,10029],[10004,10005,10032],[10021,10005,10035],[10005,2,10034],[10005,10006,10015],[10016,2,10005],[10002,10003,10031],[10001,10030,10054],[10001,10011,10006],[10001,10016,10033],[10003,10055,10056],[10003,10006,10013],[10003,10016,10037],[10006,10007,10052],[10044],[10016,10017,10018]]),
([sw163,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000,10025],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036,10059],[10008,10001,10020],[10021,10003,10023],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10011,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10059,10038],[10016,10017,10018]]),
([sw0,sw1,sw2,sw3,sw164,sw4,sw112],[[10008,10001,10020],[10021,10003,10040],[10046,10005,10041],[10000,10022,10008],[10007,10006,10009],[10016,10027],[10002,10003,10031],[10004,10005,10032],[10001,10030,10019],[10001,10012,10006],[10001,10016,10067],[10021,10005,10035],[10003,10021],[10003,10006,10013],[10003,10016,10037],[10005,10046,10034],[10005,10006,10015],[10016,10043,10044],[10006,10007],[10027,10016],[10016,10017,10018]]),
([sw128,sw12,sw1,sw2,sw3,sw4,sw112],[[10000],[10008,10001,10020],[10021,10003,10040],[10034,10005,10041],[10007,10006,10009],[10016,10027],[10019],[10003,10021],[10005,10060,10046],[10006,10011,10022],[10027,10016],[10002,10003,10031],[10004,10005,10032],[10001,10011,10006],[10001,10016,10067],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw146,sw75,sw1,sw2,sw3,sw4,sw112],[[10000,0,10022],[10001,10057],[10021,10068,10022],[10005,10060],[10006,10014],[10016,10027],[10008,10001,10020],[10023],[10034,10000,10026],[10000,10006,10009],[10016,10027],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw30,sw75,sw0,sw1,sw3,sw4,sw112],[[10003,0,10021],[10021,10068,10022],[10001,10021,10069],[10005,10056,10021],[10006,10014,10021],[10036,10016,10037],[10023],[10002,10003,10031],[10034,10003,10035],[10003,10006,10013],[10016,10027],[10019,10001],[10024,10034,10060],[10007,10006],[10016,10027],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw114,sw75,sw0,sw1,sw2,sw3,sw4],[[10016,10027],[10016,10027],[10001,10016,10033],[10036,10016,10037],[10016,10036,10038],[10016,10017,10018],[10000],[10019,10001],[10003],[10034,10005],[10007,10006],[10019,10001],[10068,10021,10022],[10024,10005,10060],[10007,10006],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10021,10005,10056],[10021,10006,10070],[10005,10006,10015]]),
([sw115,sw0,sw1,sw2,sw165,sw4,sw112],[[10000],[10004,10005,10032],[10003],[30000],[10005,10006,10015],[10016,26,10005],[10019,10001],[10021,10068,10077],[10024,10034,10060],[10078,10006,10007],[10016,10027],[10079,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10080,10016,10037],[10034,10006,10062],[10016,10027,10038],[10016,10017,10018]]),
([sw166,sw115,sw0,sw1,sw2,sw4,sw112],[[0],[10024,10034,10060],[10001,10034,10061],[10021,10055,10056],[10006,10007,10062],[10016,10036,10038],[10026],[10004,10005,10032],[10035],[10005,10006,10015],[10016,27,10005],[10019,10001],[10021,10068,10081],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10021,10006,10083],[10036,10016,10037],[10016,10017,10018]]),
([sw146,sw115,sw1,sw2,sw3,sw4,sw112],[[0],[10001,10084,10085],[10021,10068,10081],[10024,10034,10060],[10006,10014,10082],[10016,10028,10029],[10008,10001,10020],[10023],[10026],[10000,10006,10009],[10016,28,10000],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw146,sw0,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[10003,10021,10058],[10005,10024,10034],[10006,10014],[10016,10027],[10008,10001,10020],[10021,10000,10023],[10024,10000,10026],[10000,10006,10009],[10016,10027],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw30,sw115,sw0,sw1,sw3,sw4,sw112],[[0],[10021,10068,10081],[10001,10021,10069],[10021,10055,10056],[10006,10014,10083],[10036,10016,10037],[10023],[10002,10003,10031],[10035],[10003,10006,10013],[10016,29,10003],[10019,10001],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw30,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10021],[10005,10034,10086],[10006,10014],[10036,10016],[10019,10001],[10022,10003,10023],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10003,10035],[10003,10006,10013],[10003,10016,10036],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw166,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10001,10030],[10003,10021,10045],[10034],[10006,10007],[10016,10036],[10019,10001],[10021,10068,10081],[10025,10005,10026],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10005],[10016,10017,10018]]),
([sw167,sw0,sw1,sw2,sw3,sw4,sw112],[[28],[10001,10087],[29],[27],[10006,10088],[30000],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw115,sw0,sw1,sw2,sw3,sw4,sw168],[[28],[10019,10001],[29],[27],[10014,10006],[30000],[10019,10001],[10021,10068,10081],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10017,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10006,10018]]),
([sw114,sw115,sw0,sw1,sw2,sw3,sw4],[[2],[10016,10028,10029],[10001,10016,10033],[10036,10016,10037],[10016,10036,10038],[10016,10017,10018],[10000],[10019,10001],[10003],[10005],[10014,10006],[10019,10001],[10021,10068,10081],[10024,10034,10060],[10007,10006,10082],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10021,10055,10056],[10021,10006,10083],[10034,10006,10062]]),
([sw114,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10019],[10003,10021],[10005,10034],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10022,10089],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10019,10090],[10021,10005,10035],[10003,10006,10013],[10003,10021,10091],[10005,10006,10015],[10005,10034,10092],[10006,10014,10093]]),
([sw114,sw0,sw1,sw2,sw3,sw4],[[10000,10016,10022,10027,10028,10029],[10001,10017,10019,10016,10033],[10003,10036,10021,10016,10037],[10005,10016,10034,10036,10038],[10006,10016,10014,10017,10018],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10014,10005,10006,10004,10015]]),
([sw115,sw169,sw1,sw2,sw3,sw4,sw112],[[10000,2,10022],[10008,10001,10020],[10023],[10026],[10000,10006,10009],[10016,2,10000],[10001,10084,10085],[10021,10068,10081],[10024,10034,10060],[10006,10014,10082],[10029],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10050,10016,10037],[10034,10006,10062],[10016,10043,10044],[10016,10065,10066]]),
([sw170,sw115,sw1,sw2,sw3,sw4,sw112],[[28],[10001,10019],[10081,10021,10068],[10060,10034,10024],[10006,10082,10007],[10016],[10008,10001,10020],[10023],[10026],[10000,10006,10009],[10029,2,10000],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10029,10094],[10021,10055,10056],[10021,10006,10083],[10047,10029,10095],[10034,10006,10062],[10029,10047,10096],[10029,10097,10098]]),
([sw115,sw0,sw1,sw116,sw3,sw4,sw112],[[10023],[10002,10003,10031],[10003,2,10021],[10035],[10003,10006,10013],[10003,2,10036],[10019,10001],[10021,10068,10081],[10024,10034,10060],[10007,10006,10082],[10050,10036,10047],[10001,10021,10069],[10019,10001,10061],[10001,10012,10006],[10001,10036,10048],[10021,10055,10056],[10006,10014,10083],[10037],[10034,10006,10062],[30000,10036,10038],[10036,10050,10051]]),
([sw124,sw115,sw0,sw1,sw3,sw4,sw112],[[29],[10021,10081,10068],[10001,10069,10030],[10021,10056,10055],[10006,10083,10021],[10036],[10023],[10002,10003,10031],[10035],[10003,10006,10013],[10037,2,10003],[10019,10001],[10024,10034,10060],[10007,10006,10082],[10037,10100,10095],[10019,10001,10061],[10001,10012,10006],[10001,10037,10102],[10034,10006,10062],[10037,10108,10104],[10037,10105,10106]]),
([sw115,sw0,sw1,sw2,sw117,sw4,sw112],[[10026],[10004,10005,10032],[10035],[10005,2,10034],[10005,10006,10015],[10016,2,10005],[10019,10001],[10021,10068,10081],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10001,10034,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[30000,10016,10037],[10006,10007,10062],[10038],[10016,10017,10018]]),
([sw123,sw115,sw0,sw1,sw2,sw4,sw112],[[27],[10060,10034,10024],[10001,10061,10019],[10056,10021,10055],[10006,10062,10034],[10016],[10026],[10004,10005,10032],[10035],[10005,10006,10015],[10038,2,10005],[10019,10001],[10021,10068,10081],[10007,10006,10082],[10044,10038,10096],[10030,10001,10069],[10001,10012,10006],[10001,10038,10103],[10021,10006,10083],[10038,10044,10104],[10038,10101,10107]]),
([sw75,sw79,sw1,sw2,sw165,sw4,sw112],[[10022,10005,10000],[10019,10001],[10003],[10025],[10078,10006,10007],[10016,10027],[10004,10005,10032],[10021,10005,10022],[10060],[10005,10006,10015],[10016,10036,10005],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[11,10006,10062],[10016,10027,10044],[10016,10017,10018]]),
([sw115,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10003],[10005],[10014,10006],[10016,2,30000],[10019,10001],[10021,10068,10081],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw75,sw171,sw1,sw2,sw3,sw4,sw112],[[10022,0,10000],[10019,10001],[10003],[10034,6,10025],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10021,10068,10022],[10024,10034,10005],[10014,10006],[10016,10036,10047],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw75,sw0,sw1,sw137,sw3,sw4,sw112],[[10000],[10019,10001,10109],[10021,0,10003],[10058,6,10034],[10058,10006,10083],[10016,10027,10110],[10019,10001],[10021,10068,10022],[10024,10034,10060],[10007,10006],[10016,10027],[10057,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10005],[10021,10006,10070],[10027,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw172,sw166,sw0,sw1,sw2,sw4,sw112],[[30000],[10025],[10032,10005,10004],[10058],[10015,10006,10005],[10016,10027,10005],[10026,10000,10060],[10001,10034,10061],[10035,10003,10056],[10006,10007,10062],[10016,10036,10038],[10041,10026,10071],[10021,10035,10072],[10026,10006,10073],[10026,10027,10016],[10074,10035,10075],[10001,10012,10006],[10001,10016,10033],[10035,10006,10076],[10035,10016,10037],[10016,10017,10018]]),
([sw166,sw75,sw79,sw1,sw2,sw4,sw112],[[6],[10005,10022,10060],[10001,10030,10054],[10021,10055,10056],[10006,10007,10062],[10016,10036,10044],[10022,10005,10026],[10019,10001],[10081],[10007,10006,10082],[10016,10028,10029],[10004,10005,10032],[10021,10005,10022],[10005,10006,10015],[10016,10036,10005],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10021,10006,10070],[10036,10016,10037],[10016,10017,10018]]),
([sw173,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10003,10045],[10034],[10006,10007],[10036],[10008,10001,10020],[10021,10003,10023],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10005],[10016,10017,10018]]),
([sw174,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10003,10021],[10005,10034,27],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10025,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10035],[10003,10006,10013],[10003,10059,10111],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw166,sw79,sw0,sw1,sw2,sw4,sw112],[[10005,0,10034],[10024,10112,10025],[10001,10030,10054],[10003,10021,10056],[10006,10007,10062],[10016,10036,10044],[10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10036,10005],[10019,10001],[10021,10068,10081],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10021,10006,10083],[10036,10016,10037],[10016,10017,10018]]),
([sw81,sw166,sw0,sw1,sw2,sw4,sw112],[[10034],[10025],[10032,10005,10004],[10035,10005,10058],[10015,10006,10005],[10016,10027,10005],[10026,10000,10060],[10001,10030,10054],[10003,10021,10056],[10006,10007,10062],[10016,10036,10044],[10041,10026,10071],[10021,10026,10072],[10026,10006,10073],[10026,10027,10016],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10021,10006,10083],[10036,10016,10037],[10016,10017,10018]]),
([sw166,sw169,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10020,10001,10008],[10023,10000,10045],[10034],[10009,10006,10000],[10016,10059,10000],[10001,10084,10085],[10021,10068,10081],[10026,10022,10025],[10006,10014,10082],[10029],[10030,10001,10069],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10021,10026,10072],[10021,10006,10083],[10050,10016,10037],[10026,10006,10073],[10026,10059,10016],[10016,10065,10066]]),
([sw170,sw166,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10081,10021,10068],[10026,10022,10025],[10006,10082,10007],[10016],[10020,10001,10008],[10023,10000,10045],[10034],[10009,10006,10000],[10029,10047],[10030,10001,10069],[10041,10026,10071],[10001,10012,10006],[10001,10029,10094],[10021,10026,10072],[10021,10006,10083],[10047,10029,10095],[10026,10006,10073],[10026,10047,10029],[10029,10097,10098]]),
([sw166,sw0,sw1,sw99,sw2,sw4,sw112],[[10000,10060],[10001,10034,10061],[10005,0,10034],[10021,10055,10034],[10006,10007,10062],[10016,10036,10038],[10019,10001],[10022,10005,10026],[10021,10068,10081],[10007,10006,10082],[10016,10028,10029],[10004,10005,10032],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10035],[10005,10006,10015],[10016,10059,10005],[10021,10006,10083],[10036,10016,10037],[10016,10017,10018]]),
([sw101,sw166,sw0,sw1,sw2,sw4,sw112],[[10086],[10026,10005,10025],[10032,10005,10004],[10021],[10015,10006,10005],[10005,10016,10036],[10000,10060],[10001,10034,10061],[10035,10003,10056],[10006,10007,10062],[10016,10036,10038],[10019,10001],[10022,10035,10072],[10007,10006,10082],[10016,10028,10029],[10074,10035,10075],[10001,10012,10006],[10001,10016,10033],[10035,10006,10076],[10035,10016,10113],[10016,10017,10018]]),
([sw166,sw0,sw1,sw116,sw3,sw4,sw112],[[10023,10003,10022],[10031,10003,10002],[10003,10045,10021],[10034],[10013,10006,10003],[10003,10036,2],[10019,10001],[10021,10068,10081],[10025,10035,10072],[10007,10006,10082],[10050,10036,10047],[10001,10021,10069],[10074,10035,10075],[10001,10012,10006],[10001,10036,10048],[10035,10045,10021],[10006,10014,10083],[10037],[10035,10006,10076],[10035,10036,27],[10036,10050,10051]]),
([sw124,sw166,sw0,sw1,sw3,sw4,sw112],[[10003,10045,10021],[10021,10081,10068],[10001,10069,10030],[10035,10114,10021],[10006,10083,10021],[10036],[10023,10003,10022],[10031,10003,10002],[10034],[10013,10006,10003],[10037,10111],[10019,10001],[10025,10035,10072],[10007,10006,10082],[10037,10100,10095],[10074,10035,10075],[10001,10012,10006],[10001,10037,10102],[10035,10006,10076],[10037,10111,10035],[10037,10105,10106]]),
([sw120,sw75,sw1,sw2,sw3,sw4,sw112],[[10022,0,10000],[10019,10001],[10021,10068,10022],[10024,10005,10060],[10014,10006],[10016,10027,10047],[10019,10001],[10003],[10034,10005],[10007,10006,10082],[10016,10025,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw121,sw75,sw0,sw1,sw3,sw4,sw112],[[10021,0,10003],[10021,10068,10022],[10057,10001,10069],[10021,10005,10056],[10021,10006,10070],[10027,10016,10037],[10000],[10019,10001,10109],[10058,10005,10034],[10058,10006,10083],[10016,10058,10110],[10019,10001],[10024,10005,10060],[10007,10006],[10016,10036,10047],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw75,sw0,sw1,sw2,sw119,sw4,sw112],[[10000],[10019,10001],[10003],[10034,10005],[10007,10006],[10016,26,30000],[10019,10001],[10068,10021,10022],[10024,10005,10060],[10007,10006],[10016,10036,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw175,sw75,sw0,sw1,sw2,sw4,sw112],[[10034,10005],[10024,10005,10060],[10004,10005,10032],[10021,10005,10056],[10005,10006,10015],[10016,10036,10038],[10000],[10019,10001],[10003],[10007,10006],[10016,10027],[10019,10001],[10068,10021,10022],[10007,10006],[10016,10027],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10021,10006,10070],[10036,10016,10037],[10016,10017,10018]]),
([sw118,sw176,sw0,sw1,sw2,sw3,sw4],[[0],[10016,10028,10047],[10001,10016,10033],[10003,10016,10037],[10016,10036,10038],[10016,10065,10066],[10029],[10001,10027,10067],[10110],[10005,30000,10027],[10027,10017,10018],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw120,sw176,sw1,sw2,sw3,sw4,sw112],[[0],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10001,10084,10085],[10081],[10005,30000,10025],[10006,10014,10082],[10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw121,sw176,sw0,sw1,sw3,sw4,sw112],[[0],[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10081],[10001,10058,10109],[10005,30000,10058],[10006,10014,10083],[10110],[10008,10001,10020],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw176,sw0,sw1,sw2,sw119,sw4,sw112],[[30000],[10001,10057],[30000],[27],[10006,10014],[30000],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw175,sw176,sw0,sw1,sw2,sw4,sw112],[[6],[10024,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10036,10038],[10025],[10001,10057],[10058],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10028,10047],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10065,10066]]),
([sw175,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036],[10008,10001,10020],[10021,10003,10023],[10025,10000],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006],[10016,10036,10092],[10016,10017,10018]]),
([sw175,sw0,sw1,sw2,sw4,sw112],[[10025,10024,10000,10005,10026],[10019,10004,10001,10005,10032],[10021,10034,10003,10005,10035],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,10030,10003,10001,10031],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10016,10006,10017,10014,10018]]),
([sw176,sw79,sw1,sw2,sw3,sw4,sw112],[[10000,6,10025],[10001,10084,10085],[10081],[10024,6,10025],[10006,10014,10082],[10029],[10008,10001,10020],[10021,10003,10023],[10026],[10000,10006,10009],[10016,10036,10047],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10065,10066]]),
([sw82,sw176,sw1,sw2,sw3,sw4,sw112],[[30000],[10020,10001,10008],[10023,10003,10022],[10024],[10009,10006,10000],[10016,10047,10000],[10001,10084,10085],[10081],[10026,6,10025],[10006,10014,10082],[10029],[10002,10003,10031],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10021,10026,10072],[10003,10006,10013],[10003,10016,10037],[10026,10006,10073],[10026,10036,10096],[10016,10065,10066]]),
([sw118,sw75,sw169,sw1,sw2,sw3,sw4],[[10028],[10016,10022,10027],[10001,10016,10033],[10050,10016,10037],[10016,10043,10044],[10016,10065,10066],[10000,10027,10029],[10008,10001,10020],[10023],[10034,10005,10026],[10000,10006,10009],[10001,10027,10067],[10021,10027,10022],[10005,10034,10027],[10027,10017,10018],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10021,10005,10056],[10021,10006,10070],[10005,10006,10015]]),
([sw118,sw75,sw0,sw1,sw116,sw3,sw4],[[2],[10050,10036,10047],[10001,10036,10048],[10027,10021,10037],[10005,10036,10038],[10036,10050,10051],[10023],[10002,10003,10031],[10003,10027,10110],[10034,10005,10035],[10003,10006,10013],[10019,10001],[10021,10027],[10024,10005,10060],[10007,10006],[10001,10027,10067],[10004,10005,10032],[10001,10012,10006],[10005,10055,10027],[10027,10017,10018],[10005,10006,10015]]),
([sw177,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036,30000],[10008,10001,10020],[10021,10003,10023],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10034,10038],[10016,10017,10018]]),
([sw118,sw79,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10019],[10003,10021],[10025,10024,6],[10006,10082,10007],[10016],[10008,10001,10020],[10021,10003,10023],[10026],[10000,10006,10009],[10029,10022,10000],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10029,10094],[10021,10003],[10003,10006,10013],[10003,10029,10095],[10014,10006,10062],[10029,10117,30000],[10029,10097,10098]]),
([sw82,sw118,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10020,10001,10008],[10023,10003,10022],[10024],[10009,10006,10000],[10029,10089,10000],[10001,10019],[10003,10021],[10026,10060],[10006,10082,10007],[10016],[10002,10003,10031],[10041,10026,10071],[10001,10012,10006],[10001,10029,10094],[10021,10026,10072],[10003,10006,10013],[10003,10029,10095],[10026,10006,10073],[10026,10060,10029],[10029,10097,10098]]),
([sw118,sw169,sw0,sw1,sw2,sw3,sw4],[[10016,0,10027],[10016,10028,10000],[10001,10016,10033],[10003,10016,10037],[10016,10043,10044],[10016,10065,10066],[10029],[10001,10027,10067],[10003,10027,10110],[10005,10034,10027],[10027,10017,10018],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw118,sw0,sw1,sw116,sw2,sw3,sw4],[[10000,10036,10047],[10001,10036,10048],[10027,0,10016],[10003,10049,10036],[10005,10036,10038],[10036,10050,10051],[10008,10001,10020],[10000,10027,10029],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10001,10027,10067],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10110],[10005,10086,10027],[10027,10017,10018],[10034,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw123,sw118,sw0,sw1,sw2,sw3,sw4],[[10027,30000,10016],[10000,10027,10029],[10001,10027,10067],[10003,10027,10110],[10034],[10027,10017,10018],[10000,10036,10047],[10001,10036,10048],[10003,10059,10111],[10005,10036,10038],[10036,10050,10051],[10008,10001,10020],[10021,10003,10023],[30000,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw75,sw79,sw1,sw29,sw3,sw4,sw112],[[10025,10003,10000],[10002,10003,10031],[10081],[10024,10003,10025],[10003,10006,10013],[10016,10028,10029],[10019,10001],[10022],[10005],[10014,10006],[10016,10036],[8,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10050,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw30,sw75,sw79,sw1,sw3,sw4,sw112],[[10003,10025,10021],[5],[10001,10021,10069],[10021,10055,10056],[10006,10014,10021],[10036,10016,10037],[10022,10003,10023],[10002,10003,10031],[10024,10003,10025],[10003,10006,10013],[10016,10028,10029],[10019,10001],[10060],[10014,10006],[10016,10036,10047],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw75,sw178,sw1,sw2,sw3,sw4,sw112],[[10000,5,10022],[10008,10001,10020],[10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030,10119],[10021,5,10022],[10060],[10006,10120,10121],[10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10050,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw125,sw75,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10001,10019],[10022,10021,5],[10005,10060,10024],[10006,10014],[10016],[10008,10001,10020],[10023],[10024,10005,10026],[10000,10006,10009],[10047,10025,10000],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10047,10122],[10021,10005,10056],[10021,10006,10070],[10047,10123,30000],[10005,10006,10015],[10005,10047,10096],[10047,10124,10125]]),
([sw75,sw79,sw1,sw116,sw3,sw4,sw112],[[10022,10003,10023],[10002,10003,10031],[10003,10025,10021],[10024,10003,10025],[10003,10006,10013],[10003,10025,10036],[10019,10001],[10021,30000,10022],[10005],[10014,10006],[10050,10036,10047],[10001,10021,10069],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021,10055,10056],[10006,10014,10021],[10037],[10014,10006,10062],[30000,10036,10101],[10036,10050,10051]]),
([sw124,sw75,sw79,sw1,sw3,sw4,sw112],[[10081],[10021,10022,5],[10001,10069,10030],[10021,10056,10055],[10006,10070,10021],[10036],[10022,10003,10023],[10002,10003,10031],[10024,10003,10025],[10003,10006,10013],[10037,10028,10095],[10019,10001],[10005],[10014,10006],[10037,10133,30000],[10019,10001],[10001,10012,10006],[10001,10037,10102],[10014,10006,10062],[10037,10108,10104],[10037,10126,10127]]),
([sw75,sw79,sw1,sw2,sw117,sw4,sw112],[[10022,10005,10026],[10019,10001],[10003],[10024,30000,10025],[10007,10006,10082],[10016,10028,10029],[10004,10005,10032],[10021,10005,10022],[10005,10022,10060],[10005,10006,10015],[10016,10022,10005],[10030,10001,10069],[10001,10030,10054],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[30000,10016,10037],[10006,10007,10062],[10044],[10016,10017,10018]]),
([sw123,sw75,sw79,sw1,sw2,sw4,sw112],[[10024,10025,6],[10060],[10001,10019],[10056,10021,10055],[10006,10062,10014],[10016],[10022,10005,10026],[10019,10001],[10003],[10007,10006,10082],[10044,10134,30000],[10004,10005,10032],[10021,10005,10022],[10005,10006,10015],[10044,10036,10096],[10030,10001,10069],[10001,10012,10006],[10001,10044,10118],[10021,10006,10070],[10036,10044,10104],[10044,10101,10107]]),
([sw75,sw79,sw1,sw2,sw3,sw4,sw112],[[10022,5,10000],[10019,10001],[10003],[10024,6,10025],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10021,5,10022],[10005],[10014,10006],[10016,10036,10047],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw75,sw1,sw2,sw179,sw3,sw4,sw112],[[10008,10001,10020],[10023],[10025],[10060,10005,10000],[10000,10006,10009],[10016,10027],[10030,10001,10069],[10019,10001],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10045,10022],[10021,10005,10060],[10021,10006,10070],[10036,10016,10037],[10060,10005],[10121,10006,10120],[10016,10027],[10005,10006,10015],[10016,10036,10096],[10016,10017,10018]]),
([sw75,sw180,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10008,10001,10020],[10023],[10060,10005,10026],[10000,10006,10009],[10000,10025,10059],[10001,10019],[10022,10021,10045],[10005,10060],[10006,10014],[10016],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10059,10135],[10021,10005,10060],[10021,10006,10070],[10050,10059,10111],[10005,10006,10015],[10005,10059,10044],[10006,10050,10051]]),
([sw82,sw75,sw1,sw116,sw3,sw4,sw112],[[10023],[10001,10119,10042],[10021,10045,10022],[10024],[10006,10007],[10047,10036,10050],[10002,10003,10031],[10003,10025,10021],[10060,10005,10072],[10003,10006,10013],[10003,10025,10036],[10001,10021,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10005,10045,10021],[10006,10014,10021],[10037],[10005,10006,10015],[10005,10036,10096],[10036,10050,10051]]),
([sw124,sw82,sw75,sw1,sw3,sw4,sw112],[[10021,10022,10045],[10081],[10001,10069,10030],[10005,10060,10021],[10006,10070,10021],[10036],[10023],[10001,10119,10042],[10024],[10006,10007],[10037,10111],[10002,10003,10031],[10060,10005,10072],[10003,10006,10013],[10037,10028,10095],[10004,10005,10032],[10001,10012,10006],[10001,10037,10102],[10005,10006,10015],[10037,10111,10005],[10037,10126,10127]]),
([sw75,sw169,sw1,sw139,sw3,sw4,sw112],[[10000,10058,10068],[10008,10001,10020],[10023],[10058,10005,10026],[10000,10006,10009],[10016,10028,10000],[10001,10137,10057],[10022],[10005,10034,10068],[10006,10138,10068],[10027],[8,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10050,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw121,sw75,sw169,sw1,sw3,sw4,sw112],[[10021,10000,10023],[10068],[10057,10001,10069],[10021,10005,10056],[10021,10006,10070],[10050,10016,10037],[10000,10058,10081],[10008,10001,10020],[10058,10005,10026],[10000,10006,10009],[10016,10028,10000],[10001,10057],[10005,10034,10060],[10006,10014],[10047],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw135,sw75,sw1,sw2,sw3,sw4,sw112],[[10022,10000,10025],[10019,10001],[10021,10045,10022],[10005],[10014,10006],[10016,10047,10059],[10008,10001,10020],[10023],[10060,10000,10025],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10019,10001,10139],[10001,10012,10006],[10001,10016,10033],[10021,10045,10060],[10021,10006,10070],[10050,10016,10037],[10060,10006,10140],[10016,10059,10096],[10016,10017,10018]]),
([sw75,sw1,sw2,sw181,sw3,sw4,sw112],[[10019,10001],[10081],[10000],[10034,10005],[10007,10006,10082],[10028,10047,10027],[10030,10001,10069],[10119,10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10022,10021,10068],[10021,10005,10056],[10021,10006,10070],[10047,10027],[10060,10005,10034],[10121,10006,10120],[10047,10027,10016],[10005,10006,10015],[10005,10047,10096],[10027,10017,10018]]),
([sw75,sw182,sw1,sw2,sw3,sw4,sw112],[[10022,10000,10025],[10008,10001,10020],[10023],[10024,10000,10025],[10000,10006,10009],[10016,10028,10029],[10019,10001],[10021,5,10022],[10005],[10014,10006],[10016,10047],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10047,10016,10037],[10014,10006,10062],[10016,10047,10044],[10016,10017,10018]]),
([sw75,sw1,sw116,sw149,sw3,sw4,sw112],[[10002,10003,10031],[10003,10025,10068],[10023],[10034,10005,10035],[10003,10006,10013],[10003,10025,10036],[10001,10068,10137],[9,10001,10119],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,10142,10068],[10006,10014,10068],[10100],[10024,10005,10060],[10007,10006],[10050,10036,10047],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw120,sw75,sw1,sw116,sw3,sw4,sw112],[[10022,10003,10023],[10019,10001],[10068],[10024,10005,10060],[10014,10006],[10050,10036,10047],[10002,10003,10031],[10003,10025,10021],[10034,10005,10035],[10003,10006,10013],[10003,10025,10036],[10001,10021,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10005,10055,10021],[10006,10014,10021],[10037],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw75,sw0,sw1,sw116,sw117,sw3,sw4],[[10023],[10002,10003,10031],[10037,10027,10110],[10003,30000,10036],[30000,10005,10035],[10003,10006,10013],[10019,10001],[10037,10100,10027],[10050,10036,10047],[30000,10005,10022],[10007,10006],[10001,10037,10102],[10001,10036,10048],[10004,10005,10032],[10001,10012,10006],[10037,10045,10111],[10037,10108,10005],[10037,10126,10127],[10038],[10036,10050,10051],[10005,10006,10015]]),
([sw75,sw0,sw183,sw1,sw3,sw4,sw112],[[10081],[10003],[10019,10001,10109],[10058,10005,10034],[10058,10006,10083],[10037,10027],[10021,10022,10068],[10019,10001],[10024,10005,10060],[10007,10006],[10037,10100,10027],[10069,10001,10021],[10021,10005,10055],[10021,10006,10146],[10037,10027],[10004,10005,10032],[10001,10012,10006],[10001,10037,10102],[10005,10006,10015],[10037,10108,10104],[10037,10126,10127]]),
([sw0,sw1,sw2,sw3,sw127,sw4,sw112],[[10019,10001],[10021,10068,10022],[30000,10005,10022],[5,10022,10000],[10007,10006],[10016,10027],[10030,10001,10069],[10004,10005,10032],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10005,10045],[10021,10045,10003],[10021,10006,10070],[30000,10016,10037],[2,10005,10034],[10005,10006,10015],[10016,10043,10005],[7,10006,1],[10016,10027],[10016,10017,10018]]),
([sw184,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10003],[10034,10005],[10007,10006],[10016,10027],[10019,10001],[10021,10068,10022],[10024,10005,10060],[10007,10006],[10016,10027],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw185,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10025,10000],[10030,10001],[10045,10021,10003],[10034,10005,2],[10007,10006],[10036,10027,10016],[10019,10001],[10021,10068,10081],[10025,10005,10022],[10007,10006,10082],[10028,10047,10027],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10114],[10021,10006,10083],[10036,10027,10111],[10005,10006,10015],[10005,10036,10038],[10027,10017,10018]]),
([sw186,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10003],[10034,10005],[10014,10006],[10016,10027,30000],[10019,10001],[10021,10068,10081],[10024,10005,10060],[10007,10006,10082],[10016,10036,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw75,sw187,sw1,sw2,sw3,sw4,sw112],[[10022,5,10000],[10019,10001],[10003],[10024,10005],[10007,10006,10082],[10016,10025,10029],[10019,10001],[10021,5,10022],[10024,10005,10060],[10014,10006],[10016,10027,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw0,sw129,sw2,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10068,10003,10000],[10000,3,30000],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10148,10006],[10001,10016,10033],[10003,5,30000],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw123,sw0,sw129,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10003,10058],[10034],[10006,10014],[10016],[10008,10001,10020],[10068,10003,10000],[10025,10005,10026],[10000,10006,10009],[10000,10036,10059],[10002,10003,10031],[10004,10005,10032],[10001,10148,10006],[10001,10036,10048],[10058,10005,10035],[10003,10006,10013],[10003,10059,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw2,sw188,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10000,3,10022],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,5,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10034],[10006,10150],[10036],[10005,10006,10015],[10016,10043,10005],[10016,10017,10018]]),
([sw189,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10003,10021],[10005,10034,10024],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10035],[10003,10006,10013],[10003,10059,10111],[10005,10006,10015],[10005,10036,10038],[10036,10151,10152]]),
([sw0,sw1,sw2,sw190,sw117,sw4,sw112],[[10008,10001,10020],[10021,10003,10000],[10025,10005,10026],[10000,10112,10024],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10030],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10055,10024],[10003,10006,10013],[10003,10016,10037],[10005,2,10034],[10005,10006,10015],[10016,10043,10005],[10006,10007,10062],[10036],[10016,10017,10018]]),
([sw123,sw0,sw1,sw2,sw190,sw4,sw112],[[10000,10025,10024],[10001,10019],[10003,10021],[10034],[10006,10062,10014],[10016],[10008,10001,10020],[10021,10003,10000],[10025,10005,10026],[10000,10006,10009],[10000,10036,10059],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10035],[10003,10006,10013],[10003,10059,10036],[10005,10006,10015],[10005,10036,10038],[10036,10101,10107]]),
([sw191,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000,10025],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036,10050],[10008,10001,10020],[10021,10003,10023],[10025,10000,10060],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10154],[10016,10050,10038],[10016,10017,10018]]),
([sw0,sw1,sw2,sw192,sw117,sw3,sw4],[[10008,10001,10020],[10068,10003,10023],[10016,10028,10029],[10000,10136,10050],[10025,10005,10026],[10000,10006,10009],[10002,10003,10031],[10001,10016,10033],[10001,10153,10050],[10004,10005,10032],[10001,10012,10006],[10003,10016,10037],[10003,10049,10050],[10058,10005,10035],[10003,10006,10013],[10016,3,10036],[10016,10043,10005],[10016,10017,10018],[10101],[10006,10050,10051],[10005,10006,10015]]),
([sw128,sw1,sw2,sw76,sw3,sw4,sw112],[[10008,10001,10020],[10068,10003,10000],[30000],[10034,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[30000,10001,10119],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10024,10005,10060],[10007,10006],[10050,10016,10047],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw130,sw0,sw1,sw76,sw3,sw4,sw112],[[10068,10003,10000],[10002,10003,10031],[10021],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10008,10001,10020],[10022],[10149,10005,10026],[10000,10006,10009],[10016,10028,10029],[30000,10001,10141],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10024,10005,10056],[10007,10006],[10050,10016,10111],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw193,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10030,10001],[10045,10003,10021],[10034,10005,10024],[10007,10006],[10036,10016,10050],[10008,10001,10020],[10068,10003,10000],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10005,10006,10015],[10016,10043,10005],[10016,10017,10018]]),
([sw0,sw1,sw2,sw194,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10000],[10025,10000,10022],[10024,10005,10026],[10000,10006,10009],[10000,10036,10059],[10002,10003,10031],[10019,10001],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10003],[10021,10005,10035],[10003,10006,10013],[10003,10059,10037],[10024,10005,10034],[10014,10006],[10016,10050,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw79,sw0,sw1,sw2,sw132,sw4,sw112],[[10000],[10019,10001,10061],[10021,5,10034],[10034,0,10005],[10034,10006,10154],[10016,10036,10038],[10019,10001],[10021,10068,10081],[10024,10112,10025],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10003],[10021,10006,10083],[10036,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw81,sw0,sw1,sw2,sw132,sw4,sw112],[[10025],[10001,10061,10057],[10021,10058],[10005],[10006,10154,10034],[10038,10016,10027],[10008,10001,10020],[10021,10000,10023],[10060,10000,10026],[10000,10006,10009],[10016,10027,10096],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10003],[10021,10006,10083],[10036,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw0,sw1,sw116,sw132,sw3,sw4,sw112],[[10040,10023,10128],[10023,10068,10021],[10022,10023,10003],[10025,10023,10060],[10023,10006,10129],[10023,10036,10050],[10001,10021,10069],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10036,10048],[10003,10045,10021],[10021,10045,10034],[10006,10014,10083],[10037],[10035],[10003,10006,10013],[10003,10050,10036],[10034,10006,10154],[30000,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw2,sw195,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10000,10022,28],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10042],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10059],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw196,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10001,10019],[10003,10021],[10005,10034],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10025,10005,10026],[10000,10006,10009],[10000,10136,10059],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10059,10135],[10021,10005,10035],[10003,10006,10013],[10003,10059,10111],[10005,10006,10015],[10005,10059,10044],[10006,10050,10051]]),
([sw0,sw1,sw2,sw132,sw117,sw4,sw112],[[10008,10001,10020],[10021,10000,10023],[10022,10005,10026],[10000,10034,10060],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10004,10005,10032],[10001,10034,10061],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10045,10034],[10021,10006,10083],[30000,10016,10037],[10005,2,10034],[10005,10006,10015],[10016,10043,10005],[10006,10007,10154],[10038],[10016,10017,10018]]),
([sw123,sw0,sw1,sw2,sw132,sw4,sw112],[[10000,10060,10025],[10001,10061,10019],[10034,10021,10045],[10024],[10006,10154,10034],[10016],[10008,10001,10020],[10021,10000,10023],[10022,10005,10026],[10000,10006,10009],[10000,10038,10096],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10038,10103],[10021,10005,10035],[10021,10006,10083],[10038,10080,10111],[10005,10006,10015],[10038,10059,10044],[10038,10156,10157]]),
([sw169,sw0,sw1,sw2,sw197,sw3,sw4],[[10047],[10001,10036,10048],[10003,5,10036],[10016,0,10027],[10005,10036,10038],[10036,10151,10152],[10008,10001,10020],[10021,10003,10023],[10016,10028,10000],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10001,10016,10033],[10004,10005,10032],[10001,10012,10006],[10003,10016,10037],[10021,10005,10035],[10003,10006,10013],[10016,10043,10044],[10016,10065,10066],[10005,10006,10015]]),
([sw198,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,10000,10022],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036],[10008,10001,10020],[10021,10003,10023],[10024,10000,10025],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw0,sw1,sw2,sw197,sw117,sw3,sw4],[[10008,10001,10020],[10021,10003,10023],[10016,10028,10029],[10000,10036,10047],[10025,10005,10026],[10000,10006,10009],[10002,10003,10031],[10001,10016,10033],[10001,10036,10048],[10004,10005,10032],[10001,10012,10006],[10003,10016,10037],[10003,10045,10036],[10021,10005,10035],[10003,10006,10013],[10016,5,10036],[10016,10043,10005],[10016,10017,10018],[10038],[10036,10151,10152],[10005,10006,10015]]),
([sw77,sw30,sw0,sw1,sw3,sw4,sw112],[[10058],[10022],[10031,10003,10002],[10035,10003,10034],[10013,10006,10003],[10016,10036,10003],[10023,10000,10021],[10001,10021,10069],[10005,10056,10021],[10006,10014,10021],[10036,10016,10037],[10040,10023,10128],[10024,10023,10072],[10023,10006,10129],[10016,10028,10029],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw77,sw0,sw1,sw137,sw3,sw4,sw112],[[10022],[10001,10109,10030],[10003],[10058,10034,10024],[10006,10083,10058],[10110,10016,10036],[10008,10001,10020],[10021,10000,10023],[10081,10000,10026],[10000,10006,10009],[10016,10027,10095],[10057,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10005],[10021,10006,10070],[10027,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw77,sw121,sw0,sw1,sw3,sw4,sw112],[[10003],[10022],[10001,10109,10030],[10005,10034,10058],[10006,10083,10058],[10110,10016,10036],[10021,10000,10023],[10057,10001,10069],[10021,10005,10056],[10021,10006,10070],[10027,10016,10037],[10008,10001,10020],[10081,10005,10026],[10000,10006,10009],[10016,10028,10095],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw77,sw0,sw1,sw116,sw117,sw3,sw4],[[10022],[10031,10003,10002],[10110],[10003,10036,10050],[10035,10005,30000],[10013,10006,10003],[10040,10023,10128],[10037,10028,10095],[10023,10036,10050],[10025,10005,10072],[10023,10006,10129],[10001,10037,10102],[10001,10036,10048],[10004,10005,10032],[10001,10012,10006],[10037,10045,10111],[10037,10108,10005],[10037,10126,10127],[10038],[10036,10050,10051],[10005,10006,10015]]),
([sw0,sw1,sw2,sw3,sw199,sw4,sw112],[[10008,10001,10020],[10021,10000,10023],[10112,10005,10026],[10000,10022],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10004,10005,10032],[10001,10030],[10001,10012,10006],[10001,10016,10033],[10021,10005,10034],[10003,10045,10021],[10021,10006,10070],[10036,10016,10037],[10005,10034],[10005,10006,10015],[10016,10036,10038],[10006,10007],[10016,10036],[10016,10017,10018]]),
([sw128,sw77,sw1,sw2,sw3,sw4,sw112],[[10000,28,10022],[10008,10001,10020],[10021,10000,10023],[10034,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030,10119],[10003],[10005,10022,10060],[10006,10120,10121],[10016,10022,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10050,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw200,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10001,10019],[10003,10045,10021],[10005,10034],[10006,10014],[10059,10036,10016],[10008,10001,10020],[10021,10000,10023],[10025,10005,10026],[10000,10006,10009],[10000,10036,10059],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10034],[10021,10006,10083],[10036,10059,10110],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw169,sw24,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10084,10085],[10023,10068,10081],[10025,10022],[10006,10014,10082],[10029],[10008,10001,10020],[10021,10023,10000],[10026],[10000,10006,10009],[10016,10050,10000],[10040,10023,10128],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10023],[10023,10006,10129],[10023,10016,10037],[10014,10006,10158],[10016,10043,10044],[10016,10065,10066]]),
([sw0,sw201,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10008,10001,10020],[10021,10003,10023],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030],[10003,10045,29],[10034],[10006,10007],[10036],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw202,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10003,10021],[10005,10034,10086],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10025,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10035],[10003,10006,10013],[10003,10049,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw24,sw1,sw99,sw2,sw4,sw112],[[10024,10034,10000],[10019,10001],[10022,3,10086],[10021,10068,10081],[10007,10006,10082],[10016,10028,10029],[10019,10001,10061],[10034,0,10005],[10021,10055,10034],[10034,10006,10062],[10016,10036,10038],[10019,10001],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10003],[10014,10006,10158],[10016,10043,10044],[10021,10006,10083],[10036,10016,10037],[10016,10017,10018]]),
([sw101,sw0,sw24,sw1,sw2,sw4,sw112],[[10022,10025],[10005],[10001,10019],[10021],[10006,10158,10014],[10044,10016,10036],[10024,10034,10000],[10019,10001],[10056,10003,10023],[10007,10006,10082],[10016,10028,10029],[10019,10001,10061],[10056,10003,10035],[10034,10006,10062],[10016,10036,10038],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10104],[10016,10017,10018]]),
([sw0,sw24,sw1,sw2,sw117,sw4,sw112],[[10025,10005,10026],[10019,10001],[10021,10003,10023],[10025,10022],[10007,10006,10082],[10016,10028,10029],[10004,10005,10032],[10021,10005,10035],[10005,2,10034],[10005,10006,10015],[10016,2,10005],[10002,10003,10031],[10001,10030,10054],[10001,10012,10006],[10001,10016,10033],[10003,10086,10056],[10003,10006,10013],[10003,10016,10037],[10006,10007,10158],[10044],[10016,10017,10018]]),
([sw123,sw0,sw24,sw1,sw2,sw4,sw112],[[10022,10025],[10034],[10001,10019],[10003,10021],[10006,10158,10014],[10016],[10025,10005,10026],[10019,10001],[10021,10003,10023],[10007,10006,10082],[10044,10134,10047],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10044,10036,10038],[10002,10003,10031],[10001,10012,10006],[10001,10044,10118],[10003,10006,10013],[10003,10044,10104],[10044,10159,10160]]),
([sw79,sw203,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10008,10001,10020],[10081,10003,10023],[10026],[10000,10006,10009],[10016,10022,10000],[10001,10084,10085],[10003,10021,10081],[10025,10024,10086],[10006,10014,10082],[10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10081,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10065,10066]]),
([sw204,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036,10059],[10008,10001,10020],[10021,10003,10023],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10059,10038],[10016,10017,10018]]),
([sw0,sw203,sw1,sw116,sw2,sw3,sw4],[[10000,10036,10047],[10008,10001,10020],[10016,10028,10000],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10001,10036,10048],[10016,0,10027],[10003,10049,10036],[10005,10036,10038],[10036,10050,10051],[10001,10016,10033],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10037],[10016,10043,10044],[10016,10065,10066],[10034,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw79,sw1,sw2,sw205,sw3,sw4,sw112],[[10008,10001,10020],[10081,10003,10000],[10022],[10026],[10000,10006,10009],[10016,10036],[10002,10003,10031],[10085,10001,10084],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10081,10003,10021],[10081,10003],[10003,10006,10013],[10003,10016,10095],[10024,10086,10025],[10082,10006,10014],[10029,10016,10028],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw78,sw178,sw1,sw2,sw3,sw4,sw112],[[30000],[10020,10001,10008],[10021],[10026,10005,10025],[10009,10006,10000],[10029,10016,10028],[10001,10030,10119],[10023,5,10022],[10060],[10006,10120,10121],[10047],[10040,10023,10128],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10081,10005,10072],[10023,10006,10129],[10023,10016,10095],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw78,sw125,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10020,10001,10008],[10021],[10026,10005,10025],[10009,10006,10000],[10047,10089,10000],[10001,10019],[10023,10081],[10005,10060,10024],[10006,10014],[10016],[10040,10023,10128],[10004,10005,10032],[10001,10012,10006],[10001,10047,10122],[10081,10005,10072],[10023,10006,10129],[10023,10081,10047],[10005,10006,10015],[10005,10047,10096],[10047,10124,10125]]),
([sw78,sw79,sw1,sw2,sw117,sw4,sw112],[[10026],[10001,10019],[10021],[10024,10086,10025],[10006,10082,10161],[10029,10016,10028],[10004,10005,10032],[10081,10005,10072],[10005,10022,10060],[10005,10006,10015],[10016,10022,10005],[10002,10003,10031],[10001,10030,10054],[10001,10012,10006],[10001,10016,10033],[10003,10077,10024],[10003,10006,10013],[10003,10016,10095],[10006,10007,10062],[10044],[10016,10017,10018]]),
([sw123,sw78,sw79,sw1,sw2,sw4,sw112],[[10024,10025,10086],[10060],[10001,10019],[10003,10081],[10006,10062,10014],[10016],[10026],[10001,10019],[10021],[10006,10082,10161],[10036,10044,10134],[10004,10005,10032],[10081,10005,10072],[10005,10006,10015],[10044,10036,10096],[10002,10003,10031],[10001,10012,10006],[10001,10044,10118],[10003,10006,10013],[10003,10044,10036],[10044,10101,10107]]),
([sw78,sw135,sw1,sw2,sw3,sw4,sw112],[[10022,10000,10025],[10020,10001,10008],[10021],[10060,10000,10025],[10009,10006,10000],[10029,10016,10028],[10019,10001],[10081,10023],[10005],[10014,10006],[10016,10047,10059],[10040,10023,10128],[10019,10001,10139],[10001,10012,10006],[10001,10016,10033],[10081,10023],[10023,10006,10129],[10023,10016,10095],[10060,10006,10140],[10016,10059,10096],[10016,10017,10018]]),
([sw146,sw78,sw1,sw2,sw3,sw4,sw112],[[10025],[10001,10057],[10023,10003,10081],[10005,10060],[10006,10014],[10016,10027],[10020,10001,10008],[10021],[10026,10000,10086],[10009,10006,10000],[10027,10016],[10040,10023,10128],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10058,10023,10072],[10023,10006,10129],[10023,10016,10110],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw78,sw171,sw1,sw2,sw3,sw4,sw112],[[10000],[10001,10019],[10021],[10034,10086,10025],[10006,10082,10161],[10029,10016,10028],[10019,10001],[10081,10003,10023],[10024,10034,10005],[10014,10006],[10016,10036,10047],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10081,10003,10035],[10003,10006,10013],[10003,10016,10095],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw120,sw78,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10081,10003,10023],[10024,10005,10060],[10014,10006],[10016,10027,10047],[10001,10019],[10021],[10005,10086,10025],[10006,10082,10161],[10029,10016,10036],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10081,10005,10035],[10003,10006,10013],[10003,10016,10095],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw0,sw1,sw2,sw3,sw206,sw4,sw112],[[10019,10001],[10022,10003,10023],[10086,10005,10022],[10000,10022,3],[10007,10006],[10016,10027],[10002,10003,10031],[10004,10005,10032],[10001,10019],[10001,10012,10006],[10001,10016,10033],[10058,10005,10035],[10003,10045,10021],[10003,10006,10013],[10003,10016,10110],[10005,10086,10034],[10005,10006,10015],[10016,10043,10044],[10006,10007],[10027,10016],[10016,10017,10018]]),
([sw130,sw78,sw0,sw1,sw3,sw4,sw112],[[10003,29,10021],[10022,10003,10023],[10002,10003,10031],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10000],[10001,10019],[10005,10045,10056],[10006,10146,10163],[10027,10016],[10019,10001],[10024,10005,10060],[10007,10006],[10016,10027],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw207,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10003,10021],[10005,10034,10086],[10006,10014],[10036,10016,10027],[10019,10001],[10021,10003,10023],[10025,10005,10022],[10007,10006,10082],[10016,10036,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10036],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw78,sw187,sw1,sw2,sw3,sw4,sw112],[[10000],[10001,10019],[10021],[10005,10086,10025],[10006,10082,10161],[10029,10016,10036],[10019,10001],[10081,10003,10023],[10024,10005,10060],[10014,10006],[10016,10027,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10081,10005,10035],[10003,10006,10013],[10003,10016,10095],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw146,sw79,sw1,sw2,sw3,sw4,sw112],[[10000,0,10022],[10001,10084,10085],[10003,10021,10081],[10024,10112,10025],[10006,10014,10082],[10016,10028,10029],[10008,10001,10020],[10021,10000,10023],[10026],[10000,10006,10009],[10016,10036],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw114,sw79,sw0,sw1,sw2,sw3,sw4],[[10016,10036],[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,10036,10044],[10016,10017,10018],[10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10019,10001],[10021,10003],[10112,10024,10025],[10007,10006,10082],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10021,10003],[10003,10006,10013],[10014,10006,10062]]),
([sw115,sw0,sw1,sw29,sw3,sw4,sw112],[[10000],[10002,10003,10031],[30000],[10005],[10003,10006,10013],[10016,35,10003],[10019,10001],[10021,10068,10081],[10024,10112,10025],[10007,10006,10082],[10016,10028,10029],[10099,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10050,10016,10037],[10014,10006,10062],[10016,10116,10044],[10016,10017,10018]]),
([sw208,sw79,sw1,sw2,sw3,sw4,sw112],[[10022,0,10000],[10019,10001],[10021,10068,10003],[10024,10112,10025],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10021,5,10022],[10005],[10014,10006],[10016,10036,10047],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw209,sw30,sw0,sw1,sw3,sw4,sw112],[[30000],[10022],[10031,10003,10002],[10034],[10013,10006,10003],[10016,10036,10003],[10023,10000,10021],[10001,10021,10069],[10035,10005,10021],[10006,10014,10083],[10036,10016,10037],[10040,10023,10128],[10024,10035,10072],[10023,10006,10129],[10016,10028,10029],[10074,10035,10075],[10001,10012,10006],[10001,10016,10033],[10035,10006,10076],[10035,10036,10113],[10016,10017,10018]]),
([sw210,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10021],[10005,10086],[10006,10014],[10016],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10034,10005,10035],[10003,10006,10013],[10003,10049,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw211,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030],[10003,10021,29],[10005,10034],[10006,10007],[10036],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw30,sw169,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10020,10001,10008],[10021],[10026,10000,10086],[10009,10006,10000],[10000,10016,10050],[10001,10084,10085],[10023,10025,10022],[10024,10034,10060],[10006,10014,10082],[10029],[10040,10023,10128],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10023,10072],[10023,10006,10129],[10023,10016,10050],[10034,10006,10062],[10016,10043,10044],[10016,10065,10066]]),
([sw30,sw170,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10020,10001,10008],[10021],[10026,10000,10086],[10009,10006,10000],[10047,10029],[10001,10019],[10023,10164,10022],[10060,10034,10024],[10006,10082,10007],[10016],[10040,10023,10128],[10019,10001,10061],[10001,10012,10006],[10001,10029,10094],[10034,10023,10072],[10023,10006,10129],[10023,10029,10047],[10034,10006,10062],[10029,10047,10096],[10029,10097,10098]]),
([sw30,sw0,sw1,sw99,sw3,sw4,sw112],[[10000,10081,10021],[10001,10021,10069],[10003,0,10021],[10021,10055,10034],[10006,10014,10083],[10036,10016,10037],[10019,10001],[10022,10003,10023],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10035],[10003,10006,10013],[10016,10059,10003],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw102,sw30,sw0,sw1,sw3,sw4,sw112],[[10045],[10023,10003,10022],[10031,10003,10002],[10034],[10013,10006,10003],[10016,10036,10003],[10000,10081,10021],[10001,10021,10069],[10035,10005,10021],[10006,10014,10083],[10036,10016,10037],[10019,10001],[10025,10035,10072],[10007,10006,10082],[10016,10028,10029],[10074,10035,10075],[10001,10012,10006],[10001,10016,10033],[10035,10006,10076],[10035,10036,10113],[10016,10017,10018]]),
([sw30,sw0,sw1,sw2,sw117,sw4,sw112],[[10026,10005,10025],[10032,10005,10004],[10021],[10005,10086,10034],[10015,10006,10005],[10005,10016,2],[10019,10001],[10022,10035,10072],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10074,10035,10075],[10001,10034,10061],[10001,10012,10006],[10001,10016,10033],[10035,10086,10034],[10035,10006,10076],[10035,10016,29],[10006,10007,10062],[10038],[10016,10017,10018]]),
([sw123,sw30,sw0,sw1,sw2,sw4,sw112],[[10005,10086,10034],[10060,10034,10024],[10001,10061,10019],[10035,10114,10034],[10006,10062,10034],[10016],[10026,10005,10025],[10032,10005,10004],[10021],[10015,10006,10005],[10038,10044],[10019,10001],[10022,10035,10072],[10007,10006,10082],[10044,10038,10096],[10074,10035,10075],[10001,10012,10006],[10001,10038,10103],[10035,10006,10076],[10035,10044,10038],[10038,10101,10107]]),
([sw128,sw79,sw1,sw2,sw3,sw4,sw112],[[10022,0,10000],[10019,10001],[10021,10003],[10024,10112,10025],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10022,10047],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw79,sw0,sw1,sw134,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,35,30000],[10019,10001],[10021,10003],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw212,sw79,sw0,sw1,sw3,sw4,sw112],[[10021,10003],[10021,10003],[10002,10003,10031],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10000],[10019,10001],[10005],[10014,10006],[10016,10036],[10019,10001],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw135,sw79,sw0,sw1,sw2,sw4,sw112],[[10034,0,10005],[10024,10112,10025],[10019,10001],[10021,10003],[10014,10006,10062],[10016,10036,10044],[10000],[10019,10001,10061],[10021,10003],[10034,10006,10154],[10016,10034,10038],[10019,10001],[10021,10003],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw125,sw178,sw0,sw1,sw2,sw3,sw4],[[0],[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,10043,10044],[10016,10017,10018],[10047],[10001,10036,10048],[10003,30000,10036],[10038],[10036,10151,10152],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw128,sw178,sw1,sw2,sw3,sw4,sw112],[[0],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030,10119],[10003,30000,10022],[10060],[10006,10120,10121],[10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw178,sw0,sw1,sw134,sw3,sw4,sw112],[[30000],[10001,10030],[29],[30000],[10006,10150],[30000],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw212,sw178,sw0,sw1,sw3,sw4,sw112],[[5],[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10022],[10001,10030],[10034],[10006,10150],[10036],[10008,10001,10020],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw212,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10030,10001],[10003],[10034,10005],[10007,10006],[10036,10016],[10008,10001,10020],[10022,10000],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030,10001],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005],[10007,10006],[10036,10016],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw212,sw0,sw1,sw3,sw4,sw112],[[10022,10021,10000,10003,10023],[10030,10002,10001,10003,10031],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10019,10008,10001,10000,10020],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw135,sw178,sw0,sw1,sw2,sw4,sw112],[[0],[10024,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10043,10044],[10060],[10001,10034,10061],[10003,30000,10034],[10006,10150,10154],[10038],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw125,sw79,sw169,sw1,sw2,sw3,sw4],[[10136],[10016,10025,10029],[10001,10016,10033],[10003,10016,10037],[10016,10043,10044],[10016,10065,10066],[10000,10036,10047],[10008,10001,10020],[10021,10003,10023],[10026],[10000,10006,10009],[10001,10036,10048],[10003,10068,10036],[10024,10036,10025],[10036,10151,10152],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10021,10003],[10003,10006,10013],[10014,10006,10062]]),
([sw125,sw79,sw0,sw1,sw2,sw117,sw4],[[2],[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,10024,10044],[10016,10017,10018],[10026],[10004,10005,10032],[10021,10005,10035],[10005,10036,10038],[10005,10006,10015],[10019,10001],[10021,10003],[10024,10036],[10007,10006,10082],[10002,10003,10031],[10001,10036,10048],[10001,10012,10006],[10003,10055,10036],[10003,10006,10013],[10036,10151,10152]]),
([sw213,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10034,10005],[10014,10006],[10016,10036,30000],[10008,10001,10020],[10021,10000,10081],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10056],[10021,10006,10083],[10036,10021,10037],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw125,sw169,sw0,sw1,sw2,sw3,sw4],[[10016,0,10027],[10016,10028,10000],[10001,10016,10033],[10003,10016,10037],[10016,10043,10044],[10016,10065,10066],[10047],[10001,10036,10048],[10003,10058,10036],[10005,10036,10038],[10036,10151,10152],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw124,sw125,sw0,sw1,sw2,sw3,sw4],[[10016,30000,10036],[10000,10036,10047],[10001,10036,10048],[10021],[10005,10036,10038],[10036,10151,10152],[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,10043,10044],[10016,10017,10018],[10008,10001,10020],[30000,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10024,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw125,sw0,sw1,sw2,sw117,sw3,sw4],[[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,0,10036],[10016,10043,10005],[10016,10017,10018],[10008,10001,10020],[10021,10003,10023],[10000,10036,10047],[10025,10005,10026],[10000,10006,10009],[10002,10003,10031],[10001,10036,10048],[10004,10005,10032],[10001,10012,10006],[10003,10045,10036],[10021,10005,10035],[10003,10006,10013],[10038],[10036,10151,10152],[10005,10006,10015]]),
([sw121,sw79,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10085,10001,10084],[10003],[10024,10086,10025],[10082,10006,10014],[10029,10016,10036],[10008,10001,10020],[10081,10000,10022],[10026],[10000,10006,10009],[10016,10036,10047],[10030,10001,10166],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10081,10077,10024],[10081,10006,10167],[10036,10016,10095],[10014,10006,10062],[10016,10036,10044],[10016,10065,10066]]),
([sw79,sw169,sw1,sw2,sw142,sw4,sw112],[[10000,10034],[10008,10001,10020],[10021,10003,10023],[10026],[10000,10006,10009],[10016,10136,10000],[10001,10057],[10003,10058],[10025],[10006,10168,10014],[10036],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[11,10006,10062],[10016,10043,10044],[10016,10065,10066]]),
([sw135,sw79,sw169,sw1,sw2,sw4,sw112],[[10034,10000,10026],[10112],[10019,10001],[10021,10003],[10014,10006,10062],[10016,10043,10044],[10000,10034,10060],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10136,10000],[10001,10084,10085],[10003,10068,10081],[10006,10014,10082],[10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10065,10066]]),
([sw79,sw1,sw2,sw3,sw214,sw4,sw112],[[10019,10001],[10021,10003],[10060],[10000],[10014,10006],[10029,10036],[10002,10003,10031],[10019,10001],[10085,10001,10084],[10001,10012,10006],[10001,10029,10094],[10021,10003],[10081,10003,10068],[10003,10006,10013],[10003,10029,10095],[10025,10024,10112],[10014,10006,10062],[10029,10036],[10082,10006,10014],[10029,10036,10016],[10029,10097,10098]]),
([sw215,sw79,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10024,6,10025],[10007,10006,10082],[10016,10036,10029],[10008,10001,10020],[10021,10000,10022],[10026],[10000,10006,10009],[10029,10036,10047],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10029,10094],[10021,10055,10056],[10021,10006,10070],[10036,10029,10037],[10014,10006,10062],[10029,10036],[10029,10097,10098]]),
([sw0,sw1,sw2,sw126,sw3,sw4,sw112],[[10019,10001],[30000,10003,10025],[6,10025,10000],[10024,10112,10025],[10007,10006,10082],[10050,10036],[10002,10003,10031],[4,10001,0],[10019,10001],[10001,10012,10006],[10001,10036,10048],[2,10003,10021],[10024,10003,10086],[10003,10006,10013],[10003,10049,10036],[10024,10086,10005],[10007,10006],[10050,10036,10016],[10014,10006,10062],[30000,10036,10101],[10036,10050,10051]]),
([sw216,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036],[10019,10001],[10021,10003],[10024,10112,10025],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw79,sw0,sw1,sw116,sw2,sw117,sw4],[[10026],[10004,10005,10032],[10016,30000,10005],[30000,10005,10035],[10005,10036,10038],[10005,10006,10015],[10019,10001],[10016,10028,10029],[30000,10003,10025],[10101,10036],[10007,10006,10082],[10001,10016,10033],[10002,10003,10031],[10001,10036,10048],[10001,10012,10006],[10037],[10016,10086,10044],[10016,10017,10018],[10003,10173,10036],[10003,10006,10013],[10036,10101,10107]]),
([sw0,sw217,sw1,sw2,sw3,sw4,sw112],[[10025,10022,10000],[10019,10001],[10022,10003,10164],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10021,10003,2],[10086,10034,10005],[10014,10006],[10016,10036],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10003,10114],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw218,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036,30000],[10019,10001],[10021,10003],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10043,10038],[10016,10017,10018]]),
([sw219,sw79,sw1,sw2,sw3,sw4,sw112],[[10022,5,10000],[10019,10001],[10021,10003],[10024,6,10025],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10022,10047],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw79,sw1,sw2,sw117,sw156,sw4,sw112],[[10004,10005,10032],[10021,10005,10035],[10005,10022,10034],[10026],[10005,10006,10015],[10016,10022,10005],[10002,10003,10031],[10001,10030,10174],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10003,10077,10149],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007,10168],[10134],[13,10006,10082],[10016,10028,10029],[10016,10017,10018]]),
([sw128,sw79,sw1,sw2,sw117,sw4,sw112],[[10022,10005,10026],[10019,10001],[10021,10003],[10112],[10007,10006,10082],[10016,10028,10029],[10004,10005,10032],[10021,10005,10035],[10005,10022,10060],[10005,10006,10015],[10016,10022,10005],[10002,10003,10031],[10001,10030,10054],[10001,10012,10006],[10001,10016,10033],[10003,10055,10056],[10003,10006,10013],[10003,10016,10037],[10006,10007,10062],[10044],[10016,10017,10018]]),
([sw79,sw0,sw220,sw1,sw2,sw4,sw112],[[10060],[10005],[10019,10001,10061],[10021,10003],[10034,10006,10154],[10044,10036],[10024,10025,10112],[10019,10001],[10021,10003],[10007,10006,10082],[10044,10134,10036],[10054,10001,10175],[10056,10003,10055],[10062,10006,10007],[10044,10036,10016],[10002,10003,10031],[10001,10012,10006],[10001,10044,10118],[10003,10006,10013],[10003,10044,10104],[10044,10101,10107]]),
([sw0,sw1,sw221,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,3,10025],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10001,10057],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10058],[10005,6,10086],[10006,10014],[10027],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw222,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10019],[10003,10021],[10005,10034],[10006,10007],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10035],[10003,10006,10013],[10003,10027,10110],[10005,10006,10015],[10005,10059,10044],[10027,10017,10018]]),
([sw0,sw1,sw223,sw116,sw3,sw4,sw112],[[10008,10001,10020],[10022,10003,10023],[10000,10068,10021],[10024,10005,10000],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10001,10021,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10003,2,10021],[10034,10005,10035],[10003,10006,10013],[10003,10049,10036],[10005,10055,10021],[10006,10014,10021],[10037],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw124,sw0,sw1,sw223,sw3,sw4,sw112],[[10000,10022,10021],[10001,10069,10030],[10058],[10005,10034,10021],[10006,10070,10021],[10036],[10008,10001,10020],[10022,10003,10023],[10024,10005,10000],[10000,10006,10009],[10037,10100,10027],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10037,10102],[10034,10005,10035],[10003,10006,10013],[10037,10027,10110],[10005,10006,10015],[10037,10108,10005],[10037,10126,10127]]),
([sw120,sw1,sw2,sw3,sw80,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10112,10005,10000],[30000],[10000,10006,10009],[10016,10027,10047],[10002,10003,10031],[10004,10005,10032],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10024],[10005,10006,10015],[10016,10036,10038],[30000,10006,10082],[10016,10036,10029],[10016,10065,10066]]),
([sw136,sw0,sw1,sw2,sw80,sw4,sw112],[[10112,10005,10000],[10004,10005,10032],[10021,10005,10035],[10024],[10005,10006,10015],[10016,10036,10038],[10008,10001,10020],[10021,10003,10023],[10025],[10000,10006,10009],[10016,10027],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[30000,10006,10158],[10016,10027,10044],[10016,10017,10018]]),
([sw224,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,10000],[10019,10001],[10021,10003],[10086,10005,10024],[10014,10006],[10016,10027,10036],[10008,10001,10020],[10021,10003,10023],[10112,10005,10000],[10000,10006,10009],[10016,10036,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw0,sw1,sw116,sw2,sw3,sw33,sw112],[[10008,10001,10020],[10000,3,30000],[10022,10003,10023],[10112,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,6,30000],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw116,sw2,sw3,sw225,sw4],[[10008,10001,10020],[10016,10028,10000],[10022,10003,10023],[10112,10005,10026],[10000,10036,10047],[10000,10006,10009],[10001,10016,10033],[10002,10003,10031],[10004,10005,10032],[10001,10036,10048],[10001,10012,10006],[10037],[10016,10043,10005],[10016,3,10027],[10016,10065,10066],[10034,10005,10035],[10003,10049,10036],[10003,10006,10013],[10005,10036,10038],[10005,10006,10015],[10036,10050,10051]]),
([sw0,sw1,sw226,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10022,10000],[10021,10003,10023],[10024,10005,10000],[10000,10006,10009],[10016,10027],[10019,10001],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10034,10005],[10007,10006],[10016,10027],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10059,10005],[10016,10017,10018]]),
([sw124,sw0,sw1,sw2,sw3,sw33,sw112],[[10000,10022],[10001,10030],[10021],[10005,10034],[10006,10007],[10036],[10008,10001,10020],[10022,10003,10023],[10112,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw227,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10057,10001],[10003],[10034,10005],[10014,10006],[10027,10016,10036],[10008,10001,10020],[10022,10000,10081],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10030,10001,10109],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10058,10005,10056],[10058,10006,10083],[10036,10016,10110],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw0,sw1,sw228,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,10025,28],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021],[10005,10086],[10006,10161],[10016],[10058,10005,10035],[10003,10006,10013],[10003,10027,10110],[10005,10006,10015],[10005,10036,10038],[10027,10017,10018]]),
([sw229,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10057],[10003,10021,10058],[10005,10034],[10006,10014],[10027],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10058,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw0,sw1,sw137,sw116,sw3,sw4,sw112],[[10008,10001,10020],[10022,10003,10023],[10000,10058,10081],[10024,10000,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10001,10058,10109],[10019,10001,10061],[10001,10012,10006],[10001,10036,10048],[10003,2,10021],[10034,10003,10035],[10003,10006,10013],[10003,10049,10036],[10058,10086,10034],[10006,10014,10083],[10110],[10034,10006,10062],[30000,10036,10038],[10036,10050,10051]]),
([sw124,sw0,sw1,sw137,sw3,sw4,sw112],[[10000,10081,10022],[10001,10109,10030],[10021],[10058,10034,10086],[10006,10083,10058],[10036],[10008,10001,10020],[10022,10003,10023],[10024,10000,10026],[10000,10006,10009],[10016,10110,10095],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10110,10176],[10034,10003,10035],[10003,10006,10013],[10110,10016,10037],[10034,10006,10062],[10110,10116,10044],[10110,10105,10106]]),
([sw0,sw1,sw137,sw2,sw117,sw4,sw112],[[10041,10026,10071],[10022,10026,10005],[10022,10026,10081],[10026,10034,10060],[10026,10006,10073],[10026,10027,10016],[10004,10005,10032],[10030,10001,10109],[10001,10034,10061],[10001,10012,10006],[10001,10016,10033],[10035],[10005,10086,10034],[10005,10006,10015],[10005,10016,10027],[10058,10086,10034],[10058,10006,10083],[30000,10016,10110],[10006,10007,10062],[10038],[10016,10017,10018]]),
([sw169,sw0,sw1,sw2,sw3,sw230,sw4],[[10029],[10001,10027,10067],[10003,10027,10110],[10005,6,10027],[10016,0,10027],[10027,10017,10018],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10016,10028,10000],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10016,10033],[10001,10012,10006],[10021,10005,10035],[10003,10016,10037],[10003,10006,10013],[10016,10043,10044],[10005,10006,10015],[10016,10065,10066]]),
([sw231,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10034,10005],[10007,10006],[10016,10036,10027],[10008,10001,10020],[10021,10000,10022],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10056],[10021,10006,10070],[10036,10027,10037],[10005,10006,10015],[10005,10036,10038],[10027,10017,10018]]),
([sw0,sw1,sw116,sw2,sw3,sw230,sw4],[[10008,10001,10020],[10000,10027,10029],[10022,10003,10023],[10024,10005,10026],[10000,10036,10047],[10000,10006,10009],[10001,10027,10067],[10002,10003,10031],[10004,10005,10032],[10001,10036,10048],[10001,10012,10006],[10110],[10005,10086,10027],[10027,5,10016],[10027,10017,10018],[10024,10005,10035],[10003,10049,10036],[10003,10006,10013],[10005,10036,10038],[10005,10006,10015],[10036,10050,10051]]),
([sw81,sw135,sw0,sw1,sw2,sw4,sw112],[[10005],[10025],[10001,10061,10057],[10003,10058],[10006,10154,10034],[10038,10016,10027],[10060,10000,10026],[10019,10001],[10021,10003],[10014,10006,10062],[10016,10036,10044],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10027,10096],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw0,sw1,sw2,sw232,sw3,sw4,sw112],[[10008,10001,10020],[10068,10003,10023],[10000,10025],[10024,10000,10026],[10000,10006,10009],[10028,10047,10027],[10002,10003,10031],[10001,10019],[10019,10001],[10001,10012,10006],[10001,10027,10067],[10003,10058,10021],[10058,10003],[10003,10006,10013],[10003,10027,10110],[10005,10024,10086],[10006,10014],[10036,10027,10016],[10014,10006,10062],[10027,10036,10092],[10027,10017,10018]]),
([sw81,sw120,sw1,sw2,sw3,sw4,sw112],[[10000,28,10025],[10001,10084,10085],[10003,10025,10081],[10005],[10006,10014,10082],[10016,10025,10029],[10008,10001,10020],[10021,10003,10023],[10024,10000,10026],[10000,10006,10009],[10016,10027,10047],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10065,10066]]),
([sw81,sw0,sw1,sw116,sw2,sw117,sw4],[[10025],[10032,10005,10004],[10016,10027,10005],[10035,10005,30000],[10038],[10015,10006,10005],[10041,10026,10071],[10026,10027,10016],[10022,10026,10072],[10026,10036,10096],[10026,10006,10073],[10001,10016,10033],[10002,10003,10031],[10001,10036,10048],[10001,10012,10006],[10037],[10016,10086,10044],[10016,10017,10018],[10003,10173,10036],[10003,10006,10013],[10036,10101,10107]]),
([sw233,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10057],[10003,10021,10058],[10005,10086,10034],[10006,10014],[10016,10027],[10008,10001,10020],[10022,10003,10023],[10024,10000,10026],[10000,10006,10009],[10016,10027],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10058,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10043,10038],[10016,10017,10018]]),
([sw234,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10021],[10005,10086,27],[10006,10014],[10016],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10034,10005,10035],[10003,10006,10013],[10003,10059,10111],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw235,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10003,10021,10045],[10005,10034],[10006,10007],[10036],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10005],[10016,10017,10018]]),
([sw236,sw169,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10008,10001,10020],[10023],[10034,10026,10000],[10000,10006,10009],[10000,10016,10059],[10001,10084,10085],[10022,10025,10045],[10026,10034,10060],[10006,10014,10082],[10029],[10030,10001,10141],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10034,10026,10056],[10007,10006],[10050,10016,10111],[10026,10006,10073],[10026,10059,10016],[10016,10065,10066]]),
([sw236,sw0,sw1,sw99,sw3,sw4,sw112],[[10021,10068,10000],[10030,10001,10069],[10021,0,10003],[10021,10055,10034],[10021,10006,10083],[10036,10016,10037],[10019,10001],[10022,3,10045],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10005],[10014,10006],[10016,10059,10111],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw102,sw236,sw0,sw1,sw3,sw4,sw112],[[10003],[10045,10022,10025],[10001,10141,10030],[10034],[10006,10007],[10016,10111,10036],[10021,10068,10000],[10030,10001,10069],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10019,10001],[10056,10005,10026],[10007,10006,10082],[10016,10028,10029],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10104],[10016,10017,10018]]),
([sw236,sw0,sw1,sw116,sw3,sw4,sw112],[[10022,10003,10023],[10002,10003,10031],[10003,2,10021],[10034,10005,10035],[10003,10006,10013],[10003,2,10036],[10019,10001],[10022,10025,10045],[10024,10005,10026],[10007,10006,10082],[10050,10036,10047],[10001,10019],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10005,10045,10056],[10006,10014],[10016],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw124,sw236,sw0,sw1,sw3,sw4,sw112],[[10021],[10045,10022,10025],[10001,10141,10030],[10005,10056,10034],[10006,10007],[10036],[10022,10003,10023],[10002,10003,10031],[10034,10005,10035],[10003,10006,10013],[10111,10016,10037],[10019,10001],[10024,10005,10026],[10007,10006,10082],[10016,10028,10029],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10111,10104],[10016,10017,10018]]),
([sw237,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10034,10005],[10014,10006],[10016,10036,10059],[10008,10001,10020],[10021,10000,10081],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10034],[10021,10006,10083],[10036,10059,10037],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw180,sw1,sw2,sw117,sw3,sw4],[[10016,10028,10029],[10008,10001,10020],[10021,10003,10023],[10000,10136,10059],[10025,10005,10026],[10000,10006,10009],[10001,10016,10033],[10003,10016,10037],[10016,0,10036],[10016,10043,10005],[10016,10017,10018],[10002,10003,10031],[10001,10059,10135],[10004,10005,10032],[10001,10012,10006],[10003,10059,10111],[10021,10005,10035],[10003,10006,10013],[10044],[10006,10050,10051],[10005,10006,10015]]),
([sw121,sw82,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10085,10001,10084],[10003],[10060,10026],[10082,10006,10014],[10029,10016,10036],[10020,10001,10008],[10081,10000,10022],[10024],[10009,10006,10000],[10016,10047,10000],[10030,10001,10166],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10081,10026,10060],[10081,10006,10167],[10036,10016,10095],[10026,10006,10073],[10026,10036,10096],[10016,10065,10066]]),
([sw146,sw82,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10084,10085],[10003,10021,10081],[10026,10005,10060],[10006,10014,10082],[10016,10028,10029],[10020,10001,10008],[10023,10000,10045],[10024],[10009,10006,10000],[10016,10059,10000],[10030,10001,10069],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10021,10026,10072],[10021,10006,10083],[10036,10016,10037],[10026,10006,10073],[10026,10036,10038],[10016,10017,10018]]),
([sw82,sw208,sw1,sw2,sw3,sw4,sw112],[[10000],[10001,10119,10042],[10021,10045,10022],[10024],[10006,10007],[10016,10047,10059],[10019,10001],[10021,10068,10003],[10060,10005,10026],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10096],[10016,10017,10018]]),
([sw0,sw1,sw2,sw238,sw3,sw4,sw112],[[10019,10001],[10045,10003],[10000,10025,3],[10025,10005,10026],[10007,10006,10082],[10059,10036],[10002,10003,10031],[10001,10019],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10003,10045,10021],[10034,10005,10035],[10003,10006,10013],[10003,10059,10111],[10005,10086,10024],[10006,10014],[10036,10059,10016],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw136,sw82,sw0,sw1,sw2,sw4,sw112],[[10005,27,10024],[10025,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10036,10038],[10000],[10001,10175,10054],[10003,10086,10056],[10006,10007,10158],[10016,10050,10044],[10019,10001],[10021,10003],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw239,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10001,10030],[10003,10021,10045],[10005,10034],[10006,10007],[10016,10059,10036],[10019,10001],[10022,10003,10045],[10024,10005,10026],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10059,10005],[10016,10017,10018]]),
([sw82,sw219,sw1,sw2,sw3,sw4,sw112],[[10000],[10001,10119,10042],[10003,10045,10022],[10024],[10006,10007],[10016,10047,10059],[10019,10001],[10021,10003],[10060,10005,10026],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10059,10096],[10016,10017,10018]]),
([sw128,sw82,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10060,10005,10026],[10007,10006,10082],[10016,10028,10029],[10001,10119,10042],[10003,10045,10022],[10024],[10006,10007],[10016,10047,10059],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10059,10096],[10016,10017,10018]]),
([sw120,sw83,sw1,sw2,sw3,sw4,sw112],[[10000,1,10008],[10019,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10177,10007],[10016,10028,10047],[10001,41,10025],[10003,10002],[10005,10004],[10006],[10016,10151,10097],[10002,10003,10031],[10004,10005,10032],[10001,10012,10178],[10001,10016,10033],[10021,10005,10035],[10003,10002],[10003,10016,10037],[10005,10004],[10016,10036,10038],[10016,10065,10066]]),
([sw240,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,1,10025],[10001,10019],[10021],[10005,6,30000],[10006,10014],[10016],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10034,10005,10035],[10003,10006,10013],[10003,10064,10036],[10005,10006,10015],[10005,10036,10038],[10036,10064,10066]]),
([sw241,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10003,10021,10130],[10005,10034],[10006,10007],[10036],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw242,sw0,sw1,sw116,sw3,sw4,sw112],[[10022,10003,10023],[10002,10003,10031],[10003,2,10021],[10034,10005,10035],[10003,10006,10013],[10003,2,10036],[10019,10001,10020],[10000,10179,10130],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10005,10180,10181],[10006,10014,10070],[10016],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw243,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10034,10005],[10014,10006],[10016,10036,10064],[10008,10001,10020],[10021,10000,10081],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10056],[10021,10006,10083],[10036,10064,10037],[10005,10006,10015],[10005,10036,10038],[10036,10064,10066]]),
([sw0,sw1,sw2,sw244,sw3,sw4,sw112],[[10019,10001,10020],[10022,10003,10023],[10000,10008,10025],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10001,10019],[10004,10005,10032],[10001,10148,10006],[10001,10036,10048],[10003,10130,10021],[10034,10005,10035],[10003,10006,10013],[10003,10064,10036],[10005,10024],[10006,10014],[10036,10064,10016],[10005,10006,10015],[10005,10036,10038],[10036,10065,10152]]),
([sw120,sw86,sw1,sw2,sw3,sw4,sw112],[[10008],[10019,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10001,10010,10025],[10003,10184,10130],[10005,10024],[10007],[10016,10097,10064],[10002,10003,10031],[10004,10005,10032],[10001,10010,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10064,10098]]),
([sw169,sw0,sw1,sw2,sw119,sw4,sw112],[[10022],[10001,10057],[10003,30000],[10005,10034],[10006,10014],[10036],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw175,sw169,sw0,sw1,sw2,sw4,sw112],[[10005,10034],[10024,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10043,10044],[10022],[10001,10057],[10003,10058],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10065,10066]]),
([sw176,sw0,sw1,sw139,sw3,sw4,sw112],[[10025],[10001,10058,10109],[30000],[10005,30000,10058],[10006,10014,10083],[10027],[10008,10001,10020],[10021,10003,10023],[10068,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw245,sw121,sw0,sw1,sw3,sw4,sw112],[[30000],[10022],[10001,10109,10030],[10005,10034,10058],[10006,10083,10058],[10036],[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10110,10016,10037],[10008,10001,10020],[10081,10005,10026],[10000,10006,10009],[10016,10110,10095],[10004,10005,10032],[10001,10012,10006],[10001,10110,10176],[10005,10006,10015],[10110,10116,10113],[10110,10105,10106]]),
([sw246,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10005],[10014,10006],[10016,10059],[10008,10001,10020],[10021,10000,10081],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10034],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw0,sw247,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10008,10001,10020],[10021,10000,10081],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030],[10003,10021,29],[10034],[10006,10007],[10016,10036],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10044],[10016,10017,10018]]),
([sw121,sw0,sw1,sw3,sw100,sw4,sw112],[[10022,10003,10023],[10002,10003,10031],[10055,10005,10003],[10021],[10003,10006,10013],[10027,10016,10111],[10008,10001,10020],[10077,10005,10026],[30000,10000,10081],[10000,10006,10009],[10016,10028,10047],[10004,10005,10032],[10099,10001,10109],[10001,10012,10006],[10001,10016,10033],[10034],[10005,10006,10015],[10016,10116,10044],[10058,10006,10083],[30000,10016,10110],[10016,10065,10066]]),
([sw101,sw121,sw0,sw1,sw3,sw4,sw112],[[10003,29,10021],[10000,10058,10081],[10001,10058,10109],[10005],[10006,10014,10083],[10036,10016,10110],[10022,10003,10023],[10002,10003,10031],[10034,10003,10035],[10003,10006,10013],[10027,10016,10111],[10008,10001,10020],[10024,10000,10060],[10000,10006,10009],[10016,10028,10047],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10006,10062],[10016,10036,10038],[10016,10065,10066]]),
([sw169,sw0,sw1,sw134,sw3,sw4,sw112],[[10025],[10001,10057],[10003,10058],[10005,30000],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw212,sw169,sw0,sw1,sw3,sw4,sw112],[[10003,10058],[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10022],[10001,10057],[10005,10034],[10006,10014],[10027],[10008,10001,10020],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw178,sw0,sw1,sw2,sw142,sw4,sw112],[[10022],[10001,10034,10061],[10003,30000,10034],[30000],[10006,10150,10154],[10036],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw248,sw135,sw0,sw1,sw2,sw4,sw112],[[30000],[10025],[10001,10061,10057],[10003,10058],[10006,10154,10034],[10027],[10060,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10038,10036,10044],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10038,10096],[10002,10003,10031],[10001,10012,10006],[10001,10038,10103],[10003,10006,10013],[10038,10016,10037],[10038,10156,10157]]),
([sw249,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10021],[10005,10034,27],[10006,10014],[10036,10016],[10008,10001,10020],[10022,10003,10023],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10003,10035],[10003,10006,10013],[10003,10016,10111],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw135,sw0,sw1,sw2,sw100,sw4,sw112],[[10022,10005,10026],[10004,10005,10032],[10055,10005,10003],[10024],[10005,10006,10015],[10016,10036,10044],[10008,10001,10020],[10045,10003,10023],[30000,10000,10060],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10155,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021],[10003,10006,10013],[10080,10016,10111],[10034,10006,10154],[30000,10016,10038],[10016,10017,10018]]),
([sw102,sw135,sw0,sw1,sw2,sw4,sw112],[[10005,27,10034],[10000,10034,10060],[10001,10034,10061],[10003],[10006,10007,10154],[10016,10050,10038],[10022,10005,10026],[10004,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10036,10044],[10008,10001,10020],[10021,10000,10081],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10021,10006,10083],[10050,10016,10037],[10016,10017,10018]]),
([sw0,sw1,sw2,sw250,sw3,sw4,sw112],[[10008,10001,10020],[10021,10000,10058],[2,10000,10022],[10024,10000,10034],[10000,10006,10009],[10016,10028,10000],[10030,10001,10069],[10019,10001],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10058,10003],[10021,10055,10034],[10021,10006,10083],[10050,10016,10037],[10024,10034,10005],[10007,10006],[10016,10059,10027],[10034,10006,10062],[10016,10059],[10016,10065,10066]]),
([sw251,sw0,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[10003,10058],[10005,10034],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw252,sw0,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[10003,5,10058],[10005,6,10034],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw253,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000,3],[10057,10001],[10058,10003,10021],[10034,10005],[10014,10006],[10027,10016,2],[10008,10001,10020],[10045,10003,10023],[10086,10005,10026],[10000,10006,10009],[10016,10028,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10058,10005,10003],[10003,10006,10013],[10003,10016,10110],[10005,10006,10015],[10016,10043,10038],[10016,10065,10066]]),
([sw61,sw169,sw1,sw2,sw3,sw4,sw112],[[10000,2,10022],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10000],[10001,10057],[10003,10068,30000],[10005,10112,30000],[10006,10014],[10027],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10003],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw169,sw0,sw1,sw2,sw3,sw141,sw4],[[10022],[10001,10057],[10003,5,30000],[10005,6,30000],[10016,3,10027],[10006,10014],[10008,10001,10020],[10045,10003,10023],[10086,10005,10026],[10016,10028,10000],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10016,10033],[10001,10012,10006],[10055,10005,10035],[10003,10016,10037],[10003,10006,10013],[10016,10043,10044],[10005,10006,10015],[10016,10065,10066]]),
([sw0,sw254,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10008,10001,10020],[10068,10003,10023],[10024,10000,10034],[10000,10006,10009],[10016,10028,10029],[10001,10019],[10003,10058,10021],[10005,10024,10034],[10006,10014],[10059,10016,10036],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10058,10003,10035],[10003,10006,10013],[10003,10016,10111],[10034,10006,10062],[10016,10059,10092],[10016,10017,10018]]),
([sw255,sw0,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10030],[10003,10058,29],[10005,10034],[10006,10150],[10036],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw171,sw169,sw1,sw2,sw3,sw4,sw112],[[10000,2,10022],[10008,10001,10020],[10021,10003,10023],[10024,10000,10026],[10000,10006,10009],[10016,10136,10000],[10001,10084,10085],[10003,10025,10081],[10024,10034],[10006,10014,10082],[10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003,10035],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10043,10044],[10016,10065,10066]]),
([sw0,sw256,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10008,10001,10020],[10021,10000,10058],[10112,10005,10026],[10000,10006,10009],[10016,10028,10047],[10001,10057],[10003,10021,10058],[10005,10034],[10006,10014],[10016,10036,10027],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10044],[10016,10065,10066]]),
([sw257,sw0,sw1,sw2,sw3,sw4,sw112],[[10025],[10001,10057],[10003,10058],[10005,10034,27],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw208,sw169,sw1,sw2,sw3,sw4,sw112],[[10000,2,10022],[10008,10001,10020],[10021,10000,10023],[10034,10005,10026],[10000,10006,10009],[10016,10028,10000],[10001,10057],[10021,10058],[10005,10022,10060],[10006,10014],[10027],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10050,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw258,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10005],[10014,10006],[10016,10059,30000],[10008,10001,10020],[10021,10000,10081],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw259,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10003,10021,10045],[10034],[10006,10007],[10016,10036],[10008,10001,10020],[10021,10000,10081],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10005],[10016,10017,10018]]),
([sw260,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10021],[10005,10034,10086],[10006,10014],[10036,10016],[10008,10001,10020],[10022,10003,10023],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10003,10035],[10003,10006,10013],[10003,10016,10036],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw0,sw1,sw2,sw261,sw3,sw4,sw112],[[10008,10001,10020],[10021,10000,10058],[10022,10000,2],[10024,10000,10034],[10000,10006,10009],[10000,10027,10029],[10030,10001,10069],[10057,10001],[10019,10001,10061],[10001,10012,10006],[10001,10027,10067],[10058,10021,10003],[10021,10055,10056],[10021,10006,10083],[10036,10027,10110],[10034,10024,10005],[10014,10006],[10027,10059,10016],[10034,10006,10062],[10027,10036,10038],[10027,10017,10018]]),
([sw147,sw170,sw0,sw1,sw2,sw3,sw4],[[10027,30000,10016],[10000,10027,10029],[10001,10027,10067],[10003,10027,10110],[10005,10036,10038],[10027,10017,10018],[10022],[10001,10059,10135],[10003,10059,10111],[10005,10059,10044],[10006,10162,10185],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw262,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000,10022],[10019,10001],[10021,10003],[10024,10005,10034],[10007,10006],[10016,2,10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10003],[10003,10006,10013],[10003,10027,10037],[10005,10006,10015],[10005,10036,10027],[10027,10017,10018]]),
([sw170,sw61,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10019],[10003,10021],[10005,10024],[10006,10007],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10003],[10003,10006,10013],[10003,10027,10036],[10005,10006,10015],[10005,10036,10027],[10027,10017,10018]]),
([sw170,sw0,sw1,sw2,sw3,sw141,sw4],[[10022],[10001,10019],[10003,10045],[10005,10086],[10027,5,10016],[10006,10007],[10008,10001,10020],[10045,10003,10023],[10086,10005,10026],[10000,10027,10029],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10027,10067],[10001,10012,10006],[10055,10005,10035],[10003,10027,10110],[10003,10006,10013],[10005,10036,10038],[10005,10006,10015],[10027,10017,10018]]),
([sw263,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10003,10021],[10005,10034,10024],[10006,10014],[10036,10016],[10008,10001,10020],[10021,10003,10023],[10024,10000,10034],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003,10035],[10003,10006,10013],[10003,10016,10036],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw170,sw171,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10019],[10003,10021],[10034,10024],[10006,10082,10007],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10000,10026],[10000,10006,10009],[10029,10036,10047],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10029,10094],[10021,10003,10035],[10003,10006,10013],[10003,10029,10095],[10034,10006,10062],[10029,10036,10038],[10029,10097,10098]]),
([sw264,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10019],[10003,10058,10021],[10005,10024,10034],[10006,10007],[10027,10036,10016],[10008,10001,10020],[10021,10000,10058],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10035],[10021,10006,10083],[10036,10027,10110],[10005,10006,10015],[10005,10036,10027],[10027,10017,10018]]),
([sw170,sw208,sw1,sw2,sw3,sw4,sw112],[[10025],[10001,10019],[10058,10021],[10005,10060,10024],[10006,10007],[10016],[10008,10001,10020],[10021,10000,10023],[10034,10005,10026],[10000,10006,10009],[10047,10027,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10035],[10021,10006,10083],[10047,10027,10110],[10005,10006,10015],[10005,10047,10096],[10027,10017,10018]]),
([sw265,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10003,10045,0],[10034],[10006,10007],[10036],[10008,10001,10020],[10021,10003,10023],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw0,sw266,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10008,10001,10020],[10021,10003,10023],[10025,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10003,10021],[10005,10034,4],[10006,10014],[10016],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10035],[10003,10006,10013],[10003,10049,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw267,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10008,10001,10020],[10021,10003,10023],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036,10059],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10059,10038],[10016,10017,10018]]),
([sw0,sw1,sw2,sw3,sw268,sw4,sw112],[[10008,10000],[10022,10000,10040],[10025,10005,10026],[10008,10000],[10000,10006,10009],[10016,10028,10029],[10002,10186,10141],[10004,10005],[4,10030,10001],[10006,10012,10189],[10017,10016],[10055,10005,10074],[10002,10045,10003],[10007,10006,10013],[10002,10016,10105],[10004,10005],[10005,10006,10015],[10016,10043,10044],[10006,10007],[10017,10016,10036],[10016,10017,10018]]),
([sw130,sw0,sw87,sw1,sw3,sw4,sw112],[[10022,10000,10040],[10002,0,10003],[10002,10186,10030],[10034,10005,10074],[10007,10006,10013],[10036,10016],[10008,10000],[10008,10000],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001],[10004,10005],[10006,46,10045],[10036,10016,10111],[10004,10005],[10006,10012,10189],[10017,10016,10048],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw0,sw1,sw2,sw269,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10000,3,30000],[10046,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030,10042],[10004,10005,10032],[10001,10011,10006],[10001,10016,10033],[10003,0,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10059],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw270,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10019],[10003,10021],[10005,10034],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10046,10005,10026],[10000,10006,10009],[10000,10136,10059],[10002,10003,10031],[10004,10005,10032],[10001,10011,10006],[10001,10059,10135],[10021,10005,10035],[10003,10006,10013],[10003,10059,10111],[10005,10006,10015],[10005,10059,10044],[10006,10050,10051]]),
([sw0,sw1,sw2,sw271,sw117,sw4,sw112],[[10008,10001,10020],[10021,10000,10040],[10022,10005,10026],[10000,10034,10060],[10000,10006,10009],[10016,10028,10029],[10002,10001,10031],[10004,10005,10032],[10001,10034,10061],[10001,10011,10006],[10001,10016,10033],[10021,10005,10035],[10002,10055,10034],[10021,10006,10013],[10002,10016,10037],[10005,2,10034],[10005,10006,10015],[10016,10043,10005],[10006,10007,10052],[10038],[10016,10017,10018]]),
([sw272,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10036],[10008,10001,10020],[10021,10003,10023],[10024,10000,10191],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10011,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw0,sw1,sw2,sw273,sw117,sw3,sw4],[[10008,10001,10020],[10022,10003,10023],[10016,10028,10029],[10000,10036,10047],[10025,10005,10026],[10000,10006,10009],[10002,10003,10031],[10001,10016,10033],[10001,10036,10048],[10004,10005,10032],[10001,10011,10006],[10003,10016,10037],[10003,10190,10036],[10099,10005,10035],[10003,10006,10013],[10016,4,10036],[10016,10043,10005],[10016,10017,10018],[10038],[10036,10063,10192],[10005,10006,10015]]),
([sw0,sw1,sw2,sw3,sw274,sw4,sw112],[[10008,10001,10020],[10022,10000,10040],[10046,10005,10026],[10000,10022],[10000,10006,10009],[10016,10028,10029],[10002,10001,10031],[10004,10005,10032],[10001,10030],[10001,10012,10006],[10001,10016,10033],[10034,10005,10074],[10003,10045,10002],[10007,10006,10013],[10036,10016,10111],[10005,10034],[10005,10006,10015],[10016,10036,10038],[10006,10007],[10016,10036],[10016,10017,10018]]),
([sw130,sw89,sw0,sw1,sw3,sw4,sw112],[[10003],[10022,10000,10040],[10002,10001,10031],[10034,10005,10074],[10007,10006,10013],[10036,10016],[10000,10022],[10030],[10005,10056,10034],[10006,10011,10045],[10016,10111,10036],[10008,10001,10020],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10011,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw114,sw0,sw1,sw99,sw2,sw3,sw4],[[10016,10028,10029],[10001,10016,10033],[10016,10059],[10036,10016,10037],[10016,10036,10038],[10016,10017,10018],[10008,10001,10020],[10022,10000],[10021,10000,10081],[10024,10000,10060],[10000,10006,10009],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10003],[10005],[10014,10006],[10055,10034,10021],[10021,10006,10083],[10034,10006,10062]]),
([sw115,sw1,sw2,sw275,sw3,sw4,sw112],[[10008,10001,10020],[10003],[30000],[10005],[10000,10006,10009],[10016,51,10000],[10030,10001,10069],[10019,10001],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10068,10081],[10021,10055,10034],[10021,10006,10083],[10036,10016,10037],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw146,sw276,sw1,sw2,sw3,sw4,sw112],[[30000],[10001,10084,10085],[10023,10003,10081],[10026,10005,10060],[10006,10014,10082],[10016,10028,10029],[10020,10001,10008],[10045],[10086],[10009,10006,10000],[10016,10059,10000],[10040,10023,10128],[10041,10026,10071],[10001,10012,10006],[10001,10016,10033],[10021,10026,10072],[10023,10006,10129],[10023,10016,10037],[10026,10006,10073],[10026,10036,10038],[10016,10017,10018]]),
([sw0,sw1,sw2,sw277,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10000,10022,28],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10001,10019],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10003,10021],[10021,10005,10035],[10003,10006,10013],[10003,10027,10110],[10005,10024],[10006,10007],[10016],[10005,10006,10015],[10005,10036,10038],[10027,10017,10018]]),
([sw146,sw0,sw1,sw116,sw3,sw4,sw112],[[10022],[10031,10003,10002],[10003,10058,10021],[10035,10003,10034],[10013,10006,10003],[10003,10036,10050],[10040,10023,10128],[10023,10058,10021],[10024,10023,10072],[10023,10006,10129],[10023,10036,10050],[10001,10021,10069],[10019,10001,10061],[10001,10012,10006],[10001,10036,10048],[10021,10055,10056],[10006,10014,10083],[10037],[10034,10006,10062],[30000,10036,10038],[10036,10050,10051]]),
([sw146,sw124,sw0,sw1,sw3,sw4,sw112],[[10003,10058,10021],[10022],[10031,10003,10002],[10035,10003,10034],[10013,10006,10003],[10037,10110],[10023,10058,10021],[10001,10069,10030],[10021,10056,10055],[10006,10083,10021],[10036],[10040,10023,10128],[10024,10023,10072],[10023,10006,10129],[10037,10110],[10019,10001,10061],[10001,10012,10006],[10001,10037,10102],[10034,10006,10062],[10037,10108,10104],[10037,10105,10106]]),
([sw146,sw0,sw1,sw2,sw117,sw4,sw112],[[10022],[10032,10005,10004],[10035,10005,10058],[10005,10034,10024],[10015,10006,10005],[10016,10027,10005],[10041,10026,10071],[10021,10026,10072],[10026,10034,10024],[10026,10006,10073],[10026,10027,10016],[10030,10001,10069],[10001,10034,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[30000,10016,10037],[10006,10007,10062],[10038],[10016,10017,10018]]),
([sw123,sw146,sw0,sw1,sw2,sw4,sw112],[[10005,10034,10024],[10026,10034,10024],[10001,10061,10019],[10056,10021,10055],[10006,10062,10034],[10016],[10022],[10032,10005,10004],[10035,10005,10058],[10015,10006,10005],[10044,10038],[10041,10026,10071],[10021,10026,10072],[10026,10006,10073],[10026,10038,10044],[10030,10001,10069],[10001,10012,10006],[10001,10038,10103],[10021,10006,10083],[10038,10044,10104],[10038,10101,10107]]),
([sw1,sw99,sw2,sw148,sw3,sw4,sw112],[[10019,10001],[10030,10001,10069],[10008,10001,10020],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10003],[10022,10000],[10005],[10014,10006],[10016,51,30000],[10021,10000,10081],[10055,10034,10021],[10021,10006,10083],[10036,10016,10037],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw278,sw1,sw99,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10022,10000],[10021,10000,10081],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10003],[10005],[10014,10006],[10016,10059],[10055,10034,10021],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw130,sw0,sw1,sw99,sw3,sw4,sw112],[[10021,10000,10081],[10030,10001,10069],[10021,0,10003],[10021,10055,10034],[10021,10006,10083],[10036,10016,10037],[10008,10001,10020],[10022,10000],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10019,10001],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10005],[10014,10006],[10016,10045,10111],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw136,sw0,sw1,sw99,sw2,sw4,sw112],[[10024,10000,10060],[10019,10001,10061],[10034,0,10005],[10021,10055,10034],[10034,10006,10062],[10016,10036,10038],[10008,10001,10020],[10022,10000],[10021,10000,10081],[10000,10006,10009],[10016,10028,10029],[10019,10001],[10030,10001,10069],[10001,10012,10006],[10001,10016,10033],[10003],[10014,10006,10158],[10016,10086,10044],[10021,10006,10083],[10036,10016,10037],[10016,10017,10018]]),
([sw147,sw0,sw1,sw279,sw2,sw3,sw4],[[10016,10028,10029],[10001,10016,10033],[0],[10003,10016,10037],[10016,10036,10038],[10016,10017,10018],[10008,10001,10020],[10000,30000,10059],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10001,10059,10135],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10111],[10044],[10006,10162,10185],[10021,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw1,sw279,sw2,sw148,sw3,sw4,sw112],[[10001,10042],[10002,10003,10031],[10008,10001,10020],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[30000],[28],[30000],[10006,10161],[30000],[10021,10003,10023],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw278,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10024,10005],[10007,10006],[10016,10027],[10019,10001],[10021,10003],[10024,10005],[10007,10006],[10016,10027],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw278,sw1,sw279,sw2,sw3,sw4,sw112],[[10008,10001,10020],[3],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10042],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10045],[10086],[10006,10161],[10059],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw278,sw1,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw130,sw0,sw1,sw279,sw3,sw4,sw112],[[10021,10003,10023],[10002,10003,10031],[0],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10008,10001,10020],[10000,30000,10045],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10045,10141],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10056],[10006,10146,10163],[10111],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw136,sw0,sw1,sw279,sw2,sw4,sw112],[[10024,10005,10026],[10004,10005,10032],[0],[10021,10005,10035],[10005,10006,10015],[10016,10036,10038],[10008,10001,10020],[10000,30000,10086],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10001,10175,10054],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10056],[10006,10161,10158],[10044],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw147,sw0,sw1,sw99,sw116,sw3,sw4],[[10000,10036,10047],[10001,10036,10048],[10049],[10036,10021,10037],[5,10036,10038],[10036,10050,10051],[10008,10001,10020],[10022,10003,10023],[10000,10068,10059],[10024,10000,10060],[10000,10006,10009],[10002,10003,10031],[10001,10059,10135],[10019,10001,10061],[10001,10012,10006],[10003,10059,10111],[10035],[10003,10006,10013],[10021,10059],[10006,10162,10185],[10034,10006,10062]]),
([sw147,sw0,sw1,sw99,sw2,sw117,sw4],[[10016,10028,10029],[10001,10016,10033],[10043],[6,10016,10037],[10016,10034,10038],[10016,10017,10018],[10008,10001,10020],[10022,10005,10026],[10021,10000,10081],[10000,10034,10059],[10000,10006,10009],[10004,10005,10032],[10030,10001,10069],[10001,10059,10135],[10001,10012,10006],[10035],[10005,10059,10044],[10005,10006,10015],[10021,10059,10034],[10021,10006,10083],[10006,10162,10185]]),
([sw280,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10034,10005],[10014,10006],[10016,10027,30000],[10019,10001],[10021,10003],[10024,10005,10060],[10007,10006,10082],[10016,10022,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw147,sw0,sw1,sw116,sw2,sw3,sw4],[[10000,10036,10047],[10001,10036,10048],[10036,0,10016],[10003,10049,10036],[10005,10036,10038],[10036,10050,10051],[10008,10001,10020],[10000,10025,10059],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10001,10059,10135],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10111],[10005,10059,10044],[10006,10162,10185],[10034,10005,10035],[10003,10006,10013],[10005,10006,10015]]),
([sw147,sw0,sw1,sw2,sw117,sw3,sw4],[[10016,10028,10029],[10001,10016,10033],[10003,10016,10037],[10016,0,10036],[10016,10043,10005],[10016,10017,10018],[10008,10001,10020],[10021,10003,10023],[10000,10022,10059],[10025,10005,10026],[10000,10006,10009],[10002,10003,10031],[10001,10059,10135],[10004,10005,10032],[10001,10012,10006],[10003,10059,10111],[10021,10005,10035],[10003,10006,10013],[10044],[10006,10162,10185],[10005,10006,10015]]),
([sw0,sw1,sw99,sw116,sw2,sw117,sw4],[[10008,10001,10020],[10022,10005,10026],[10016,10028,10029],[10022,10000],[10000,10038,10096],[10000,10006,10009],[10004,10005,10032],[10001,10016,10033],[10030,10001],[10001,10038,10103],[10001,10012,10006],[10016,10043,10005],[10035],[10038,2,10005],[10005,10006,10015],[10037],[10038,5,10016],[10016,10017,10018],[10038,10080,5],[10007,10006],[10038,10101,10107]]),
([sw0,sw1,sw99,sw116,sw151,sw4,sw112],[[10008,10001,10020],[10022,10003,10023],[10000,10025,10055],[10024,10000,10060],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10001,10019],[10024,10001,10061],[10001,10012,10006],[10001,10036,10048],[10003,10086,10055],[10035],[10003,10006,10013],[10003,10049,10036],[10021],[10006,10201,10014],[10108],[10034,10006,10062],[5,10036,10038],[10036,10050,10051]]),
([sw136,sw0,sw1,sw99,sw116,sw4,sw112],[[10024,10000,10060],[10019,10001,10061],[10034,10003,10035],[10055],[10034,10006,10062],[5,10036,10038],[10008,10001,10020],[10022,10003,10023],[10000,10068,10021],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10001,10021,10069],[10001,10012,10006],[10001,10036,10048],[10003,10086,10021],[10003,10006,10013],[10003,10049,10036],[10006,10014,10083],[10037],[10036,10050,10051]]),
([sw0,sw1,sw99,sw116,sw117,sw3,sw4],[[10008,10001,10020],[10022,10003,10023],[10037,10100,10095],[10000,10036,10047],[10025,10000],[10000,10006,10009],[10002,10003,10031],[10001,10037,10102],[10001,10036,10048],[10019,10001],[10001,10012,10006],[10037,2,10003],[10003,10049,10036],[10035],[10003,10006,10013],[10037,5,10036],[10037,10108,6],[10037,10105,10106],[10038],[10036,10050,10051],[10014,10006]]),
([sw0,sw1,sw99,sw116,sw117,sw4],[[10019,10008,10001,10000,10020],[30000,10022,10035,10000,10072],[10037,10000,10110,10025,10100,10095],[10101,10000,10038,10022,10096],[10007,10000,10006,10008,10009],[10074,10019,10035,10001,10075],[10105,10001,10037,10019,10102],[10101,10001,10038,10030,10103],[10006,10001,10011,10010,10012],[10037,10035,6,2,10043],[10038,10035,5,2,10049],[10014,10035,10006,10074,10076],[10038,10037,5,6,10055],[10006,10037,10014,10105,10106],[10006,10038,10007,10101,10107]]),
([sw0,sw1,sw99,sw3,sw281,sw4,sw112],[[10008,10001,10020],[10022,10000],[10024,10000,10060],[10021,10000,10068],[10000,10006,10009],[10037,10100,10095],[10019,10001],[10019,10001,10061],[10069,10001,10021],[10001,10012,10006],[10001,10037,10102],[10056],[10003],[10014,10006],[10037,10059],[10021,10034,10055],[10034,10006,10062],[10037,10108,10059],[10083,10006,10014],[10037,10059,10036],[10037,10105,10106]]),
([sw0,sw1,sw99,sw117,sw158,sw4,sw112],[[10008,10001,10020],[10022,10005,10026],[10000,10077,10055],[10021,10000,10081],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10202,10079],[10099,10001,10069],[10001,10012,10006],[10001,10016,10033],[10005,10045,10055],[10035],[10005,10006,10015],[10016,10043,10005],[10034],[10006,10007,10201],[10080],[10021,10006,10083],[6,10016,10037],[10016,10017,10018]]),
([sw130,sw0,sw1,sw99,sw117,sw4,sw112],[[10021,10000,10081],[10030,10001,10069],[10021,10005,10035],[10055],[10021,10006,10083],[6,10016,10037],[10008,10001,10020],[10022,10005,10026],[10000,10034,10060],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10034,10061],[10001,10012,10006],[10001,10016,10033],[10005,10045,10056],[10005,10006,10015],[10016,10043,10005],[10006,10007,10062],[10038],[10016,10017,10018]]),
([sw0,sw1,sw99,sw2,sw282,sw4,sw112],[[10008,10001,10020],[10022,10000],[10021,10000,10081],[10060,10000,10034],[10000,10006,10009],[10000,10038,10096],[10019,10001],[10030,10001,10069],[10061,10001,10034],[10001,10012,10006],[10001,10038,10103],[10056],[10005],[10014,10006,10158],[10038,10043,10059],[10034,10021,10055],[10021,10006,10083],[10038,10080,10059],[10062,10006,10007],[10038,10059,10016],[10038,10101,10107]]),
([sw283,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,5],[10001,10019],[10003,10021],[10005,10034,10024],[10006,10007],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10035],[10003,10006,10013],[10003,10027,10110],[10005,10006,10015],[10005,10036,10038],[10027,10017,10018]]),
([sw252,sw61,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[10003,5,30000],[10005,6,30000],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10003],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw283,sw61,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10019],[10003,10021],[10005,10024],[10006,10007],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10003],[10003,10006,10013],[10003,10027,10036],[10005,10006,10015],[10005,10036,10027],[10027,10017,10018]]),
([sw284,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10034,10005,10024],[10014,10006],[10016,10027,5],[10019,10001],[10021,10003],[10024,10005,10060],[10007,10006,10082],[10016,10022,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw252,sw0,sw1,sw2,sw3,sw141,sw4],[[10022],[10001,10057],[10003,5,30000],[10005,6,30000],[10027],[10006,10014],[10008,10001,10020],[10045,10003,10023],[10086,10005,10026],[10028,10016,10000],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10016,10033],[10001,10012,10006],[10055,10005,10035],[10003,10016,10037],[10003,10006,10013],[10016,10043,10044],[10005,10006,10015],[10016,10065,10066]]),
([sw0,sw1,sw2,sw3,sw141,sw285,sw4],[[10019,10001],[10022,10003,10045],[10025,10005,10022],[10028,10022,10027],[10000],[10007,10006,10082],[10002,10003,10031],[10004,10005,10032],[10001,10027,10067],[9,10001,10],[10001,10012,10006],[10055,10005,10035],[10003,10027,10110],[55,10003,5],[10003,10006,10013],[10005,10036,10038],[55,10005,6],[10005,10006,10015],[10016],[10027,10017,10018],[13,10006,16]]),
([sw284,sw0,sw1,sw2,sw3,sw141,sw4],[[10000],[10019,10001],[10045,10003],[10086,10005],[10027],[10014,10006],[10019,10001],[10022,10003,10045],[10025,10005,10022],[10016,10022,10029],[10007,10006,10082],[10002,10003,10031],[10004,10005,10032],[10001,10016,10033],[10001,10012,10006],[10055,10005,10035],[10003,10016,10037],[10003,10006,10013],[10016,10043,10044],[10005,10006,10015],[10016,10065,10066]]),
([sw286,sw0,sw1,sw2,sw3,sw141,sw4],[[10022],[10001,10019],[10003,10045],[10005,10086],[10016],[10006,10007],[10008,10001,10020],[10045,10003,10023],[10086,10005,10026],[10000,10027,10029],[10000,10006,10009],[10002,10003,10031],[10004,10005,10032],[10001,10027,10067],[10001,10012,10006],[10055,10005,10035],[10003,10027,10110],[10003,10006,10013],[10005,10036,10038],[10005,10006,10015],[10027,10017,10018]]),
([sw287,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10003,10021],[10005,10024],[10006,10014],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10035],[10003,10006,10013],[10003,10021,10036],[10005,10006,10015],[10005,10036,10038],[10036,10151,10152]]),
([sw171,sw0,sw1,sw2,sw117,sw4,sw112],[[10026],[10004,10005,10032],[10021,10035,10005],[10005,10034,10024],[10005,10006,10015],[10016,2,10005],[10019,10001],[10021,10035],[10024,10034],[10007,10006,10082],[10016,10028,10029],[10074,10035,10075],[10001,10034,10061],[10001,10012,10006],[10001,10016,10033],[10035,10055,10056],[10035,10006,10076],[10035,10016,10037],[10006,10007,10062],[10038],[10016,10017,10018]]),
([sw288,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10034,10005],[10007,10006],[10016,10027],[10019,10001],[10021,10003],[10024,10005,10060],[10007,10006],[10016,10027],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10017,10018]]),
([sw0,sw1,sw116,sw2,sw3,sw289,sw4],[[10008,10001,10020],[10016,10028,10029],[10022,10003,10023],[10024,10005,10026],[10000,10036,10047],[10000,10006,10009],[10001,10016,10033],[10002,10003,10031],[10004,10005,10032],[10001,10036,10048],[10001,10012,10006],[10037],[10016,10043,10005],[10016,0,10036],[10016,10017,10018],[10034,10005,10035],[10003,10049,10036],[10003,10006,10013],[10005,10036,10038],[10005,10006,10015],[10036,10050,10051]]),
([sw101,sw136,sw0,sw1,sw2,sw4,sw112],[[10005],[10000,10025],[10001,10019],[10021],[10006,10158,10014],[10044,10016,10036],[10024,10000,10060],[10019,10001,10061],[10056,10003,10035],[10034,10006,10062],[10016,10036,10038],[10008,10001,10020],[10056,10003,10023],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10104],[10016,10017,10018]]),
([sw101,sw0,sw1,sw116,sw2,sw117,sw4],[[10026,10005,10025],[10032,10005,10004],[10005,10016,10043],[50],[10086],[10015,10006,10005],[10008,10001,10020],[10016,10028,10029],[10022,10035,10072],[10000,10038,10096],[10000,10006,10009],[10001,10016,10033],[10074,10035,10075],[10001,10038,10103],[10001,10012,10006],[10045],[10038,5,10016],[10016,10017,10018],[10035,10049,10038],[10035,10006,10076],[10038,10101,10107]]),
([sw290,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10019],[10003,10021],[10005,10024,10034],[10006,10007],[10016],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10035],[10003,10006,10013],[10003,10027,10110],[10005,10006,10015],[10005,10024,10027],[10027,10017,10018]]),
([sw208,sw0,sw1,sw116,sw3,sw4,sw112],[[10023],[10002,10003,10031],[10003,10058,10021],[10034,10035,10003],[10003,10006,10013],[10003,2,10036],[10019,10001],[10021,10058],[10024,10035,10060],[10007,10006],[10050,10036,10047],[10001,10021,10069],[10074,10035,10075],[10001,10012,10006],[10001,10036,10048],[10035,10055,10021],[10006,10014,10083],[10037],[10035,10006,10076],[10035,10036,10101],[10036,10050,10051]]),
([sw291,sw0,sw1,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[10024,10005,10034],[10014,10006],[10016,10027,10036],[10019,10001],[10021,10003],[10024,10005],[10007,10006,10082],[10016,10036,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw0,sw1,sw2,sw292,sw117,sw3,sw4],[[10008,10001,10020],[10021,10003,10023],[10016,10028,10029],[10000,10036,10047],[10025,10005,10026],[10000,10006,10009],[10002,10003,10031],[10001,10016,10033],[10001,10036,10048],[10004,10005,10032],[10001,10012,10006],[10003,10016,10037],[10003,10049,10036],[10021,10005,10035],[10003,10006,10013],[10016,0,10036],[10016,10043,10005],[10016,10017,10018],[10038],[10036,10050,10051],[10005,10006,10015]]),
([sw102,sw0,sw1,sw116,sw117,sw3,sw4],[[10023,10003,10022],[10031,10003,10002],[10045],[10003,10036,10049],[50],[10013,10006,10003],[10008,10001,10020],[10037,10100,10095],[10000,10036,10047],[10025,10035,10072],[10000,10006,10009],[10001,10037,10102],[10001,10036,10048],[10074,10035,10075],[10001,10012,10006],[10037,5,10036],[10037,10043,10035],[10037,10105,10106],[10086],[10036,10050,10051],[10035,10006,10076]]),
([sw130,sw102,sw0,sw1,sw3,sw4,sw112],[[10003],[10021,10000,10081],[10030,10001,10069],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10000,10022],[10001,10141,10030],[10034],[10006,10007],[10016,10111,10036],[10008,10001,10020],[10056,10005,10026],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10036,10104],[10016,10017,10018]]),
([sw0,sw1,sw116,sw2,sw119,sw4,sw112],[[10008,10001,10020],[10000,30000],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,10086],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw175,sw0,sw1,sw116,sw2,sw4,sw112],[[10024,10005,10026],[10004,10005,10032],[10005,10086],[10034,10005,10035],[10005,10006,10015],[10005,10036,10038],[10008,10001,10020],[10000,10025],[10022,10003,10023],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10001,10012,10006],[10001,10036,10048],[10021],[10006,10014],[10016],[10003,10006,10013],[10049,10036,10003],[10036,10050,10051]]),
([sw176,sw1,sw2,sw149,sw3,sw4,sw112],[[10001,10084,10085],[10058],[30000],[10005,30000,10025],[10006,10014,10082],[10027],[10002,10003,10031],[10008,10001,10020],[10004,10005,10032],[10001,10012,10006],[10001,10028,10194],[10022,10003,10023],[10068,10005,10035],[10003,10006,10013],[10003,10028,10100],[10024,10005,10026],[10000,10006,10009],[10000,10028,10016],[10005,10006,10015],[10005,10036,10038],[10028,10204,10205]]),
([sw120,sw293,sw1,sw2,sw3,sw4,sw112],[[30000],[10008,10001,10020],[10081,10003,10023],[10024,10005,10026],[10000,10006,10009],[10029,10027,10047],[10001,10019],[10021],[10005,10086,10025],[10006,10082,10161],[10016],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10029,10094],[10081,10005,10035],[10003,10006,10013],[10003,10029,10095],[10005,10006,10015],[10029,10036,10038],[10029,10097,10098]]),
([sw0,sw1,sw2,sw294,sw3,sw4,sw112],[[10019,10001],[10021,10003],[10000,28,10025],[10025,10005,10026],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10001,10042],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10016,10059],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw1,sw116,sw2,sw148,sw3,sw4,sw112],[[10001,10019],[10002,10003,10031],[10008,10001,10020],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10000,10025],[10005,30000],[10006,10014],[10016],[10022,10003,10023],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw278,sw1,sw116,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,10025],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,10086],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw279,sw2,sw151,sw4,sw112],[[10008,10001,10020],[10000,30000,10086],[10055,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10175,10054],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10045],[30000],[10006,10161,10158],[10059],[10034,10005,10035],[10003,10006,10013],[10003,10043,10108],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw153,sw1,sw116,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,10025],[10022,10003,10023],[10024,10000,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021],[10024,10086],[10006,10014],[10016],[10024,10003,10086],[10003,10006,10013],[10049,10036,10003],[10014,10006,10062],[30000,10036,10101],[10036,10050,10051]]),
([sw295,sw1,sw116,sw2,sw3,sw4,sw112],[[10020,10001,10008],[10000,10025],[10023,10003,10022],[10026,10000,10024],[10009,10006,10000],[10047,10036,10000],[10001,10019],[10002,10003,10031],[10041,10026,10071],[10001,10012,10006],[10001,10036,10048],[10081],[10026,10086],[10006,10014],[10029],[10060,10026,10072],[10003,10006,10013],[10049,10036,10003],[10026,10006,10073],[10026,10036,10096],[10036,10050,10051]]),
([sw0,sw1,sw116,sw2,sw117,sw151,sw4],[[10008,10001,10020],[10000,10171,10043],[10022,10003,10023],[10000,10036,10047],[30000,10005,10026],[10000,10006,10009],[10001,10043,10207],[10002,10003,10031],[10001,10036,10048],[10004,10005,10032],[10001,10012,10006],[10108],[10036,10086,10043],[10016],[10006,10208,10209],[10003,10049,10036],[2,10005,10035],[10003,10006,10013],[10038],[10036,10050,10051],[10005,10006,10015]]),
([sw0,sw1,sw116,sw2,sw3,sw296,sw112],[[10008,10001,10020],[10000,10025],[10022,10003,10023],[10025,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10019,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,10086],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw297,sw136,sw0,sw1,sw2,sw4,sw112],[[30000],[10000,10025],[10001,10019],[10021],[10006,10158,10014],[10016],[10024,10005,10026],[10004,10005,10032],[10056,10005,10035],[10005,10006,10015],[10044,10036,10038],[10008,10001,10020],[10056,10003,10023],[10000,10006,10009],[10044,10134,10206],[10002,10003,10031],[10001,10012,10006],[10001,10044,10118],[10003,10006,10013],[10003,10044,10104],[10044,10159,10160]]),
([sw136,sw0,sw1,sw116,sw2,sw117,sw4],[[10025,10005,10026],[10004,10005,10032],[10043],[2,10005,10035],[10005,10036,10038],[10005,10006,10015],[10008,10001,10020],[10016,10028,10029],[10022,10003,10023],[10000,10036,10047],[10000,10006,10009],[10001,10016,10033],[10002,10003,10031],[10001,10036,10048],[10001,10012,10006],[10037],[10016,10086,10044],[10016,10017,10018],[10003,10049,10036],[10003,10006,10013],[10036,10050,10051]]),
([sw298,sw0,sw1,sw2,sw3,sw4,sw112],[[10025],[10001,10057],[10003,10058],[10005,10024,27],[10006,10014],[10016,10027],[10008,10001,10020],[10021,10003,10023],[10024,10000,10026],[10000,10006,10009],[10016,10027],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw136,sw0,sw1,sw2,sw107,sw4,sw112],[[10025,10005,10026],[10019,10005,10032],[10021,10005,10035],[10005,1,10004],[10005,10210,10014],[10016,10036,10038],[10008,10001,10020],[10021,10003,10023],[10000,10008],[10000,10008],[10016,10028,10029],[10002,10003,10031],[10001,56,10086],[10001,10148,10178],[10001,10016,10033],[10003,10002],[10003,10002],[10003,10016,10037],[10006],[10016,10050,10159],[10016,10017,10018]]),
([sw110,sw136,sw0,sw1,sw2,sw4,sw112],[[10004],[10000,10025],[10001,10010],[10003,10181,10099],[10014],[10016,10159,10017],[10025,10005,10026],[10019,10005,10032],[10021,10005,10035],[10005,10006,10015],[10016,10036,10038],[10008,10001,10020],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10003,10006,10013],[10003,10016,10037],[10016,10017,10160]]),
([sw0,sw1,sw2,sw3,sw299,sw4,sw112],[[10008,10001,10020],[10022,10003,10023],[10025,10005,10026],[10000,10008],[10000,10008],[10000,10036,10047],[10002,10003,10031],[10019,10005,10032],[10001,10019],[10001,10148,10178],[10001,10036,10048],[10034,10005,10035],[10003,10002],[10003,10002],[10003,10049,10036],[10005,10086,10004],[10005,10210,10158],[10005,10036,10038],[6,10014,10006],[10036,10050,10016],[10036,10050]]),
([sw300,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10021],[10005,10086,1],[10006,10014],[10016],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10034,10005,10035],[10003,10006,10013],[10003,10049,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw2,sw301,sw3,sw4,sw112],[[10008,10001,10020],[10022,10003,10023],[10000,10025],[10025,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10001,10019],[10019,10005,10032],[10001,10012,10006],[10001,10036,10048],[10003,10099,10021],[10034,10005,10035],[10003,10006,10013],[10003,10017,10036],[10005,10004,10086],[10006,10014],[10036,10017,10016],[10005,10006,10015],[10005,10036,10038],[10036,10017,10051]]),
([sw0,sw1,sw302,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,3,30000],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,1,10086],[10006,10014,10161],[10016],[10034,10005,10035],[10003,10006,10013],[10003,10017,10036],[10005,10006,10015],[10005,10036,10038],[10036,10017,10018]]),
([sw0,sw1,sw303,sw116,sw3,sw4,sw112],[[10008,10001,10020],[10022,10003,10023],[10000,10099,10184],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10002,10003,10031],[10001,10019],[10019,10005,10032],[10001,10012,10006],[10001,10036,10048],[10003,2,10021],[10034,10005,10035],[10003,10006,10013],[10003,10049,10036],[10005,10180,10099],[10006,10161,10083],[10016],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw116,sw2,sw3,sw304,sw4],[[10008,10001,10020],[10000,10017,10097],[10022,10003,10023],[10025,10005,10026],[10000,10036,10047],[10000,10006,10009],[10001,10064,10183],[10002,10003,10031],[10004,10005,10032],[10001,10036,10048],[10001,10012,10006],[10105],[10005,10211,10017],[10036,5,10016],[10006,10017,10018],[10034,10005,10035],[10003,10049,10036],[10003,10006,10013],[10005,10036,10038],[10005,10006,10015],[10036,10050,10051]]),
([sw0,sw1,sw116,sw117,sw3,sw158,sw4],[[10008,10001,10020],[10016,10028,10029],[10000,10143,10123],[10025,10005,10026],[30000,10003,10023],[10000,10006,10009],[10001,10016,10033],[10001,10213,10212],[10004,10005,10032],[10002,10003,10031],[10001,10012,10006],[10016,10045,10059],[10016,10043,10005],[10037],[10016,10017,10018],[10080],[10036],[10006,10049,10214],[2,10005,10035],[10005,10006,10015],[10003,10006,10013]]),
([sw130,sw0,sw1,sw116,sw117,sw3,sw4],[[10022,10003,10023],[10002,10003,10031],[10003,10016,10037],[10049],[2,10005,10035],[10003,10006,10013],[10008,10001,10020],[10016,10028,10029],[10000,10036,10047],[10025,10005,10026],[10000,10006,10009],[10001,10016,10033],[10001,10036,10048],[10004,10005,10032],[10001,10012,10006],[10016,10045,10111],[10016,10043,10005],[10016,10017,10018],[10038],[10036,10050,10051],[10005,10006,10015]]),
([sw305,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10025,10022],[10001,10030],[10003,10045],[10034],[10006,10007],[10016,10059,10036],[10019,10001],[10021,10003],[10025,10005,10026],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10059,10005],[10016,10017,10018]]),
([sw306,sw0,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[10003,10058],[10005,10024,10034],[10006,10014],[10016,10027],[10008,10001,10020],[10021,10003,10023],[10024,10000,10026],[10000,10006,10009],[10016,10027],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10062],[10016,10043,10038],[10016,10017,10018]]),
([sw0,sw1,sw2,sw3,sw307,sw4,sw112],[[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10022],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10030],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10021,7],[10003,10006,10013],[10003,10016,10037],[10005,10034],[10005,10006,10015],[10016,10043,10044],[10006,10007],[10036],[10016,10017,10018]]),
([sw0,sw1,sw308,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10022,10000],[10021,10000,10081],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10019,10001],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10003],[10034,10005],[10014,10006],[10016,10036,10162],[10021,10005,10056],[10021,10006,10083],[10036,10162,10037],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw309,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10003,10021,10099],[10005,10034],[10006,10007,10014],[10036],[10008,10001,10020],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10185]]),
([sw310,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,10000],[10019,10001],[10003],[10034,10005],[10007,10006,10014],[10016,10036,10017],[10008,10001,10020],[10021,10000,10081],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10056],[10021,10006,10007],[10036,10017,10037],[10005,10006,10015],[10005,10036,10038],[10036,10017,10018]]),
([sw0,sw1,sw134,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10000,30000],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10059],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw212,sw0,sw1,sw117,sw3,sw4,sw112],[[10021,10003,10023],[10002,10003,10031],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10008,10001,10020],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw178,sw1,sw2,sw3,sw156,sw4,sw112],[[10001,10030,10119],[10003,30000,10022],[10034],[30000],[10006,10120,10121],[10036],[10002,10003,10031],[10004,10005,10032],[10008,10001,10020],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10003,10023],[10003,10006,10013],[10003,10016,10037],[10025,10005,10026],[10005,10006,10015],[10016,10043,10005],[10000,10006,10009],[10016,10028,10029],[10016,10017,10018]]),
([sw128,sw311,sw1,sw2,sw3,sw4,sw112],[[30000],[10008,10001,10020],[10021,10003,10023],[10060,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10119,10042],[10003,10045,10022],[10024],[10006,10007],[10059],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10047,10016,10037],[10005,10006,10015],[10016,10047,10096],[10016,10017,10018]]),
([sw0,sw1,sw312,sw2,sw3,sw4,sw112],[[10019,10001],[10000,28,10022],[10022,10003,10023],[10024,10005,10060],[10007,10006],[10016,10027],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021],[10005,10086],[10006,10161],[10027,10016],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw1,sw2,sw148,sw117,sw3,sw4,sw112],[[10002,10003,10031],[10008,10001,10020],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10003,10023],[10003,30000],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw278,sw1,sw2,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10021,10003,10023],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw1,sw279,sw3,sw158,sw4,sw112],[[10008,10001,10020],[10000,30000,10045],[10055,10005,10026],[10021,10003,10023],[10000,10006,10009],[10016,10028,10029],[10001,10045,10141],[10004,10005,10032],[10002,10003,10031],[10001,10012,10006],[10001,10016,10033],[10086],[30000],[10006,10146,10163],[10059],[10021,10005,10035],[10005,10006,10015],[10016,10043,10005],[10003,10006,10013],[10003,10016,10037],[10016,10017,10018]]),
([sw155,sw1,sw2,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10021,10000,10023],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10045],[10021,10005,10045],[10021,10006,10070],[30000,10016,10037],[10024],[10006,10007],[10059],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw313,sw1,sw2,sw117,sw3,sw4,sw112],[[10020,10001,10008],[10023,10000,10021],[10000,10022],[10026,10005,10025],[10009,10006,10000],[10029,10016,10028],[10040,10023,10128],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10023,10045],[10081,10005,10072],[10023,10006,10129],[10023,10016,10095],[10060],[10006,10007],[10047],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw314,sw2,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10022,10000,10040],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10001,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10002,10045],[10099,10005,10074],[10007,10006,10013],[10002,10016,10105],[10024],[10006,10007],[10059],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw130,sw315,sw0,sw1,sw3,sw4,sw112],[[30000],[10021,10003,10023],[10002,10003,10031],[10021,10005,10035],[10003,10006,10013],[10111,10016,10037],[10000,10022],[10001,10141,10030],[10034],[10006,10007],[10036],[10008,10001,10020],[10056,10005,10026],[10000,10006,10009],[10016,10028,10029],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10005,10006,10015],[10016,10111,10104],[10016,10017,10018]]),
([sw316,sw0,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10030],[10003,10021,29],[10005,10034],[10006,10150],[10016,10036],[10008,10001,10020],[10021,10000,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10017,10018]]),
([sw317,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,10022,10025],[10001,10019],[10021],[10005,10086],[10006,10014],[10036,10016,10027],[10019,10001],[10022,10003,10023],[10024,10005,10060],[10007,10006,10082],[10016,10036,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10036],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw318,sw0,sw1,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[10003,10021,10058],[10005,10034],[10006,10014],[10016,10036,10027],[10008,10001,10020],[10021,10000,10023],[10024,10005,10026],[10000,10006,10009],[10016,10028,10036],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x0 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x1 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x2 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x3 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x4 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x5 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x6 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x7 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x8 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x9 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x10 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x11 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x12 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x13 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x14 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x15 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x16 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x17 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x18 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x19 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (19*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x20 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (20*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x21 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (21*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x22 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (22*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x23 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (23*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x24 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (24*16)).take 16) = true := by decide +kernel
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := levelStep stop_B stop_W stop_I5 (chunks 16 stop_D6 25 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C6x0
  · exact stop_C6x1
  · exact stop_C6x2
  · exact stop_C6x3
  · exact stop_C6x4
  · exact stop_C6x5
  · exact stop_C6x6
  · exact stop_C6x7
  · exact stop_C6x8
  · exact stop_C6x9
  · exact stop_C6x10
  · exact stop_C6x11
  · exact stop_C6x12
  · exact stop_C6x13
  · exact stop_C6x14
  · exact stop_C6x15
  · exact stop_C6x16
  · exact stop_C6x17
  · exact stop_C6x18
  · exact stop_C6x19
  · exact stop_C6x20
  · exact stop_C6x21
  · exact stop_C6x22
  · exact stop_C6x23
  · exact stop_C6x24
  ))
noncomputable def stop_D7 : List StD := [
([sw14,sw0,sw1,sw2,sw3,sw112],[[7,10000,10007,10008,10006,10009],[4,10001,10006,10010,10011,10012],[7,10003,10007,10002,10006,10013],[7,10005,10014,10004,10006,10015],[7,10016,10006,10017,10014,10018],[4,10019,10008,10001,10000,10020],[8,10021,10022,10003,10000,10023],[8,10024,10025,10005,10000,10026],[8,10016,10000,10027,10022,10028,10029],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10017,10001,10016,10019,10033],[9,10034,10021,10005,10003,10035],[9,10036,10003,10016,10021,10037],[13,10016,10005,10036,10034,10038]]),
([sw9,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000],[10001],[10002,10003],[4,17],[10004,10005],[10006,21,13],[10016,10027],[10039,10019,10008],[10021,10003,10040],[10008,3,30000],[10025,10005,10041],[10007,10006,10009],[10016,10027],[10002,10003],[10019,10042],[10004,10005],[10006,10012,10019],[10017,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw162,sw1,sw2,sw3,sw4,sw112],[[3,10025,0,10008,10000],[10019,10008,10001,3,4,10020],[10021,9,10003,10008,10040,3],[10046,10025,3,10008],[10007,11,10006,10008,10009,3],[10016,10008,10027,10025,10028,10029],[10019,4,10001,0],[10021,9,10003,5],[3,10005],[10014,7,10006,1],[10016,30000,10036,2],[10002,10030,10003,10001,10031],[4,10019,10046,10001],[10006,10001,10011,10010],[10017,10001,10016,10019,10033],[10046,10021,9,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,11,10006,10046,10052,10],[10016,30000,10036,10046,10,10044],[10016,10006,10017,10014,10018]]),
([sw0,sw319,sw1,sw2,sw3,sw4,sw112],[[2,10000,0,10025,10022],[3,10008,10001,10000,10020],[10021,9,10003,10000,10023,3],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,3,10025,10028],[10001,4,10057,0,10019],[10003,9,10058,5],[10005,30000,10034,6],[10006,7,10014,1],[3,10027],[10002,10030,10003,10001,10031],[10004,10057,10005,10001,10032],[10006,10001,10011,11,4],[4,10001,10016,10057,10033],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10063,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10059,10034,10043,10044],[10016,10006,10064,10014,10065,10066]]),
([sw12,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000],[10019],[10003,10021],[3,30000],[10005,6,30000],[10006,10011],[10027,10016],[10008,10001,10020],[10021,10003,10040],[10008,3,30000],[10025,10005,10041],[10007,10006,10009],[10016,10027],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10011,10006],[10001,10016,10067],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw115,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[6],[30000],[10019,10001],[30000],[10005],[10014,10006],[10016,25,30000],[10025],[10019,10001],[10058],[30000,10034],[10007,10006],[10016,10027],[10019,10001],[10068,10021,10022],[10024,10034,10060],[10007,10006],[10016,10027],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw115,sw0,sw1,sw2,sw3,sw4,sw112],[[30000,10000],[10019,4,10001,0],[30000,10003],[30000,10005],[10014,7,10006,1],[10016,30000,2],[10019,10025,10001,10022],[10021,10022,10058,10025,10068,10081],[10024,10025,10034,10022,10060],[10007,10022,10006,10025,10082],[10016,30000,10027,10022,10028,10029],[10099,10030,10021,10001,10069],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10021,10086,10045,10055,10056],[10007,10021,10006,10099,10083],[10036,30000,10016,10021,10037],[10014,10034,10006,10024,10062],[10016,30000,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw75,sw0,sw1,sw2,sw3,sw165,sw4,sw112],[[10000],[10019,10001],[10003],[30000,6,10005],[30000],[10007,10006],[10016,10027],[10019,10001],[10068,10021,10022],[30000,10005,10022],[5,10022,3],[10007,10006],[10016,10027],[10030,10001,10069],[10004,10005,10032],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10005,10045],[10021,10045],[10021,10006,10070],[10036,10016,10037],[10034],[10005,10006,10015],[10016,10036,10005],[11,10006,16],[10016,10027],[10016,10017,10018]]),
([sw172,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[30000],[30000],[10001,10057],[30000],[10005],[10006,10014],[10016,10027],[10000],[10019,10001],[10003],[10034,6,30000],[10007,10006],[10016,10027],[10019,10001],[10068,10021,10022],[10024,10034,10060],[10007,10006],[10016,10027],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw166,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[6],[5,10022,3],[10001,10030],[10021,10045],[10034],[10006,10007],[10016,10036],[10025],[10019,10001],[10058],[30000,10005],[10007,10006],[10016,10027],[10019,10001],[10068,10021,10022],[30000,10005,10022],[10007,10006],[10016,10027],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10045],[10021,10006,10070],[10036,10016,10037],[10005,10006,10015],[10016,10036,10005],[10016,10017,10018]]),
([sw166,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,5,10000,10022,3],[10001,4,10030,0],[10021,3,10003,10045,5],[30000,10034],[10006,7,10007,1],[10016,30000,10036,2],[10019,10025,10001,10022],[10021,10022,10058,10025,10068,10081],[30000,10025,10005,10022,10026],[10007,10022,10006,10025,10082],[10016,30000,10027,10022,10028,10029],[10099,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[30000,10021,10005,10045,10035],[10007,10021,10006,10099,10083],[10036,30000,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,27],[10016,10006,10017,10014,10018]]),
([sw176,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[2],[30000],[10001,10057],[30000],[10005,30000],[10006,10014],[10027],[10000],[10019,10001],[10003],[10034,10005],[10007,10006],[25,10016,30000],[10019,10001],[10068,10021,10022],[10024,10005,10060],[10007,10006],[10016,10036,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10036,10016,10037],[10005,10006,10015],[10016,10036,10038],[10016,10065,10066]]),
([sw176,sw0,sw1,sw2,sw3,sw4,sw112],[[30000,30,10025],[10001,4,10057,0],[30000,31,10058],[10005,30000,6],[10006,7,10014,1],[30000,25,10027],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,30000,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10036,10022,10028,10047],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10064,10014,10065,10066]]),
([sw118,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[2],[5,10022,3],[10001,10019],[3,10021,5],[10005,10034],[10006,10007],[10016],[10000],[10019,10001],[10003],[10034,10005],[10007,10006],[30000,10027,25],[10019,10001],[10068,10021,10022],[10024,10005,10060],[10007,10006],[30000,10027,10022],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10056],[10021,10006,10070],[30000,10027,10021],[10005,10006,10015],[10005,10034,10027],[10027,10017,10018]]),
([sw118,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,5,10022,2],[10001,4,10019,0],[10003,3,10021,2],[10005,30000,10034,6],[10006,7,10007,1],[30000,25,10016],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,30000,10005,10000,10026],[10007,10000,10006,10008,10009],[30000,10000,10027,10022,25,10029],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10027,10019,10067],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[30000,10003,10027,10021,25,10110],[10014,10005,10006,10004,10015],[10027,10005,25,10034,30000],[10027,10006,10017,10014,10018]]),
([sw75,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[30000,5,6],[10025],[10019,10001],[10003],[10024,6,30000],[10007,10006],[10016,10027],[10022],[10019,10001],[10021,5,30000],[10005],[10014,10006],[10016,10036],[10019,10001],[10068,10021,3],[10112,10024,3],[10007,10006],[10016,10027],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw75,sw79,sw1,sw2,sw3,sw4,sw112],[[10022,10025,5,6,10000],[10019,10025,10001,10],[3,10003],[10024,10025,30000,6],[10007,11,10006,10025,10082],[10016,30000,10027,10025,10028,10029],[10019,8,10001,10022],[10021,10022,30000,5],[3,10005],[10014,10022,10006,16],[10016,30000,10036,10022,10047],[8,10030,10021,10001,10069],[10024,10019,10046,10001],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10021,10086,10045,10055,10056],[10007,10021,10006,10130,10070],[10036,30000,10016,10021,10037],[10014,11,10006,10024,10062],[10016,30000,10036,10024,10044],[10016,10006,10017,10014,10018]]),
([sw81,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[6,5,30000],[30000],[10001,10057],[10021,5,30000],[10005],[10006,10014],[10016,10027],[10000],[10019,10001],[10003],[10024,6,30000],[10007,10006],[10016,10027],[10019,10001],[3,10021,10022],[10024,10022,10060],[10007,10006],[10016,10027],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw82,sw75,sw1,sw2,sw3,sw4,sw112],[[3,30000,10000],[10001,3,10042,10022,10119,8],[10021,10022,10045,5,3],[3,30000,10024],[10006,10022,10007,11,3],[10016,3,10059,10022,10047,30000],[10019,10025,10001,8],[3,10003],[10060,10025,10005,6,10026],[10007,11,10006,10025,10082],[10016,30000,10027,10025,10028,10029],[8,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10060,10021,10005,10045],[10007,10021,10006,10130,10070],[10036,30000,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10060,10096],[10016,10006,10017,10014,10018]]),
([sw75,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[25,2,5],[10000],[10019,10001],[10003],[10034,10005],[10007,10006],[10016,2,30000],[10022],[10001,10057],[10021,5,30000],[10005,10034],[10006,10014],[10027],[10019,10001],[3,10021],[10024,10005],[10007,10006],[10136,10016,3],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10050,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw75,sw169,sw1,sw2,sw3,sw4,sw112],[[10022,10000,5,2],[10019,10008,10001,10000,10020],[3,10023],[10034,30000,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,25,2,10028,30000],[10001,8,10057,10022],[10021,10022,30000,5,10068],[10005,30000,10034,10022,10060],[10006,10022,10014,16],[3,10027],[8,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10034,10021,10005,10045,10056],[10007,10021,10006,10130,10070],[10050,25,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10059,10034,10043,10044],[10016,10006,10064,10014,10065,10066]]),
([sw170,sw75,sw1,sw2,sw3,sw4,sw112],[[3,30000,10025],[10001,3,10019,10022,8],[3,10022,10021,5,10068],[10005,3,10024,10022,10060,30000],[10006,10022,10007,11,3],[3,25,10016],[10019,10008,10001,10000,10020],[3,10023],[10034,30000,10005,10000,10026],[10007,10000,10006,10008,10009],[10047,10000,10027,2,10029],[8,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10027,10019,10067],[10034,10021,10005,10045,10056],[10007,10021,10006,10130,10070],[10047,25,10027,10021],[10014,10005,10006,10004,10015],[10027,10005,10047,10034,10096],[10027,10006,10017,10014,10018]]),
([sw75,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[30000,3,6],[10058],[10034,6,30000],[10007,10006],[10016,10027],[10019,10001],[10022,3,30000],[10068,10021,10022],[10024,10034,10060],[10007,10006],[10016,10027],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10045],[10005],[10014,10006],[10016,10059],[10055,10034,10021],[10021,10006,10070],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw101,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[6,3,30000],[10022,3,30000],[10001,10019],[10021],[10005],[10006,10014],[10036,10016],[10000],[10019,10001],[10003],[10034,6,30000],[10007,10006],[10016,10027],[10019,10001],[5,10045,10022],[10024,10034,10060],[10007,10006],[10016,10027],[10030,10001,10141],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10045,10056],[10007,10006],[10036,10016,10111],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw75,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[25,2,3],[10003],[10034,10005],[10007,10006],[10036,2,30000],[10019,10001],[10022,3,30000],[5,10022],[10024,10005,10060],[10007,10006],[10050,10036,10047],[10001,10019],[10030,10001],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,10086],[10006,10014],[10016],[10034,10005],[10007,10006],[10049,10036,5],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw75,sw0,sw1,sw116,sw3,sw4,sw112],[[5,10023],[10019,10002,10001,10003,10031],[10021,10003,3,2],[10034,30000,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,25,2,30000],[10019,9,10001,10022],[10021,10022,3,30000,10068],[10024,30000,10005,10022,10060],[10007,10022,10006,16],[10050,25,10036,10022,10047],[8,10001,10021,10019,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10036,10019,10048],[10005,10021,10086,10045,10055],[10006,10021,10014,10130],[5,10037],[10014,10005,10006,10004,10015],[30000,10005,10036,10034,25,10038],[10036,10006,10050,10014,10051]]),
([sw124,sw75,sw0,sw1,sw3,sw4,sw112],[[5,30000,10058],[5,10021,10022,3,10068],[10001,5,10030,10021,10069,8],[10005,10021,10034,10045,10056],[10006,10021,10007,10130,10070],[5,25,10036],[5,10023],[10019,10002,10001,10003,10031],[10034,30000,10005,10003,10035],[10007,10003,10006,10002,10013],[10037,10003,10027,2,10110],[10019,9,10001,10022],[10024,30000,10005,10022,10060],[10007,10022,10006,16],[10037,25,10027,10022,10100],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10037,10019,10102],[10014,10005,10006,10004,10015],[10037,10005,10111,10034,10108,10104],[10037,10006,10147,10014,10126,10127]]),
([sw75,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000],[10019,10001],[10003],[30000],[30000,10005,6],[10007,10006],[10016,10027],[10019,10001],[10068,10021,10022],[30000,10022,3],[30000,10005,10022],[10007,10006],[10016,10027],[10030,10001,10069],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10045],[10021,10005,10045],[10021,10006,10070],[30000,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw123,sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[6,30000],[10022,3,30000],[10001,10019],[10045,10021],[10034],[10006,10014],[10016],[10000],[10019,10001],[10003],[30000,10005,6],[10007,10006],[10036,2,30000],[10019,10001],[10068,10021,10022],[30000,10005,10022],[10007,10006],[10059,10036,10047],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10045],[10021,10006,10070],[10036,10059,10111],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw129,sw2,sw3,sw4,sw112],[[3,10019,10008,10001,10000,10020],[3,5,10068,10003,10000],[3,10024,10025,10005,10000,10026],[3,10007,10000,10006,10008,10009],[3,10016,10000,10027,10025,10028,10029],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10006,10001,10010,10148],[4,10017,10001,10016,10019,10033],[5,10034,10058,10005,10003,10035],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10058,10110],[11,10014,10005,10006,10004,10015],[30000,10016,10005,32,10036,10034,10038],[11,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw190,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,5,10003,10000,3],[3,10025,10000,10022],[10024,10025,3,10000],[10007,10000,10006,10008,10009],[10016,10000,10027,10025,10028,10029],[10002,10030,10003,10001,10031],[4,10019,0,10001],[10024,10019,10046,10001],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[5,10021,10003],[10024,10021,5,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[3,10005],[10014,7,10006,1],[10016,30000,10036,2],[10014,11,10006,10024,10062],[10016,30000,10036,10024],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw192,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[3,5,10068,10003,10000,10023],[2,10000,3,10025,10022],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10050,10000,3,10025,10136],[10002,10030,10003,10001,10031],[4,10001,0,10019],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10063,10019,10153],[2,10003,5,10058,10021],[10034,10058,10005,10003,10035],[10007,10003,10006,10002,10013],[10050,10003,5,10058,10049],[10005,30000,10034,6],[10006,7,10014,1],[3,10016],[10014,10005,10006,10004,10015],[30000,10005,10050,10034,33,10101],[11,10006,10050,10014,10051]]),
([sw0,sw1,sw2,sw76,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10068,10000,10003],[10022],[10000,3,30000],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[30000,10001,10],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021],[10003,5,30000],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[30000,3],[30000,10005,6],[10007,10006],[30000,10016,2],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw123,sw0,sw1,sw2,sw76,sw3,sw4,sw112],[[10000,10025],[10001,10019],[10003,10058],[6,3,30000],[10034],[10006,10014],[10016],[10008,10001,10020],[10068,10000,10003],[10022],[10025,10005,10026],[10000,10006,10009],[10000,10036,10059],[10002,10003,10031],[30000,10001,10],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10058,10005,10035],[10003,10006,10013],[10003,10059,10036],[30000,10005,6],[10007,10006],[10050,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[5,3,10000],[10019,4,10001,0],[3,10003],[10034,30000,10005,6],[10007,7,10006,1],[10016,25,10027,2],[10019,8,10001,10022,3],[3,10068,10021,5,10022],[10024,30000,10005,10022,10060,3],[10007,10022,10006,3,11],[10016,25,10027,10022,3],[8,10030,10021,10001,5,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10021,10005,10045,10056],[10007,10021,10006,10130,10070],[10036,25,10016,10021,10037,5],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw132,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,5,10058,10000,10023],[30000,10025,10022,3,10000],[30000,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10025,10028,10029],[10099,10030,10021,10001,10069],[4,10019,0,10001],[10155,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[5,10021,3,10045,10003],[10034,10021,5,10045],[10007,10021,10006,10099,10083],[10036,30000,10016,10021,10037,5],[5,10005],[10014,7,10006,1],[10016,30000,10059,2],[10014,10034,10006,10155,10154],[10016,30000,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw197,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,5,10003,10000,10023],[25,10000,2,10025,10022,30],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[30000,10000,10036,10025,30,10047],[10002,10030,10003,10001,10031],[4,10001,0,10019],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10151,10001,10036,10019,10048],[2,10003,3,10021],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,5,10021],[10005,30000,10024,6],[10006,7,10014,1],[5,10016],[10014,10005,10006,10004,10015],[30000,10005,10036,10034,30,10038],[10036,10006,10151,10014,10152]]),
([sw77,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[5,6,30000],[30000],[10001,10030],[10003],[10024,6,30000],[10006,10150],[10016,10036],[10000],[10019,10001],[10021,5,30000],[10005],[10014,10006],[10016,10036],[10019,10001],[10021,10025,10081],[3,10024,10025],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw81,sw77,sw0,sw1,sw2,sw3,sw4,sw112],[[5,30000,6],[10025],[10001,10057],[10021,5,30000],[10005],[10006,10014],[10016,10027],[10022],[10001,10030],[10003],[10024,6,30000],[10006,10150],[10016,10036],[10008,10001,10020],[10021,10000,10023],[10024,10000,10026],[10000,10006,10009],[10016,10027],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10070],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw77,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[5,2,25],[25],[10001,10030],[10003],[10005,10034],[10006,10150],[10016,2,30000],[10025],[10001,10057],[10021,5,30000],[10005,10034],[10006,10014],[10027],[10008,10001,10020],[10021,10000,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10056],[10021,10006,10070],[10050,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw77,sw0,sw1,sw116,sw3,sw4,sw112],[[5,25,10022],[10001,10002,10031,10030,10003],[5,33,10058],[10005,5,10035,10034,10003,30000],[10006,10003,10013,10150,10002],[10050,10003,10036,2],[10019,10040,10001,10023,10128],[10021,10023,3,10025],[10024,10025,10005,10023,10072],[10007,10023,10006,10040,10129],[10050,10023,10036,10025],[8,10001,10021,10019,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10036,10019,10048],[10005,10021,10086,10045,10055],[10006,10021,10014,10130],[5,10037],[10014,10005,10006,10004,10015],[30000,10005,10036,10034,30,10038],[10036,10006,10050,10014,10051]]),
([sw77,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10022],[10001,10030],[10003],[5,30000],[10005,6,30000],[10006,10150],[10016,2,30000],[10008,10001,10020],[10021,10000,10023],[10000,3,30000],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10045],[10021,10005,10045],[10021,10006,10070],[30000,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw123,sw77,sw0,sw1,sw2,sw3,sw4,sw112],[[5,30000,6],[10000,10025],[10001,10019],[10045,10021],[10034],[10006,10014],[10016],[10022],[10001,10030],[10003],[10005,6,30000],[10006,10150],[10059,10036],[10008,10001,10020],[10021,10000,10023],[10025,10005,10026],[10000,10006,10009],[10000,10036,10059],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021,10005,10045],[10021,10006,10070],[10036,10059,10111],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw24,sw1,sw2,sw3,sw4,sw112],[[3,10025,10022,10000],[10019,10025,10001,10022],[10021,10022,10003,10025,10023],[10086,10025,3,10022],[10007,10022,10006,10025,10082],[10016,30000,10027,10022,10028,3,10029],[10019,4,10001,0],[10021,30000,10003,5],[3,10005],[10014,7,10006,1],[10016,30000,10036,2],[10002,10030,10003,10001,10031],[10086,10019,8,10001],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[30000,10021,10086,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,11,10006,10086,10158],[10016,30000,10036,10086,10044],[10016,10006,10017,10014,10018]]),
([sw0,sw203,sw1,sw2,sw3,sw4,sw112],[[2,10000,3,10022],[10019,10008,10001,10000,10020],[3,10022,10003,10000,10023],[10024,30000,10005,10000,10026,3],[10007,10000,10006,10008,10009],[10016,10000,3,10022,10028],[10001,4,10057,0],[10003,25,10058,2,10021,31],[10005,30000,10034,6],[10006,7,10014,1],[3,10027],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10162,10001,10016,10019,10033],[10034,10058,10005,10003,10035],[10007,10003,10006,10002,10013],[30000,10003,10016,10058,31,10037],[10014,10005,10006,10004,10015],[10016,10005,10059,10034,10043,10044],[10016,10006,10064,10014,10065,10066]]),
([sw78,sw79,sw1,sw2,sw3,sw4,sw112],[[3,30000,10000],[10001,10025,10019,8,3],[3,30000,10021],[10024,10025,10086,6,3],[10006,3,10161,10025,10082,11],[10027,3,10029,10016,10025,10028,30000],[10019,8,10001,10022],[10081,10022,10003,5,10023],[3,10005],[10014,10022,10006,11],[10016,30000,10036,10022,10047],[10002,10030,10003,10001,10031],[10024,10019,10046,10001],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10081,10086,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10081,10095],[10014,11,10006,10024,10062],[10016,30000,10036,10024,10044],[10016,10006,10017,10014,10018]]),
([sw78,sw169,sw1,sw2,sw3,sw4,sw112],[[3,33,10025],[10001,10008,10020,10019,10000],[3,25,10021],[10005,3,10026,10086,10000,30000],[10006,10000,10009,10161,10008],[10050,10000,10016,2,10028],[10001,8,10057,10022],[10023,10022,10058,5,10081],[10005,30000,10034,10022,10060],[10006,10022,10014,11],[3,10027],[10040,10030,10023,10001,10128],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10034,10058,10005,10023,10072],[10007,10023,10006,10040,10129],[10050,10023,10016,10058],[10014,10005,10006,10004,10015],[10016,10005,10059,10034,10043,10044],[10016,10006,10064,10014,10065,10066]]),
([sw78,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10000],[10001,10019],[3,6,30000],[10021],[10034,6,30000],[10006,10161],[10027,10016],[10019,10001],[10022,3,30000],[10022,10058,10081],[10024,10034,10060],[10007,10006],[10016,10027],[10019,10001],[10030,10001,10109],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10003],[10005],[10014,10006],[10016,10059],[5,10034,10058],[10058,10006,10083],[10036,10016,10110],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw101,sw78,sw0,sw1,sw2,sw3,sw4,sw112],[[3,30000,6],[10022,3,30000],[10001,10019],[10058],[10005],[10006,10014],[10036,10016],[10000],[10001,10019],[10045],[10034,6,30000],[10006,10161],[10027,10016],[10019,10001],[10022,10003,10023],[10024,10034,10060],[10007,10006],[10016,10027],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10003,10035],[10003,10006,10013],[10003,10016,10036],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw78,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000],[10001,10019],[3,2,25],[25],[10005,10086],[10006,10161],[10036,2,30000],[10019,10001],[10022,3,30000],[10022,10003,10023],[10024,10005,10060],[10007,10006],[10050,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10058],[10005,10086],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[5,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw78,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000],[10001,10019],[10021],[3,30000],[10005,6,30000],[10006,10161],[10027,10016],[10019,10001],[10022,10003,10023],[30000,10022,3],[30000,10005,10022],[10007,10006],[10016,10027],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,5,30000],[10058,10005,10035],[10003,10006,10013],[10003,10016,10110],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw123,sw78,sw0,sw1,sw2,sw3,sw4,sw112],[[3,30000,6],[10022,3,30000],[10001,10019],[10003,10058],[10034],[10006,10014],[10016],[10000],[10001,10019],[10021],[10005,6,30000],[10006,10161],[10036,10059],[10019,10001],[10022,10003,10023],[30000,10005,10022],[10007,10006],[10059,10036,10047],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10058,10005,10035],[10003,10006,10013],[10003,10059,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw115,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[5],[30000],[10019,10001],[10003],[30000],[10014,10006],[10016,34,30000],[10022],[10019,10001],[30000,10021],[10034],[10014,10006],[10016,10036],[10019,10001],[10021,10068,10081],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw79,sw0,sw1,sw2,sw29,sw3,sw4,sw112],[[10000],[10019,10001],[30000,5,10003],[30000],[10005],[10014,10006],[10016,10036],[10019,10001],[30000,10003,10025],[6,10025,3],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[8,10001,10],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021],[10024,10003,10086],[10003,10006,10013],[10003,10016,10036],[10024,10086],[10007,10006],[10050,10016],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw209,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[30000],[30000],[10001,10030],[10003],[30000],[10006,10150],[10016,10036],[10000],[10019,10001],[10021,5,30000],[10005],[10014,10006],[10016,10036],[10019,10001],[10021,10068,10081],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10055,10056],[10021,10006,10083],[10036,10016,10037],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw30,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[5],[6,10025,3],[10001,10019],[10021],[10024,10086],[10006,10014],[10036,10016],[10022],[10019,10001],[30000,10003],[10034],[10014,10006],[10016,10036],[10019,10001],[30000,10003,10025],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10024,10003,10086],[10003,10006,10013],[10003,10016,10036],[10014,10006,10062],[10016,10036,10044],[10016,10017,10018]]),
([sw30,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,6,10000,10025,3],[10001,4,10019,0],[30000,10021],[10034,3,10005,10086,5],[10006,7,10014,1],[10036,30000,10016,2],[10019,10025,10001,10022],[30000,10022,10003,10025,10023],[10024,10025,10034,10022,10060],[10007,10022,10006,10025,10082],[10016,30000,10027,10022,10028,10029],[10002,10030,10003,10001,10031],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,30000,10086,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,29],[10014,10034,10006,10024,10062],[10016,30000,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw178,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[2],[30000],[10001,10030],[10003,30000],[30000],[10006,10150],[10036],[10000],[10019,10001],[10021,10003],[10005],[10014,10006],[34,10016,30000],[10019,10001],[10021,10003],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw178,sw0,sw1,sw2,sw3,sw4,sw112],[[30000,36,10022],[10001,4,10030,0],[10003,30000,5],[30000,37,10034],[10006,7,10150,1],[30000,34,10036],[10019,10008,10001,10000,10020],[10021,30000,10003,10000,10023],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10025,10028,10029],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10050,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10059,10024,10043,10044],[10016,10006,10017,10014,10018]]),
([sw125,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[2],[6,10025,3],[10001,10019],[10003,10021],[3,10024,6],[10006,10014],[10016],[10000],[10019,10001],[10021,10003],[10005],[10014,10006],[30000,10036,34],[10019,10001],[10021,10003],[10112,10024,10025],[10007,10006,10082],[30000,10036,10025],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021,10003],[10003,10006,10013],[10003,10021,10036],[10014,10006,10062],[30000,10036,10024],[10036,10151,10152]]),
([sw125,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,6,10025,2,10022],[10001,4,10019,0],[10003,30000,10021,5],[10005,3,10024,2,10034],[10006,7,10014,1],[30000,34,10016],[10019,10008,10001,10000,10020],[10021,30000,10003,10000,10023],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[30000,10000,10036,10025,34,10047],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10151,10001,10036,10019,10048],[10024,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,34,10021,30000],[10014,10005,10006,10004,10015],[30000,10005,10036,10024,34,10038],[10036,10006,10151,10014,10152]]),
([sw79,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[34,2,6],[10000],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,2,30000],[10025],[10001,10057],[10003,10058],[10024,6,30000],[10006,10014],[10027],[10019,10001],[10021,10003],[3,10024],[10007,10006],[10028,10016,3],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10065,10066]]),
([sw79,sw169,sw1,sw2,sw3,sw4,sw112],[[10025,10000,6,2,10022],[10019,10008,10001,10000,10020],[10021,30000,10003,10000,10023],[3,10026],[10014,10000,10006,10008,10009],[10016,10000,34,2,10136,30000],[10001,10025,10057,10,10084,10085],[10003,30000,10058,10025,10068,10081],[10024,10025,30000,6,10112],[10006,11,10014,10025,10082],[3,10029],[10002,10030,10003,10001,10031],[10024,10019,10046,10001],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10024,10021,10086,10003],[10007,10003,10006,10002,10013],[10050,10003,10016,10021,10037],[10014,11,10006,10024,10062],[10016,34,10059,10024,10043,10044],[10016,10006,10064,10014,10065,10066]]),
([sw170,sw79,sw1,sw2,sw3,sw4,sw112],[[3,30000,10022],[10001,10025,10019,8,3],[10003,3,10021,10025,30000],[3,10025,10024,6,10112],[10006,3,10007,10025,10082,11],[3,34,10016],[10019,10008,10001,10000,10020],[10021,30000,10003,10000,10023],[3,10026],[10014,10000,10006,10008,10009],[10029,10000,10036,2,10047],[10002,10030,10003,10001,10031],[10024,10019,10046,10001],[10006,10001,10011,10010,10012],[10097,10001,10029,10019,10094],[10024,10021,10086,10003],[10007,10003,10006,10002,10013],[10036,10003,10029,10021,10095],[10014,11,10006,10024,10062],[10029,34,10036,10024],[10029,10006,10097,10014,10098]]),
([sw79,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[30000,3,5],[10021,5,30000],[10034],[10014,10006],[10016,10036],[10019,10001],[10025,3,30000],[10021,10068,10081],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10003],[10086],[10014,10006],[10016,10059],[10055,10024,10021],[10021,10006,10083],[10036,10016,10037],[10014,10006,10062],[10016,10036],[10016,10017,10018]]),
([sw102,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[5,3,30000],[10025,3,30000],[10001,10030],[10003],[10024],[10006,10007],[10016,10036],[10000],[10019,10001],[10021,5,30000],[10005],[10014,10006],[10016,10036],[10019,10001],[10021,10068,10081],[6,10086,10025],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10086,10056],[10021,10006,10083],[10036,10016,10037],[10014,10006,10158],[10016,10036,10044],[10016,10017,10018]]),
([sw79,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[30000],[30000,10003,5],[10005],[10014,10006],[10050,10036],[10019,10001],[30000,10025,3],[30000,10003,10025],[10112,10024,10025],[10007,10006,10082],[10050,10036],[10001,10019],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021],[10024,10086],[10006,10014],[10016],[10024,10003,10086],[10003,10006,10013],[10049,10036,10003],[10014,10006,10062],[30000,10036,10101],[10036,10050,10051]]),
([sw124,sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[5,30000],[10025,3,30000],[10001,10030],[10021],[10086,10024],[10006,10007],[10036],[10000],[10019,10001],[30000,10003,5],[10005],[10014,10006],[10016,2,30000],[10019,10001],[30000,10003,10025],[10112,10024,10025],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10024,10003,10086],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw79,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[34,2,3],[10005],[10014,10006],[10016,2,30000],[10019,10001],[10021,10003],[10025,3,30000],[6,10025],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10036],[10014,10006],[10043,10016,6],[10016,10017,10018]]),
([sw79,sw0,sw1,sw2,sw117,sw4,sw112],[[6,10026],[10019,10004,10001,10005,10032],[10021,30000,10003,10005,10035],[10024,10005,3,2,10034],[10014,10005,10006,10004,10015],[10016,10005,34,2,30000],[10019,10025,10001,10],[10021,30000,10003,10025],[10024,10025,3,30000,10112],[10007,13,10006,10025,10082],[10016,34,10027,10025,10028,10029],[10002,10030,10003,10001,10031],[10024,10001,10046,10030,10054],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10003,10086,10045,10055,10056],[10007,10003,10006,10002,10013],[30000,10003,10016,10021,34,10037],[10006,11,10007,10024,10062],[6,10044],[10016,10006,10017,10014,10018]]),
([sw123,sw79,sw0,sw1,sw2,sw4,sw112],[[6,30000,10034],[6,10024,10025,3,10112],[10001,10024,10019,10046],[10003,10024,10021,10086],[10006,6,10014,10024,10062,11],[6,34,10016],[6,10026],[10019,10004,10001,10005,10032],[10021,30000,10003,10005,10035],[10014,10005,10006,10004,10015],[10044,10005,10036,2,10038],[10019,10025,10001,10],[10021,30000,10003,10025],[10007,13,10006,10025,10082],[10044,34,10036,10025,10134],[10002,10030,10003,10001,10031],[10006,10001,10011,10010,10012],[10101,10001,10044,10019,10118],[10007,10003,10006,10002,10013],[10036,10003,10044,10021,10104],[10044,10006,10101,10014,10107]]),
([sw0,sw1,sw223,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[3,10022,10000],[10021,10022,3,10000],[10024,6,10005,10000,3],[10007,10000,10006,10008,10009],[10016,10000,10027,10022],[4,10019,0,10001],[8,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[3,10003],[10034,5,10005,6],[10007,7,10006,1],[10016,30000,10027,2],[10034,10021,10005,6],[10007,10021,10006,10130,10070],[10036,30000,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw116,sw2,sw3,sw80,sw4,sw112],[[10008,10001,10020],[10000,3,30000],[10022,10003,10023],[10112,10000,10005],[10025],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021],[10005,6,30000],[30000,3],[10006,10014],[10016],[10034,10005,10035],[30000,10003,5],[10003,10006,10013],[10049,10036,10003],[10024],[10005,10006,10015],[10005,10036,10038],[30000,10006,16],[30000,10036,2],[10036,10050,10051]]),
([sw124,sw0,sw1,sw2,sw3,sw80,sw4,sw112],[[10000,10022],[10001,10030],[10021],[10005,10034],[5,3,30000],[10006,10007],[10036],[10008,10001,10020],[10022,10003,10023],[10112,10000,10005],[10025],[10000,10006,10009],[10016,10027],[10002,10003,10031],[10004,10005,10032],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[30000,10003,5],[10003,10006,10013],[10003,10016,10037],[10024],[10005,10006,10015],[10016,10059,10005],[30000,10006,16],[10016,10027],[10016,10017,10018]]),
([sw0,sw1,sw2,sw3,sw33,sw112],[[3,10019,10008,10001,10000,10020],[3,10021,10022,10003,10000,10023],[3,6,10112,10005,10000,10026],[3,10007,10000,10006,10008,10009],[3,10016,10000,10027,10022,10028,10029],[8,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[7,10006,10001,10011,10012],[8,10017,10001,10016,10019,10033],[6,10034,10021,10005,10003,10035],[7,10007,10003,10006,10002,10013],[30000,10036,10003,39,10016,10021,10037],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw225,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[3,6,10112,10005,10000,10026],[2,10000,3,10022],[10007,10000,10006,10008,10009],[10016,10000,3,10022,10028],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[4,10001,0,10057],[10006,10001,10011,10010,10012],[8,10001,10016,10019,10033],[10034,10021,10005,10003,10035],[30000,10003,5,10058],[10007,10003,10006,10002,10013],[30000,10003,10016,10021,38,10037],[2,10005,6,10034],[10014,10005,10006,10004,10015],[10016,10005,6,10034,10043],[10006,7,10014,1],[3,10027],[10016,10006,10064,10014,10065,10066]]),
([sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[6,3,10000],[10019,4,10001,0],[10021,30000,10003,5],[3,10005],[10014,7,10006,1],[10016,34,10036,2],[10019,10025,10001,3,8],[10021,30000,10003,10025,3],[3,10112,10024,6,10025],[10007,11,10006,10025,10082,3],[10016,34,10027,10025,10028,3,10029],[10002,10030,10003,10001,10031],[10024,10019,10046,10001],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10021,10086,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,11,10006,10024,10062,6],[10016,34,10036,10024,6,10044],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw137,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[30000,10022,3,10000],[30000,10022,10058,10000,10081],[10024,6,10034,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022],[4,10057,0,10001],[10099,10030,10058,10001,10109],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[6,10003],[10034,5,10086,3,10005],[10014,7,10006,1],[10027,30000,10016,2],[10034,10058,10086,6],[10007,10058,10006,10099,10083],[10036,30000,10016,10058,10110],[10014,10034,10006,10024,10062],[10016,30000,10036,10034,10038,6],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw230,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,6,10005,10000,10026],[34,10000,2,10022,36],[10007,10000,10006,10008,10009],[30000,10000,10027,10022,36,10029],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[4,10001,0,10019],[10006,10001,10011,10010,10012],[10017,10001,10027,10019,10067],[10024,10021,10005,10003,10035],[30000,10003,5,10021],[10007,10003,10006,10002,10013],[30000,10003,10027,10021,36,10110],[2,10005,3,10024,10034],[10014,10005,10006,10004,10015],[10027,10005,6,10024],[10006,7,10007,1],[6,10016],[10027,10006,10017,10014,10018]]),
([sw81,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[6,2,34],[34],[10001,10057],[10003,10058],[10005],[10006,10014],[10016,2,30000],[10022],[10001,10057],[10003,10058],[10024,6,30000],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10000,10026],[10000,10006,10009],[10136,10016,10000],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10065,10066]]),
([sw81,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10025],[10001,10057],[6,30000],[10003,5,30000],[10005],[10006,10014],[10036,2,30000],[10008,10001,10020],[10000,3,30000],[10022,10003,10023],[10024,10000,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021],[10024,10086],[10006,10014],[10016],[10024,10003,10086],[10003,10006,10013],[10049,10036,10003],[10014,10006,10062],[30000,10036,10101],[10036,10050,10051]]),
([sw81,sw124,sw0,sw1,sw2,sw3,sw4,sw112],[[5,30000,6],[10025],[10001,10057],[10003,5,30000],[10005],[10006,10014],[10016,10027],[10000,10022],[10001,10030],[10021],[10086,10024],[10006,10007],[10036],[10008,10001,10020],[10022,10003,10023],[10024,10000,10026],[10000,10006,10009],[10016,10027],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10024,10003,10086],[10003,10006,10013],[10003,10016,10037],[10014,10006,10062],[10016,10043,10044],[10016,10017,10018]]),
([sw81,sw0,sw1,sw2,sw117,sw4,sw112],[[6,34,10025],[10001,10004,10032,10057,10005],[10003,6,10035,10058,10005,30000],[6,38,10034],[10006,10005,10015,10014,10004],[10016,10005,10027,2],[10019,10041,10001,10026,10071],[10021,10022,10003,10026,10072],[10024,10026,3,10022,10060],[10007,10026,10006,10041,10073],[10016,10026,10027,10022],[10002,10030,10003,10001,10031],[10024,10001,10046,10030,10054],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10003,10086,10045,10055,10056],[10007,10003,10006,10002,10013],[30000,10003,10016,10021,36,10037],[10006,11,10007,10024,10062],[6,10044],[10016,10006,10017,10014,10018]]),
([sw236,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,3,10025,10000],[10030,4,10001,0],[3,10003],[10034,30000,10005,5],[10007,7,10006,1],[10036,30000,10016,2],[10019,10025,10001,10022],[10045,10022,3,10025],[10024,10025,10005,10022,10026],[10007,10022,10006,10025,10082],[10016,30000,10027,10022,10028,3,10029],[8,10030,10045,10001,10141],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,30000,10005,10045,10056],[10007,10045,10006,11],[10036,30000,10016,10045,10111],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw0,sw180,sw1,sw2,sw3,sw4,sw112],[[2,10000,3,10025,10022],[10019,10008,10001,10000,10020],[10021,30000,10003,10000,10023,3],[3,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10059,10000,3,10025,10136],[10001,4,10019,0],[10003,30000,10021,5],[10005,34,10034,2,37],[10006,7,10014,1],[3,10016],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10059,10019,10135],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10050,10003,10059,10021,10111],[10014,10005,10006,10004,10015],[30000,10005,10059,10034,37,10044],[10059,10006,10050,10014,10051]]),
([sw82,sw169,sw1,sw2,sw3,sw4,sw112],[[3,38,10022],[10001,10008,10020,10042,10000],[10003,3,10023,10045,10000,30000],[3,34,10024],[10006,10000,10009,10007,10008],[10016,10000,10059,2],[10001,10025,10057,8,10084,10085],[10003,30000,10058,10025,10068,10081],[10026,10025,10034,6,10060],[10006,11,10014,10025,10082],[3,10029],[10002,10030,10003,10001,10031],[10041,10019,10026,10001,10071],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10034,10021,10026,10003,10072],[10007,10003,10006,10002,10013],[10050,10003,10016,10021,10037],[10014,10026,10006,10041,10073],[10016,10026,10059,10034],[10016,10006,10064,10014,10065,10066]]),
([sw82,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10000],[10001,10042],[3,5,30000],[10021,5,30000],[10024],[10006,10007],[10016,10059],[10019,10001],[10025,3,30000],[10021,10068,10081],[10025,10034,10060],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10003],[10005],[10014,10006],[10016,10059],[6,10034,10021],[10021,10006,10083],[10036,10016,10037],[10034,10006,10154],[10016,10036,10038],[10016,10017,10018]]),
([sw102,sw82,sw0,sw1,sw2,sw3,sw4,sw112],[[3,30000,5],[10025,3,30000],[10001,10030],[10003],[10034],[10006,10007],[10016,10036],[10000],[10001,10042],[10021,5,30000],[10086],[10006,10007],[10016,10059],[10019,10001],[10021,10068,10081],[10025,10005,10026],[10007,10006,10082],[10016,10028,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10036,10016,10037],[10005,10006,10015],[10016,10036,10005],[10016,10017,10018]]),
([sw82,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000],[10001,10042],[3,30000],[10003,5,30000],[10024],[10006,10007],[10036,10050],[10019,10001],[30000,10025,3],[30000,10003,10025],[10025,10005,10026],[10007,10006,10082],[10050,10036],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,6,30000],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw124,sw82,sw0,sw1,sw2,sw3,sw4,sw112],[[3,30000,5],[10025,3,30000],[10001,10030],[10021],[10005,10034],[10006,10007],[10036],[10000],[10001,10042],[10003,5,30000],[10024],[10006,10007],[10016,10059],[10019,10001],[30000,10003,10025],[10025,10005,10026],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10034,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10059,10005],[10016,10017,10018]]),
([sw82,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000],[10001,10042],[10003,10045],[3,2,34],[34],[10006,10007],[10016,2,30000],[10019,10001],[10021,10003],[10025,3,30000],[10025,10005,10026],[10007,10006,10082],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[6,10016,10005],[10016,10017,10018]]),
([sw36,sw0,sw2,sw3,sw4,sw112],[[4,10008,10019,10000,10001,10020],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10006,10001,10011,10010,10012],[4,10017,10001,10016,10019,10033],[8,10021,10022,10003,10000,10023],[8,10024,10025,10005,10000,10026],[7,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[9,10034,10021,10005,10003,10035],[7,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[7,10014,10005,10006,10004,10015],[13,10016,10005,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw83,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10008],[10001,40,9],[7,19],[10003,10002],[10005,10004],[10006],[10036,10151],[10019,10001,10020],[10000,3,30000],[10022,10003,10023],[10024,10005,10026],[10177,10007,10000],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10178],[10001,10036,10048],[10021],[10005,10086],[10007,10161],[10016],[10034,10005,10035],[10003,10002],[10049,10036,10003],[10005,10004],[10005,10036,10038],[10036,10050,10051]]),
([sw242,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,3,10000,1,10008],[10030,4,10001,0],[3,10003],[10034,13,10005,6],[10007,7,10006,1],[10036,30000,10016,2],[10019,8,10001,10000,10020,3],[10130,10022,3,10000],[10024,13,10005,10000,10026,3],[10007,10000,10006,3,7,10009],[10016,10000,10027,10022,10028,10029],[8,10030,10130,10001],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10130,10005,13],[10007,7,10006,10130,10070],[10036,30000,10016,10130,16],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw0,sw320,sw1,sw2,sw3,sw4,sw112],[[2,10000,1,10022],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,13,10005,10000,10026,3],[3,10000,10006,10008,10009],[10064,10000,3,10022,10182],[10001,4,10019,0],[10003,30000,10021,5],[10005,13,10034,6],[10006,7,10014,1],[3,10016],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,8,10010,7],[10050,10001,10064,10019,10183],[10034,10021,10005,10003,10035],[10150,10003,10006,10002,10013],[10050,10003,10064,10021,10147],[10014,10005,10006,10004,10015],[10064,10005,10050,10034,10101],[7,10006,10064,10014,10066]]),
([sw86,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10008],[10001,10010],[3,30000],[10003,5,30000],[10005,10024],[10007],[10036,10050],[10019,10001,10020],[10000,3,30000],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10010,10006],[10001,10036,10048],[10021],[10005,10086],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10152]]),
([sw176,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[5],[30],[10001,10057],[10058],[10005,30000],[10006,10014],[30000],[10022],[10001,10057],[30000,10003],[10005,10034],[10006,10014],[10036],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw169,sw0,sw1,sw2,sw139,sw3,sw4,sw112],[[10025],[10001,10057],[30000,5,10058],[31],[10005,10034],[10006,10014],[10027],[10008,10001,10020],[30000,10000,10058],[2,10000,3],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10030,10001,10109],[8,10001,17],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003],[10058,10005,10034],[10058,10006,10083],[10050,10016],[10024,10005],[10007,10006],[10050,10016],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw245,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[25],[25],[10001,10030],[10058],[10005,10034],[10006,10150],[30000],[10025],[10001,10057],[10003,5,30000],[10005,10034],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw121,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[5],[2,10000,3],[10057,10001],[10003],[10034,10005],[10014,10006],[10050,10016],[10022],[10001,10057],[30000,10058],[10005,10034],[10006,10014],[10036],[10008,10001,10020],[30000,10000,10058],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10030,10001,10109],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10058,10005,10034],[10058,10006,10083],[10050,10016],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw121,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,2,10000,3],[10057,4,10001,0],[30000,25,10003],[10034,30000,10005,6],[10014,7,10006,1],[10036,3,10027,10016,2],[10019,10008,10001,10000,10020],[30000,10022,10058,10000,10081],[10024,30000,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10036,10022,10028,10047],[10099,10030,10058,10001,10109],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10034,10058,10005,30000],[10007,10058,10006,10099,10083],[10036,31,10016,10058,10110],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10064,10014,10065,10066]]),
([sw178,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[6],[36],[10001,10030],[10003,30000],[10034],[10006,10150],[30000],[10025],[10001,10057],[10003,10058],[30000,10005],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw169,sw0,sw1,sw2,sw3,sw142,sw4,sw112],[[10022],[10001,10057],[10003,10058],[30000,6,10034],[37],[10006,10014],[10036],[10008,10001,10020],[10021,10003,10023],[30000,10000,10034],[2,10000,3],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10019,10001,10061],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10005],[10034,10006,10154],[10016,10059],[11,10006,19],[10016,10059],[10016,10065,10066]]),
([sw248,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[34],[34],[10001,10057],[10003,10058],[10034],[10006,10014],[30000],[10022],[10001,10057],[10003,10058],[10005,6,30000],[10006,10014],[10036],[10008,10001,10020],[10021,10003,10023],[10024,10005,10026],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw135,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[6],[2,10000,3],[10019,10001],[10021,10003],[10005],[10014,10006],[10016,10059],[10025],[10001,10057],[10003,10058],[30000,10034],[10006,10014],[10027],[10008,10001,10020],[10021,10003,10023],[30000,10000,10034],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034,10006,10154],[10016,10059],[10016,10065,10066]]),
([sw135,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,2,10022,10000,3],[10019,4,10001,0],[10021,30000,10003,5],[30000,34,10005],[10014,7,10006,1],[10016,3,10059,2,10036],[10019,10008,10001,10000,10020],[10021,30000,10003,10000,10023],[30000,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10025,10028,10029],[10002,10030,10003,10001,10031],[10155,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10021,30000,10003],[10007,10003,10006,10002,10013],[10050,10003,10016,10021,10037],[10014,10034,10006,10155,10154],[10016,37,10059,10034,10038],[10016,10006,10017,10014,10018]]),
([sw169,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[30000],[10021,10058],[10024,10034],[10006,10014],[10027],[10008,10001,10020],[30000,10000,3],[10021,10000,10058],[10024,10000,10034],[10000,10006,10009],[10028,10016,10000],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10003],[10005],[10014,10006],[10016,10059],[10055,10034,10021],[10021,10006,10083],[10050,10016,10037],[10034,10006,10062],[10016,10059],[10016,10065,10066]]),
([sw169,sw0,sw1,sw2,sw3,sw100,sw4,sw112],[[10022],[10001,10057],[10003,5,30000],[10005,6,30000],[30000,5],[10006,10014],[10027],[10008,10001,10020],[10045,10003,10023],[10086,10005,10026],[30000,10000,3],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10004,10005,10032],[8,10001,17],[10001,10012,10006],[10001,10016,10033],[10055,10003,10005],[10021],[10003,10006,10013],[10003,10016,10111],[10034],[10005,10006,10015],[10016,10043,10044],[11,10006,19],[30000,10016,2],[10016,10065,10066]]),
([sw101,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[6,30000],[10000,3,30000],[10001,10019],[10021],[10005],[10006,10014],[10059,10016],[10022],[10001,10057],[10003,5,30000],[10024,10034],[10006,10014],[10027],[10008,10001,10020],[10045,10003,10023],[10024,10000,10034],[10000,10006,10009],[10028,10016,10000],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10034,10003,10035],[10003,10006,10013],[10003,10016,10111],[10034,10006,10062],[10016,10059],[10016,10065,10066]]),
([sw102,sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[5,30000],[10000,3,30000],[10001,10030],[10003],[10034],[10006,10007],[10016,10050],[10022],[10001,10057],[10021,10058],[10005,6,30000],[10006,10014],[10027],[10008,10001,10020],[10021,10000,10058],[10086,10005,10026],[10000,10006,10009],[10028,10016,10000],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,10005,10035],[10021,10006,10083],[10050,10016,10037],[10005,10006,10015],[10016,10043,10044],[10016,10065,10066]]),
([sw215,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,3,10000,2],[10019,4,10001,0],[3,10003],[10034,30000,10005,6],[10007,7,10006,1],[10036,25,10016,10027,2],[10019,10008,10001,10000,10020],[10021,10022,3,10000],[10024,30000,10005,10000,10026,3],[10007,10000,10006,10008,10009],[10050,10000,10027,10022,10029],[8,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10027,10019,10067],[10034,10021,10005,10045,10056],[10007,10021,10006,10130,10070],[10036,25,10027,10021,10037],[10014,10005,10006,10004,10015],[10027,10005,10036,10034,10038],[10027,10006,10017,10014,10018]]),
([sw182,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,3,10000,2,10022],[10019,4,10001,0],[10021,30000,10003,5],[3,10005],[10014,7,10006,1],[10016,34,10036,2],[10019,10008,10001,10000,10020],[10021,30000,10003,10000,10023,3],[10024,10025,3,10000],[10007,10000,10006,10008,10009],[10016,10000,10027,10025,10028,10029],[10002,10030,10003,10001,10031],[10024,10019,10046,10001],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10021,10086,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,11,10006,10024,10062],[10016,34,10036,10024,10044],[10016,10006,10017,10014,10018]]),
([sw170,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10022],[10001,10019],[3,30000],[10058,10021],[10034,10024],[10006,10007],[10016],[10008,10001,10020],[30000,10000,3],[10021,10000,10058],[10024,10000,10034],[10000,10006,10009],[10000,10027,10029],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10027,10067],[10003],[10005],[10014,10006],[10027,2,30000],[10055,10034,10021],[10021,10006,10083],[10036,10027,10110],[10034,10006,10062],[10027,10036,10038],[10027,10017,10018]]),
([sw170,sw0,sw1,sw2,sw3,sw100,sw4,sw112],[[10022],[10001,10019],[10003,10045],[10005,10086],[3,5,30000],[10006,10007],[10016],[10008,10001,10020],[10045,10003,10023],[10086,10005,10026],[30000,10000,3],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10004,10005,10032],[8,10001,17],[10001,10012,10006],[10001,10027,10067],[10055,10003,10005],[10021],[10003,10006,10013],[10003,10027,10036],[10034],[10005,10006,10015],[10005,10036,10027],[11,10006,19],[30000,10027,2],[10027,10017,10018]]),
([sw101,sw170,sw0,sw1,sw2,sw3,sw4,sw112],[[3,30000,6],[10000,3,30000],[10001,10019],[10021],[10005],[10006,10014],[10036,10027],[10022],[10001,10019],[10003,10045],[10034,10024],[10006,10007],[10016],[10008,10001,10020],[10045,10003,10023],[10024,10000,10034],[10000,10006,10009],[10000,10027,10029],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10027,10067],[10034,10003,10035],[10003,10006,10013],[10003,10027,10036],[10034,10006,10062],[10027,10036,10038],[10027,10017,10018]]),
([sw102,sw170,sw0,sw1,sw2,sw3,sw4,sw112],[[3,30000,5],[10000,3,30000],[10001,10030],[10003],[10034],[10006,10007],[10027,10036],[10022],[10001,10019],[10058,10021],[10005,10086],[10006,10007],[10016],[10008,10001,10020],[10021,10000,10058],[10086,10005,10026],[10000,10006,10009],[10000,10027,10029],[10030,10001,10069],[10004,10005,10032],[10001,10012,10006],[10001,10027,10067],[10021,10005,10035],[10021,10006,10083],[10036,10027,10110],[10005,10006,10015],[10005,10036,10027],[10027,10017,10018]]),
([sw42,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,8,10008,3],[10019,4,10001,10030,0],[10021,0,10003,10002,5],[4,10004],[10014,7,10006,1],[10016,30000,10036,2],[10019,10008,10057,10000],[10021,10022,10002,10000,10040],[8,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,10030,10021,10019,10186,10069],[4,10019,10005,10030,10032],[10006,10019,10011,10010,10012],[10017,4,10016,10019,10033,10],[9,10021,10005,10002,10035],[10007,10021,10006,10002,10013],[10036,10002,10016,10021,10037],[10014,10005,10006,10187,10188],[10016,10005,10036,10,44,10044],[10016,10006,10017,10014,10018]]),
([sw44,sw0,sw1,sw2,sw3,sw112],[[7,10000,10007,10008,10006,10009],[4,10001,10006,7,10011,10012],[7,10003,10007,10002,10006,10013],[7,10005,10014,10004,10006,10015],[7,10016,10006,10017,10014,10018],[4,10019,10008,10001,10000,10020],[8,10021,10022,10003,10000,10023],[8,10024,10025,10005,10000,10026],[8,10016,10000,10027,10022,10028,10029],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10017,10001,10016,10019,10033],[9,10034,10021,10005,10003,10035],[9,10036,10003,10016,10021,10037],[13,10016,10005,10036,10034,10038]]),
([sw321,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,8,10022,3],[10001,4,10030,0,10019],[10003,0,10099,2,10021],[10005,30000,10034,6],[10006,7,10014,1],[4,10036],[4,10008,10001,10000,8,10020],[8,10022,10003,10000,10023],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,10030,10003,10001,10031],[10004,4,10005,10001,10032,45],[10006,10001,10011,14,10012,4],[4,10001,10016,10030,10033],[10034,10099,10005,10003,10035],[10007,10003,10006,10002,10013],[9,10003,10016,10099,10037],[10014,10005,10006,10004,10015],[10016,10005,10059,10034,10043,10044],[10016,10006,10064,10014,10065,10066]]),
([sw0,sw87,sw1,sw2,sw117,sw3,sw4,sw112],[[10008,10000],[10008,10000],[10022,10000,10040],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001],[10003],[4,30000],[10004,10005],[10006,21,13],[10017,10016],[10186,10002,10030],[4,10030,0],[10004,10005],[10006,10012,10189],[10017,10016],[10002,5,30000],[10099,10005,10074],[10007,10006,10013],[10002,10016,10105],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw1,sw2,sw271,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,10022,10002,10000,10040],[8,10022,3,10000],[10046,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,4,10021,10001,10031,5],[4,10019,0,10001],[4,10019,10034,10001,10061],[10006,10001,10011,10010],[10017,10001,10016,10019,10033],[5,10021,0,10002,10003],[10034,10021,5,10002],[10007,10021,10006,10002,10013],[10036,10002,10016,10021,10037],[4,10005],[10014,7,10006,1],[10016,30000,10059,2],[10014,10034,10006,10046,10052],[10016,30000,10036,10034,10038,10],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw273,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[8,10022,10003,10000,5,10023],[8,10000,3,10025],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10063,10000,10036,10022,10047],[10002,4,10003,10001,10031,5],[4,10001,0,10019],[10004,10019,10005,10001,10032],[10006,10001,10011,10010],[4,10001,10036,10019,10048],[2,10003,0,10099,10021],[10034,10099,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,5,10099,10190],[10005,30000,10024,6],[10006,7,10014,1],[4,10016],[10014,10005,10006,10004,10015],[30000,10005,10036,10034,48,10038],[10036,10006,10063,10014,10192]]),
([sw89,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000,10022],[10030],[10003],[4,30000],[10005,6,30000],[10006,10011],[10016,2,30000],[10008,10001,10020],[10022,10000,10040],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10001,10031],[10001,10042],[10004,10005,10032],[10001,10011,10006],[10001,10016,10033],[10002,5,30000],[10099,10005,10074],[10007,10006,10013],[10002,10016,10105],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw47,sw1,sw2,sw3,sw4,sw112],[[3,10042,10008,10001,10000,10020],[3,10045,10022,10003,10000,10023],[3,10024,10025,10026,10000],[3,10007,10000,10006,10008,10009],[3,10059,10000,10016,10022,10047],[4,10002,10030,10003,10001,10031],[4,10004,10084,10026,10001,10032],[4,10006,10001,10011,10,10012],[4,10017,10001,10016,10084,10194],[6,10060,10021,10026,10003,10072],[9,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[6,10014,10026,10006,10004,10015],[6,10016,10026,10036,10060,10096],[11,10016,10006,10017,10014,10018]]),
([sw48,sw1,sw2,sw3,sw4,sw112],[[4,10019,10008,10001,10000,10020],[8,10021,10022,10003,10000,10023],[6,10024,10025,10004,10000,10026],[8,10007,10000,10006,10008,10009],[8,10016,10000,10036,10022,10047],[4,10002,10030,10003,10001,10031],[4,10004,10019,10046,10001,10032],[4,10006,10001,10011,10010,10012],[4,10017,10001,10016,10019,10033],[6,10024,10021,10004,10003,10074],[9,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[6,10014,13,10006,10004,10015],[6,10016,10004,10036,10024,10044],[13,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw50,sw112],[[4,10019,10008,10001,10000,10020],[8,10021,10022,10003,10000,10023],[6,10024,10025,10005,10000,10026],[7,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10006,10001,10011,7,10012],[4,10017,10001,10016,10019,10033],[6,10034,10021,10005,10003,10035],[7,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw322,sw4,sw112],[[10042,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,10025,10005,10000,10026],[8,10000,3,10022],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,10030,10003,10001,10031],[10004,4,10005,10001,10032,6],[4,10001,0,10030,10019],[10006,10001,10011,10,10012,4],[4,10001,10016,10030,10033],[10024,10021,10005,10003,10035],[9,10003,5,10045],[10007,10003,10006,10002,10013],[9,10003,10016,10021,10037],[2,10005,0,10024,10034],[10014,10005,10006,10004,10015],[10016,10005,6,10024,10043],[10006,7,10014,1],[4,10036],[10016,10006,10064,10014,10065,10066]]),
([sw323,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,8,10000,3],[10019,2,10001,0],[10021,9,10003,5],[4,10005],[10014,7,10006,1],[10016,0,10050,2,10036],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10046,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,4,10003,10001,10031,9],[4,10019,10034,10001,10061],[10006,10001,10011,10010],[10017,10001,10016,10019,10033],[10034,10021,9,10003],[10007,10003,10006,10002,10013],[10050,10003,10016,10021,10037],[10014,10034,10006,10046,10052],[10016,49,10050,10034,10038,10],[10016,10006,10017,10014,10018]]),
([sw115,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[3],[30000],[30000],[10014,10006],[10016,50,30000],[10019,10001],[30000,10022],[10021,10068,10081],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10045],[10086],[10014,10006],[10016,10059],[10055,10034,10021],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw0,sw1,sw99,sw2,sw275,sw3,sw4,sw112],[[10008,10001,10020],[30000,10000,3],[10021,10000,10058],[10022],[10024,10000,10034],[10000,10006,10009],[10016,10027],[10019,10001],[10030,10001,10069],[10019,10001],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10003],[30000],[10005],[10014,10006],[10016,10059],[10021,10058],[10055,10034,10021],[10021,10006,10083],[10036,10016,10037],[10024,10034],[10007,10006],[10016,10027],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw146,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10022],[10001,10057],[3],[10021,10058],[10024,10034],[10006,10014],[10016,10027],[10008,10001,10020],[30000,10000],[10021,10000,10058],[10024,10000,10034],[10000,10006,10009],[10016,10027],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10045],[10086],[10014,10006],[10016,10059],[10055,10034,10021],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw146,sw0,sw1,sw2,sw3,sw4,sw112],[[30000,10022],[10001,4,10057,0],[10021,6,10003,10058,3],[10024,5,10005,10034,3],[10006,7,10014,1],[10016,30000,10027,2],[10019,10008,10001,10000,10020],[10021,30000,10058,10000,10023],[10024,30000,10034,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,28],[10099,10030,10021,10001,10069],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10021,10086,10045,10055,10056],[10007,10021,10006,10099,10083],[10036,30000,10016,10021,10037],[10014,10034,10006,10024,10062],[10016,30000,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw276,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10000],[10001,10042],[30000],[30000],[30000],[10006,10161],[10016,10059],[10019,10001],[10022,3,30000],[10021,10068,10081],[10024,10034,10060],[10007,10006,10082],[10016,10028,10029],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[10003],[10005],[10014,10006],[10016,10059],[10055,10034,10021],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw0,sw1,sw279,sw99,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,30000],[10022,10000],[10021,10000,10081],[10024,10000,10060],[10000,10006,10009],[10016,10028,10029],[10001,10042],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10016,10033],[2],[30000],[30000],[10006,10161],[10059],[10003],[10005],[10014,10006],[50,10016,30000],[10055,10034,10021],[10021,10006,10083],[10036,10016,10037],[10034,10006,10062],[10016,10036,10038],[10016,10017,10018]]),
([sw0,sw1,sw279,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[30000,10000,3],[10021,10022,10003,10000,10023],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[4,10001,0,10042],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[30000,52,10045],[30000,53,10086],[10006,7,10161,1],[30000,50,10059],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw147,sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10000,10022],[10001,10019],[2],[6,10021,5],[5,10034,6],[10006,10014],[10016],[10008,10001,10020],[10022,10000],[10021,10000,10081],[10024,10000,10060],[10000,10006,10009],[10000,10022,10059],[10019,10001],[10030,10001,10069],[10019,10001,10061],[10001,10012,10006],[10001,10059,10135],[10003],[10005],[10014,10006],[30000,10059,50],[10055,10034,10021],[10021,10006,10083],[30000,10059,10021],[10034,10006,10062],[30000,10059,10034],[10006,10162,10185]]),
([sw147,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,30000,10022,3],[10001,4,10019,0],[10003,6,10021,2],[10005,5,10034,2],[10006,7,10014,1],[30000,50,10016],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10059,10000,50,10022,30000],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10162,10001,10059,10019,10135],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[30000,10003,10059,10021,50,10111],[10014,10005,10006,10004,10015],[30000,10005,10059,10034,50,10044],[10059,10006,10162,10014,10185]]),
([sw0,sw1,sw99,sw116,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10022,10000],[10000,10025],[10022,10000],[10024,10000,10060],[10000,10006,10009],[10000,10036,10047],[10019,10001],[10001,10019],[10030,10001],[10019,10001,10061],[10001,10012,10006],[10001,10036,10048],[50,2,6],[10003],[10005],[10014,10006],[10036,2,30000],[10021],[10034,6,30000],[10006,10014],[10016],[5,10034],[10007,10006],[5,10036],[10034,10006,10062],[30000,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw99,sw116,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[30000,10022,10003,10000,10023],[10021,10000,10058,10025,10068],[10024,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10050,10000,10036,10022,10047],[10002,10019,10003,10001,10031],[10099,10001,10021,10019,10069],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10050,10001,10036,10019,10048],[10021,10003,6,2],[5,10035],[10014,10003,10006,10002,10013],[10036,10003,50,2,10049,30000],[10034,10021,30000,6,10055],[10006,10021,10014,10099,10083],[5,10037],[10014,10034,10006,10024,10062],[30000,50,10036,10034,10038],[10036,10006,10050,10014,10051]]),
([sw124,sw0,sw1,sw99,sw3,sw4,sw112],[[10000,10021,10022,10058,10081],[10001,10099,10030,10021,10069],[5,30000,10045],[5,10021,10034,6,10055],[10006,10021,10007,10099,10083],[5,50,10036],[10019,10008,10001,10000,10020],[30000,10022,10003,10000,10023],[10024,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10037,10000,10110,10022,10100,10095],[10002,10019,10003,10001,10031],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10105,10001,10037,10019,10102],[5,10035],[10014,10003,10006,10002,10013],[10037,10003,10059,2,10111],[10014,10034,10006,10024,10062],[10037,50,10059,10034,10108],[10037,10006,10105,10014,10106]]),
([sw0,sw1,sw99,sw2,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10022,10000],[10021,10000,10081],[10000,10022],[10025,10000],[10000,10006,10009],[10016,10028,10029],[10019,10001],[10030,10001,10069],[10001,10030],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10003],[50,2,5],[10005],[10014,10006],[10016,2,30000],[10021,5,30000],[6,10021],[10021,10006,10083],[30000,10016,10037],[10034],[10006,10007],[10036],[10014,10006],[6,10016],[10016,10017,10018]]),
([sw0,sw1,sw99,sw2,sw117,sw4,sw112],[[10019,10008,10001,10000,10020],[30000,10022,10005,10000,10026],[10021,10022,10058,10000,10081],[10024,10000,10034,10022,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10004,10019,10005,10001,10032],[10099,10030,10021,10001,10069],[10024,10001,10034,10030,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[6,10035],[10034,10005,5,2],[10014,10005,10006,10004,10015],[10016,10005,50,2,10043,30000],[10034,10021,5,30000,10055],[10007,10021,10006,10099,10083],[30000,50,10016,10021,10037],[10006,10034,10007,10024,10062],[6,10038],[10016,10006,10017,10014,10018]]),
([sw123,sw0,sw1,sw99,sw2,sw4,sw112],[[10000,10024,10025,10034,10060],[10001,10024,10019,10034,10061],[6,30000,10086],[6,10034,10021,5,10055],[10006,10034,10014,10024,10062],[6,50,10016],[10019,10008,10001,10000,10020],[30000,10022,10005,10000,10026],[10021,10022,10058,10000,10081],[10007,10000,10006,10008,10009],[10059,10000,10038,10022,10096],[10004,10019,10005,10001,10032],[10099,10030,10021,10001,10069],[10006,10001,10011,10010,10012],[10101,10001,10038,10019,10103],[6,10035],[10014,10005,10006,10004,10015],[10038,10005,10059,2,10044],[10007,10021,10006,10099,10083],[10038,50,10059,10021,10080],[10038,10006,10101,10014,10107]]),
([sw61,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000],[10019,4,10001,0],[10021,3,10003,5],[10024,3,10005,6,10034],[10007,7,10006,1],[10016,30000,10027,2],[10019,9,10001],[10021,5,10003],[10024,6,10005],[10007,13,10006],[10016,30000,10027,54],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10021,10005,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10024,10044],[10016,10006,10017,10014,10018]]),
([sw61,sw1,sw2,sw3,sw4,sw112],[[9,10019,10008,10001,10000,10020],[5,10021,10022,10003,10000,10023],[6,10024,10025,10005,10000,10026],[13,10007,10000,10006,10008,10009],[30000,10016,10000,54,10027,10022,10028,10029],[5,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[9,10006,10001,10011,10010,10012],[9,10017,10001,10016,10019,10033],[5,10024,10021,10005,10003],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10021,10037],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10024,10044],[13,10016,10006,10017,10014,10018]]),
([sw62,sw1,sw2,sw3,sw4,sw112],[[3,10001,10008,10020,10019,10000],[3,10003,10022,10023,10045,10000,10021],[3,10005,10025,10026,10086,10000,10024],[3,10006,10000,10009,10007,10008],[3,10027,10000,10029,10016,10022,10028],[5,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[8,10006,10001,10011,10010,10012],[8,10017,10001,10016,10019,10033],[5,10060,10081,10005,10003,10072],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10081,10095],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10060,10096],[11,10016,10006,10017,10014,10018]]),
([sw0,sw63,sw2,sw3,sw4,sw112],[[4,10019,10008,10001,10000,10020],[5,10045,10022,10003,10000,10023],[6,10024,10025,10005,10000,10026],[8,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10006,10001,10011,10010,10012],[4,10017,10001,10016,10019,10033],[5,10024,10099,10055,10005,10003],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10045,10111],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10024,10044],[13,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw65,sw112],[[9,10019,10008,10001,10000,10020],[5,10021,10022,10003,10000,10023],[6,10086,10025,10005,10000,10026],[7,10007,10000,10006,10008,10009],[11,10016,10000,10027,10022,10028,10029],[5,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[7,10006,10001,10011,10010,10012],[9,10017,10001,10016,10019,10033],[5,10034,10021,10005,10003,10035],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10021,10037],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw141,sw4,sw112],[[10019,10008,10001,10000,10020],[10045,10022,10003,10000,10023],[10086,10025,10005,10000,10026],[30000,10000,3,10022],[10007,10000,10006,10008,10009],[30000,10000,55,10022],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[4,10001,0,10019],[10006,10001,10011,10010,10012],[9,10001,10019],[5,6,10055,10005,10003,10035],[2,10003,5,10045,10021],[10007,10003,10006,10002,10013],[5,10003,10045],[2,10005,6,10086,10034],[10014,10005,10006,10004,10015],[6,10005,10086],[10006,7,10014,1],[5,10016],[13,10006,10014]]),
([sw0,sw1,sw2,sw3,sw141,sw4],[[9,10019,10008,10001,10000,10020],[5,10045,10022,10003,10000,10023],[6,10086,10025,10005,10000,10026],[30000,10016,10000,10027,10022,10028,10029],[13,10007,10000,10006,10008,10009],[5,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[9,10017,10001,10016,10019,10033],[9,10006,10001,10011,10010,10012],[5,6,10055,10005,10003,10035],[5,10036,10003,10016,10045,10037],[5,10007,10003,10006,10002,10013],[6,10016,10005,10036,10086,10038],[6,10014,10005,10006,10004,10015],[13,10006,10016,10014,10017,10018]]),
([sw171,sw0,sw1,sw2,sw3,sw4,sw112],[[6,10000],[10019,4,10001,0],[10021,30000,10003,3],[10024,3,10034,5,10005],[10014,7,10006,1],[10016,30000,10036,2],[10019,10025,10001,10],[10021,30000,10003,10025],[10024,10025,10034,6],[10007,13,10006,10025,10082],[10016,30000,10027,10025,10028,10029],[10002,10030,10003,10001,10031],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10021,10086,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,10034,10006,10024,10062],[10016,30000,10036,10034,10038,6],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[30000,10022,3,10000],[10021,10022,10058,10000,10081],[10024,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[4,10019,0,10001],[10099,10030,10021,10001,10069],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[6,5,10003],[5,10005],[10014,7,10006,1],[10016,50,10059,2],[5,10055,10034,6,10021],[10007,10021,10006,10099,10083],[10036,50,10016,10021,10037,5],[10014,10034,10006,10024,10062],[10016,50,10036,10034,10038,6],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw289,sw4,sw112],[[10019,10008,10001,10000,10020],[10045,10022,10003,10000,10023],[10024,10025,10005,10000,10026],[30000,10000,3,10022],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[4,10001,0,10030],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,6,10005,10003,10035],[50,10003,2,10045,10021,52],[10007,10003,10006,10002,10013],[30000,10003,10016,10045,52,10037],[2,10005,5,10034],[10014,10005,10006,10004,10015],[10016,10005,6,10034,10043],[10006,7,10007,1],[6,10036],[10016,10006,10017,10014,10018]]),
([sw101,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[6,2,50],[50],[10005],[10006,10014],[10036,2,30000],[10008,10001,10020],[10000,10025],[10022,10003,10023],[10024,10000,10060],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10019,10001,10061],[10001,10012,10006],[10001,10036,10048],[10045],[10034,6,30000],[10006,10014],[10016],[10034,10003,10035],[10003,10006,10013],[10049,10036,10003],[10034,10006,10062],[30000,10036,10038],[10036,10050,10051]]),
([sw101,sw0,sw1,sw2,sw117,sw4,sw112],[[10000,6,10026,10025,10005,30000],[10001,10004,10032,10019,10005],[6,50,10021],[6,55,10086],[10006,10005,10015,10014,10004],[6,10005,10016,2,10043],[10019,10008,10001,10000,10020],[10045,10022,10035,10000,10072],[10024,10000,10034,10022,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10074,10030,10035,10001,10075],[10024,10001,10034,10030,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10035,5,10045,10056],[10007,10035,10006,10074,10076],[30000,10035,10016,10045,52],[10006,10034,10007,10024,10062],[6,10038],[10016,10006,10017,10014,10018]]),
([sw208,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000],[10019,4,10001,0],[10021,3,10058,5,10003],[10024,30000,10034,10005,3],[10007,7,10006,1],[10016,30000,10027,2],[10019,9,10001,10022],[10021,10022,10058,5],[10024,30000,10005,10022,10060],[10007,10022,10006,16],[10016,30000,10027,10022],[10099,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10021,10005,10045,10035],[10007,10021,10006,10099,10083],[10036,30000,10016,10021,10037,5],[10014,10005,10006,10004,10015],[10016,10005,10036,10024,10044],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw292,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[30000,10000,3,10025],[10086,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10050,10000,10036,10022,10047],[10002,10030,10003,10001,10031],[4,10001,0,10019],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10036,10019,10048],[2,10003,5,10021],[5,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,5,10021,10049],[10005,50,10086,2,10034,53],[10006,7,10014,1],[5,10016],[10014,10005,10006,10004,10015],[30000,10005,10036,10086,53,10038],[10036,10006,10050,10014,10051]]),
([sw102,sw0,sw1,sw116,sw3,sw4,sw112],[[10000,5,10023,10022,10003,30000],[10001,10002,10031,10030,10003],[5,55,10045],[5,50,10034],[10006,10003,10013,10007,10002],[5,10003,10036,2,10049],[10019,10008,10001,10000,10020],[10021,10000,10058,10025,10068],[10086,10025,10035,10000,10072],[10007,10000,10006,10008,10009],[10050,10000,10036,10022,10047],[10099,10001,10021,10019,10069],[10074,10019,10035,10001,10075],[10006,10001,10011,10010,10012],[10050,10001,10036,10019,10048],[10035,10021,10086,6],[10006,10021,10014,10099,10083],[5,10037],[10014,10035,10006,10074,10076],[30000,10035,10036,10086,53],[10036,10006,10050,10014,10051]]),
([sw102,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10003],[5,2,50],[50],[10006,10007],[10016,2,30000],[10008,10001,10020],[10021,10000,10081],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030,10001,10069],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10021,5,30000],[10021,10005,10035],[10021,10006,10083],[30000,10016,10037],[10086],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw324,sw1,sw2,sw3,sw4,sw112],[[3,10019,10008,10001,10000,10020],[3,10021,10022,10003,10000,10023],[3,10086,10025,10005,10000,10026],[3,10161,10000,10006,10008,10009],[3,10016,10000,10027,10022,10028,10029],[5,10040,10030,10003,10001,10031],[8,10004,10019,10005,10001,10032],[7,10006,10001,8,10010,10148],[8,10017,10001,10016,10019,10033],[5,10034,10021,10005,10003,10035],[5,10120,10003,10006,10040,10013],[5,10036,10003,10016,10021,10037],[7,10014,10005,10006,10004,10015],[13,10016,10005,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw325,sw1,sw2,sw3,sw4,sw112],[[9,10019,10008,10001,10000,10020],[5,10021,10022,10003,10000,10023],[11,10024,10025,10005,10000,10026],[7,10007,10000,10006,10008,10009],[11,10016,10000,10027,10022,10028,10029],[5,9,10030,10003,10001,10031],[9,10004,10019,10005,10001,10032],[7,10006,10001,10011,10010,10012],[9,10017,10001,10016,10019,10033],[5,10034,10021,10005,10003,10035],[5,10007,10003,10006,10130,10013],[5,10036,10003,10016,10021,10037],[7,10014,10005,10006,10004,10015],[13,10016,10005,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw0,sw326,sw2,sw3,sw4,sw112],[[4,10019,10008,10001,10000,10020],[5,10021,10022,10003,10000,10023],[8,10024,10025,10005,10000,10026],[7,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10006,10001,10010,10012],[4,10017,10001,10016,10019,10033],[5,10034,10021,10005,10003,10035],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10021,10037],[7,10014,10005,10006,10004,10015],[13,10016,10005,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw327,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[11,10000,3,10022],[10024,10025,10005,10000,10026],[10161,10000,10006,10008,10009],[10050,10000,10151,10022,10136],[10002,10030,10003,10001,10031],[4,10001,0,10019],[10004,10019,10005,10001,10032],[10006,10001,9,10010,10148,7],[10050,10001,10063,10019,10153],[2,10003,1,10021],[10034,10021,10005,10003,10035],[5,10003,10006,10002,10013],[10050,10003,5,10021,10049],[10005,13,10034,6],[10006,7,10014,1],[5,10016],[10014,10005,10006,10004,10015],[13,10005,10050,10034,10101],[7,10006,10050,10014,10051]]),
([sw176,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10025],[10001,10057],[3],[31],[10005,30000],[10006,10014],[30000],[10008,10001,10020],[30000,10000],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,10086],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw116,sw2,sw149,sw3,sw4,sw112],[[10019,10001],[30000,10025,3],[30000,10003,10025],[10000],[10024,10005],[10007,10006,10082],[10050,10036],[10001,10019],[10002,10003,10031],[9,10001,40],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10058],[30],[10005,10086],[10006,10014],[10027],[2,10003,5],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10024,10005],[10007,10006],[10050,10036],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw120,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000],[10019,10001],[3],[2,10003,5],[10024,10005],[10014,10006],[10050,10036],[10019,10001],[30000,10025],[30000,10003,10025],[10024,10005],[10007,10006,10082],[10050,10036],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,10086],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw120,sw0,sw1,sw2,sw3,sw4,sw112],[[30000,25,10000],[10019,4,10001,0],[10021,2,10003,3],[10024,30000,10005,6],[10014,7,10006,1],[10016,5,10036,2,10027],[10019,10025,10001,41],[10021,30000,10003,10025],[10024,10025,10005,30000],[10007,30000,10006,10025,10082],[10016,30,10036,10025,10029],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10064,10014,10065,10066]]),
([sw293,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10025],[10001,10019],[25],[25],[10005,10086],[10006,10161],[30000],[10008,10001,10020],[10000,3,30000],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10058],[10005,10086],[10006,10014],[10027],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw279,sw116,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,30000],[10000,10025],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10042],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[6],[52],[10086],[10006,10161],[30000],[10021],[30000,10005],[10006,10014],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw116,sw2,sw3,sw151,sw4,sw112],[[10008,10001,10020],[10000,10025],[10022,10003,10023],[10025,10000],[30000,10000],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10019,10001],[9,10001,40],[10001,10012,10006],[10001,10036,10048],[10045],[30000,6,10086],[53],[10006,10014],[10059],[30000,10003,10086],[2,10003,5],[10003,10006,10013],[10049,10036,10003],[10005],[10014,10006,10158],[30000,10036,10086],[30000,10006,16],[5,10036,2],[10036,10050,10051]]),
([sw297,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10019],[50],[50],[10086],[10006,10014],[30000],[10008,10001,10020],[10000,10025],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[10045],[10005,6,30000],[10006,10014],[10059],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw136,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10025,10000],[10019,10001],[6],[2,10003,5],[10005],[10014,10006],[5,10036,2],[10008,10001,10020],[10000,10025],[10022,10003,10023],[10025,10000],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10019,10001],[10001,10012,10006],[10001,10036,10048],[10021],[30000,10086],[10006,10014],[10016],[30000,10003,10086],[10003,10006,10013],[10049,10036,10003],[10014,10006,10158],[30000,10036,10086],[10036,10050,10051]]),
([sw136,sw0,sw1,sw2,sw3,sw4,sw112],[[10025,30000,10000,3],[10019,4,10001,0],[10021,2,10003,5],[30000,50,10005],[10014,7,10006,1],[10016,5,10036,2],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[10086,10025,30000,10000],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10002,10030,10003,10001,10031],[10086,10019,56,10001],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[30000,10021,10086,10003],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,30000,10006,10086,10158],[10016,53,10036,10086,10044],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw328,sw116,sw2,sw3,sw4,sw112],[[10008,10001,10020],[10000,10025],[10000,10025],[10022,10003,10023],[10024,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10010],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10012,10006],[10001,10036,10048],[1],[57],[10005,10086],[10014],[16],[10021],[10005,10086],[16,10006,7],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw329,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000,10008],[10001,40,9],[1],[10003,10002],[10005,10004],[10006],[10036,10050],[10008,10001,10020],[10000,10025],[10022,10003,10023],[10024,10005,10026],[10000,10008],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10004,10005,10032],[10001,10148,10178],[10001,10036,10048],[10021],[10005,10086],[7,10014,16],[10016],[10034,10005,10035],[10003,10002],[10049,10036,10003],[10005,10004],[10005,10036,10038],[10036,10050]]),
([sw0,sw1,sw116,sw2,sw107,sw3,sw4,sw112],[[10008,10001,10020],[10000,10025],[10022,10003,10023],[10000,10008],[10025,10005,10026],[10000,10008],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10001,40,9],[10019,10005,10032],[10001,10148,10178],[10001,10036,10048],[10021],[7,30000],[10005,6,30000],[7,10014,1],[10016],[10003,10002],[10034,10005,10035],[10003,10002],[10049,10036,10003],[10004],[10006],[10036,10050],[10210,10014,10005],[10005,10036,10038],[10036,10050]]),
([sw110,sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[10000,10025],[10001,10010],[6,30000],[10003,5,30000],[10004],[10014],[10036,2,30000],[10008,10001,10020],[10000,10025],[10022,10003,10023],[10025,10005,10026],[10000,10006,10009],[10000,10036,10047],[10001,10019],[10002,10003,10031],[10019,10005,10032],[10001,10012,10006],[10001,10036,10048],[10021],[10005,6,30000],[10006,10161],[10016],[10034,10005,10035],[10003,10006,10013],[10049,10036,10003],[10005,10006,10015],[10005,10036,10038],[10036,10050,10051]]),
([sw0,sw1,sw116,sw2,sw117,sw3,sw4],[[10019,10008,10001,10000,10020],[10016,10000,10027,10025,10028,10029],[30000,10022,10003,10000,10023],[10050,10000,10036,10022,10047],[30000,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10017,10001,10016,10019,10033],[10002,10030,10003,10001,10031],[10050,10001,10036,10030,10048],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[2,10037],[10036,10016,5,6],[10005,10016,30000,6,10043],[10006,10016,10014,10017,10018],[10036,10003,5,30000,10049],[30000,10005,10003,10035],[10007,10003,10006,10002,10013],[2,10038],[10006,10036,10007,10050,10051],[10014,10005,10006,10004,10015]]),
([sw219,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000],[10019,4,10001,0],[10021,3,10003,2],[10034,30000,10005,6],[10007,7,10006,1],[10016,25,10027,2],[10019,9,10001,10022],[10021,10022,10003,5],[10024,30000,10005,10022,10060],[10007,10022,10006,16],[10016,25,10027,10022],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10050,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10059,10034,10043,10044],[10016,10006,10017,10014,10018]]),
([sw0,sw1,sw330,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[30000,10022,3,10000],[10021,10022,10003,10000,10023],[10024,10025,10034,10000,10060],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[4,10019,0,10001],[10002,10030,10003,10001,10031],[10024,10019,10034,10001,10061],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10021,5,10003,2],[5,10005],[10014,7,10006,1],[10016,50,10059,2,10036],[10034,10021,5,10003],[10007,10003,10006,10002,10013],[5,10003,10016,10021,10037],[10014,10034,10006,10024,10062],[10016,50,10059,10034,10038],[10016,10006,10017,10014,10018]]),
([sw331,sw0,sw2,sw3,sw4,sw112],[[4,10008,10019,10000,10001,10020],[4,10002,10030,10003,10001,10031],[4,10004,10019,10005,10001,10032],[4,10006,10001,10010,10012],[4,10017,10001,10016,10019,10033],[8,10021,10022,10003,10000,10023],[8,10024,10025,10005,10000,10026],[7,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[9,10034,10021,10005,10003,10035],[7,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[7,10014,10005,10006,10004,10015],[13,10016,10005,10,10036,10034,10038],[7,10016,10006,10017,10014,10018]]),
([sw72,sw0,sw1,sw2,sw3,sw4,sw112],[[10008,11,10000,3],[10030,4,10001,0],[7,10003],[10034,1,10004,10005,5],[10007,6,10006,10014,1],[10036,30000,10016,2],[10019,10008,10001,10000,10020],[11,10022,10002,10000,10040],[10024,10025,10005,10000,10026],[10007,10000,10014,10008],[10016,10000,10027,10022,10028,10029],[10002,10030,10196,10001,10215],[10024,10019,10005,10001,10032],[10014,10001,10011,10010,10012,10178],[10017,10001,10016,10019,10033],[10034,13,10005,10002,10074],[10007,7,10014,10002,10013],[10036,10002,10016,16,58],[10014,10005,10007,10024,10210,10062],[10016,10005,10036,10034,10038],[10016,7,10017,10014,10018,16]]),
([sw332,sw0,sw1,sw2,sw3,sw4,sw112],[[10000,11,10022,3],[10001,4,10019,0],[10003,30000,10021,5],[10005,1,10034,2],[10006,6,10014,1],[7,10016],[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[11,10025,10005,10000,10026],[7,10000,10006,10008,11,10009],[10050,10000,10151,10022,10136],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,12,10010,10148,7],[10050,10001,10063,10019,10153],[10034,10021,10005,10003,10035],[7,10003,10006,10002,60,10013],[10050,10003,10162,10021,10049],[10014,10005,10006,10004,10015],[13,10005,10050,10034,10101],[7,10006,10050,10014,10051]]),
([sw0,sw1,sw303,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[11,10022,3,10000],[10130,10022,10099,10000],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[4,10030,0,10001],[10099,10030,10130,10001],[10024,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[6,10003],[10034,5,10005,1,10004],[10007,7,10014,10006,1],[10036,30000,10016,2],[10034,10099,10005,6],[10007,7,10006,10099,10083],[10036,30000,10016,10099,16],[6,10005,10006,10024,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10007,10051]]),
([sw0,sw1,sw2,sw3,sw304,sw4,sw112],[[10019,10008,10001,10000,10020],[10021,10022,10003,10000,10023],[11,10025,10005,10000,6,10026],[11,10000,3,10022],[10007,10000,10006,10008,10009],[10064,10000,10017,10022,10097],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[4,10001,0,10019],[10006,10001,10011,10010,10012],[10017,10001,10064,10019,10183],[10034,10021,10005,10003,10035],[30000,10003,5,10021],[10007,10003,10006,10002,10013],[30000,10003,10017,10021,61,10105],[2,10005,1,10034],[6,10005,10006,10004,10015],[10017,10005,6,10034,10211],[10006,7,10007,1,10014],[6,10016],[7,10006,10017,10007,10018]]),
([sw178,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10022],[10001,10030],[10003,30000],[3],[37],[10006,10150],[30000],[10008,10001,10020],[10021,10003,10023],[30000,10000],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10059],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw1,sw2,sw117,sw3,sw156,sw4,sw112],[[10019,10001],[10021,10003],[30000,10022,3],[30000,10005,10022],[10000],[10007,10006],[10016,10027],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10019,10001],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10021,10003],[10003,10006,10013],[10003,10016,10037],[10034],[36],[10006,10007],[10036],[2,10005,6],[10005,10006,10015],[10043,10016,10005],[13,10006,21],[10016,10027],[10016,10017,10018]]),
([sw128,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000],[10019,10001],[10021,10003],[3],[2,10005,6],[10007,10006],[10016,10027],[10019,10001],[10021,10003],[30000,10022],[30000,10005,10022],[10007,10006],[10016,10027],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10059],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw128,sw0,sw1,sw2,sw3,sw4,sw112],[[30000,34,10000],[10019,4,10001,0],[10021,30000,10003,5],[10024,2,10034,10005,3],[10007,7,10006,1],[10016,6,10027,2],[10019,30000,10001,10022],[10021,10022,10003,30000],[10024,30000,10005,10022,10060],[10007,10022,10006,22],[10016,36,10027,10022],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10024,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10050,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10059,10024,10043,10044],[10016,10006,10017,10014,10018]]),
([sw311,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10022],[10001,10042],[10003,10045],[34],[34],[10006,10007],[30000],[10008,10001,10020],[10021,10003,10023],[10000,3,30000],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw333,sw1,sw2,sw117,sw3,sw4,sw112],[[10000,10022],[10008,10001,10020],[10021,10003,10023],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030],[10003,10045],[0],[49],[10006,10011],[10],[10002,10003,10031],[10,4,10001],[10004,10005,10032],[10001,10011,10006],[10001,10016,10033],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10050],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw334,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10008,10000],[10001],[10002,10003],[0],[10004,10005],[10006,21,13],[10017,10016],[10008,10000],[10021,10003,10023],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003],[4,10030,10],[10004,10005],[10006,10012,10189],[10017,10016],[10003,10045],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10024],[10006,10007],[10050],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw1,sw279,sw2,sw117,sw3,sw4,sw112],[[10008,10001,10020],[10000,30000],[10021,10003,10023],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10001,10042],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10045],[5],[53],[10006,10161],[30000],[30000,10003],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw0,sw1,sw2,sw117,sw3,sw158,sw4,sw112],[[10008,10001,10020],[10022,10000],[10000,10022],[10025,10005,10026],[30000,10000],[10000,10006,10009],[10016,10028,10029],[10030,10001,10141],[10001,10030],[10004,10005,10032],[30000,10001,10],[10001,10012,10006],[10001,10016,10033],[30000,10045,5],[30000,10005,10045],[10003],[10007,10006],[30000,10016,10045],[10086],[52],[10006,10007],[10059],[2,10005,6],[10005,10006,10015],[10043,10016,10005],[13,10006,21],[6,10016,2],[10016,10017,10018]]),
([sw130,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10022,10000],[10030,10001],[10003],[5],[2,10005,6],[10007,10006],[6,10016,2],[10008,10001,10020],[10022,10000],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10030,10001,10141],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[30000,10045],[30000,10005,10045],[10007,10006],[30000,10016,10045],[10034],[10006,10007],[10036],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw130,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,30000,10000,3],[10030,4,10001,0],[30000,50,10003],[10034,2,10005,5],[10007,7,10006,1],[10036,6,10016,2],[10019,10008,10001,10000,10020],[10045,10022,30000,10000],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[30000,10030,10045,10001,10141],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10017,10001,10016,10019,10033],[10034,30000,10005,10045,10056],[10007,10045,10006,46],[10036,52,10016,10045,10111],[10014,10005,10006,10004,10015],[10016,10005,10036,10034,10038],[10016,10006,10017,10014,10018]]),
([sw315,sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[10000,10022],[10001,10030],[10045],[50],[50],[10006,10007],[30000],[10008,10001,10020],[10021,10003,10023],[10000,10022],[10025,10005,10026],[10000,10006,10009],[10016,10028,10029],[10002,10003,10031],[10001,10030],[10004,10005,10032],[10001,10012,10006],[10001,10016,10033],[10003,5,30000],[10021,10005,10035],[10003,10006,10013],[10003,10016,10037],[10086],[10006,10007],[10059],[10005,10006,10015],[10043,10016,10005],[10016,10017,10018]]),
([sw187,sw0,sw1,sw2,sw3,sw4,sw112],[[6,10000],[10019,4,10001,0],[10021,30000,10003,5],[10024,3,10005,2,10034],[10014,7,10006,1],[10016,34,10036,2,10027],[10019,10025,10001,10],[10021,30000,10003,10025],[10024,10025,10005,6],[10007,13,10006,10025,10082],[10016,34,10036,10025,10029],[10002,10030,10003,10001,10031],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10024,10021,10005,10003,10035],[10007,10003,10006,10002,10013],[10036,10003,10016,10021,10037],[10014,10005,10006,10004,10015],[10016,10005,10036,10024,10038],[10016,10006,10064,10014,10065,10066]]),
([sw0,sw1,sw335,sw2,sw3,sw4,sw112],[[10019,10008,10001,10000,10020],[30000,10022,3,10000],[10021,10022,10058,10000,10081],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10059,10000,10036,10022,10047],[4,10019,0,10001],[10099,10030,10021,10001,10069],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10036,10019,10048],[6,10003],[10034,5,10005,2],[10014,7,10006,1],[10036,50,10016,10059,2],[10034,10021,10005,6],[10007,10021,10006,10099,10083],[10036,50,10059,10021,10037],[10014,10005,10006,10004,10015],[6,10005,10036,10034,10038],[10036,10006,10050,10014,10051]]),
([sw336,sw0,sw1,sw2,sw3,sw4,sw112],[[10022,11,10000,3],[10030,4,10001,0],[7,10003],[10034,13,10005,6],[10007,2,10014,10006,1],[10036,1,10016,2],[10019,10008,10001,10000,10020],[10130,10022,10099,10000],[10024,10025,10005,10000,10026],[10007,10000,10006,10008,10009],[10016,10000,10027,10022,10028,10029],[10099,10030,10130,10001],[10004,10019,10005,10001,10032],[10006,10001,10011,10010,10012],[10050,10001,10016,10019,10033],[10034,10099,10005,13],[10007,7,10006,10099,10083],[10036,57,10016,10099,16],[7,10005,10006,10004,13,10015],[10016,10005,10036,10034,10038],[10016,10006,10050,10007,10065,10051]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x0 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x1 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x2 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x3 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x4 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x5 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x6 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x7 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x8 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x9 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x10 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x11 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x12 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (12*16)).take 16) = true := by decide +kernel
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := levelStep stop_B stop_W stop_I6 (chunks 16 stop_D7 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C7x0
  · exact stop_C7x1
  · exact stop_C7x2
  · exact stop_C7x3
  · exact stop_C7x4
  · exact stop_C7x5
  · exact stop_C7x6
  · exact stop_C7x7
  · exact stop_C7x8
  · exact stop_C7x9
  · exact stop_C7x10
  · exact stop_C7x11
  · exact stop_C7x12
  ))
noncomputable def stop_D8 : List StD := [
([sw9,sw0,sw1,sw2,sw3,sw4,sw112],[[0,10000],[0,3,10001],[4,10002,10003,5,9],[4,10004,10005,6,17],[4,10006,1,7,30000],[4,10016,10027,2,17],[0,10039,10019,3,10008],[8,10021,9,3,10003,10008,10040],[8,10024,10025,3,10005,10008,10041],[8,10007,12,3,10006,10008,10009],[8,10016,10008,3,10027,10025],[0,10002,4,10003,10019],[0,10004,10019,10005,10042],[0,10006,10019,10011,10010,10012],[0,10017,4,10016,10019,10033],[9,10034,10021,10005,10003,10035],[9,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[11,10014,10005,10,10006,10004,14,10015],[30000,10016,10005,10,10036,10034,23,10038],[11,10016,10006,14,10017,10014,10018]]),
([sw12,sw0,sw1,sw2,sw3,sw4,sw112],[[0,10000],[0,3,10019],[3,10003,10021,5,9],[3,10005,10046,6,30000],[3,10006,10011,1,7],[3,10027,10016,2,30000],[0,3,10008,10001,10020],[3,10021,9,10003,10008,10040],[3,10024,10025,10005,10008,10041],[3,10007,11,10006,10008,10009],[3,10016,10008,10027,10025],[0,10002,10030,10003,10001,10031],[0,10004,10057,10005,10001,10032],[0,10006,10001,10011,4],[0,10017,10001,10016,10057,10067],[9,10034,10021,10005,10003,10035],[9,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[11,10014,10005,10,10006,10004,10015],[30000,10016,10005,10,10036,10034,24,10038],[11,10016,10006,10017,10014,10018]]),
([sw75,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000],[8,10019,4,17,10001,0],[3,10003],[30000,10034,10005,6],[11,10007,7,16,10006,1],[30000,10016,25,10027,2],[8,10019,9,3,10001,10022],[3,5,10068,10021,10022],[30000,10024,3,10005,10022,10060],[11,10007,10022,3,10006,16],[30000,10016,3,10027,10022,25],[8,10030,5,10021,10001,9,10069],[8,10004,10019,17,10005,10001,10032],[8,10006,10001,16,10011,10010,10012,11],[8,10017,10001,17,10016,10019,10033],[30000,10034,10021,5,10005,10045,10056],[11,10007,10021,5,10006,10130,16,10070],[30000,10036,5,10016,10021,25,10037],[11,10014,10005,16,10006,10004,10015],[30000,10016,10005,25,10036,10034,10038],[11,10016,10006,16,10017,10014,10018]]),
([sw0,sw1,sw2,sw76,sw3,sw4,sw112],[[3,10019,10008,10001,10000,10020],[3,5,10068,10000,10003],[3,10022],[3,10024,10025,10005,10000,10026],[3,10007,10000,10006,10008,10009],[3,10016,10000,10027,10025,10028,10029],[5,10002,10030,10003,10001,10031],[3,4,30000,0,10001],[8,10004,10019,10005,10001,10032],[8,10006,10001,10011,10010,10012],[8,10017,10001,10016,10019,10033],[3,5,10021],[5,10034,10058,10005,10003,10035],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10058,10110],[3,10024,30000,10005,6],[3,10007,7,10006,1],[3,10050,30000,10016,2],[11,10014,10005,10006,10004,10015],[30000,10016,10005,33,10036,10034,10038],[11,10016,10006,10017,10014,10018]]),
([sw77,sw0,sw1,sw2,sw3,sw4,sw112],[[5,30000,10022],[5,10001,4,10030,0],[3,10003],[5,10005,10034,6,30000],[5,10006,10150,1,7],[5,10016,10036,2,30000],[8,10019,10008,3,10001,10000,10020],[5,10021,3,10000,10023],[30000,10024,10025,3,10005,10000,10026],[11,10007,10000,3,10006,10008,10009],[30000,10016,10000,3,10027,10025,10028,30,10029],[5,8,10030,10021,10001,10069],[8,10004,10019,9,10005,10001,10032],[8,10006,10001,9,10011,10010,10012],[8,10017,10001,9,10016,10019,10033],[5,10034,10021,10005,10045,10056],[5,10007,10021,10006,10130,10070],[5,10036,30000,10016,10021,10037],[11,10014,10005,16,10006,10004,10015],[30000,10016,10005,30,10036,10034,10038],[11,10016,10006,16,10017,10014,10018]]),
([sw78,sw0,sw1,sw2,sw3,sw4,sw112],[[3,10000],[3,10001,10019,0,4],[3,30000,10021],[3,10005,10086,6,30000],[3,10006,10161,1,7],[3,10027,10016,2,30000],[3,10019,8,10001,10022],[3,10022,10003,5,10023],[3,10024,30000,10005,10022,10060],[3,10007,10022,10006,11],[3,10016,30000,10027,10022],[8,10002,10030,5,10003,10001,10031],[8,10004,10019,10005,10001,10032],[8,10006,10001,10011,10010,10012],[8,10017,10001,10016,10019,10033],[30000,10034,10058,5,10005,10003,10035],[11,10007,10003,5,10006,10002,10013],[30000,10036,10003,5,10016,10058,31,10110],[11,10014,10005,10006,10004,10015],[30000,10016,10005,31,10036,10034,10038],[11,10016,10006,10017,10014,10018]]),
([sw79,sw0,sw1,sw2,sw3,sw4,sw112],[[6,10000],[8,10019,4,10,10001,0],[30000,10021,10003,5],[3,10005],[11,10014,7,19,10006,1],[30000,10016,34,10036,2],[8,10019,10025,3,10001,10],[30000,10021,3,10003,10025],[3,6,10112,10024,10025],[11,10007,13,3,10006,10025,10082],[30000,10016,3,10027,10025,10028,34,10029],[8,10002,10030,10,10003,10001,10031],[8,10024,10019,6,10046,10001,10],[8,10006,10001,10,10011,10010,10012],[8,10017,10001,10,10016,10019,10033],[30000,10024,10021,6,10086,10003],[11,10007,10003,19,10006,10002,10013],[30000,10036,10003,34,10016,10021,10037],[11,10014,6,10006,10024,13,10062],[30000,10016,6,10036,10024,34,10044],[11,10016,10006,19,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw80,sw4,sw112],[[3,10019,10008,10001,10000,10020],[3,10021,10022,10003,10000,10023],[3,6,10112,10000,10005],[3,10025],[3,10007,10000,10006,10008,10009],[3,10016,10000,10027,10022],[8,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[3,4,10019,0,10001],[8,10006,10001,10011,10010,10012],[8,10017,10001,10016,10019,10033],[6,10034,10021,10005,10003,10035],[3,30000,10021,10003,5],[11,10007,10003,10006,10002,10013],[30000,10036,10003,38,10016,10021,10037],[3,6,10024],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10034,10038],[3,7,30000,10006,1],[3,10016,30000,10027,2],[11,10016,10006,10017,10014,10018]]),
([sw81,sw0,sw1,sw2,sw3,sw4,sw112],[[6,30000,10025],[6,10001,4,10057,0],[6,10003,10058,5,30000],[3,10005],[6,10006,10014,1,7],[6,10016,10027,2,30000],[8,10019,10008,3,10001,10000,10020],[30000,10021,10022,3,10003,10000,10023],[6,10024,3,10000,10026],[11,10007,10000,3,10006,10008,10009],[30000,10016,10000,3,10027,10022,36],[8,10002,10030,10,10003,10001,10031],[6,10024,10019,10046,10001],[8,10006,10001,10,10011,10010,10012],[8,10017,10001,10,10016,10019,10033],[6,10024,10021,10086,10003],[11,10007,10003,13,10006,10002,10013],[30000,10036,10003,36,10016,10021,10037],[6,10014,11,10006,10024,10062],[6,10016,30000,10036,10024,10044],[11,10016,10006,13,10017,10014,10018]]),
([sw82,sw0,sw1,sw2,sw3,sw4,sw112],[[3,10000],[3,10001,10042,0,4],[3,10003,10045,5,30000],[3,30000,10024],[3,10006,10007,1,7],[3,10016,10059,2,30000],[3,10019,10025,10001,8],[3,10021,30000,10003,10025],[3,10025,10005,6,10026],[3,10007,11,10006,10025,10082],[3,10016,30000,10027,10025,10028,10029],[8,10002,10030,10003,10001,10031],[8,10004,10019,6,10005,10001,10032],[8,10006,10001,10011,10010,10012],[8,10017,10001,10016,10019,10033],[30000,10034,10021,6,10005,10003,10035],[11,10007,10003,10006,10002,10013],[30000,10036,10003,37,10016,10021,10037],[11,10014,10005,6,10006,10004,10015],[30000,10016,10005,6,10036,10034,37,10038],[11,10016,10006,10017,10014,10018]]),
([sw83,sw0,sw1,sw2,sw3,sw4,sw112],[[1,10008],[7,10001,4,0,30000],[7,10003,10002,5,19],[7,10005,10004,6,13],[1,3,10006],[7,10016,10017,2,19],[8,10019,12,3,10001,10000,10020,11],[11,10021,10022,3,10003,10000,10023],[11,10024,13,3,10005,10000,10026],[1,10177,10007,3,10000],[11,10016,10000,3,10027,10022,10028,10029],[8,10002,10030,12,10003,10001,10031],[8,10004,10019,12,10005,10001,10032],[1,10007,10001,10011,10010,10012,10178],[8,10017,10001,12,10016,10019,10033],[13,10034,10021,10005,10003,10035],[1,10007,10003,10161,10002],[30000,10036,10003,16,10016,10021,42,10037],[1,7,10005,10007,10004],[13,10016,10005,10036,10034,10038],[1,10016,7,10017,10007,10066]]),
([sw86,sw0,sw1,sw2,sw3,sw4,sw112],[[1,10008],[3,10001,10010,0,4],[3,10003,10130,5,30000],[3,10005,10024,6,13],[1,3,10007],[3,10016,10064,2,30000],[3,10019,8,10001,10000,10020],[3,10021,10022,10003,10000,10023],[3,10024,13,10005,10000,10026],[1,3,10000,10006,10009],[3,10016,10000,10027,10022,10028,10029],[8,10002,10030,10003,10001,10031],[8,10004,10019,10005,10001,10032],[1,10006,10001,10010,7],[8,10017,10001,10016,10019,10033],[13,10034,10021,10005,10003,10035],[1,10150,10003,10006,10002,10013],[30000,10036,10003,16,10016,10021,43,10037],[1,10014,10005,10006,10004,10015],[13,10016,10005,10036,10034,10038],[1,10016,10006,10017,10014,10018]]),
([sw169,sw0,sw1,sw2,sw3,sw4,sw112],[[2,10022],[8,10001,4,17,10057,0],[30000,10003,10058,5],[30000,10005,10034,6],[11,10006,7,19,10014,1],[2,3,10027],[8,10019,10008,3,10001,10000,10020],[30000,10021,3,10003,10000,10023],[30000,10024,3,10005,10000,10026],[11,10007,10000,3,10006,10008,10009],[2,10028,10016,3,10000],[8,10002,10030,17,10003,10001,10031],[8,10004,10019,17,10005,10001,10032],[8,10006,10001,17,10011,10010,10012,11],[2,10050,10001,10016,10019,10033],[30000,10034,10021,10005,10003,10035],[11,10007,10003,19,10006,10002,10013],[2,10050,10003,10016,10021,10037],[11,10014,10005,19,10006,10004,10015],[2,10016,10005,10059,10034,10043,10044],[2,10016,10006,10064,10014,10065,10066]]),
([sw170,sw0,sw1,sw2,sw3,sw4,sw112],[[2,10022],[3,10001,10019,0,4],[3,10003,10021,5,30000],[3,10005,10024,6,30000],[3,10006,10007,1,7],[2,3,10016],[3,10019,10008,10001,10000,10020],[3,10021,30000,10003,10000,10023],[3,10024,30000,10005,10000,10026],[3,10007,10000,10006,10008,10009],[2,3,10000,10027,10029],[8,10002,10030,10003,10001,10031],[8,10004,10019,10005,10001,10032],[8,10006,10001,10011,10010,10012],[2,10017,10001,10027,10019,10067],[30000,10034,10021,10005,10003,10035],[11,10007,10003,10006,10002,10013],[2,10036,10003,10027,10021,10110],[11,10014,10005,10006,10004,10015],[2,10027,10005,10036,10034,10038],[2,10027,10006,10017,10014,10018]]),
([sw0,sw87,sw1,sw2,sw3,sw4,sw112],[[4,10008,3,10000,8],[0,4,10008,10030,10000],[8,10022,5,10002,10000,10040],[8,10024,10025,10005,10000,10026],[8,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[0,4,10001],[0,10003],[4,10004,10005,6,30000],[4,10006,1,7,30000],[4,10036,10016,2,30000],[0,10186,10002,4,10030],[0,10004,4,10005,10030],[0,10006,10030,10011,10012,4,10189],[0,10017,4,10016,10030,10048],[9,10034,10099,5,10005,10002,10074],[9,10007,12,5,10006,10002,10013],[9,10036,10002,5,10016,10099],[12,10014,10005,10,10006,10004,14,10015],[30000,10016,10005,10,10036,10034,47,10038],[12,10016,10006,14,10017,10014,10018]]),
([sw89,sw0,sw1,sw2,sw3,sw4,sw112],[[4,10000,10022,3,8],[0,4,10030],[0,10003],[4,10005,10034,6,30000],[4,10006,10011,1,7],[4,10016,10036,2,30000],[0,10019,10008,10001,10000,10020],[5,8,10022,10002,10000,10040],[8,10024,10025,10005,10000,10026],[8,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[0,10002,4,10001,10031],[0,10004,10019,10005,10001,10032],[0,10006,10001,10011,10010],[0,10017,10001,10016,10019,10033],[5,10034,10099,10005,10002,10074],[5,10007,12,10006,10002,10013],[5,10036,10002,10016,10099],[12,10014,10005,10,10006,10004,14,10015],[30000,10016,10005,10,10036,10034,48,10038],[12,10016,10006,14,10017,10014,10018]]),
([sw0,sw91,sw1,sw2,sw3,sw4,sw112],[[4,10008,3,10000,8],[0,10019,10008,10057,10000],[8,10021,10022,10003,10000,10023],[8,10024,10025,6,10004,10000,10041],[8,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[0,4,10001],[4,10002,10003,5,9],[0,10005],[4,10006,10011,1,7],[4,10016,10036,2,10],[0,10002,4,10003,10019],[0,10193,10004,4,10019],[0,10006,10019,10011,10010],[0,10017,4,10016,10019,10033],[9,10024,10021,6,10004,10003,10074],[9,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[10,10014,12,6,10006,10004,10015],[10,10016,10004,6,10036,10024],[12,10016,10006,14,10017,10014,10018]]),
([sw93,sw0,sw1,sw2,sw3,sw4,sw112],[[4,10000,3,30000,8],[0,4,10019],[4,10003,10021,5,9],[0,10005],[4,10006,1,7,30000],[4,10036,10016,2,30000],[0,10042,10008,10001,10000,10020],[8,10021,10022,10003,10000,10023],[6,10024,10025,10004,10000,10041],[8,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[0,10002,10030,10003,10001,10031],[0,10004,4,10001,10032],[0,10006,10001,10011,10012,4],[0,10017,10001,10016,10030,10048],[6,10024,10021,10004,10003,10074],[9,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[6,10014,12,10006,10004,10015],[6,10016,10004,10036,10024],[12,10016,10006,13,10017,10014,10018]]),
([sw0,sw95,sw1,sw2,sw3,sw4,sw112],[[4,10000,3,10195,8],[0,10019,10008,10001,10000,10020],[8,10021,10022,10003,10000,10023],[8,10024,10025,10005,10000,10026],[1,10007,10000,10006,10008,10009],[8,10016,10000,10027,10022,10028,10029],[0,1,10010],[4,10003,10196,5,9],[4,10005,10187,6,13],[0,10011],[4,10016,10064,2,15],[0,10002,10030,10003,10001,10031],[0,10004,10019,10005,10001,10032],[0,10012,10006,1,10001],[0,10017,10001,10016,10019,10033],[9,10034,10021,10005,10003,10035],[1,10007,10003,10006,10002,10013],[9,10036,10003,10016,10021,10037],[1,10014,10005,10006,10004,10015],[13,10016,10005,10,10036,10034,10038],[1,10016,10006,10017,10014,10018]]),
([sw0,sw337,sw1,sw2,sw3,sw4,sw112],[[4,10000,3,10022,8],[0,4,10008,10001,10000,10020],[8,10021,10022,10003,10000,10023],[8,10024,10025,10005,10000,10026],[8,10007,10000,10006,10008,10009],[2,10050,10000,10017,10022,10097],[0,2,10019],[4,10003,10021,5,9],[4,10005,10034,6,30000],[4,10006,10011,1,7],[0,10016],[0,10002,4,10003,10001,10031],[0,10004,4,10005,10001,10032],[0,10006,10001,10011,4],[0,10197,10017,2,10001],[9,10034,10021,10005,10003,10035],[9,10007,10003,10006,10002,10013],[2,10050,10003,10017,10021,10105],[12,10014,10005,10,10006,10004,14,10015],[2,10017,10005,10050,10034,10101],[2,12,10006,10017,10014,10018]]),
([sw0,sw1,sw99,sw2,sw3,sw4,sw112],[[9,10019,10008,10,10001,10000,10020],[30000,10022,3,10000],[30000,10021,10022,5,10058,10000,10081],[30000,10024,10025,6,10034,10000,10060],[13,10007,10000,16,10006,10008,10009],[30000,10016,10000,50,10027,10022,10028,10029],[9,4,10019,10,0,10001],[9,10099,10030,5,10021,10001,10069],[9,10024,10019,6,10034,10001,10,10061],[9,10006,10001,10,10011,10010,10012],[9,10017,10001,10,10016,10019,10033],[6,10003],[5,10005],[13,10014,7,16,10006,1],[30000,10016,50,10059,2],[5,6,10055,10034,10021],[13,10007,10021,5,10006,10099,16,10083],[30000,10036,5,10016,10021,50,10037],[13,10014,10034,6,10006,10024,10062],[30000,10016,6,10036,10034,50,10038],[13,10016,10006,16,10017,10014,10018]]),
([sw0,sw1,sw2,sw3,sw100,sw4,sw112],[[9,10019,10008,10001,10000,10020],[5,10045,10022,10003,10000,10023],[6,10086,10025,10005,10000,10026],[5,30000,3,10000],[13,10007,10000,10006,10008,10009],[30000,10016,10000,55,10027,10022,10028,10029],[5,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[5,4,30000,0,10001],[9,10006,10001,10011,10010,10012],[9,10017,10001,10016,10019,10033],[5,6,10055,10003,10005],[5,10021],[5,10007,10003,10006,10002,10013],[5,10036,10003,10016,10045,10111],[5,6,10034],[6,10014,10005,10006,10004,10015],[6,10016,10005,10036,10086,10044],[5,7,30000,10006,1],[5,30000,10016,2],[13,10016,10006,10017,10014,10018]]),
([sw101,sw0,sw1,sw2,sw3,sw4,sw112],[[6,10000,10025,3,30000],[6,10001,4,10019,0],[6,30000,10021],[5,10005],[6,10006,10014,1,7],[6,10036,10016,2,30000],[9,10019,10008,10,10001,10000,10020],[30000,10045,10022,5,10003,10000,10023],[6,10024,10025,10034,10000,10060],[13,10007,10000,10006,10008,10009],[30000,10016,10000,52,10027,10022,10028,10029],[9,10002,10030,5,10003,10001,10031],[6,10024,10019,10034,10001,10061],[9,10006,10001,10,10011,10010,10012],[9,10017,10001,10,10016,10019,10033],[6,10034,5,10003,10035],[13,10007,10003,5,10006,10002,10013],[30000,10036,10003,5,10016,10045,52,10111],[6,10014,10034,10006,10024,10062],[6,10016,30000,10036,10034,10038],[13,10016,10006,10017,10014,10018]]),
([sw102,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000,10022,3,30000],[5,10001,4,10030,0],[5,10003],[5,30000,10034],[5,10006,10007,1,7],[5,10016,10036,2,30000],[9,10019,10008,10001,10000,10020],[5,10021,10022,10058,10000,10081],[30000,10086,10025,6,10005,10000,10026],[13,10007,10000,16,10006,10008,10009],[30000,10016,10000,53,10027,10022,10028,10029],[5,10099,10030,10021,10001,10069],[9,10004,10019,6,10005,10001,10032],[9,10006,10001,10011,10010,10012],[9,10017,10001,10016,10019,10033],[5,10021,10005,6,10035],[5,10007,10021,10006,10099,10083],[5,10036,30000,10016,10021,10037],[13,10014,10005,6,10006,10004,10015],[30000,10016,10005,6,10036,10086,53,10044],[13,10016,10006,16,10017,10014,10018]]),
([sw0,sw1,sw103,sw2,sw3,sw4,sw112],[[9,10019,10008,11,10001,10000,10020],[7,10000,3,10008,11],[11,10021,10022,5,10003,10000,10023],[11,10024,10025,10005,10000,10026],[1,10007,10000,10150,10008],[11,10016,10000,10027,10022,10028,10029],[7,4,10001,0,10010],[9,12,10030,5,10003,10001,10031],[9,10004,10019,12,10005,10001,10032],[1,10007,10001,10011,10010,10012],[9,10017,10001,12,10016,10019,10033],[1,10002],[7,10005,10004,6,13],[1,5,10006],[7,10016,10017,2,16],[13,10034,10021,5,10005,10003,10035],[1,10203,10007,5,10003],[16,10036,10003,5,10016,10021,10037],[1,7,10005,10007,10004],[13,10016,10005,10036,10034,10038],[1,10016,7,10017,10007,10051]]),
([sw106,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000,3,30000,11],[5,10001,4,0,30000],[1,10002],[5,10005,10024,6,13],[1,5,10007],[5,10016,10050,2,30000],[9,10019,10008,10001,10000,10020],[5,10021,10022,10003,10000,10023],[11,10024,10025,10005,10000,10026],[1,10161,10000,10006,10008,10009],[11,10016,10000,10027,10022,10028,10029],[5,9,10030,10003,10001,10031],[9,10004,10019,10005,10001,10032],[1,10006,10001,10010,10148,7],[9,10017,10001,10016,10019,10033],[5,10034,10021,10005,10003,10035],[1,5,10003,10006,10013],[5,10036,10003,10016,10021,10037],[1,10014,10005,10006,10004,10015],[13,10016,10005,10036,10034,10038],[1,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw116,sw2,sw3,sw4,sw112],[[9,10019,10008,40,10001,10000,10020],[30000,10000,3,10025],[30000,10022,5,10003,10000,10023],[30000,10024,10025,10005,10000,10026],[30000,10007,10000,16,10006,10008,10009],[2,10050,10000,10036,10022,10047],[9,4,10001,40,0,10019],[9,10002,10030,5,10003,10001,10031],[9,10004,10019,40,10005,10001,10032],[9,10006,10001,16,10011,10010,10012,20],[2,10050,10001,10036,10019,10048],[2,10021],[30000,10005,10086,6],[30000,10006,7,16,10014,1],[2,5,10016],[30000,10034,5,10005,10003,10035],[16,10007,10003,5,10006,10002,10013],[2,10049,10036,5,10003],[30000,10014,10005,16,10006,10004,10015],[2,30000,10005,10036,10034,10038],[2,10036,10006,10050,10014,10051]]),
([sw124,sw0,sw1,sw2,sw3,sw4,sw112],[[5,10000,10022,3,30000],[5,10001,4,10030,0],[2,10021],[5,10005,10034,6,30000],[5,10006,10007,1,7],[2,5,10036],[9,10019,10008,10001,10000,10020],[5,30000,10022,10003,10000,10023],[30000,10024,10025,10005,10000,10026],[16,10007,10000,10006,10008,10009],[2,10016,10000,10027,10022,10028,10029],[5,10002,10030,10003,10001,10031],[9,10004,10019,10005,10001,10032],[9,10006,10001,10011,10010,10012],[2,10017,10001,10016,10019,10033],[5,10034,30000,10005,10003,10035],[5,10007,10003,10006,10002,10013],[2,5,10003,10016,10037],[16,10014,10005,10006,10004,10015],[2,10016,10005,10059,10034,10043,10044],[2,10016,10006,10017,10014,10018]]),
([sw0,sw1,sw2,sw107,sw3,sw4,sw112],[[11,10019,10008,10,10001,10000,10020],[11,10021,10022,10003,10000,10023],[7,10000,3,10008,11],[11,10025,6,10005,10000,10026],[1,7,10000,10014,10008],[11,10016,10000,10027,10022,10028,10029],[12,10002,10030,10,10003,10001,10031],[7,4,10001,0,30000],[10,12,10019,6,10005,10001,10032],[1,10014,10001,10010,10148,10178,7],[12,10017,10001,10,10016,10019,10033],[7,10003,5,10002,30000],[13,10034,10021,6,10005,10003,10035],[1,7,10003,10014,10002],[30000,10036,10003,16,10016,10021,59,10037],[1,10004],[1,6,10006],[7,10016,10050,2,30000],[1,10210,10014,6,10005],[13,10016,10005,6,10036,10034,10038],[1,10016,7,10017,10014,10018]]),
([sw110,sw0,sw1,sw2,sw3,sw4,sw112],[[6,10000,10025,3,11],[6,10001,4,10010,0],[6,10003,10099,5,30000],[1,10004],[1,6,10014],[6,10016,10017,2,30000],[10,10019,10008,10001,10000,10020],[11,10021,10022,10003,10000,10023],[6,11,10025,10005,10000,10026],[1,10007,10000,10006,10008,10009],[11,10016,10000,10027,10022,10028,10029],[10,10002,10030,10003,10001,10031],[6,10,10019,10005,10001,10032],[1,10006,10001,10011,10010,10012],[10,10017,10001,10016,10019,10033],[6,10034,10021,10005,10003,10035],[1,10007,10003,10006,10002,10013],[30000,10036,10003,16,10016,10021,61,10037],[1,6,10005,10006,10015],[6,10016,10005,10036,10034,10038],[1,10016,10006,10017,10007,10051]]),
([sw0,sw1,sw2,sw117,sw3,sw4,sw112],[[30000,10019,10008,10,10001,10000,10020],[30000,10021,10022,10003,10000,10023],[30000,10000,3,10022],[30000,10025,6,10005,10000,10026],[13,10007,10000,21,10006,10008,10009],[2,10016,10000,10027,10022,10028,10029],[30000,10002,10030,10,10003,10001,10031],[30000,4,10001,10,0,10030],[10,10004,10019,6,10005,10001,10032],[13,10006,10001,10,10011,10010,10012,18],[2,10017,10001,10016,10019,10033],[30000,10003,5,10045],[30000,10021,6,10005,10003,10035],[13,10007,10003,21,10006,10002,10013],[2,30000,10003,10016,10021,10037],[2,10034],[13,10006,7,21,10007,1],[2,6,10036],[13,10014,10005,6,10006,10004,10015],[2,10043,10016,6,10005],[2,10016,10006,10017,10014,10018]]),
([sw123,sw0,sw1,sw2,sw3,sw4,sw112],[[6,10000,10025,3,30000],[6,10001,4,10019,0],[6,10003,10021,5,30000],[2,10034],[6,10006,10014,1,7],[2,6,10016],[10,10019,10008,10001,10000,10020],[30000,10021,10022,10003,10000,10023],[6,30000,10025,10005,10000,10026],[13,10007,10000,10006,10008,10009],[2,10059,10000,10036,10022,10047],[10,10002,10030,10003,10001,10031],[6,10004,10019,10005,10001,10032],[10,10006,10001,10011,10010,10012],[2,10050,10001,10036,10019,10048],[6,30000,10021,10005,10003,10035],[13,10007,10003,10006,10002,10013],[2,10036,10003,10059,10021,10111],[6,10014,10005,10006,10004,10015],[2,6,10005,10036,10038],[2,10036,10006,10050,10014,10051]]),
([sw0,sw1,sw2,sw3,sw338,sw4,sw112],[[11,10019,10008,10001,10000,10020],[11,10021,10022,10003,10000,10023],[11,10024,10025,10005,10000,10026],[7,10000,3,10025,11],[1,7,10000,10006,10008,10009],[2,10016,10000,10027,10022,10028,10029],[12,10002,10030,10003,10001,10031],[12,10004,10019,10005,10001,10032],[7,4,10001,0,10010],[1,10006,10001,10010,7],[2,12,10001,10016,10019,10033],[13,10034,10021,10005,10003,10035],[7,10003,5,10099,30000],[1,7,10003,10006,10002,10013],[2,10036,10003,10016,10021,10037],[7,10005,6,10024,13],[1,7,10005,10006,10004,10015],[2,10016,10005,10036,10034,10038],[1,2,10014],[1,10017],[1,10065,10016,2,10006]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C8x0 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C8x1 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C8x2 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (2*16)).take 16) = true := by decide +kernel
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := levelStep stop_B stop_W stop_I7 (chunks 16 stop_D8 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C8x0
  · exact stop_C8x1
  · exact stop_C8x2
  ))
noncomputable def stop_D9 : List StD := [
([sw0,sw1,sw2,sw3,sw4,sw112],[[30000,10019,10008,0,10001,10000,10020],[30000,10021,10022,10003,10000,10023],[30000,10024,10025,10005,10000,10026],[30000,10007,10000,1,10006,10008,10009],[30000,10016,10000,2,10027,10022,10028,10029],[30000,10002,10030,0,10003,10001,10031],[30000,10004,10019,0,10005,10001,10032],[30000,10006,10001,0,10011,10010,10012,1],[30000,10017,10001,0,10016,10019,2,10033],[30000,10034,10021,10005,10003,10035],[30000,10007,10003,1,10006,10002,10013],[30000,10036,10003,2,10016,10021,10037],[30000,10014,10005,1,10006,10004,10015],[30000,10016,10005,2,10036,10034,10038],[30000,10016,10006,1,10017,10014,2,10018]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C9x0 : levelOK true stop_T stop_t 8 (stop_D8.map Prod.fst) ((stop_D9.drop (0*16)).take 16) = true := by decide +kernel
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep stop_B stop_W stop_I8 (chunks 16 stop_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C9x0
  ))
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_I9 (by decide +kernel)

open PEqualNP.MetaComplexity

def tableFunction (x : Fin 6 → Bool) : Bool :=
  (8786469611077631 : ℕ).testBit (tableIndex x)

def target (x : Fin 6 → Bool) : Bool := !(tableFunction x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stop_T
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target tableFunction; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physical_neg (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = tableFunction x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    change bit r ((execute C.gates theInputs).getD C.output zero) = bit r (neg graph)
    rw [bit_neg, theTable r, target, Bool.not_not]
    exact (theEval C legal C.output r).trans (computes (sample r))
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W stop_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_neg, nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stop_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem mono_wires (gates : List Gate) (hlegal : ∀ g ∈ gates, g.op = .and ∨ g.op = .or) :
    ∀ (w1 w2 : List Bool), w1.length = w2.length → (∀ i, w1.getD i false = true → w2.getD i false = true) →
      ∀ i, (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w1).getD i false = true →
           (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w2).getD i false = true := by
  induction gates with
  | nil => intro w1 w2 _ hle i hi; exact hle i hi
  | cons g gs ih =>
    intro w1 w2 hlen hle
    apply ih (fun g' hg' => hlegal g' (List.mem_cons_of_mem _ hg'))
    · simp [hlen]
    · intro i hi
      by_cases hlt : i < w1.length
      · rw [List.getD_append _ _ _ _ hlt] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact hle i hi
      · by_cases heq : i = w1.length
        · subst heq
          have h1 : (w1 ++ [g.op.eval (g.inputs.map fun j => w1.getD j false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun j => w1.getD j false) := by simp
          have h2 : (w2 ++ [g.op.eval (g.inputs.map fun j => w2.getD j false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun j => w2.getD j false) := by rw [hlen]; simp
          rw [h1] at hi; rw [h2]
          rcases hlegal g (List.mem_cons_self ..) with hop | hop
          · rw [hop] at hi ⊢
            simp only [GateOp.eval, List.all_eq_true, id_eq, List.mem_map] at hi ⊢
            rintro _ ⟨k, hk, rfl⟩
            exact hle k (hi _ ⟨k, hk, rfl⟩)
          · rw [hop] at hi ⊢
            simp only [GateOp.eval, List.any_eq_true, id_eq, List.mem_map] at hi ⊢
            rcases hi with ⟨_, ⟨k, hk, rfl⟩, htrue⟩
            exact ⟨_, ⟨k, hk, rfl⟩, hle k htrue⟩
        · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; simp at hi

theorem noMono (C : Circuit) (legal : FanInTwo C) (mono : ∀ g ∈ C.gates, isNot g = false)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = tableFunction x) : False := by
  have hlegal : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have h1 := (legal g hg).1
    have h2 := mono g hg
    cases hop : g.op <;> simp [hop, isNot] at h1 h2 ⊢
  have h0 : C.eval (List.ofFn (fun _ : Fin 6 => false)) = true := by
    rw [correct]; decide
  have h1 : C.eval (List.ofFn (fun _ : Fin 6 => true)) = false := by
    rw [correct]; decide
  have hle : ∀ i, (List.ofFn (fun _ : Fin 6 => false)).getD i false = true → (List.ofFn (fun _ : Fin 6 => true)).getD i false = true := by
    intro i hi
    by_cases h : i < 6
    · interval_cases i <;> simp at hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; simp at hi
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) (List.ofFn (fun _ : Fin 6 => false))).getD C.output false = true at h0
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) (List.ofFn (fun _ : Fin 6 => true))).getD C.output false = false at h1
  have hm := mono_wires C.gates hlegal (List.ofFn (fun _ : Fin 6 => false)) (List.ofFn (fun _ : Fin 6 => true)) (by simp) hle C.output h0
  rw [h1] at hm; exact Bool.noConfusion hm

theorem tooSmall (h : HasCircuitSize 6 tableFunction 10) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 10 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · exact noMono C legal mono correct
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
        simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical_neg C legal correct
    exact excludes (u:=true) (L:=10) stop_L k (by omega) run

def tableWitness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 9]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [13, 14]⟩,
    ⟨.not, [15]⟩], 16⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 tableFunction 11 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 6 tableFunction t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_78496__k11

theorem PEqualNP.Outside.V_meta_78496__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8786469611077631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8786469611077631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78496__k11.upper, PEqualNP.Outside.V_meta_78496__k11.lower⟩
