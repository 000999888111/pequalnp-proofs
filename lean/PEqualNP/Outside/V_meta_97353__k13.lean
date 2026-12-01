import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97353__k13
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
  bif Nat.blt i 210 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 251 then (match t.seps[i-210]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 275 then (match t.kws[i-251]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-275]? with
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
      cases h1 : Nat.blt i 210
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 251
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 275
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-275]? with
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
            cases hg : t.kws[i-251]? with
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
          cases hg : t.seps[i-210]? with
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


def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w5 : Nat := 0x55005500550055005500550055005500
def w6 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w7 : Nat := 0x33003300330033003300330033003300
def w8 : Nat := 0xf000f000f000f000f000f000f000f000
def w9 : Nat := 0xf000f000f000f000f000f000f000f00
def w10 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w11 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w12 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w13 : Nat := 0xff000000ff000000ff000000ff000000
def w14 : Nat := 0xff000000ff000000ff000000ff00
def w15 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w16 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w17 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w18 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w19 : Nat := 0x55550000555500005555000055550000
def w20 : Nat := 0x30303030303030303030303030303030
def w21 : Nat := 0xffffccccffffccccffffccccffffcccc
def w22 : Nat := 0x33330000333300003333000033330000
def w23 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w24 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w25 : Nat := 0xffff5500ffff5500ffff5500ffff5500
def w26 : Nat := 0xaaff0000aaff0000aaff0000aaff0000
def w27 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w28 : Nat := 0xaa00ff00aa00ff00aa00ff00aa00ff00
def w29 : Nat := 0xffff3030ffff3030ffff3030ffff3030
def w30 : Nat := 0xcfcf0000cfcf0000cfcf0000cfcf0000
def w31 : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w32 : Nat := 0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w33 : Nat := 0xf0000000f0000000f0000000f0000000
def w34 : Nat := 0xfffff000fffff000fffff000fffff000
def w35 : Nat := 0xf0000000f0000000f0000000f000
def w36 : Nat := 0xfff00000fff00000fff00000fff0000
def w37 : Nat := 0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w38 : Nat := 0xff000f00ff000f00ff000f00ff000f00
def w39 : Nat := 0xffccccccffccccccffccccccffcccccc
def w40 : Nat := 0xf0f000f0f0f000f0f0f000f0f0f000f0
def w41 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w42 : Nat := 0xff000000ff000000ff000000ff0000
def w43 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w44 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w45 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w46 : Nat := 0xffffffff00000000ffffffff00000000
def w47 : Nat := 0x88888888888888888888888888888888
def w48 : Nat := 0x22222222222222222222222222222222
def w49 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w50 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w51 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w52 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def w53 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w54 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w55 : Nat := 0xcccccccc00000000cccccccc00000000
def w56 : Nat := 0xffffffffccccccccffffffffcccccccc
def w57 : Nat := 0xcccccccc00000000cccccccc
def w58 : Nat := 0x33333333000000003333333300000000
def w59 : Nat := 0xff00ff0000000000ff00ff0000000000
def w60 : Nat := 0xff00ff0000000000ff00ff00
def w61 : Nat := 0xffff000000000000ffff000000000000
def w62 : Nat := 0xffffffffffff0000ffffffffffff0000
def w63 : Nat := 0xffff000000000000ffff0000
def w64 : Nat := 0xffff000000000000ffff00000000
def w65 : Nat := 0x77007700770077007700770077007700
def w66 : Nat := 0xffff2222ffff2222ffff2222ffff2222
def w67 : Nat := 0xdddddddd00000000dddddddd00000000
def w68 : Nat := 0xffff555500000000ffff555500000000
def w69 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w70 : Nat := 0xff00ff0055005500ff00ff0055005500
def w71 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w72 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w73 : Nat := 0xccffccff00000000ccffccff00000000
def w74 : Nat := 0xffffcccc00000000ffffcccc00000000
def w75 : Nat := 0xcccc000000000000cccc00000000
def w76 : Nat := 0xffff333300000000ffff333300000000
def w77 : Nat := 0x8888aaaa8888aaaa8888aaaa8888aaaa
def w78 : Nat := 0xffffccccffff0000ffffccccffff0000
def w79 : Nat := 0xaaaaaaaa88888888aaaaaaaa88888888
def w80 : Nat := 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w81 : Nat := 0xff00ff00cc00cc00ff00ff00cc00cc00
def w82 : Nat := 0xffff0000cccc0000ffff0000cccc0000
def w83 : Nat := 0xffff0000cccc0000ffff0000cccc
def w84 : Nat := 0xffff3333ffff0000ffff3333ffff0000
def w85 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w86 : Nat := 0xffff00ff00000000ffff00ff00000000
def w87 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w88 : Nat := 0xaaaaaaaa00aa00aaaaaaaaaa00aa00aa
def w89 : Nat := 0xcccccccccccc0000cccccccccccc
def w90 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w91 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w92 : Nat := 0xcccccccccccc0000cccccccccccc0000
def w93 : Nat := 0x33333333333300003333333333330000
def w94 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w95 : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w96 : Nat := 0xcccccccc0000cccccccccccc0000cccc
def w97 : Nat := 0xffff222200000000ffff222200000000
def w98 : Nat := 0xffff222222222222ffff222222222222
def w99 : Nat := 0xdddddddddddd0000dddddddddddd0000
def w100 : Nat := 0x22222222ffff222222222222ffff2222
def w101 : Nat := 0xffff330000000000ffff330000000000
def w102 : Nat := 0xffff330033003300ffff330033003300
def w103 : Nat := 0xccffccffccff0000ccffccffccff0000
def w104 : Nat := 0x33003300ffff330033003300ffff3300
def w105 : Nat := 0x3333cccc3333cccc3333cccc3333cccc
def w106 : Nat := 0xffffcccc0000ccccffffcccc0000cccc
def w107 : Nat := 0x88888888888800008888888888880000
def w108 : Nat := 0x222222222222aaaa222222222222aaaa
def w109 : Nat := 0xcc00cc00cc000000cc00cc00cc000000
def w110 : Nat := 0x330033003300ff00330033003300ff00
def w111 : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a00000
def w112 : Nat := 0xc0c0c0c0c0c00000c0c0c0c0c0c00000
def w113 : Nat := 0x30303030303000003030303030300000
def w114 : Nat := 0xf000f000f0000000f000f000f0000000
def w115 : Nat := 0x770077007700ff00770077007700ff00
def w116 : Nat := 0x22aa22aa22aaaaaa22aa22aa22aaaaaa
def w117 : Nat := 0x3f3f3f3f000000003f3f3f3f00000000
def w118 : Nat := 0xffffffffffffffff0000000000000000
def w119 : Nat := 0xfafafafafafafafafafafafafafafafa
def w120 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w121 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w122 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w123 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w124 : Nat := 0xeeeeeeee00000000eeeeeeee00000000
def w125 : Nat := 0xfafafafa00000000fafafafa00000000
def w126 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w127 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w128 : Nat := 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w129 : Nat := 0xfcfcfcfcccccccccfcfcfcfccccccccc
def w130 : Nat := 0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w131 : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w132 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w133 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w134 : Nat := 0xffccffccffccffccffccffccffccffcc
def w135 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w136 : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0
def w137 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w138 : Nat := 0x88008800880088008800880088008800
def w139 : Nat := 0x88880000888800008888000088880000
def w140 : Nat := 0x88888888000000008888888800000000
def w141 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w142 : Nat := 0xffffffffffffffffa0a0a0a0a0a0a0a0
def w143 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w144 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w145 : Nat := 0xfafa0000fafa0000fafa0000fafa0000
def w146 : Nat := 0xeecceecceecceecceecceecceecceecc
def w147 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w148 : Nat := 0xaa000000aa000000aa000000aa000000
def w149 : Nat := 0xaa00aa0000000000aa00aa0000000000
def w150 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w151 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w152 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w153 : Nat := 0xffaaffaa00000000ffaaffaa00000000
def w154 : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w155 : Nat := 0xaaaa000000000000aaaa000000000000
def w156 : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w157 : Nat := 0xffffffffffffffffc0c0c0c0c0c0c0c0
def w158 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w159 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w160 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w161 : Nat := 0xcc000000cc000000cc000000cc000000
def w162 : Nat := 0xcc00cc0000000000cc00cc0000000000
def w163 : Nat := 0xffffffffcc00cc00ffffffffcc00cc00
def w164 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w165 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w166 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc0000
def w167 : Nat := 0xffccffcc00000000ffccffcc00000000
def w168 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w169 : Nat := 0xcccc000000000000cccc000000000000
def w170 : Nat := 0xfffffffffffffffff000f000f000f000
def w171 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w172 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w173 : Nat := 0xfff00000fff00000fff00000fff00000
def w174 : Nat := 0xfff0fff000000000fff0fff000000000
def w175 : Nat := 0xfffffffffffffffff0f00000f0f00000
def w176 : Nat := 0xfffffffffffffffff0f0f0f000000000
def w177 : Nat := 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
def w178 : Nat := 0xccccccccccccccccc0c0c0c0c0c0c0c0
def w179 : Nat := 0xff00ff00ff00ff00f000f000f000f000
def w180 : Nat := 0xffff0000ffff0000f0f00000f0f00000
def w181 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w182 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w183 : Nat := 0xff00000000000000ff00000000000000
def w184 : Nat := 0xffffffffffffffffff000000ff000000
def w185 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w186 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w187 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w188 : Nat := 0xffffffffffffffffffff000000000000
def w189 : Nat := 0xf800f800f800f800f800f800f800f800
def w190 : Nat := 0xf8f80000f8f80000f8f80000f8f80000
def w191 : Nat := 0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
def w192 : Nat := 0xf8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
def w193 : Nat := 0xf8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0
def w194 : Nat := 0x88888888888888888080808080808080
def w195 : Nat := 0xff888888ff888888ff888888ff888888
def w196 : Nat := 0xffff888888888888ffff888888888888
def w197 : Nat := 0xee000000ee000000ee000000ee000000
def w198 : Nat := 0xcccccccccccccccc8080808080808080
def w199 : Nat := 0xffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
def w200 : Nat := 0xffffa0a0a0a0a0a0ffffa0a0a0a0a0a0
def w201 : Nat := 0xfac8fac8fac8fac8fac8fac8fac8fac8
def w202 : Nat := 0xfa000000fa000000fa000000fa000000
def w203 : Nat := 0xc800c800c800c800c800c800c800c800
def w204 : Nat := 0xfeccfeccfeccfeccfeccfeccfeccfecc
def w205 : Nat := 0xfa00fa0000000000fa00fa0000000000
def w206 : Nat := 0xc8c80000c8c80000c8c80000c8c80000
def w207 : Nat := 0xfafa000000000000fafa000000000000
def w208 : Nat := 0xfaf00000faf00000faf00000faf00000
def w209 : Nat := 0xfaf0f0f0faf0f0f0faf0f0f0faf0f0f0
def w210 : Nat := 0xffffffffffffffffaa000000aa000000
def w211 : Nat := 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f0
def w212 : Nat := 0xa800a800a800a800a800a800a800a800
def w213 : Nat := 0xffffaa00aa00aa00ffffaa00aa00aa00
def w214 : Nat := 0xfa00f000fa00f000fa00f000fa00f000
def w215 : Nat := 0xfafaf0f000000000fafaf0f000000000
def w216 : Nat := 0xfafaf0f0f0f0f0f0fafaf0f0f0f0f0f0
def w217 : Nat := 0xffffffffffffffffaaaa000000000000
def w218 : Nat := 0xa8a80000a8a80000a8a80000a8a80000
def w219 : Nat := 0xaa880000aa880000aa880000aa880000
def w220 : Nat := 0xaaa00000aaa00000aaa00000aaa00000
def w221 : Nat := 0xfa00fa00f000f000fa00fa00f000f000
def w222 : Nat := 0xfafa0000f0f00000fafa0000f0f00000
def w223 : Nat := 0xffaaaaaaff000000ffaaaaaaff000000
def w224 : Nat := 0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w225 : Nat := 0xffffc0c0c0c0c0c0ffffc0c0c0c0c0c0
def w226 : Nat := 0xfc000000fc000000fc000000fc000000
def w227 : Nat := 0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
def w228 : Nat := 0xfcf00000fcf00000fcf00000fcf00000
def w229 : Nat := 0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
def w230 : Nat := 0xfcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0
def w231 : Nat := 0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w232 : Nat := 0xa080a080a080a080a080a080a080a080
def w233 : Nat := 0xffccffccffccffccf0c0f0c0f0c0f0c0
def w234 : Nat := 0xf0c00000f0c00000f0c00000f0c00000
def w235 : Nat := 0xa8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0
def w236 : Nat := 0xfc00f000fc00f000fc00f000fc00f000
def w237 : Nat := 0xfcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0
def w238 : Nat := 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0
def w239 : Nat := 0xfc00fc00f000f000fc00fc00f000f000
def w240 : Nat := 0xfcfc0000f0f00000fcfc0000f0f00000
def w241 : Nat := 0xccccccccccccccccc000c000c000c000
def w242 : Nat := 0xfffff000f000f000fffff000f000f000
def w243 : Nat := 0xfffffffffffffffffff00000fff00000
def w244 : Nat := 0xccccccccccccccccc0c00000c0c00000
def w245 : Nat := 0xccccccccccccccccc0c0c0c000000000
def w246 : Nat := 0xfff0f0f0ff000000fff0f0f0ff000000
def w247 : Nat := 0xeeeeeeeeeeeeeeeeecececececececec
def w248 : Nat := 0xffaaffaaffaaffaaffa0ffa0ffa0ffa0
def w249 : Nat := 0xffffffffccccccccffffffffc0c0c0c0
def w250 : Nat := 0xfffffffffffffffffff0f0f0fff0f0f0
def w251 : Nat := 0xcc888888cc888888cc888888cc888888
def w252 : Nat := 0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
def w253 : Nat := 0xffaaaaaa00000000ffaaaaaa00000000
def w254 : Nat := 0xffffffffffffffffcc000000cc000000
def w255 : Nat := 0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w256 : Nat := 0xfffffffffffffffff0000000f0000000
def w257 : Nat := 0xaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0
def w258 : Nat := 0xffccccccccccccccffcccccccccccccc
def w259 : Nat := 0xffffffffffffffffff00000000000000
def w260 : Nat := 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
def w261 : Nat := 0xaaaaaaaaaaaaaaaaaa000000aa000000
def w262 : Nat := 0xcccccccccccccccccc000000cc000000
def w263 : Nat := 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0
def w264 : Nat := 0xfff00000f0f00000fff00000f0f00000
def w265 : Nat := 0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
def w266 : Nat := 0xff00f000f000f000ff00f000f000f000
def w267 : Nat := 0xfffffffffffffffffffff0f0f0f0f0f0
def w268 : Nat := 0xaaaaaaaaaaaaaaaaaaaa000000000000
def w269 : Nat := 0xcccccccccccccccccccc000000000000
def w270 : Nat := 0xeeeeeeeeeeeeeeeeee000000ee000000
def w271 : Nat := 0xfac80000fac80000fac80000fac80000
def w272 : Nat := 0xfecc0000fecc0000fecc0000fecc0000
def w273 : Nat := 0xfeccfecc00000000feccfecc00000000
def w274 : Nat := 0xfffffffffffffffffa000000fa000000
def w275 : Nat := 0xfffffffffffffffffafa000000000000
def w276 : Nat := 0xfafafafafafafafafa000000fa000000
def w277 : Nat := 0xfffffffffffffffffaf0f0f0faf0f0f0
def w278 : Nat := 0xfffffffffffffffffa00f000fa00f000
def w279 : Nat := 0xfffffffffffffffffafaf0f0f0f0f0f0
def w280 : Nat := 0xfcfcfcfcfcfcfcfcfc000000fc000000
def w281 : Nat := 0xfaf80000faf80000faf80000faf80000
def w282 : Nat := 0xaa88aa88aa88aa88a080a080a080a080
def w283 : Nat := 0xffaaaaaaffaaaaaaffa0a0a0ffa0a0a0
def w284 : Nat := 0xffffaaaaaaaaaaaaffffa0a0a0a0a0a0
def w285 : Nat := 0xffccccccffccccccffc0c0c0ffc0c0c0
def w286 : Nat := 0xffffccccccccccccffffc0c0c0c0c0c0
def w287 : Nat := 0xfafafafafafafafafaf0f0f0faf0f0f0
def w288 : Nat := 0xfcfcfcfcfcfcfcfcfcf0f0f0fcf0f0f0
def w289 : Nat := 0xfafafafafafafafafafaf0f0f0f0f0f0
def w290 : Nat := 0xfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0
def b0_T : Nat := 0xe800e800e800e800e800e800e800e800
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(11,10),(13,12),(11,9),(14,12),(13,9),(14,10),(11,3),(14,6),(13,5)],[],[[]])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b0_D4 : List StD := [
([w0,w1,w2,w3],[[210,211,212,213],[210,211,214,215],[210,216,217,275],[212,213,214,215],[212,216,218,275],[216,218,214,275]])]
noncomputable def b0_D3 : List StD := [
([w4,w1,w2,w3],[[210,211],[210,211],[216],[212,213],[212,217,275],[214,217,275]]),
([w5,w1,w2,w3],[[210,211],[210,211],[217],[212,213],[212,216,218],[216,218]]),
([w0,w6,w2,w3],[[210,211],[210,211],[210,218,275],[212,213],[216],[214,218,275]]),
([w7,w0,w2,w3],[[210,211],[212,213],[218],[210,211],[210,216,217],[216,217]]),
([w0,w1,w8,w3],[[210,211],[210,211],[210,216,275],[212,213],[212,216,275],[218]]),
([w9,w0,w1,w3],[[210,211],[212,213],[216],[210,211],[210,218,217],[212,218,217]])]
noncomputable def b0_D2 : List StD := [
([w4,w6,w2],[[210,211],[210,211],[212,213]]),
([w4,w1,w8],[[210,211],[210,211],[212,213]]),
([w0,w6,w8],[[210,211],[210,211],[212,213]])]
def b0_D1 : List StD := []
theorem b0_I1 : LevelN true b0_T 1 b0_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C2x0 : levelOK true b0_T b0_t 1 (b0_D1.map Prod.fst) ((b0_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := levelStep b0_B b0_W b0_I1 (chunks 16 b0_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x0 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 16 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  ))
theorem b0_L : LowN true b0_R b0_T 5 := lowSearch b0_B b0_I4 (by decide +kernel)
def b1_T : Nat := 0xf8800000f8800000f8800000f8800000
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,19,27),(4,7,23)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],[[]])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b1_D5 : List StD := [
([w0,w1,w2,w3,w10],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b1_D4 : List StD := []
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C5x0 : levelOK true b1_T b1_t 4 (b1_D4.map Prod.fst) ((b1_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 16 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
theorem b1_L : LowN true b1_R b1_T 6 := lowSearch b1_B b1_I5 (by decide +kernel)
def b2_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b2_R : List Nat := [0, 1, 2]
def b2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[(3,2),(5,4),(3,1),(6,4),(5,1),(6,2)],[],[[]])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b2_D3 : List StD := [
([w0,w1,w2],[[210,211,212,213],[210,211,214,215],[212,213,214,215]])]
def b2_D2 : List StD := []
theorem b2_I2 : LevelN true b2_T 2 b2_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C3x0 : levelOK true b2_T b2_t 2 (b2_D2.map Prod.fst) ((b2_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := levelStep b2_B b2_W b2_I2 (chunks 16 b2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C3x0
  ))
theorem b2_L : LowN true b2_R b2_T 4 := lowSearch b2_B b2_I3 (by decide +kernel)
def b3_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(12,4),(12,8),(11,3)],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b3_D3 : List StD := [
([w0,w1,w2,w3],[[210,211],[212,213],[214,215,216],[210,212,217],[210,215,218],[212,217]])]
def b3_D2 : List StD := []
theorem b3_I2 : LevelN true b3_T 2 b3_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3_C3x0 : levelOK true b3_T b3_t 2 (b3_D2.map Prod.fst) ((b3_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := levelStep b3_B b3_W b3_I2 (chunks 16 b3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C3x0
  ))
theorem b3_L : LowN true b3_R b3_T 4 := lowSearch b3_B b3_I3 (by decide +kernel)
def b4_T : Nat := 0xeee0c000eee0c000eee0c000eee0c000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x55555555,5,[2, 3, 4, 1]) := mkSlice (w:=0) b4_B b0_B b0_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b4_B b2_B b2_L (by decide +kernel)
theorem b4_S2 : SliceN true b4_R b4_T (0xf0f0f0f0,4,[0, 3, 1, 4]) := mkSlice (w:=4) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S3 : SliceN true b4_R b4_T (0xff00ff00,4,[0, 2, 1, 4]) := mkSlice (w:=8) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S4 : SliceN true b4_R b4_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b4_B b2_B b2_L (by decide +kernel)
def b4_Z : List SliceD := [(0x55555555,5,[2, 3, 4, 1]),(0x44444444,4,[2, 3, 4]),(0xf0f0f0f0,4,[0, 3, 1, 4]),(0xff00ff00,4,[0, 2, 1, 4]),(0x88888888,4,[2, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,b4_S3,b4_S4,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(2,[]),(3,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[(15,13),(26,24),(22,20),(14,10),(21,17),(25,17),(25,9),(14,6),(21,5),(22,18),(26,18),(22,6),(29,13),(15,11),(26,10),(15,7)],[],[[]])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b4_D6 : List StD := [
([w0,w1,w2,w3,w10],[[0,210,1],[0,2],[0,2],[0,2],[1,210,211],[1,210,212],[1,210,212],[213,214,3,215,4,275],[213,214,3,216,275],[215,4,217,218,275]])]
noncomputable def b4_D5 : List StD := [
([w0,w1,w8,w2,w3,w10],[[210,212],[0,2],[214,219],[215,220],[218,221],[210,212],[210,211],[210,212],[210,212],[213],[217],[218,222],[3,215],[214,218,216],[218,216]]),
([w0,w1,w11,w2,w3,w10],[[210,212],[0,2],[213,223],[217,215],[216,224],[210,212],[213,210,211],[217,215],[210,212],[214],[217,4,275],[218],[213,217,215],[3,216],[217,215]]),
([w12,w0,w1,w2,w3,w10],[[0,2],[210,212],[213],[217,215],[218],[210,212],[214,219],[217,215],[216,224],[210,211],[217,215],[210,212],[217,215],[3,216],[217,215]]),
([w0,w1,w2,w13,w3,w10],[[210,212],[213,223],[0,2],[217,225],[218,221],[213,214],[210,211],[217,210,212],[210,212],[213,3,275],[213,214],[213,214],[215],[216],[4,218]]),
([w14,w0,w1,w2,w3,w10],[[0,2],[210,212],[213,214],[217],[216],[210,212],[213,223],[215,220],[218,221],[213,214],[210,212],[210,212],[213,214],[213,214],[4,218]])]
noncomputable def b4_D4 : List StD := [
([w15,w0,w1,w2,w10],[[217,225],[217,215],[213,214],[217,215],[210,212],[213,223],[218,221],[213,214],[210,212],[213,214]]),
([w16,w0,w1,w3,w10],[[213,223],[213,214],[213,214],[213,214],[210,212],[217,225],[218,221],[217,215],[210,212],[217,215]])]
def b4_D3 : List StD := []
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C4x0 : levelOK true b4_T b4_t 3 (b4_D3.map Prod.fst) ((b4_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 16 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C5x0 : levelOK true b4_T b4_t 4 (b4_D4.map Prod.fst) ((b4_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := levelStep b4_B b4_W b4_I4 (chunks 16 b4_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C6x0 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 16 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_L : LowN true b4_R b4_T 7 := lowSearch b4_B b4_I6 (by decide +kernel)
def b5_T : Nat := 0xfac8e000fac8e000fac8e000fac8e000
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x55555555,5,[1, 3, 4, 2]) := mkSlice (w:=0) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0x33333333,5,[0, 2, 4, 3]) := mkSlice (w:=0) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0xcccccccc,4,[0, 3, 2, 4]) := mkSlice (w:=2) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S4 : SliceN true b5_R b5_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S5 : SliceN true b5_R b5_T (0x33003300,4,[0, 2, 4]) := mkSlice (w:=8) b5_B b2_B b2_L (by decide +kernel)
def b5_Z : List SliceD := [(0x55555555,5,[1, 3, 4, 2]),(0xaaaaaaaa,4,[1, 2, 3, 4]),(0x33333333,5,[0, 2, 4, 3]),(0xcccccccc,4,[0, 3, 2, 4]),(0x50505050,4,[1, 3, 4]),(0x33003300,4,[0, 2, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,b5_S4,b5_S5,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(1,[]),(3,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(13,12),(19,18),(19,17),(13,9),(13,5),(19,3),(14,10),(14,12),(14,6),(22,18),(25,17),(28,24),(28,20),(28,12),(15,7),(25,9),(22,20),(22,6),(25,24),(14,26),(13,21)],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b5_D7 : List StD := [
([w0,w1,w2,w3,w10],[[210,211,0,212,1,275],[210,211,0,213,2],[210,211,0,214,3,275],[210,211,0,215,275],[213,2,212,216,1,275],[214,3,212,217,218],[217,212,1,215,275],[213,2,219,220,3,275],[213,219,2,215,275],[214,220,3,215,275]])]
noncomputable def b5_D6 : List StD := [
([w0,w1,w17,w2,w3,w10],[[0,1],[1],[0,213,2],[0,3,214],[0,211,215,4],[0],[1,2,216],[1,218,3],[1,212,215,5],[4,2,221],[4,3,222],[4,223,275],[2,3,219],[2,213,219],[3,214,220]]),
([w5,w0,w1,w2,w3,w10],[[3],[4,3,217],[4,2,216],[0],[4,223,275],[0,4],[0,4],[0,4],[0,4],[2,3,216],[3,214,224],[3,217,212],[2,3,219],[2,213,219],[3,214,220]]),
([w0,w1,w2,w3,w10,w18],[[0,4],[0,4],[0,4],[0,4],[4,210],[2,213,216],[214,218,217,212],[217,212,215,225],[4,217,1,5],[2,213,219],[2,213,219],[4,2,216],[214,220,215,225],[4,218,3,275],[0]]),
([w19,w0,w1,w2,w3,w10],[[4,211],[4,1,5,226],[4,2,219],[4,222,3,275],[0],[0,4],[0,4],[0,4],[0,4],[2,213,216],[214,218,217,212],[217,212,215,225],[2,213,219],[2,213,219],[214,220,215,225]]),
([w20,w0,w1,w2,w3,w10],[[5,2,210],[2],[1],[5,3,214],[5,223,275],[1,5],[2,210,211],[2,3,214],[2,210,211],[1,5],[1,5],[1,5],[2,3,219],[2,216,219],[3,214,220]]),
([w0,w1,w2,w3,w10,w21],[[1,5],[210,211,213,216],[3,214,218],[210,211,215,227],[5,210,0,4],[1,5],[1,5],[1,5],[5,217],[3,214,220],[213,219,215,227],[5,213,2,275],[3,214,220],[5,3,214],[1]]),
([w22,w0,w1,w2,w3,w10],[[5,0,4,228],[5,212],[5,221,2,275],[5,3,220],[1],[1,5],[210,211,213,216],[3,214,218],[210,211,215,227],[1,5],[1,5],[1,5],[3,214,220],[213,219,215,227],[3,214,220]]),
([w0,w1,w8,w2,w3,w10],[[2,3,211],[2,210,211],[2,210,211],[2,3,211],[2,210,211],[3,217,212],[2,3,212],[3,217,212],[3,217,212],[3],[2],[215,223,275],[2,3],[2,215,219,275],[3,215,220,275]]),
([w0,w1,w11,w2,w3,w10],[[2,210,211],[2,210,275],[2,210,211],[2,210,211],[2,210,211],[217,226,1,5],[2,213,216],[214,218,217,212],[217,212,215,225],[219,2,275],[214,222,3,275],[2],[2,213,220,275],[2,215,275],[214,220,215,225]]),
([w12,w0,w1,w2,w3,w10],[[2,210,211],[217,212,1,5],[213,2,275],[214,220,3,275],[2],[2,210,211],[2,210,211],[2,210,211],[2,210,211],[2,212,219,221],[214,218,217,212],[217,212,215,225],[2,219,221],[2,215,275],[214,220,215,225]]),
([w0,w1,w2,w13,w3,w10],[[3,217,212],[210,211,213,216],[210,228,0,4],[3,214,218],[210,211,215,227],[3,217,212],[3,217,275],[3,214,218],[3,217,212],[213,221,2,275],[3,214,219,275],[213,219,215,227],[220,3,275],[3],[3,215,275]]),
([w14,w0,w1,w2,w3,w10],[[210,211,0,4],[3,217,212],[213,219,2,275],[214,3,275],[3],[3,217,212],[210,211,213,216],[3,211,220,222],[210,211,215,227],[3,217,212],[3,217,212],[3,217,212],[3,219,220,222],[213,219,215,227],[3,215,275]])]
noncomputable def b5_D5 : List StD := [
([w0,w1,w23,w2,w3,w10],[[210,211],[210,211],[210,211],[210,211],[210,211],[217,212],[213,216],[214,218],[217,212],[213,219],[214,220],[215],[213,219],[213,219],[214,220]]),
([w24,w0,w1,w2,w3,w10],[[210,211,4],[217,212,0],[213,219],[214,220],[215],[211,228],[213,216],[214,218],[211,223,4],[213,216],[214,218],[212,223,5],[213,219],[213,219],[214,220]]),
([w0,w1,w2,w3,w10,w25],[[217,212],[213,216],[214,222],[211,223,4],[210,211,4],[213,216],[214,224],[217,212],[217,1,5],[213,219],[213,219],[213,216],[214,220],[214,220],[215]]),
([w0,w26,w1,w2,w3,w10],[[210,211],[210,211],[210,211],[210,211],[210,211],[217,212],[213,219],[214,220],[215],[213,216],[214,218],[217,212],[213,219],[213,219],[214,220]]),
([w0,w1,w2,w27,w3,w10],[[217,212],[213,216],[210,211,228],[218,4],[211,215,227],[213,216],[217,1,5],[217,212],[217,212],[213,216],[213,219],[213,219],[214],[215,225],[218,215,225]]),
([w28,w0,w1,w2,w3,w10],[[210,211],[217,212],[213,219],[214],[215,225],[210,211],[210,211],[210,211],[210,211],[213,216],[217,212],[217,212],[213,219],[213,219],[215,225]]),
([w0,w1,w2,w3,w10,w29],[[210,211],[210,211],[210,211],[210,211],[210,0,4],[216,221],[214,218],[212,223,5],[217,212,5],[214,220],[216,219],[213,216,219],[214,220],[214,218],[215]]),
([w0,w1,w30,w2,w3,w10],[[210,211],[210,211],[210,211],[210,211],[210,211],[217,212],[213,216],[214,218],[217,212],[213,219],[214,220],[215],[213,219],[213,219],[214,220]]),
([w0,w1,w31,w2,w3,w10],[[210,211],[210,0,4],[210,211],[210,211],[210,211],[217,212,226],[213,5],[214,218],[212,215,225],[216],[214,218],[215,227],[213,214,220],[213,215,227],[214,220]]),
([w0,w32,w1,w2,w3,w10],[[210,211],[210,211],[210,211],[210,211],[210,211],[217,212],[213],[214,220],[215,227],[217,212],[214,218],[217,212],[214,220],[215,227],[214,220]]),
([w0,w1,w33,w2,w3,w10],[[210,211],[210,0,4],[210,211],[210,211],[210,211],[217,1,5],[213,216],[214,218],[217,212],[221],[222],[223],[213,219],[213,219],[214,220]]),
([w0,w1,w2,w3,w10,w34],[[210,211],[210,211],[210,211],[210,211],[210,0,4],[217,212],[217,212],[217,212],[217,1,5],[219,221],[219,223,229],[213,219,3],[220,223,230],[214,220,2],[215]]),
([w35,w0,w1,w2,w3,w10],[[210,211],[217,212],[213],[214],[223],[210,211],[210,211],[210,211],[210,211],[217,212],[217,212],[217,212],[219,221],[215,227],[215,225]]),
([w36,w0,w1,w2,w3,w10],[[210,211],[217,212],[213,219],[214,220],[215],[210,211],[210,211],[210,211],[210,211],[213,216],[214,218],[217,212],[213,219],[213,219],[214,220]]),
([w0,w1,w8,w11,w3,w10],[[210,211],[210,211],[210,219,275],[210,211],[210,211],[213,216],[217,226],[217,212],[217,212],[213,219,3],[214],[213,215,229],[219,3],[227],[215,225]]),
([w0,w1,w8,w2,w13,w10],[[210,211],[210,211],[210,211],[210,228],[210,211],[214,218],[217,212],[217,220,275],[217,212],[213],[214,220,2],[214,215,230],[219,220,2],[215,227],[225]]),
([w1,w11,w2,w37,w3,w10],[[217,226],[213,216],[210,211],[214,218],[217,212],[275],[0],[214,222],[2],[210,211],[213,214,220],[2,215],[210,211],[2],[214,220]]),
([w1,w2,w37,w3,w10],[[2,213,216],[4,210,211],[214,218,217,212],[217,212,215,225],[4,2,216],[2,213,220,275],[2,213,215,275],[4,210,211],[2],[214,220,215,225]]),
([w12,w0,w1,w11,w3,w10],[[210,211],[213,216],[0],[213,214,220],[229],[210,211],[210,219,275],[210,211],[210,211],[217,226],[214,218],[217,212],[214,222],[2],[214,220]]),
([w15,w0,w1,w2,w3,w10],[[210,211],[217,212],[213,219],[214],[215,225],[210,211],[210,211],[210,211],[210,211],[213,216],[217,212],[217,212],[213,219],[213,219],[215,225]]),
([w0,w1,w2,w38,w3,w10],[[210,211],[210,211],[210,228],[210,211],[210,211],[217,212],[217,1,5],[214,218],[217,212],[213,219,221],[214,219,221],[215,227],[220],[215,225],[214,215,225]]),
([w0,w2,w13,w3,w39,w10],[[210,211],[210,228],[210,211],[210,211],[210,211],[213,221],[213,219],[213,216],[213,219],[275],[1],[3],[214,218],[3,215],[3]]),
([w0,w2,w3,w39,w10],[[210,211,213,216],[3,214,218],[5,210,217,212],[210,211,215,227],[3,214,219,275],[5,213,217,212],[213,219,215,227],[5,3,214],[3,214,215,275],[3]]),
([w16,w0,w1,w2,w3,w10],[[210,211],[217,212],[213],[214,220],[215,227],[210,211],[210,211],[210,211],[210,211],[217,212],[214,218],[217,212],[214,220],[215,227],[214,220]]),
([w14,w0,w1,w2,w13,w10],[[210,211],[214,218],[213,219],[0],[230],[210,211],[210,211],[210,228],[210,211],[213,216],[217,220,275],[217,212],[213,221],[213,219],[3]]),
([w0,w1,w40,w2,w3,w10],[[210,211],[210,0,4],[210,211],[210,211],[210,211],[217,226],[213,216],[217,212],[217,212],[219],[214,220,222],[215,227],[213,220,222],[213,215,227],[215,225]])]
noncomputable def b5_D4 : List StD := [
([w1,w8,w37,w3,w10],[[213,216],[210,211],[217,212],[217,212],[210,211],[214],[213,215,229],[210,211],[2],[215,225]]),
([w0,w8,w2,w39,w10],[[210,211],[210,211],[210,211],[210,211],[213],[214,218],[214,215,230],[217,212],[215,227],[3]]),
([w12,w1,w37,w3,w10],[[213,216],[2],[213,214,220],[229],[210,211],[214,218],[217,212],[210,211],[2],[214,220]]),
([w14,w0,w2,w39,w10],[[210,211],[213,219],[3],[230],[210,211],[210,211],[210,211],[213,216],[213,219],[3]])]
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C4x0 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 16 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C5x0 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C5x1 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 16 b5_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  · exact b5_C5x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C6x0 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 16 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C7x0 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 16 b5_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  ))
theorem b5_L : LowN true b5_R b5_T 8 := lowSearch b5_B b5_I7 (by decide +kernel)
def b6_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b6_R : List Nat := [0, 1, 2, 3]
def b6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b6_B b2_B b2_L (by decide +kernel)
def b6_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b6_D4 : List StD := [
([w0,w1,w2,w3],[[0],[0],[0],[0],[0],[0]])]
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x0 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b7_B b6_B b6_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S2 : SliceN true b7_R b7_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b7_B b2_B b2_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,b7_S2,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[(21,17),(14,12),(22,20),(14,10),(14,6),(24,16),(21,5),(24,8),(15,13),(15,7),(22,6),(21,13),(25,17),(25,9)],[],[[]])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b7_D6 : List StD := [
([w0,w1,w2,w3,w10],[[0,1],[0,2],[0,2],[0,2],[2,1,210],[2,211,212],[2,211,212],[1,210,213],[1,213,210],[214,215,216,217,275]])]
noncomputable def b7_D5 : List StD := [
([w0,w1,w2,w13,w3,w10],[[211,218],[213,210],[0,2],[214,219],[216,220],[211,213,210],[211,2,275],[211,212],[211,212],[213,1,275],[213,210],[213,210],[215],[217],[214,216,221]]),
([w0,w1,w2,w3,w10,w41],[[211,218],[213,210],[215,222],[217,223],[0,2],[211,213,210],[211,212],[211,212],[211,2,275],[213,210],[213,210],[213,1,275],[215,217,221],[214],[216]]),
([w14,w0,w1,w2,w3,w10],[[0,2],[211,212],[213,210],[214],[217],[211,218],[213,210],[215,222],[216,220],[211,213,210],[211,212],[211,212],[213,210],[213,210],[216,215,275]]),
([w42,w0,w1,w2,w3,w10],[[0,2],[211,212],[213,210],[215],[216],[211,218],[213,210],[214,219],[217,223],[211,213,210],[211,212],[211,212],[213,210],[213,210],[214,217,275]])]
noncomputable def b7_D4 : List StD := [
([w43,w0,w2,w3,w10],[[211,218],[211,213,210],[211,212],[211,212],[213,210],[214,219],[216,220],[213,210],[213,210],[214,215]]),
([w16,w0,w1,w3,w10],[[213,210],[211,213,210],[213,210],[213,210],[211,218],[214,219],[216,220],[211,212],[211,212],[214,215]]),
([w0,w44,w2,w3,w10],[[211,218],[213,210],[215,222],[216,217],[211,213,210],[211,212],[211,212],[213,210],[213,210],[216,217]]),
([w0,w1,w45,w3,w10],[[211,218],[213,210],[215,222],[217,223],[211,213,210],[211,212],[211,212],[213,210],[213,210],[215,217,221]]),
([w14,w42,w0,w1,w2],[[221],[214,219],[211,212],[213,210],[216,220],[211,212],[213,210],[211,218],[213,210],[211,213,210]])]
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x0 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 16 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C5x0 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 16 b7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C6x0 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 16 b7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  ))
theorem b7_L : LowN true b7_R b7_T 7 := lowSearch b7_B b7_I6 (by decide +kernel)
def b8_T : Nat := 0xff88e080c0800000ff88e080c0800000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,22,30),(4,7,23),(5,7,39)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0x5555555555555555,6,[1, 2, 4, 5, 3]) := mkSlice (w:=0) b8_B b1_B b1_L (by decide +kernel)
theorem b8_S1 : SliceN true b8_R b8_T (0xaaaaaaaaaaaaaaaa,7,[3, 1, 2, 4, 5]) := mkSlice (w:=1) b8_B b4_B b4_L (by decide +kernel)
theorem b8_S2 : SliceN true b8_R b8_T (0xf0f0f0f0f0f0f0f0,8,[0, 4, 3, 5, 1]) := mkSlice (w:=4) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S3 : SliceN true b8_R b8_T (0xff00ff00ff00ff00,7,[0, 1, 2, 4, 5]) := mkSlice (w:=8) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S4 : SliceN true b8_R b8_T (0x4444444444444444,5,[2, 4, 5, 3]) := mkSlice (w:=2) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S5 : SliceN true b8_R b8_T (0x88008800880088,4,[2, 4, 5]) := mkSlice (w:=3) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S6 : SliceN true b8_R b8_T (0x5050505050505050,5,[1, 4, 5, 3]) := mkSlice (w:=4) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S7 : SliceN true b8_R b8_T (0xaa00aa00aa00aa00,5,[1, 2, 4, 5]) := mkSlice (w:=9) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S8 : SliceN true b8_R b8_T (0xaaaa0000aaaa0000,4,[2, 3, 5, 1]) := mkSlice (w:=17) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S9 : SliceN true b8_R b8_T (0x4400440044004400,4,[2, 4, 5]) := mkSlice (w:=10) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S10 : SliceN true b8_R b8_T (0xf0f00000f0f0,5,[0, 1, 3, 5]) := mkSlice (w:=4) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S11 : SliceN true b8_R b8_T (0xf0f00000f0f00000,4,[0, 5, 3, 1]) := mkSlice (w:=20) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S12 : SliceN true b8_R b8_T (0xffff00000000,5,[0, 1, 3, 2]) := mkSlice (w:=32) b8_B b0_B b0_L (by decide +kernel)
def b8_Z : List SliceD := [(0x5555555555555555,6,[1, 2, 4, 5, 3]),(0xaaaaaaaaaaaaaaaa,7,[3, 1, 2, 4, 5]),(0xf0f0f0f0f0f0f0f0,8,[0, 4, 3, 5, 1]),(0xff00ff00ff00ff00,7,[0, 1, 2, 4, 5]),(0x4444444444444444,5,[2, 4, 5, 3]),(0x88008800880088,4,[2, 4, 5]),(0x5050505050505050,5,[1, 4, 5, 3]),(0xaa00aa00aa00aa00,5,[1, 2, 4, 5]),(0xaaaa0000aaaa0000,4,[2, 3, 5, 1]),(0x4400440044004400,4,[2, 4, 5]),(0xf0f00000f0f0,5,[0, 1, 3, 5]),(0xf0f00000f0f00000,4,[0, 5, 3, 1]),(0xffff00000000,5,[0, 1, 3, 2])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,b8_S3,b8_S4,b8_S5,b8_S6,b8_S7,b8_S8,b8_S9,b8_S10,b8_S11,b8_S12,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(5,[]),(6,[]),(10,[]),(12,[]),(7,[]),(4,[]),(9,[]),(2,[(0,2,4)]),(2,[(2,2,4)]),(2,[(1,1,4)]),(2,[(3,1,4)]),(8,[]),(2,[(0,3,4)]),(2,[(1,3,4)]),(2,[(3,3,4)]),(2,[(2,3,4)]),(2,[(3,1,2)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(1,[(0,3,4)]),(3,[(0,3,4)]),(2,[(1,1,3)]),(3,[(1,3,4)]),(1,[(2,3,4)]),(3,[(2,3,4)]),(2,[(3,1,3)]),(3,[(3,3,4)]),(11,[]),(2,[(2,2,4),(2,3,5)]),(2,[(1,1,4),(0,3,5)]),(2,[(3,1,4),(2,3,5)]),(2,[(3,3,4),(2,4,5)]),(2,[(3,1,2),(2,3,5)]),(3,[(0,3,4),(2,1,5)]),(1,[(0,3,4),(2,2,5)]),(3,[(0,3,4),(2,2,5)]),(2,[(1,1,3),(0,4,5)]),(3,[(1,3,4),(0,1,5)]),(3,[(1,3,4),(0,2,5)]),(3,[(2,3,4),(3,3,4)])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[(23,22),(45,44),(30,28),(23,19),(30,26),(30,22),(30,14),(46,14),(45,41),(23,21),(45,37),(39,37),(56,40),(45,13),(23,7),(39,7),(51,19),(46,44),(57,41),(31,29),(57,49),(56,24),(51,49),(39,53),(51,35),(39,38),(39,35),(46,38),(23,53),(51,50),(45,29),(57,25),(31,15),(56,48),(46,42),(58,42),(58,26),(60,44),(58,50),(61,29)],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b8_D9 : List StD := [
([w0,w1,w2,w3,w10,w46],[[210,211,0,212,275],[1,213,214],[210,211,0,215,2,275],[210,211,0,216,275],[210,211,0,217,275],[1,213,218],[212,215,2,219,220,275],[219,216,221,222,275],[219,221,217,223,275],[1,213,214],[1,213,218],[1,213,218],[215,220,2,224,275],[215,220,2,225,275],[224,222,225,226,275]])]
noncomputable def b8_D8 : List StD := [
([w47,w0,w1,w2,w3,w10,w46],[[0,210,3],[0],[3,213,1,4],[3,2,4,275],[3,4],[3,4],[0,3],[3,0],[3,0],[3,0],[3,0],[4,212,218,5],[4,212,215,220],[4,212,227],[4,212,227],[4,5,214],[5,213,218],[5,213,218],[4,215,220],[4,215,220],[224,222,225,226,275]]),
([w48,w0,w1,w2,w3,w10,w46],[[3,211],[0],[3,218,5],[3,220,4],[3,228,6,275],[3,223,7,275],[0,3],[3,0],[3,0],[3,0],[3,0],[4,5,218],[4,212,215,220],[4,212,227],[4,212,227],[4,5,214],[5,213,218],[5,213,218],[4,215,220],[4,215,220],[224,222,225,226,275]]),
([w4,w0,w1,w2,w3,w10,w46],[[2],[3,4,229],[3,218,5],[0],[3,228,8],[3,8],[3,0],[3,0],[0,3],[3,0],[3,0],[4,5,218],[2,219,4],[4,219,221],[4,219,221],[2,4],[5,213,218],[5,213,218],[2,4],[2,4],[224,222,225,226,275]]),
([w49,w0,w1,w2,w3,w10,w46],[[3,210],[3,219,9],[3,213,5],[3,2,4,230],[0],[3,226,7],[3,0],[3,0],[3,0],[0,3],[3,0],[9,5,218],[9,219,212],[9,6,219],[9,7,219],[5,213,214],[5,7,213],[5,7,213],[6,215,216,4],[7,215,225,223],[6,216,222]]),
([w50,w0,w1,w2,w3,w10,w46],[[6],[3,221,9],[3,218,5],[3,220,2,4],[0],[3,225,7,275],[3,0],[3,0],[3,0],[0,3],[3,0],[9,5,218],[9,219,212],[9,219,221],[9,219,221],[5,213,214],[5,213,218],[5,213,218],[10,215,220],[10,215,220],[216,222,6,226,7]]),
([w51,w0,w1,w2,w3,w10,w46],[[7],[3,221,9],[3,218,5],[3,220,10],[3,228,6,275],[0],[3,0],[3,0],[3,0],[3,0],[0,3],[9,5,218],[9,219,212],[9,219,221],[9,219,221],[5,10,213],[5,213,218],[5,213,218],[10,224,215,220],[10,215,220],[224,222,7,217,231]]),
([w52,w0,w1,w2,w3,w10,w46],[[3,210],[3,219,9],[3,213,5],[3,2,4,275],[3,224,7],[0],[3,0],[3,0],[3,0],[3,0],[0,3],[9,5,218],[9,219,212],[9,7,219],[9,7,219],[5,10,213],[5,7,213],[5,7,213],[10,7,224],[10,7,215],[7,224,222]]),
([w0,w6,w1,w2,w3,w10,w46],[[4,210,0,275],[4,210,211],[4,10],[2,210,4],[4,10],[4,10],[2],[4,10],[9],[4,10],[4,10],[4,219,232],[2,219,9],[4,219,221],[4,219,221],[2,4],[11,213,218],[11,213,218],[2,4],[2,4],[224,222,225,226,275]]),
([w7,w0,w1,w2,w3,w10,w46],[[9,210,211],[2],[9,218,1,12],[4,220],[9,222,6,275],[9,223,7,275],[9,210,211],[12,9,213],[2,9,210],[9,4],[9,4],[12,9,218],[2,219,9],[9,219,221],[9,219,221],[12,2,213],[12,213,218],[12,213,218],[2,4],[2,4],[224,222,225,226,275]]),
([w0,w53,w1,w2,w3,w10,w46],[[6,210,3,0],[210,211,9,221,227],[6,213,214],[210,211,9,220,4],[6,210,222,228],[7,210,225,217],[6,219,275],[6,213,218],[6,215,2,4],[9],[6,226,7],[6,213,218],[215,220,4,221,227],[6,222,9,233],[7,225,223],[6,213,214],[6,213,218],[6,7,213],[6,215,222,4],[7,215,225,223],[6,226,7]]),
([w0,w1,w2,w3,w10,w21,w46],[[9,210,211],[9,4],[9,210,211],[9,4],[9,210,211],[9,4],[9,219,232],[9,219,212],[9,219,233,6],[6],[9,219,232],[4,10],[13,213,218],[13,9,218],[13,213,218],[4,10],[9,220,4],[4,10],[9,222,275],[224,6,226,7,234],[9,223,7,275]]),
([w54,w0,w1,w2,w3,w10,w46],[[210,9,4,235],[6],[14,213,236],[215,4,10,237],[9],[225,223,7,15,275],[210,211,9,219,212],[14,213,214],[210,211,9,15],[210,235,9,4],[210,235,9,4],[14,213,218],[219,212,9,220,4],[9,6,219,222,275],[219,232,9,223,7,275],[14,213,214],[14,213,236],[14,213,236],[215,220,4,10],[215,220,4,10],[225,226,7,222,275]]),
([w22,w0,w1,w2,w3,w10,w46],[[9,210,0,275],[9,219],[9,1,6,275],[9,230,4],[6,222],[9,231,7],[9,210,211],[9,4],[9,210,211],[9,4],[9,4],[9,6,218],[9,221,227],[9,6,275],[9,7,223],[4,10],[6,213,236],[6,7,213],[4,10],[4,10],[6,224,234]]),
([w0,w55,w1,w2,w3,w10,w46],[[210,235,9,4],[210,211,9,219,212],[16,213,214],[210,211,9,220,4],[210,235,9,4],[210,235,9,4],[7],[16,213,236],[215,237,4,10],[224,234,7,275],[9],[16,213,218],[219,212,9,220,4],[219,9,222,7,224,275],[9,7,219,223,238],[16,213,214],[16,213,236],[16,213,236],[224,216,7,215,4,10],[215,220,4,10],[224,234,7,223,231]]),
([w0,w1,w2,w3,w10,w46,w56],[[9,210,211],[9,4],[9,210,211],[9,4],[9,4],[9,210,0,275],[9,221,232],[9,221,227],[9,7,232],[9,7,238],[9,219],[4,10],[7,213,224,234],[7,213,225,226],[9,1,17,275],[4,10],[4,10],[9,2,4,275],[7,224,234],[9,7,275],[7,223]]),
([w57,w0,w1,w2,w3,w10,w46],[[7,210,3,0],[7,219,275],[7,213,1,18],[7,215,2,4],[7,224,234],[9],[210,211,9,221,227],[18,213,214],[210,211,9,220,4],[7,210,224,216],[7,210,223,231],[18,213,218],[215,220,4,221,227],[7,224,222],[7,223,9,275],[18,213,214],[18,7,213],[18,7,213],[7,224,216],[7,215,223,4],[7,224,234]]),
([w58,w0,w1,w2,w3,w10,w46],[[9,210,211],[7],[9,218,1,19],[9,220,4],[9,222,6,275],[9,223,275],[9,210,211],[19,9,213],[9,210,211],[9,4],[9,4],[19,9,218],[9,219,212],[9,219,222,7],[9,219,7,275],[19,4,214],[19,213,236],[19,213,236],[4,10],[4,10],[224,234,7,225,226]]),
([w0,w1,w2,w13,w3,w10,w46],[[4,210,211],[4,6,214],[4,210,0,275],[2,210,4],[4,6,210],[4,7,210],[4,6,218],[4,219,212],[2,219,4],[4,6,219],[4,7,219],[4,214,6],[2,4],[6,213,236],[6,7,213],[4,215],[2],[4,231,7],[2,4],[2,4],[6,224,234]]),
([w14,w0,w1,w2,w3,w10,w46],[[4,210,211],[4,219,227],[4,218,1,20],[6],[2],[4,223,7,275],[4,210,211],[20,4,214],[2,210,4],[4,210,235],[4,210,235],[20,4,218],[2,219,4],[4,219,221],[4,219,221],[20,2,213],[20,213,236],[20,213,236],[2,4],[2,4],[224,234,15,6]]),
([w0,w1,w2,w59,w3,w10,w46],[[4,210,211],[4,210,239],[4,210,211],[2,210,4],[4,210,235],[4,210,235],[4,219,232],[4,219,227],[2,219,4],[4,219,221],[4,219,221],[4,218,1,21],[21,2,213],[21,213,236],[21,213,236],[7],[4,222,6,275],[2],[2,4],[2,4],[224,234,7,225,226]]),
([w60,w0,w1,w2,w3,w10,w46],[[4,210,0,275],[4,219,212],[4,214,1,22],[4,215],[4,216,7],[2],[4,210,211],[22,4,214],[2,210,4],[4,7,210],[4,7,210],[22,4,218],[2,219,4],[4,7,219],[4,7,219],[22,2,213],[22,7,213],[22,7,213],[2,4],[2,4],[7,224,234]]),
([w0,w1,w2,w3,w61,w10,w46],[[210,211,219,212,23,275],[6,213,214],[210,211,23,215,24,275],[6,239,3,0],[6,210,224,216],[7,210,225,217],[6,213,218],[219,212,215,220,24,275],[6,232,9,275],[6,219,224,275],[7,219,225,223],[6,213,214],[6,213,1,275],[6,213,236],[6,7,213],[6,230,2,4],[6,224,216],[7,215,225,223],[6,234],[7,226],[7,224,225,240]]),
([w0,w1,w2,w3,w10,w46,w62],[[210,211,15,212,275],[25,213,214],[210,211,15,215,26,275],[7,210,234,222],[7,210,226,231],[7,0,3,275],[25,213,218],[219,212,215,220,26,275],[7,219,234,222],[7,219,226,231],[7,9,275],[25,213,214],[25,7,213],[25,7,213],[25,7,275],[7,215,234,222],[7,215,226,231],[7,2,4,275],[7,234,226,240],[7,224],[6]]),
([w63,w0,w1,w2,w3,w10,w46],[[6,210,3,0],[6,219,9,275],[6,213,236],[6,215,2,4],[6,224],[7,226],[210,211,219,212,27,275],[6,213,214],[210,211,27,215,28,275],[6,210,234,222],[7,210,225,217],[6,213,218],[219,212,215,220,28,275],[6,219,234,222],[7,219,225,223],[6,213,214],[6,213,236],[6,7,213],[6,215,234,222],[7,215,225,223],[7,225,234,275]]),
([w64,w0,w1,w2,w3,w10,w46],[[7,210,3,0],[7,219,9,275],[7,213,1,29],[7,215,2,4],[7,234],[6],[210,211,15,212,275],[29,213,214],[210,211,15,215,30,275],[7,210,224,216],[7,210,226,231],[29,213,218],[219,212,215,220,30,275],[7,219,224,275],[7,219,226,231],[29,213,214],[29,7,213],[29,7,213],[7,224,216],[7,215,226,231],[7,224,226,275]])]
noncomputable def b8_D7 : List StD := [
([w65,w0,w1,w2,w10,w46],[[3,210,211],[9,219,212],[4,10],[4,10],[4,10],[3,210,211],[3,4],[3,4],[3,4],[9,5,218],[9,219,221],[9,219,221],[5,213,236],[5,213,236],[224,234,225,226,275]]),
([w47,w0,w1,w2,w3,w61,w10,w46],[[210],[219],[213,214],[215,24,275],[3,4],[224,216],[225,223],[23,212],[213,214],[215,220],[211,3,0],[224,216],[225,217],[213,218],[212,215,220],[212,9,275],[224,212,227],[212,227],[213,214],[213,5,275],[213,236],[213,236],[215,230],[224,216],[215,220],[234],[226],[224,225,240]]),
([w47,w0,w1,w2,w3,w10,w46,w62],[[210],[219],[213,214],[215,26,275],[234,222],[226,231],[3,4],[15,212],[213,214],[215,220],[211,234,222],[211,226,231],[211,3,0],[213,218],[212,215,220],[212,227],[212,227],[212,9,275],[213,214],[213,236],[213,236],[213,5,275],[215,220],[215,220],[215,4,8],[234,226,240],[224],[225]]),
([w63,w47,w0,w1,w2,w3,w10,w46],[[3,4],[211,3,0],[212,227],[213,236],[215,220],[224],[226],[210],[219],[213,214],[215,28,275],[234,222],[225,223],[27,212],[213,214],[215,220],[211,234,222],[225,217],[213,218],[212,215,220],[212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[225,234,275]]),
([w64,w47,w0,w1,w2,w3,w10,w46],[[3,4],[211,3,0],[212,227],[213,236],[215,220],[234],[225],[210],[219],[213,214],[215,30,275],[224,216],[226,231],[15,212],[213,214],[215,220],[224,216],[211,226,231],[213,218],[212,215,220],[224,212,227],[212,227],[213,214],[213,236],[213,236],[224,216],[215,220],[224,226,275]]),
([w0,w1,w2,w3,w10,w66,w46],[[3,15],[3,4],[3,15],[3,4],[3,4],[3,4],[9,5,218],[9,219,212],[9,15,227],[9,15,221],[9,219,227],[4,10],[5,15,236],[5,15,236],[5,213,236],[4,10],[4,10],[4,10],[3],[15,225,228,275],[15,225,7,275]]),
([w0,w1,w67,w2,w3,w10,w46],[[3,210,219,9],[3,4],[3,4],[3,210,220,4],[3,4],[3,4],[9,219,227],[9,5,218],[9,219,212],[9,219,227],[9,219,227],[5,213,236],[4,10],[224,234,15,6],[3],[4,10],[5,213,236],[5,213,236],[4,10],[4,10],[224,234,223,241]]),
([w48,w0,w1,w2,w3,w61,w10,w46],[[211],[219],[213,218],[215,220],[3,6,275],[224,6,275],[225,223],[23,212],[210,239],[210,215,220],[210,239],[210,235],[210,235],[213,218],[212,215,220],[212,9,275],[224,212,227],[212,227],[213,214],[213,5,275],[213,236],[213,236],[215,230],[224,216],[215,220],[234],[226],[224,225,240]]),
([w48,w0,w1,w2,w3,w10,w46,w62],[[211],[219],[213,218],[215,220],[234,228],[226,241],[3,15,275],[15,212],[210,239],[210,215,220],[210,235],[210,235],[210,3,0],[213,218],[212,215,220],[212,227],[212,227],[212,9,275],[213,214],[213,236],[213,236],[213,5,275],[215,220],[215,220],[215,4,8],[234,226,240],[224],[225]]),
([w63,w48,w0,w1,w2,w3,w10,w46],[[3,6,275],[210,235],[212,227],[213,236],[215,220],[224],[226],[211],[219],[213,218],[215,220],[234,228],[225,223],[27,212],[210,239],[210,215,220],[210,235],[210,235],[213,218],[212,215,220],[212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[225,234,275]]),
([w64,w48,w0,w1,w2,w3,w10,w46],[[3,15,7],[210,235],[212,227],[213,236],[215,220],[234],[225],[211],[219],[213,218],[215,220],[224,15,6],[226,241],[15,212],[210,239],[210,215,220],[210,235],[210,235],[213,218],[212,215,220],[224,212,227],[212,227],[213,214],[213,236],[213,236],[224,216],[215,220],[224,226,275]]),
([w4,w0,w1,w2,w3,w61,w10,w46],[[211],[219,229],[213,218],[220],[3,8],[224,242],[225,223],[210,219,212],[210,239],[23,215],[210,239],[210,235],[210,235],[219,232],[219,212],[219,232],[219,221],[219,221],[213,214],[213,5,275],[213,236],[213,236],[215,243],[224,216],[215,237],[234],[226],[224,225,240]]),
([w4,w0,w1,w2,w3,w10,w46,w62],[[211],[219,229],[213,218],[220],[234,228],[226,241],[3,8],[210,219,212],[210,239],[26,210],[210,235],[210,235],[210,3,0],[219,232],[219,212],[219,221],[219,221],[219,9,275],[213,214],[213,236],[213,236],[213,5,275],[215,237],[215,237],[215,2,4],[234,226,240],[224],[225]]),
([w63,w4,w0,w1,w2,w3,w10,w46],[[3,8],[210,235],[219,221],[213,236],[215,237],[224],[226],[211],[219,229],[213,218],[220],[234,228],[225,223],[210,219,212],[210,239],[27,215],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[225,234,275]]),
([w64,w4,w0,w1,w2,w3,w10,w46],[[3,8],[210,235],[219,221],[213,236],[215,237],[234],[225],[211],[219,229],[213,218],[220],[224,242],[226,241],[210,219,212],[210,239],[30,210],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[224,216],[215,237],[224,226,275]]),
([w0,w1,w2,w3,w10,w68,w46],[[3,23],[3,23],[3,23],[3,23],[7],[3,23],[9,5,218],[9,219,212],[9,7,219],[9,219,227],[9,7,219],[5,10,213],[5,7,213],[5,213,244],[5,7,213],[10,7,224],[10,215,237],[10,7,215],[23,7],[7,224,222],[3]]),
([w0,w1,w2,w3,w10,w69,w46],[[3,15],[3,15],[3,15],[3,7,210],[7],[3,15],[9,5,218],[9,219,212],[9,15,221],[9,15,227],[9,7,219],[5,10,213],[5,15,236],[5,15,244],[5,7,213],[15,7],[15,10,237],[10,7,215],[3],[15,217,7],[15,7,217]]),
([w0,w1,w2,w70,w10,w46],[[3,210,211],[3,4],[3,210,211],[3,4],[3,4],[9,5,218],[9,219,212],[9,7,219],[9,7,219],[4,10],[5,7,213],[5,7,213],[4,10],[4,10],[7,224,234]]),
([w71,w1,w2,w3,w10,w46],[[3,210,211],[3,4],[3,210,211],[3,4],[3,4],[9,5,218],[9,219,212],[9,219,221],[9,219,221],[4,10],[5,213,236],[5,213,236],[4,10],[4,10],[224,234,225,226,275]]),
([w0,w6,w1,w2,w3,w61,w10,w46],[[210,23,275],[210,211],[210,239],[210,211],[210,239],[210,235],[210,235],[212],[213,214],[215],[4,10],[224,216],[225,217],[219,232],[24,219],[219,232],[219,221],[219,221],[213,214],[213,11,275],[213,236],[213,236],[220,243],[224,216],[225,223],[234],[226],[224,225,240]]),
([w0,w6,w1,w2,w3,w10,w46,w62],[[210,15,275],[210,211],[210,239],[210,211],[210,235],[210,235],[210,9,4],[212],[213,214],[215],[234,245],[226,246],[4,10],[219,232],[26,219],[219,221],[219,221],[219,9,275],[213,214],[213,236],[213,236],[213,11,275],[220,243],[220,226,231],[220,2,4],[234,226,240],[224],[225]]),
([w63,w0,w6,w1,w2,w3,w10,w46],[[210,235],[4,10],[219,221],[213,236],[220,2,4],[224],[226],[210,27,275],[210,211],[210,239],[210,211],[210,235],[210,235],[212],[213,214],[215],[234,245],[225,217],[219,232],[28,219],[219,221],[219,221],[213,214],[213,236],[213,236],[220,243],[225,223],[225,234,275]]),
([w64,w0,w6,w1,w2,w3,w10,w46],[[210,235],[4,10],[219,221],[213,236],[220,243],[234],[225],[210,15,275],[210,211],[210,239],[210,211],[210,235],[210,235],[212],[213,214],[215],[224,216],[226,246],[219,232],[30,219],[219,221],[219,221],[213,214],[213,236],[213,236],[224,216],[220,226,231],[224,226,275]]),
([w0,w1,w2,w3,w10,w72,w46],[[9,210,211],[9,4],[9,15],[9,4],[9,4],[9,4],[9,219,232],[9,219,212],[9,15,221],[9,15,221],[9,219,221],[4,10],[15,236,222,247],[15,236,1,31],[31,213,236],[4,10],[4,10],[4,10],[9],[15,225,222,275],[15,225,7,275]]),
([w0,w1,w73,w2,w3,w10,w46],[[9,210,211],[9,4],[9,4],[9,210,211],[9,4],[9,4],[9,219,221],[9,219,232],[9,219,212],[9,219,221],[9,219,221],[213,236,1,32],[4,10],[224,234,15,6],[9],[32,4,214],[32,213,236],[32,213,236],[4,10],[4,10],[224,234,223,231]]),
([w7,w0,w1,w2,w3,w61,w10,w46],[[210,211],[212],[213,218],[220],[9,6,275],[224,6,275],[225,223],[210,211],[210,239],[210,211],[210,239],[210,235],[210,235],[219,232],[24,219],[219,232],[219,221],[219,221],[213,214],[213,12,275],[213,236],[213,236],[215,248],[224,216],[215,237],[234],[226],[224,225,240]]),
([w7,w0,w1,w2,w3,w10,w46,w62],[[210,211],[212],[213,218],[220],[234,222],[226,231],[9,15,275],[210,211],[210,239],[210,211],[210,235],[210,235],[210,9,4],[219,232],[26,219],[219,221],[219,221],[219,9,275],[213,214],[213,236],[213,236],[213,12,275],[215,237],[215,237],[215,2,4],[234,226,240],[224],[225]]),
([w63,w7,w0,w1,w2,w3,w10,w46],[[9,6,275],[210,235],[219,221],[213,236],[215,237],[224],[226],[210,211],[212],[213,218],[220],[234,222],[225,223],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[28,219],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[225,234,275]]),
([w64,w7,w0,w1,w2,w3,w10,w46],[[9,15,7],[210,235],[219,221],[213,236],[215,237],[234],[225],[210,211],[212],[213,218],[220],[224,15,6],[226,231],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[30,219],[219,221],[219,221],[213,214],[213,236],[213,236],[224,216],[215,237],[224,226,275]]),
([w54,w0,w1,w2,w3,w10,w46],[[9,4],[6],[15,6,236],[4,10],[9],[15,7,225],[9,210,211],[9,4],[9,15],[9,4],[9,4],[9,6,218],[9,219,212],[9,6],[9,7,219],[4,10],[15,7],[6,7,213],[4,10],[4,10],[15,6]]),
([w0,w1,w2,w3,w10,w74,w46],[[9,210,211],[9,4],[9,210,211],[9,4],[9,4],[9,4],[9,219,232],[9,219,212],[9,7,219],[7],[9,7,219],[4,10],[7,213,224,234],[213,236,1,33],[33,7,213],[4,10],[4,10],[4,10],[7,224,234],[7,224,234],[9]]),
([w75,w0,w1,w2,w3,w10,w46],[[15,210,235],[7],[15,236,31],[15,237,2,4],[15,234],[225,15,7],[15,210,211],[15,31,214],[15,210,211],[15,210,235],[15,7,210],[31,213,218],[219,212,215,220],[15,7],[7,219,223,226],[31,213,214],[15,7],[31,7,213],[15,7],[7,215,223,226],[15,224,222]]),
([w54,w0,w1,w2,w3,w10,w76,w46],[[210,235],[7],[213,236],[215,237],[224],[7],[15,225],[210,211],[210,239],[210,211],[210,235],[210,211],[210,235],[219,232],[219,212],[7,219],[7],[219,232],[213,214],[213,236],[213,218],[213,236],[215,220],[215,220],[215,220],[222,9,6],[225,15],[223]]),
([w0,w1,w2,w3,w10,w76,w46],[[210,211,219,212],[210,239,213,214],[210,211,215,220],[7,210,224,216],[210,211,3,0],[7,210,225,217],[219,232,213,218],[219,212,215,220],[7,219,224,222],[7],[7,219,225,275],[213,214,215,243],[7,213,224,222],[213,218,1,34],[34,7,213],[7,224,216],[215,220,2,4],[7,215,225,217],[7,224,222],[7,224,222],[15]]),
([w54,w22,w0,w2,w3,w46],[[9,233,275],[9,4],[6,213,236],[4,10],[7,224,225,223],[9,210,219,212],[9,219,232],[9,219,212],[9,219,232],[9,4],[9,210,211],[9,4],[4,10],[6,7,213],[4,10]]),
([w54,w0,w55,w1,w2,w3,w10,w46],[[210,235],[7],[7],[213,236],[215,237],[224],[223,7,275],[210,235],[210,211],[210,239],[210,211],[210,235],[210,235],[232],[213,236],[215,237],[222,15,6],[225],[219,213,218],[219,212],[9,222],[9,223],[213,214],[213,236],[213,236],[215,220],[215,220],[223,231]]),
([w54,w0,w1,w2,w3,w61,w46],[[210,235,224,216],[6],[6,213,236],[224,216,215,237],[234,6,275],[7,224,225,223],[210,211,219,212],[6,213,214],[210,211,215,220],[6,239,222,228],[7,210,225,217],[6,213,218],[219,212,215,220],[6,232,222,9],[7,219,225,223],[6,213,214],[6,213,222,247],[6,7,213],[6,243,222,4],[7,215,225,223],[15]]),
([w54,w64,w0,w1,w2,w3,w46],[[15,224,7],[15,210,235],[6],[15,224,236,31],[15,224,216],[15,7,224],[15,210,235],[15,7],[15,7],[15,7],[6],[15,210,211],[15,31,214],[15,210,211],[15,7,210],[31,213,218],[219,212,215,220],[7,219,226,231],[31,213,214],[31,7,213],[7,215,226,231]]),
([w77,w1,w2,w3,w10,w46],[[3,210,211],[3,4],[3,210,211],[3,4],[3,4],[9,5,218],[9,212,221],[9,6,212],[9,7,212],[4,10],[5,7,213],[5,7,213],[4,10],[4,10],[6,224,234]]),
([w0,w32,w1,w3,w10,w46],[[9,4],[9,210,211],[9,210,211],[9,4],[9,4],[9,6,218],[4,10],[6,213,236],[6,7,213],[9,221,227],[9,6,232],[9,7,223],[4,10],[4,10],[6,224,234]]),
([w0,w55,w1,w2,w3,w10,w78,w46],[[210,235],[210,211],[210,239],[210,211],[210,235],[210,211],[210,235],[232],[213,236],[215,237],[7,15],[6],[226],[219,213,218],[219,212],[219,7],[7],[7,219],[213,214],[213,236],[213,218],[213,236],[215,220],[215,220],[215,220],[224],[223,231],[223,231]]),
([w0,w1,w2,w3,w10,w78,w46],[[15,210,211],[15,31,214],[15,210,211],[15,210,235],[15,210,211],[15,7,210],[31,213,218],[219,212,215,220],[15,7],[7],[7,219,223,226],[31,213,214],[15,7],[15,218,31],[31,7,213],[15,7],[15,220,2,4],[7,215,223,226],[15,224],[15,223,7],[15,7,223]]),
([w75,w0,w55,w1,w2,w3,w10,w46],[[210,235],[6],[7],[213,236],[215,237],[234],[275],[210,235],[210,211],[210,239],[210,211],[210,235],[210,235],[232],[213,236],[215,237],[7,15],[226],[219,213,218],[219,212],[219,7],[7,219],[213,214],[213,236],[213,236],[224,216],[215,220],[224,222]]),
([w79,w1,w2,w3,w10,w46],[[3,210,211],[3,4],[3,210,211],[3,4],[3,4],[9,5,218],[9,212,221],[9,7,212],[9,7,212],[4,10],[5,7,213],[5,7,213],[4,10],[4,10],[7,224,234]]),
([w0,w1,w80,w3,w10,w46],[[9,210,211],[9,4],[9,210,211],[9,4],[9,4],[17,9],[9,221,227],[9,7,232],[9,7,231],[4,10],[7,213,224,234],[17,7],[4,10],[4,10],[7,224,234]]),
([w0,w1,w2,w81,w10,w46],[[9,210,211],[9,4],[9,210,211],[9,4],[9,4],[9,219,232],[9,219,227],[9,7,219],[9,7,219],[4,10],[7,213,224,234],[7,213,225,226],[4,10],[4,10],[7,224,234]]),
([w0,w1,w2,w3,w82,w46],[[9,210,211],[9,4],[9,210,211],[9,4],[9,4],[9,6,218],[9,221,227],[9,6,219],[9,7,223],[4,10],[6,213,236],[6,7,213],[4,10],[4,10],[6,224,234]]),
([w83,w0,w1,w2,w3,w46],[[9,4],[9,7,219],[7,213,224,234],[4,10],[7,224,234],[9,210,211],[9,4],[9,210,211],[9,4],[9,219,232],[9,219,212],[9,7,219],[4,10],[7,213,225,226],[4,10]]),
([w0,w55,w1,w2,w3,w10,w46],[[9,4],[9,210,211],[9,4],[9,210,211],[9,4],[9,4],[7],[213,236,1,35],[4,10],[7,224,234],[9],[35,9,218],[9,219,212],[9,7,219],[9,35],[35,4,214],[35,7,213],[35,7,213],[4,10],[4,10],[7,224,234]]),
([w57,w58,w0,w2,w3,w10],[[9,238,7],[9,4],[7,219,226],[4,10],[7,219,225],[9,210,211],[9,221,232],[9,221,223],[9,7,232],[9,4],[9,210,211],[9,4],[4,10],[7,213,224,234],[4,10]]),
([w0,w1,w2,w3,w10,w84,w46],[[9,210,211],[9,4],[9,15],[9,4],[9,4],[9,4],[9,31,218],[9,219,212],[9,15,222],[7],[9,7,219],[4,10],[15,7],[15,236,31],[31,7,213],[4,10],[4,10],[4,10],[9],[15,225,7],[15,7,225]]),
([w85,w1,w2,w3,w10,w46],[[3,210,211],[3,4],[3,210,211],[3,4],[3,4],[9,5,218],[9,219,212],[9,6,219],[9,7,219],[4,10],[5,7,213],[5,7,213],[4,10],[4,10],[6,224,234]]),
([w0,w1,w2,w3,w10,w86,w46],[[4,210,211],[4,210,239],[24,210,4],[4,7,210],[4,210,235],[4,7,210],[4,219,232],[24,219,4],[4,7,219],[4,219,221],[4,7,219],[24,4],[7,213,224,234],[213,236,1,36],[36,7,213],[24,4],[7],[24,4],[24,7],[7,224,234],[4]]),
([w0,w1,w2,w3,w10,w87,w46],[[4,210,211],[4,31,214],[26,15,210],[4,31,235],[4,31,235],[4,7,210],[4,31,218],[26,219,4],[4,15,221],[4,15,221],[4,7,219],[26,4],[15,7],[15,236,31],[31,7,213],[26,4],[7],[26,4],[4],[15,225,7],[26,7]]),
([w88,w1,w2,w3,w10,w46],[[3,210,211],[3,4],[3,210,211],[3,4],[3,4],[9,5,218],[9,219,212],[9,7,219],[9,7,219],[4,10],[5,7,213],[5,7,213],[4,10],[4,10],[7,224,234]]),
([w89,w0,w1,w2,w3,w10,w46],[[210,211,3,0],[6],[6,213,218],[215,220,2,4],[6,224,222],[7,225,223],[210,211,232,275],[6,213,214],[210,211,215,220],[6,210,224,216],[7,210,225,217],[6,213,218],[215,220,232,37],[6,224,222],[7,225,223],[6,213,214],[6,213,236],[6,7,213],[6,224,216],[7,215,225,223],[6,224,222]]),
([w90,w0,w1,w3,w10,w46],[[6,213,214],[6,213,218],[6,213,214],[6,213,236],[6,7,213],[210,211,219,212,38,275],[210,211,38,215,39,275],[6,210,224,216],[7,210,225,217],[219,212,215,220,39,275],[6,219,224,222],[7,219,225,223],[6,224,216],[7,215,225,223],[6,224,234]]),
([w91,w1,w2,w3,w10,w46],[[3,210,211],[3,210,239],[3,210,211],[3,7,210],[3,7,210],[9,5,218],[9,219,212],[9,7,219],[9,7,219],[5,10,213],[5,7,213],[5,7,213],[10,7,215],[10,7,215],[7,216,234]]),
([w0,w92,w1,w2,w3,w10,w46],[[210,211,3,0],[210,211,15,275],[210,239,213,214],[210,211,215,220],[7,210,234,222],[7,210,223,231],[15],[213,218,1,40],[215,220,2,4],[7,234,222],[7,223,226],[40,213,218],[215,220,41,275],[7,234,222],[7,223,226],[40,213,214],[40,7,213],[40,7,213],[7,215,234,222],[7,215,223,226],[7,223,226]]),
([w0,w92,w2,w3,w10,w46],[[210,211,15,212,275],[40,213,214],[210,211,15,215,41,275],[7,210,234,222],[7,210,223,231],[40,213,218],[219,212,215,220,41,275],[7,219,234,222],[7,219,223,226],[40,213,214],[40,7,213],[40,7,213],[7,215,234,222],[7,215,223,226],[7,223,226]]),
([w93,w0,w2,w3,w10,w46],[[9,210,211],[9,219,232],[9,219,212],[9,7,219],[9,7,219],[9,4],[9,210,211],[9,4],[9,4],[4,10],[7,213,224,234],[7,213,225,226],[4,10],[4,10],[7,224,234]]),
([w0,w1,w94,w3,w10,w46],[[210,211,15,212,275],[210,239,15,214,31,275],[210,211,15,215,42,275],[7,210,234,222],[7,210,226,231],[219,232,213,218,31,275],[219,212,215,220,42,275],[7,219,234,222],[7,219,226,231],[213,214,31,243,42,275],[25,213,234,15],[25,6],[7,215,234,222],[7,215,226,231],[7,234,226,240]]),
([w0,w1,w2,w95,w10,w46],[[4,210,211],[4,210,239],[4,210,211],[4,7,210],[4,7,210],[4,219,232],[4,219,212],[4,7,219],[4,7,219],[4,214,215,243],[7,213,224,234],[7,213,225,226],[4,7,215],[4,7,215],[7,224,234]]),
([w0,w96,w1,w2,w3,w10,w46],[[210,235,3,0],[210,211,219,212],[6,213,214],[210,211,215,220],[6,210,234,222],[7,210,225,217],[6],[6,213,236],[215,237,2,4],[6,234,222],[7,225,223],[6,213,218],[219,212,215,220],[6,219,234,222],[7,219,225,223],[6,213,214],[6,213,236],[6,7,213],[6,215,234,222],[7,215,225,223],[6,234,231,7]]),
([w63,w64,w0,w1,w2,w3],[[7,240],[6,210,224,216],[6,219,224,231],[6,213,236],[6,224,216],[7,210,225,217],[7,219,225,223],[6,7,213],[7,215,225,223],[210,211,15,212,275],[6,213,214],[210,211,15,215,43,275],[6,213,218],[219,212,215,220,43,275],[6,213,214]])]
noncomputable def b8_D6 : List StD := [
([w65,w0,w1,w2,w61,w10,w46],[[210,211],[219,212],[213,214],[215,243],[224,216],[215,220],[210,211],[210,239],[210,239],[210,235],[210,235],[219,232],[219,232],[219,221],[219,221],[213,5,275],[213,236],[213,236],[234],[226],[224,225,240]]),
([w65,w0,w1,w2,w10,w46,w62],[[210,211],[219,212],[213,214],[215,220],[215,220],[215,4,10],[210,211],[210,239],[210,235],[210,235],[210,3,4],[219,232],[219,221],[219,221],[219,9,275],[213,236],[213,236],[213,5,275],[234,226,240],[224],[225]]),
([w63,w65,w0,w1,w2,w10,w46],[[215,220],[210,235],[219,221],[213,236],[224],[226],[210,211],[219,212],[213,214],[215,220],[215,220],[210,211],[210,239],[210,235],[210,235],[219,232],[219,221],[219,221],[213,236],[213,236],[225,234,275]]),
([w64,w65,w0,w1,w2,w10,w46],[[215,220],[210,235],[219,221],[213,236],[234],[225],[210,211],[219,212],[213,214],[224,216],[215,220],[210,211],[210,239],[210,235],[210,235],[219,232],[219,221],[219,221],[213,236],[213,236],[224,226,275]]),
([w89,w47,w0,w2,w3,w10,w46],[[219,212,0],[212,0],[213,218],[212,4],[224,222],[212,227],[210],[213,214],[215,232,37],[224,216],[225,223],[213,214],[215,220],[224,216],[225,217],[213,214],[213,236],[213,236],[224,216],[215,220],[224,222]]),
([w90,w47,w0,w1,w3,w10,w46],[[213,214],[213,214],[213,218],[213,214],[213,236],[213,236],[210],[219],[215,39,275],[224,216],[225,223],[38,212],[215,220],[224,216],[225,217],[212,215,220],[224,222],[212,227],[224,216],[215,220],[224,234]]),
([w47,w0,w92,w2,w3,w10,w46],[[210],[15],[213,214],[215,41,275],[234,222],[223,226],[212,0],[213,214],[215,220],[211,234,222],[211,223,231],[213,218],[212,4],[224,212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[223,226]]),
([w47,w0,w1,w94,w3,w10,w46],[[210],[219],[213,214],[215,42,275],[234,222],[226,231],[15,212],[213,214],[215,220],[211,234,222],[211,226,231],[213,218],[212,215,220],[212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[234,226,240]]),
([w63,w64,w47,w0,w1,w2,w3],[[240],[224,216],[224,216],[224,231],[213,236],[224,216],[225,223],[225,217],[212,227],[213,236],[215,220],[210],[219],[213,214],[215,43,275],[15,212],[213,214],[215,220],[213,218],[212,215,220],[213,214]]),
([w0,w1,w2,w3,w61,w66,w46],[[210,219,212],[210,239],[210,215,220],[210,239],[210,235],[210,235],[219,232],[219,212],[219,232],[219,227],[219,227],[213,214],[213,228,5],[213,236],[213,236],[215,243],[224,216],[215,220],[234],[226],[224,7]]),
([w0,w1,w2,w3,w10,w97,w46],[[210,219,212],[210,239],[210,215,220],[210,235],[210,239],[210,235],[219,232],[219,212],[219,227],[219,232],[219,227],[213,214],[213,236],[213,218],[213,236],[224,216],[215,220],[215,220],[224,228],[224,228],[223]]),
([w0,w1,w2,w3,w10,w98,w46],[[210,212,232],[210,239],[210,215,220],[210,235],[210,239],[210,235],[213,218],[212,232],[224,228],[219,212,232],[212,227],[213,214],[213,236],[213,218],[213,236],[224,216],[215,220],[215,220],[224,228],[224,228],[225,223]]),
([w89,w48,w0,w2,w3,w10,w46],[[219],[210,239],[213,218],[212,4],[224,222],[212,227],[211],[213,218],[215,220],[224,228],[225,223],[210,239],[210,215,220],[210,235],[210,235],[213,214],[213,236],[213,236],[224,216],[215,220],[224,222]]),
([w90,w48,w0,w1,w3,w10,w46],[[213,218],[210,239],[213,218],[213,214],[213,236],[213,236],[211],[219],[215,220],[224,228],[225,223],[38,212],[210,215,220],[210,235],[210,235],[212,215,220],[224,222],[212,227],[224,216],[215,220],[224,234]]),
([w0,w1,w99,w2,w3,w10,w46],[[210,212,15],[210,211,0],[210,239],[210,215,220],[210,235],[210,235],[15],[213,218],[212,215,220],[212,227],[212,227],[213,218],[215,220],[224,234,228],[225,223,226],[213,214],[213,236],[213,236],[215,220],[215,220],[223,226]]),
([w48,w0,w92,w2,w3,w10,w46],[[211],[219],[213,218],[215,220],[234,228],[223,226],[210,212,0],[210,239],[210,215,220],[210,235],[210,235],[213,218],[212,4],[224,212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[223,226]]),
([w48,w0,w1,w94,w3,w10,w46],[[211],[219],[213,218],[215,220],[234,228],[226,241],[15,212],[210,239],[210,215,220],[210,235],[210,235],[213,218],[212,215,220],[212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[234,226,240]]),
([w100,w0,w1,w2,w3,w10,w46],[[210,235],[219,227],[213,236],[215,237],[224,234,228],[225,223],[210,219,212],[210,239],[210,215,220],[210,235],[210,235],[219,213,218],[219,212],[219,227],[219,227],[213,214],[213,236],[213,236],[215,220],[215,220],[225,241]]),
([w63,w64,w48,w0,w1,w2,w3],[[240],[224,241],[210,235],[224,231],[213,236],[224,216],[225,223],[210,235],[212,227],[213,236],[215,220],[211],[219],[213,218],[215,220],[15,212],[210,239],[210,215,220],[213,218],[212,215,220],[213,214]]),
([w90,w4,w0,w1,w3,w10,w46],[[213,218],[210,239],[219,232],[213,214],[213,236],[213,236],[211],[219,229],[220],[224,242],[225,223],[210,219,212],[38,215],[210,235],[210,235],[219,212],[219,221],[219,221],[224,216],[215,237],[224,234]]),
([w4,w0,w92,w2,w3,w10,w46],[[211],[219,229],[213,218],[220],[234,228],[223,226],[210,219,212],[210,239],[41,210],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[223,226]]),
([w4,w0,w1,w94,w3,w10,w46],[[211],[219,229],[213,218],[220],[234,228],[226,241],[210,219,212],[210,239],[42,210],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[234,226,240]]),
([w63,w64,w4,w0,w1,w2,w3],[[240],[224,242],[210,235],[219,221],[213,236],[224,216],[225,223],[210,235],[219,221],[213,236],[215,237],[211],[219,229],[213,218],[220],[210,219,212],[210,239],[43,210],[219,232],[219,212],[213,214]]),
([w71,w1,w2,w3,w61,w10,w46],[[210,211],[210,239],[210,211],[210,239],[210,235],[210,235],[219,232],[219,212],[219,232],[219,221],[219,221],[213,214],[213,5,275],[213,236],[213,236],[215,243],[224,216],[215,220],[234],[226],[224,225,240]]),
([w71,w1,w2,w3,w10,w46,w62],[[210,211],[210,239],[210,211],[210,235],[210,235],[210,3,4],[219,232],[219,212],[219,221],[219,221],[219,9,275],[213,214],[213,236],[213,236],[213,5,275],[215,220],[215,220],[215,4,8],[234,226,240],[224],[225]]),
([w63,w71,w1,w2,w3,w10,w46],[[210,235],[219,221],[213,236],[215,220],[224],[226],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,220],[215,220],[225,234,275]]),
([w64,w71,w1,w2,w3,w10,w46],[[210,235],[219,221],[213,236],[215,220],[234],[225],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[224,216],[215,220],[224,226,275]]),
([w90,w0,w6,w1,w3,w10,w46],[[210,239],[213,214],[219,232],[213,214],[213,236],[213,236],[210,38,275],[210,211],[210,211],[210,235],[210,235],[212],[215],[224,216],[225,217],[39,219],[219,221],[219,221],[224,216],[225,223],[224,234]]),
([w0,w6,w92,w2,w3,w10,w46],[[210,15,275],[210,211],[210,239],[210,211],[210,235],[210,235],[41,219],[213,214],[215],[234,245],[223,246],[219,232],[219,2],[219,221],[219,221],[213,214],[213,236],[213,236],[220,243],[220,223,226],[223,226]]),
([w0,w6,w1,w94,w3,w10,w46],[[210,15,275],[210,211],[210,239],[210,211],[210,235],[210,235],[212],[213,214],[215],[234,245],[226,246],[219,232],[42,219],[219,221],[219,221],[213,214],[213,236],[213,236],[220,243],[220,226,231],[234,226,240]]),
([w63,w64,w0,w6,w1,w2,w3],[[240],[210,235],[224,216],[219,221],[213,236],[224,216],[210,235],[225,217],[219,221],[213,236],[225,223],[210,15,275],[210,211],[210,239],[210,211],[212],[213,214],[215],[219,232],[43,219],[213,214]]),
([w0,w1,w2,w3,w61,w72,w46],[[210,211],[210,239],[210,211],[210,239],[210,235],[210,235],[219,232],[219,212],[219,232],[219,221],[219,221],[213,214],[213,222,247],[213,236],[213,236],[215,243],[224,216],[215,237],[234],[226],[224,7]]),
([w0,w1,w2,w3,w10,w101,w46],[[210,211],[210,239],[210,211],[210,235],[210,211],[210,235],[219,232],[219,212],[219,221],[219,232],[219,221],[213,214],[213,236],[213,218],[213,236],[224,216],[215,243],[215,237],[224,222],[224,222],[223]]),
([w0,w1,w2,w3,w10,w102,w46],[[210,211],[210,239],[210,211],[210,235],[210,211],[210,235],[219,232],[219,37],[219,221],[37,219],[219,221],[213,214],[213,236],[213,218],[213,236],[224,216],[215,243],[215,237],[224,222],[224,222],[225,223]]),
([w90,w7,w0,w1,w3,w10,w46],[[213,218],[210,239],[219,232],[213,214],[213,236],[213,236],[210,211],[212],[220],[224,222],[225,223],[210,211],[210,211],[210,235],[210,235],[39,219],[219,221],[219,221],[224,216],[215,237],[224,234]]),
([w0,w1,w103,w2,w3,w10,w46],[[210,211],[210,211],[210,239],[210,211],[210,235],[210,235],[41,219],[219,232],[219,41],[219,221],[219,221],[213,218],[215,220,2],[224,234,222],[225,223,226],[213,214],[213,236],[213,236],[215,237],[215,237],[223,226]]),
([w7,w0,w92,w2,w3,w10,w46],[[210,211],[212],[213,218],[220],[234,222],[223,226],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,2],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[223,226]]),
([w7,w0,w1,w94,w3,w10,w46],[[210,211],[212],[213,218],[220],[234,222],[226,231],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[42,219],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[234,226,240]]),
([w104,w0,w1,w2,w3,w10,w46],[[210,235],[219,221],[213,236],[215,237],[224,234,222],[225,223],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[225,231]]),
([w63,w64,w7,w0,w1,w2,w3],[[240],[224,231],[210,235],[219,221],[213,236],[224,216],[225,223],[210,235],[219,221],[213,236],[215,237],[210,211],[212],[213,218],[220],[210,211],[210,239],[210,211],[219,232],[43,219],[213,214]]),
([w0,w55,w1,w2,w3,w10,w76],[[210,235],[210,211],[210,239],[210,211],[210,235],[210,211],[232],[213,236],[215,237],[224,225,15],[7],[219,213,218],[219,212],[219,7],[7],[213,214],[213,236],[213,218],[224,216],[215,220],[224,222]]),
([w54,w105,w0,w2,w3,w46],[[9],[9,4],[15,6,236],[4,10],[15,7,225],[9,4],[6,213,236],[4,10],[7,219,225,223],[9,4],[9,15],[9,4],[4,10],[6,7,213],[4,10]]),
([w54,w0,w1,w2,w3,w106,w46],[[210,235],[233],[213,236],[215,237],[224],[225,223],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,212],[6],[219,232],[213,214],[213,236],[213,236],[215,237],[215,220],[15]]),
([w107,w0,w92,w2,w3,w10,w46],[[210],[219],[213,214],[215,41,275],[234,222],[223,226],[15,212],[213,214],[215,220],[211,234,222],[211,223,231],[213,218],[212,215,220],[212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[223,226]]),
([w108,w0,w92,w2,w3,w10,w46],[[211],[219],[213,218],[215,220],[234,228],[223,226],[15,212],[210,239],[210,215,220],[210,235],[210,235],[213,218],[212,215,220],[212,227],[212,227],[213,214],[213,236],[213,236],[215,220],[215,220],[223,226]]),
([w0,w109,w92,w2,w3,w10,w46],[[210,15,275],[210,211],[210,239],[210,211],[210,235],[210,235],[212],[213,214],[215],[234,245],[223,246],[219,232],[41,219],[219,221],[219,221],[213,214],[213,236],[213,236],[220,243],[220,223,226],[223,226]]),
([w110,w0,w92,w2,w3,w10,w46],[[210,211],[212],[213,218],[220],[234,222],[223,226],[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[41,219],[219,221],[219,221],[213,214],[213,236],[213,236],[215,237],[215,237],[223,226]]),
([w111,w0,w1,w94,w3,w10,w46],[[210],[219,212],[213],[215,220],[234,15,6],[226,249],[219,212],[15,214],[215,220],[239,234,222],[239,226,231],[219,232],[219,212],[219,221],[219,221],[214,215,243],[214,244],[214,244],[215,220],[215,220],[234,226,240]]),
([w0,w112,w1,w94,w3,w10,w46],[[210,211],[210,211],[210,239],[210,211],[210,235],[210,235],[219],[213],[215,220],[234,15,6],[226,6,275],[31,232],[215,220],[232,234,222],[232,226,231],[215,243],[40,234],[40,218],[215,220],[215,220],[234,226,240]]),
([w113,w0,w1,w94,w3,w10,w46],[[210,211],[219],[218],[215,220],[234,247],[226,249],[210,211],[210,239],[210,211],[210,235],[210,235],[31,232],[215,220],[232,234,222],[232,226,231],[213,214],[213,236],[213,236],[215,220],[215,220],[234,226,240]]),
([w0,w1,w114,w94,w3,w10,w46],[[210,211],[210,211],[210,239],[210,211],[210,235],[210,235],[219,212],[219,232],[219,212],[219,221],[219,221],[214],[215],[234,247],[226,249],[42,213],[213,236],[213,236],[234,222],[226,231],[234,226,240]])]
noncomputable def b8_D5 : List StD := [
([w90,w65,w0,w1,w10,w46],[[213,214],[210,239],[219,232],[213,236],[213,236],[210,211],[219,212],[224,216],[215,220],[210,211],[210,235],[210,235],[219,221],[219,221],[224,234]]),
([w65,w0,w92,w2,w10,w46],[[210,211],[219,212],[213,214],[215,220],[215,220],[210,211],[210,239],[210,235],[210,235],[219,232],[219,221],[219,221],[213,236],[213,236],[223,226]]),
([w65,w0,w1,w94,w10,w46],[[210,211],[219,212],[213,214],[215,220],[215,220],[210,211],[210,239],[210,235],[210,235],[219,232],[219,221],[219,221],[213,236],[213,236],[234,226,240]]),
([w63,w64,w65,w0,w1,w2],[[240],[224,216],[210,235],[219,221],[213,236],[215,220],[210,235],[219,221],[213,236],[210,211],[219,212],[213,214],[210,211],[210,239],[219,232]]),
([w90,w71,w1,w3,w10,w46],[[210,239],[219,232],[213,214],[213,236],[213,236],[210,211],[210,211],[210,235],[210,235],[219,212],[219,221],[219,221],[224,216],[215,220],[224,234]]),
([w71,w92,w2,w3,w10,w46],[[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,220],[215,220],[223,226]]),
([w71,w1,w94,w3,w10,w46],[[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,220],[215,220],[234,226,240]]),
([w63,w64,w71,w1,w2,w3],[[240],[210,235],[219,221],[213,236],[224,216],[210,235],[219,221],[213,236],[215,220],[210,211],[210,239],[210,211],[219,232],[219,212],[213,214]]),
([w115,w0,w92,w2,w10,w46],[[210,211],[219,212],[213,214],[215,220],[215,220],[210,211],[210,239],[210,235],[210,235],[219,232],[219,221],[219,221],[213,236],[213,236],[223,226]]),
([w116,w92,w2,w3,w10,w46],[[210,211],[210,239],[210,211],[210,235],[210,235],[219,232],[219,212],[219,221],[219,221],[213,214],[213,236],[213,236],[215,220],[215,220],[223,226]]),
([w117,w0,w1,w94,w3,w10],[[210,211],[219,232],[213,218],[215,220],[234,226,240],[210,211],[210,239],[210,211],[210,235],[219,232],[219,212],[219,234,222],[213,214],[213,225],[215,220]])]
def b8_D4 : List StD := []
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x0 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 16 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x0 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x1 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x2 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x3 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 16 b8_D6 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  · exact b8_C6x1
  · exact b8_C6x2
  · exact b8_C6x3
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x0 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x1 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x2 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x3 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x4 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 16 b8_D7 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  · exact b8_C7x1
  · exact b8_C7x2
  · exact b8_C7x3
  · exact b8_C7x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C8x0 : levelOK true b8_T b8_t 7 (b8_D7.map Prod.fst) ((b8_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C8x1 : levelOK true b8_T b8_t 7 (b8_D7.map Prod.fst) ((b8_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I8 : LevelN true b8_T 8 b8_D8 := levelStep b8_B b8_W b8_I7 (chunks 16 b8_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C8x0
  · exact b8_C8x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C9x0 : levelOK true b8_T b8_t 8 (b8_D8.map Prod.fst) ((b8_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I9 : LevelN true b8_T 9 b8_D9 := levelStep b8_B b8_W b8_I8 (chunks 16 b8_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C9x0
  ))
theorem b8_L : LowN true b8_R b8_T 10 := lowSearch b8_B b8_I9 (by decide +kernel)
def b9_T : Nat := 0xfa88a888c8888888fa88a080c8808080
def b9_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,11,27),(5,13,45),(6,3,67)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xffffffffffffffff,10,[5, 3, 4, 1, 2, 0]) := mkSlice (w:=0) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0xffffffffffffffff,10,[5, 3, 4, 1, 2, 0])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[[]])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b9_D10 : List StD := [
([w0,w1,w2,w3,w10,w46,w118],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b9_D9 : List StD := []
theorem b9_I9 : LevelN true b9_T 9 b9_D9 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C10x0 : levelOK true b9_T b9_t 9 (b9_D9.map Prod.fst) ((b9_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I10 : LevelN true b9_T 10 b9_D10 := levelStep b9_B b9_W b9_I9 (chunks 16 b9_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C10x0
  ))
theorem b9_L : LowN true b9_R b9_T 11 := lowSearch b9_B b9_I10 (by decide +kernel)
def b10_T : Nat := 0xfcfcfca0fc000000fcfcfca0fc000000
def b10_R : List Nat := [0, 1, 2, 3, 4, 5]
def b10_E : List (Nat × Nat × Nat) := [(0,36,37),(1,24,26),(2,24,28),(3,18,26),(4,10,26),(5,5,37)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0x505050505050505,5,[3, 4, 5, 1]) := mkSlice (w:=0) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0x1111111111111111,5,[3, 4, 5, 2]) := mkSlice (w:=0) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0x404040404040404,4,[3, 4, 5]) := mkSlice (w:=2) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S3 : SliceN true b10_R b10_T (0xa0a0a0a0a0a0a0a,5,[3, 4, 5, 1]) := mkSlice (w:=1) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S4 : SliceN true b10_R b10_T (0xff00ff00000000,4,[0, 1, 4, 2]) := mkSlice (w:=32) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S5 : SliceN true b10_R b10_T (0xffff00000000,4,[0, 1, 3, 2]) := mkSlice (w:=32) b10_B b3_B b3_L (by decide +kernel)
def b10_Z : List SliceD := [(0x505050505050505,5,[3, 4, 5, 1]),(0x1111111111111111,5,[3, 4, 5, 2]),(0x404040404040404,4,[3, 4, 5]),(0xa0a0a0a0a0a0a0a,5,[3, 4, 5, 1]),(0xff00ff00000000,4,[0, 1, 4, 2]),(0xffff00000000,4,[0, 1, 3, 2])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[]),(5,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[(28,24),(29,25),(39,35),(26,18),(42,34),(26,10),(37,5),(42,10),(50,18),(26,24),(27,25),(27,19),(27,11),(28,20),(28,12)],[],[[]])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b10_D7 : List StD := [
([w0,w1,w2,w3,w10,w46],[[0,1],[0,210,211],[0,1],[0,1],[0,1],[0,210,212],[2,3],[2,3],[2,3],[0,210,212],[0,210,212],[0,210,212],[213,214,4,215,5,275],[213,214,4,216,217],[215,4,216,5,218]])]
noncomputable def b10_D6 : List StD := [
([w0,w1,w2,w3,w10,w41,w46],[[219,220],[210,211],[213,221],[215,222],[0,1],[216,217],[219,210,212],[219,4],[219,5],[219,2,3],[219,4],[213,223],[215,224],[210,212],[210,212],[4,215],[214],[213,5],[4],[215,4],[216,217]])]
def b10_D5 : List StD := []
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x0 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 16 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x0 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 16 b10_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  ))
theorem b10_L : LowN true b10_R b10_T 8 := lowSearch b10_B b10_I7 (by decide +kernel)
def b11_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b11_R : List Nat := [0, 1, 2, 3]
def b11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b11_B b2_B b2_L (by decide +kernel)
def b11_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],[[]])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b11_D4 : List StD := [
([w0,w1,w2,w3],[[0],[0],[0],[0],[0],[0]])]
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C4x0 : levelOK true b11_T b11_t 3 (b11_D3.map Prod.fst) ((b11_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 16 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_L : LowN true b11_R b11_T 5 := lowSearch b11_B b11_I4 (by decide +kernel)
def b12_T : Nat := 0xfefcfe00c0c00000fefcfe00c0c00000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,40,41),(1,20,22),(2,18,22),(3,33,41),(4,6,22),(5,9,41)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0x5555555555555555,7,[3, 4, 1, 2, 5]) := mkSlice (w:=0) b12_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0x4444444444444444,4,[2, 3, 5, 4]) := mkSlice (w:=2) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0x5050505050505050,4,[1, 3, 5, 4]) := mkSlice (w:=4) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S3 : SliceN false b12_R b12_T (0x55005500550055,5,[1, 2, 5, 4]) := mkSlice (w:=0) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S4 : SliceN false b12_R b12_T (0x8888888888888888,4,[2, 3, 5, 4]) := mkSlice (w:=3) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S5 : SliceN false b12_R b12_T (0x5500550055005500,5,[4, 1, 2, 5]) := mkSlice (w:=8) b12_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b12_S6 : SliceN false b12_R b12_T (0xaa00aa00aa00aa,5,[1, 2, 5, 4]) := mkSlice (w:=1) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S7 : SliceN false b12_R b12_T (0x55000000550000,4,[1, 2, 5]) := mkSlice (w:=16) b12_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b12_S8 : SliceN false b12_R b12_T (0xaaaa0000aaaa0000,5,[3, 1, 2, 5]) := mkSlice (w:=17) b12_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b12_S9 : SliceN false b12_R b12_T (0x3333333300000000,4,[0, 4, 2, 3]) := mkSlice (w:=32) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S10 : SliceN false b12_R b12_T (0xf0f0f0f00000000,4,[0, 4, 1, 3]) := mkSlice (w:=32) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S11 : SliceN false b12_R b12_T (0xff000000ff000000,5,[0, 1, 2, 5]) := mkSlice (w:=24) b12_B b11_B (lower_down b11_L) (by decide +kernel)
def b12_Z : List SliceD := [(0x5555555555555555,7,[3, 4, 1, 2, 5]),(0x4444444444444444,4,[2, 3, 5, 4]),(0x5050505050505050,4,[1, 3, 5, 4]),(0x55005500550055,5,[1, 2, 5, 4]),(0x8888888888888888,4,[2, 3, 5, 4]),(0x5500550055005500,5,[4, 1, 2, 5]),(0xaa00aa00aa00aa,5,[1, 2, 5, 4]),(0x55000000550000,4,[1, 2, 5]),(0xaaaa0000aaaa0000,5,[3, 1, 2, 5]),(0x3333333300000000,4,[0, 4, 2, 3]),(0xf0f0f0f00000000,4,[0, 4, 1, 3]),(0xff000000ff000000,5,[0, 1, 2, 5])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,b12_S8,b12_S9,b12_S10,b12_S11,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(5,[]),(7,[]),(1,[]),(9,[]),(8,[]),(6,[]),(2,[]),(10,[]),(0,[(0,2,3)]),(0,[(0,2,4)]),(0,[(0,3,4)]),(4,[]),(11,[])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[(22,29),(22,27),(41,56),(42,56),(44,56),(41,39),(52,39),(41,15),(50,39),(22,15),(41,49),(50,27),(22,39),(50,49),(44,39),(44,15),(52,49),(42,39),(50,56),(52,56),(41,27),(52,29),(41,29),(42,15)],[(50,29,49,22,27,41),(52,27,49,22,29,41),(22,56,29,42,27,44),(42,49,56,50,39,41),(22,39,29,50,27,52)],[[]])
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b12_D8 : List StD := [
([w0,w1,w2,w3,w10,w46],[[0,210,275],[0,211,275],[0,212],[0,212],[0,212],[211,213,210,214,275],[210,215,1,2],[213,216,3,275],[217,210,213,275],[211,215,1,2],[214,218,3,275],[217,211,214,275],[219,3,220],[221,215,1,2,275],[222,3,217,275]])]
noncomputable def b12_D7 : List StD := [
([w1,w17,w2,w3,w10,w46],[[],[211,214,210,223,4,5],[210,215,4,1],[216,3,6],[217,5,210,223],[6,212],[6,1,224],[6,212],[6,225,275],[211,215,1,2],[6,218],[217,5,211,251],[6,219],[221,5,1,7],[6,219]]),
([w1,w2,w119,w3,w10,w46],[[211,213,210,226,8,9],[7,212],[7,215],[6,216],[217,9,210,252],[],[7,215],[6,218],[217,9,211,226],[7,227],[7,212],[7,221,275],[7,220],[7,215],[6,219]]),
([w0,w120,w1,w2,w3,w10,w46],[[5,7],[223,5],[226,9],[227,212,10],[219,212],[225,5],[],[],[215,1,2],[218,3,5],[217,5],[4,8,275],[215,228],[213,216],[217,5],[215,229],[214,218],[217,5],[219,220],[221,5],[222,230]]),
([w0,w1,w2,w121,w3,w10,w46],[[210,4],[211,8],[4,212,7],[227,212,4],[219,212],[225,212,4],[4,8,275],[],[210,215],[216,210,275],[217,210,4],[],[211,215],[218,211,275],[217,211,8],[215,4,1],[4,253,275],[217,4,275],[219,220],[221,215,275],[222,230]]),
([w0,w53,w1,w2,w3,w10,w46],[[3,6],[3,6],[211,212,6],[227,3],[212,216],[225,5],[],[5,211,8],[3,2,5],[],[230,5],[5,211,275],[215,3],[3],[217,5],[211,215],[214,216,275],[217,5],[220,3],[221,5],[230,5]]),
([w0,w55,w1,w2,w3,w10,w46],[[5,7],[210,5],[211,252],[227,212,11],[219,212],[225,5],[],[5,8,275],[215,1,2],[222,3,5],[],[5,210],[210,215],[216,210,5],[217,5],[211,215],[214,218],[217,5],[219,220],[5,231],[222,230]]),
([w0,w1,w2,w3,w10,w46,w56],[[223,4],[211,9],[227,212,4],[219,212],[225,5],[4,212,0],[4,213],[215,228],[213,216],[217,5],[],[211,215],[214,218],[217,5],[4,9,275],[219,220],[221,5],[4,1],[222,230],[4,254,275],[]]),
([w0,w1,w11,w2,w3,w10,w46],[[210,212,6],[3,6],[3,6],[227,3],[212,218],[225,9],[9,210,4],[9,210,275],[210,215],[213,218,275],[217,9],[],[3,2,9],[],[9,232],[215,3],[3],[217,9],[220,3],[221,9],[230,9]]),
([w0,w1,w122,w2,w3,w10,w46],[[210,251],[9,7],[211,9],[227,212,12],[219,212],[221,9],[9,4,275],[9,211],[210,215],[213,216],[217,9],[],[215,1,2],[222,3,9],[],[211,215],[218,211,9],[217,5],[219,220],[221,9],[222,230]]),
([w0,w1,w2,w3,w10,w46,w123],[[210,5],[226,8],[227,212,8],[219,212],[225,5],[8,212,0],[8,214],[210,215],[213,216],[217,5],[8,5,275],[215,229],[214,218],[217,5],[],[219,220],[231,5],[8,1],[222,232],[8,254,275],[]]),
([w0,w1,w2,w59,w10,w46],[[1,7],[1,7],[1,227],[1,212],[1,212],[211,213,5,210,275],[1,215],[3,216],[210,213,5,221,231],[1,215],[3,218],[211,214,9,221,231],[1,220],[],[3,219]]),
([w0,w1,w2,w3,w61,w10,w46],[[210,212,6],[211,212,6],[227,3],[212,3],[219,212],[225,212,3],[211,213,210,214],[210,215],[213,4,5],[213,219,5],[217,210,213],[211,215],[214,8,9],[214,219,9],[217,211,214],[220,3],[219,220],[3,215],[],[],[3]])]
noncomputable def b12_D6 : List StD := [
([w1,w124,w2,w3,w10,w46],[[11],[5,210],[210,215],[216,6],[225,5],[226,212,8],[224,7],[222,212],[],[211,215],[214,218],[5,211,251],[219,220],[231,5],[222,6]]),
([w1,w2,w125,w3,w10,w46],[[9,211],[223,212,4],[210,215],[213,216],[9,210,252],[12],[211,215],[218,6],[9,233],[227,7],[222,212],[],[219,220],[221,9],[222,6]]),
([w0,w120,w121,w3,w10,w46],[[211,5],[223,4],[227,212,4],[219,212],[233,5],[],[211,215],[218,211,5],[217,5],[215,228],[213,4],[217,5],[219,220],[221,5],[222,230]]),
([w0,w53,w2,w121,w3,w10,w46],[[210],[211],[212,6],[227],[212],[233],[211,5],[],[210],[],[230],[],[211],[211,255],[217],[215],[213],[217],[220],[221],[230]]),
([w0,w1,w11,w121,w3,w10,w46],[[210],[211],[212,6],[227],[212],[233],[211,5],[],[210],[255],[217],[],[211],[],[232],[215],[214],[217],[220],[221],[230]]),
([w0,w1,w2,w126,w3,w46],[[210,4],[211,8],[219,212,13],[227,212,4],[233,212,4],[4,213],[216,210,213],[210,215],[217,210,213],[218,211,214],[211,215],[217,211,214],[219,253],[222,230],[221,253]]),
([w0,w1,w2,w127,w3,w10,w46],[[210],[211],[212,13],[227],[219],[217,4],[211,5],[9],[210],[216],[217],[5],[211],[218],[217],[215],[222],[],[219],[217,275],[222]]),
([w0,w1,w2,w121,w59,w10,w46],[[210],[211],[212,7],[227],[219],[221],[5],[],[215],[216],[210,221],[],[215],[218],[211,231],[215],[253],[221,275],[220],[],[222]]),
([w0,w53,w1,w11,w2,w3,w46],[[218],[212,6],[216],[212,6],[227],[233],[],[218,4],[218],[215,14],[230],[216],[213,255],[215],[217],[],[215,14],[232],[215],[217],[221]]),
([w0,w1,w128,w3,w10,w46],[[210,5],[211,8],[227,212,8],[219,212],[233,5],[8,214],[210,215],[216,210,5],[217,5],[211,215],[214,8],[217,5],[219,220],[231,5],[222,230]]),
([w0,w1,w80,w3,w10,w46],[[223,4],[211,9],[227,212,4],[219,212],[233,5],[4,213],[215,228],[213,216],[217,5],[211,215],[214,218],[217,5],[219,220],[221,5],[222,230]]),
([w0,w1,w2,w3,w82,w46],[[223,4],[211,9],[227,212,4],[219,212],[233,5],[4,213],[215,228],[213,216],[217,5],[211,215],[214,218],[217,5],[219,220],[221,5],[222,230]]),
([w0,w2,w129,w3,w10,w46],[[211,9],[210,4],[227,212,4],[219,212],[233,9],[4,213],[211,215],[218,211,9],[217,9],[210,215],[213,4],[217,9],[219,220],[221,9],[222,230]]),
([w0,w130,w2,w3,w10,w46],[[210,5],[226,8],[227,212,8],[219,212],[233,5],[8,214],[210,215],[213,216],[217,5],[215,229],[214,218],[217,5],[219,220],[231,5],[222,230]]),
([w0,w1,w2,w3,w131,w46],[[210,5],[226,8],[227,212,8],[219,212],[233,5],[8,214],[210,215],[213,216],[217,5],[215,229],[214,218],[217,5],[219,220],[231,5],[222,232]])]
noncomputable def b12_D5 : List StD := [
([w0,w1,w2,w127,w59,w10],[[210],[211],[221],[227],[219],[211,5],[9],[217],[216],[5],[217],[218],[215],[222],[230]])]
def b12_D4 : List StD := []
theorem b12_I4 : LevelN false b12_T 4 b12_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C5x0 : levelOK false b12_T b12_t 4 (b12_D4.map Prod.fst) ((b12_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 16 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C6x0 : levelOK false b12_T b12_t 5 (b12_D5.map Prod.fst) ((b12_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN false b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 16 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C7x0 : levelOK false b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN false b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 16 b12_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C8x0 : levelOK false b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN false b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 16 b12_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  ))
theorem b12_L : LowN false b12_R b12_T 9 := lowSearch b12_B b12_I8 (by decide +kernel)
def b13_T : Nat := 0xfef08800fef08800fef08800fef08800
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN false b13_R b13_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S1 : SliceN false b13_R b13_T (0xcccccccc,4,[0, 2, 4, 3]) := mkSlice (w:=2) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S2 : SliceN false b13_R b13_T (0xf0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S3 : SliceN false b13_R b13_T (0xff00ff00,5,[2, 0, 1, 4]) := mkSlice (w:=8) b13_B b11_B (lower_down b11_L) (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3]),(0xcccccccc,4,[0, 2, 4, 3]),(0xf0f0f0f,5,[0, 1, 4, 3]),(0xff00ff00,5,[2, 0, 1, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[(11,13),(25,24),(26,24),(20,19),(26,19),(20,7),(11,14),(25,19),(11,7)],[(25,7,19,11,13,20),(26,13,24,11,14,20)],[[]])
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b13_D6 : List StD := [
([w0,w1,w2,w3,w10],[[210,211,0,212,251],[1,213],[2,214],[215,211,216,3,252],[1,213],[2,217],[215,210,212,0,251],[1,2],[1,213],[2,218]])]
def b13_D5 : List StD := []
theorem b13_I5 : LevelN false b13_T 5 b13_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x0 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN false b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 16 b13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  ))
theorem b13_L : LowN false b13_R b13_T 7 := lowSearch b13_B b13_I6 (by decide +kernel)
def b14_T : Nat := 0xfffef000fffef000fffef000fffef000
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,1,17)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b14_B b11_B b11_L (by decide +kernel)
def b14_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],[[]])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b14_D5 : List StD := [
([w0,w1,w2,w3,w10],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b14_D4 : List StD := []
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C5x0 : levelOK true b14_T b14_t 4 (b14_D4.map Prod.fst) ((b14_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I5 : LevelN true b14_T 5 b14_D5 := levelStep b14_B b14_W b14_I4 (chunks 16 b14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C5x0
  ))
theorem b14_L : LowN true b14_R b14_T 6 := lowSearch b14_B b14_I5 (by decide +kernel)
def b15_T : Nat := 0xfffac000fffac000fffac000fffac000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b15_B b6_B b6_L (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],[[]])
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b15_D5 : List StD := [
([w0,w1,w2,w3,w10],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b15_D4 : List StD := []
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C5x0 : levelOK true b15_T b15_t 4 (b15_D4.map Prod.fst) ((b15_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 16 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_L : LowN true b15_R b15_T 6 := lowSearch b15_B b15_I5 (by decide +kernel)
def b16_T : Nat := 0xe8000000e8000000e8000000e8000000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,25,29),(3,19,27),(4,11,27)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0xff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) b16_B b0_B b0_L (by decide +kernel)
def b16_Z : List SliceD := [(0xff00ff00,5,[0, 1, 2, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],[[]])
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b16_D5 : List StD := [
([w0,w1,w2,w3,w10],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b16_D4 : List StD := []
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C5x0 : levelOK true b16_T b16_t 4 (b16_D4.map Prod.fst) ((b16_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 16 b16_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  ))
theorem b16_L : LowN true b16_R b16_T 6 := lowSearch b16_B b16_I5 (by decide +kernel)
def b17_T : Nat := 0xfac00000fac00000fac00000fac00000
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
def b17_Z : List SliceD := []
theorem b17_Y : ∀ s ∈ b17_Z, SliceN false b17_R b17_T s := by
  intro s h; cases h
def b17_C : List (Nat × List (Nat × Nat × Nat)) := []
def b17_t : Tabs := (b17_C.map (mkCut false b17_Z),[(22,21),(22,19),(28,21),(22,15),(28,26),(25,19),(25,15),(22,26)],[],[[]])
theorem b17_W : TabsP false b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b17_D4 : List StD := [
([w0,w1,w2,w3,w10],[[210],[211],[212],[213],[214],[215],[216],[217],[216],[213]])]
def b17_D3 : List StD := []
theorem b17_I3 : LevelN false b17_T 3 b17_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C4x0 : levelOK false b17_T b17_t 3 (b17_D3.map Prod.fst) ((b17_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I4 : LevelN false b17_T 4 b17_D4 := levelStep b17_B b17_W b17_I3 (chunks 16 b17_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C4x0
  ))
theorem b17_L : LowN false b17_R b17_T 5 := lowSearch b17_B b17_I4 (by decide +kernel)
def b18_T : Nat := 0xfff8f000fff8f000fff8f000fff8f000
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b18_B b2_B b2_L (by decide +kernel)
def b18_Z : List SliceD := [(0x11111111,4,[2, 3, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],[[]])
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b18_D5 : List StD := [
([w0,w1,w2,w3,w10],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b18_D4 : List StD := []
theorem b18_I4 : LevelN true b18_T 4 b18_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C5x0 : levelOK true b18_T b18_t 4 (b18_D4.map Prod.fst) ((b18_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I5 : LevelN true b18_T 5 b18_D5 := levelStep b18_B b18_W b18_I4 (chunks 16 b18_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C5x0
  ))
theorem b18_L : LowN true b18_R b18_T 6 := lowSearch b18_B b18_I5 (by decide +kernel)
def b19_T : Nat := 0xffa8c080ffa8c080ffa8c080ffa8c080
def b19_R : List Nat := [0, 1, 2, 3, 4]
def b19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0xaaaaaaaa,5,[3, 1, 2, 4]) := mkSlice (w:=1) b19_B b11_B b11_L (by decide +kernel)
def b19_Z : List SliceD := [(0xaaaaaaaa,5,[3, 1, 2, 4])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],[[]])
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b19_D5 : List StD := [
([w0,w1,w2,w3,w10],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b19_D4 : List StD := []
theorem b19_I4 : LevelN true b19_T 4 b19_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C5x0 : levelOK true b19_T b19_t 4 (b19_D4.map Prod.fst) ((b19_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I5 : LevelN true b19_T 5 b19_D5 := levelStep b19_B b19_W b19_I4 (chunks 16 b19_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C5x0
  ))
theorem b19_L : LowN true b19_R b19_T 6 := lowSearch b19_B b19_I5 (by decide +kernel)
def b20_T : Nat := 0xfa88a888c8888888fa88a080c8808080
def b20_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,11,27),(5,13,45),(6,3,67)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN false b20_R b20_T (0xff00ff00ff00ff00ff00ff00ff00ff00,8,[6, 5, 1, 2, 4, 0]) := mkSlice (w:=8) b20_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b20_S1 : SliceN false b20_R b20_T (0xffffffff00000000ffffffff00000000,9,[6, 2, 4, 1, 3, 0]) := mkSlice (w:=32) b20_B b12_B b12_L (by decide +kernel)
theorem b20_S2 : SliceN false b20_R b20_T (0xffffffffffffffff,10,[5, 3, 4, 1, 2, 0]) := mkSlice (w:=0) b20_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b20_S3 : SliceN false b20_R b20_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[3, 5, 6, 4, 1]) := mkSlice (w:=1) b20_B b13_B b13_L (by decide +kernel)
theorem b20_S4 : SliceN false b20_R b20_T (0xaaaa0000aaaa0000aaaa0000aaaa0000,6,[2, 6, 3, 5, 1]) := mkSlice (w:=17) b20_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b20_S5 : SliceN false b20_R b20_T (0x3300330033003300,5,[0, 2, 4, 5]) := mkSlice (w:=8) b20_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b20_S6 : SliceN false b20_R b20_T (0xcc00cc0000000000cc00cc00,5,[6, 2, 4, 0]) := mkSlice (w:=10) b20_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b20_S7 : SliceN false b20_R b20_T (0xcccc0000cccc0000cccc0000cccc0000,6,[5, 6, 2, 3, 0]) := mkSlice (w:=18) b20_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b20_S8 : SliceN false b20_R b20_T (0x3333333300000000,5,[0, 2, 4, 3]) := mkSlice (w:=32) b20_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b20_S9 : SliceN false b20_R b20_T (0xcccccccc00000000cccccccc00000000,6,[6, 3, 2, 4, 0]) := mkSlice (w:=34) b20_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b20_S10 : SliceN false b20_R b20_T (0x33333333333333330000000000000000,6,[0, 2, 4, 3, 5]) := mkSlice (w:=64) b20_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b20_S11 : SliceN false b20_R b20_T (0xcccccccccccccccc,7,[5, 3, 4, 2, 0]) := mkSlice (w:=2) b20_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b20_S12 : SliceN false b20_R b20_T (0xf000f000f000f000f000f000f000f00,5,[5, 6, 1, 4, 0]) := mkSlice (w:=8) b20_B b17_B b17_L (by decide +kernel)
theorem b20_S13 : SliceN false b20_R b20_T (0xf0f00000f0f00000,4,[0, 5, 3, 1]) := mkSlice (w:=20) b20_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b20_S14 : SliceN false b20_R b20_T (0xf0f0f0f000000000f0f0f0f00000000,5,[3, 6, 1, 4, 0]) := mkSlice (w:=32) b20_B b17_B b17_L (by decide +kernel)
theorem b20_S15 : SliceN false b20_R b20_T (0xf0f0f0f000000000,4,[1, 4, 3, 0]) := mkSlice (w:=36) b20_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b20_S16 : SliceN false b20_R b20_T (0xf0f0f0f0f0f0f0f,6,[1, 3, 5, 0, 4]) := mkSlice (w:=0) b20_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b20_S17 : SliceN false b20_R b20_T (0xff000000ff000000ff000000ff00,5,[5, 6, 1, 2, 0]) := mkSlice (w:=8) b20_B b17_B b17_L (by decide +kernel)
theorem b20_S18 : SliceN false b20_R b20_T (0xff00ff0000000000ff00ff0000000000,6,[1, 6, 2, 4, 0]) := mkSlice (w:=40) b20_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b20_S19 : SliceN false b20_R b20_T (0xff00ff00ff00ff000000000000000000,6,[5, 2, 4, 1, 0]) := mkSlice (w:=72) b20_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b20_S20 : SliceN false b20_R b20_T (0xffff000000000000ffff00000000,5,[3, 6, 1, 2, 0]) := mkSlice (w:=32) b20_B b17_B b17_L (by decide +kernel)
theorem b20_S21 : SliceN false b20_R b20_T (0xffff000000000000,4,[1, 2, 3, 0]) := mkSlice (w:=48) b20_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b20_S22 : SliceN false b20_R b20_T (0xffff0000ffff0000,8,[2, 5, 0, 1, 3]) := mkSlice (w:=16) b20_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b20_S23 : SliceN false b20_R b20_T (0xffffffff,6,[3, 4, 0, 2, 1]) := mkSlice (w:=0) b20_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b20_S24 : SliceN false b20_R b20_T (0xffffffff000000000000000000000000,7,[2, 4, 1, 3, 0]) := mkSlice (w:=96) b20_B b13_B b13_L (by decide +kernel)
def b20_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[6, 5, 1, 2, 4, 0]),(0xffffffff00000000ffffffff00000000,9,[6, 2, 4, 1, 3, 0]),(0xffffffffffffffff,10,[5, 3, 4, 1, 2, 0]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[3, 5, 6, 4, 1]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,6,[2, 6, 3, 5, 1]),(0x3300330033003300,5,[0, 2, 4, 5]),(0xcc00cc0000000000cc00cc00,5,[6, 2, 4, 0]),(0xcccc0000cccc0000cccc0000cccc0000,6,[5, 6, 2, 3, 0]),(0x3333333300000000,5,[0, 2, 4, 3]),(0xcccccccc00000000cccccccc00000000,6,[6, 3, 2, 4, 0]),(0x33333333333333330000000000000000,6,[0, 2, 4, 3, 5]),(0xcccccccccccccccc,7,[5, 3, 4, 2, 0]),(0xf000f000f000f000f000f000f000f00,5,[5, 6, 1, 4, 0]),(0xf0f00000f0f00000,4,[0, 5, 3, 1]),(0xf0f0f0f000000000f0f0f0f00000000,5,[3, 6, 1, 4, 0]),(0xf0f0f0f000000000,4,[1, 4, 3, 0]),(0xf0f0f0f0f0f0f0f,6,[1, 3, 5, 0, 4]),(0xff000000ff000000ff000000ff00,5,[5, 6, 1, 2, 0]),(0xff00ff0000000000ff00ff0000000000,6,[1, 6, 2, 4, 0]),(0xff00ff00ff00ff000000000000000000,6,[5, 2, 4, 1, 0]),(0xffff000000000000ffff00000000,5,[3, 6, 1, 2, 0]),(0xffff000000000000,4,[1, 2, 3, 0]),(0xffff0000ffff0000,8,[2, 5, 0, 1, 3]),(0xffffffff,6,[3, 4, 0, 2, 1]),(0xffffffff000000000000000000000000,7,[2, 4, 1, 3, 0])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN false b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,b20_S1,b20_S2,b20_S3,b20_S4,b20_S5,b20_S6,b20_S7,b20_S8,b20_S9,b20_S10,b20_S11,b20_S12,b20_S13,b20_S14,b20_S15,b20_S16,b20_S17,b20_S18,b20_S19,b20_S20,b20_S21,b20_S22,b20_S23,b20_S24,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(22,[]),(1,[]),(2,[]),(3,[]),(5,[]),(0,[]),(22,[(0,2,3)]),(8,[]),(2,[(0,3,5)]),(11,[]),(1,[(0,3,5)]),(4,[]),(6,[]),(24,[]),(22,[(0,0,2)]),(1,[(0,1,5)]),(2,[(0,4,5)]),(1,[(1,1,5)]),(2,[(1,4,5)]),(22,[(0,2,4)]),(1,[(0,4,5)]),(2,[(0,1,5)]),(2,[(1,1,5)]),(1,[(0,2,5)]),(22,[(0,1,2)]),(2,[(0,0,5)]),(2,[(0,3,4)]),(7,[]),(9,[]),(22,[(0,3,4)]),(2,[(0,1,3)]),(22,[(0,1,3)]),(2,[(0,0,3)]),(22,[(0,0,4)]),(1,[(0,1,4)]),(2,[(0,1,4)]),(2,[(1,1,4)]),(22,[(1,0,4)]),(18,[]),(1,[(0,1,2)]),(2,[(0,0,4)]),(1,[(0,2,4)]),(22,[(0,1,4)]),(2,[(0,0,1)]),(13,[]),(2,[(0,3,5),(1,4,6)]),(10,[]),(15,[]),(3,[(0,0,4)]),(22,[(0,2,3),(0,4,5)]),(3,[(0,3,4)]),(3,[(0,1,4)]),(22,[(0,2,3),(0,1,5)]),(1,[(0,3,5),(0,4,5)]),(22,[(0,2,3),(0,2,4)]),(17,[]),(1,[(0,3,5),(0,2,5)]),(22,[(0,2,3),(0,1,2)]),(22,[(0,2,3),(0,3,4)]),(19,[]),(24,[(0,2,4)]),(1,[(0,3,5),(0,2,4)]),(3,[(0,0,3)]),(24,[(0,0,4)]),(2,[(0,4,5),(0,1,3)]),(12,[]),(3,[(1,0,4)]),(11,[(0,3,4)]),(2,[(0,4,5),(0,0,3)]),(3,[(0,0,1)]),(2,[(0,4,5),(0,0,1)]),(3,[(0,1,3)]),(21,[]),(2,[(1,4,5),(0,3,6)]),(24,[(1,0,4)]),(2,[(1,4,5),(0,1,3)]),(0,[(1,3,5)]),(11,[(1,3,4)]),(22,[(1,0,2)]),(2,[(1,4,5),(0,0,3)]),(2,[(1,4,5),(0,1,6)]),(1,[(1,1,5),(0,4,6)]),(1,[(1,1,5),(0,2,6)]),(2,[(1,4,5),(0,2,6)]),(2,[(1,4,5),(0,0,6)]),(2,[(1,4,5),(0,0,1)]),(22,[(0,2,4),(0,3,5)]),(11,[(0,1,4)]),(2,[(0,1,5),(1,4,6)]),(22,[(0,2,4),(1,0,5)]),(20,[]),(22,[(0,2,4),(0,1,5)]),(24,[(0,3,4)]),(2,[(0,1,5),(0,0,6)]),(16,[]),(1,[(0,4,5),(0,2,4)]),(2,[(0,1,5),(0,0,1)]),(2,[(1,1,5),(0,3,6)]),(2,[(1,1,5),(0,4,6)]),(22,[(1,2,4)]),(2,[(1,1,5),(0,2,6)]),(2,[(1,1,5),(0,0,6)]),(1,[(0,2,5),(1,1,6)]),(11,[(0,2,4)]),(4,[(1,0,1)]),(24,[(0,1,4)]),(22,[(0,1,2),(1,0,5)]),(2,[(0,0,5),(1,4,6)]),(6,[(1,0,1)]),(23,[]),(22,[(0,1,2),(0,1,4)]),(11,[(0,1,2)]),(2,[(0,1,3),(1,4,6)]),(22,[(0,3,4),(0,1,5)]),(22,[(0,3,4),(0,1,4)]),(7,[(1,1,2)]),(9,[(1,0,2)]),(22,[(1,0,3)]),(2,[(0,0,3),(1,4,6)]),(22,[(0,1,3),(0,1,4)]),(24,[(0,0,3)]),(1,[(0,1,4),(0,2,4)]),(2,[(1,1,4),(0,5,6)]),(22,[(1,0,4),(0,3,5)]),(22,[(0,0,1)]),(3,[(0,2,4)]),(22,[(0,0,3)]),(24,[(0,1,3)]),(18,[(1,1,2)]),(3,[(0,0,2)]),(3,[(0,2,3)]),(1,[(0,2,4),(1,5,6)]),(2,[(0,0,1),(1,4,6)]),(22,[(1,0,1)]),(1,[(1,1,2)]),(24,[(0,2,4),(0,3,4)]),(10,[(0,0,3)]),(1,[(0,3,5),(0,4,5),(0,2,4)]),(1,[(0,3,5),(0,2,4),(1,6,7)]),(22,[(0,2,3),(1,4,5)]),(0,[(1,3,4)]),(1,[(0,3,5),(1,1,2)]),(4,[(1,1,2)]),(3,[(0,0,3),(1,2,5)]),(6,[(1,0,2)]),(10,[(0,2,3)]),(3,[(1,0,4),(0,3,5)]),(3,[(1,0,4),(0,1,5)]),(22,[(0,0,2),(1,4,5)]),(3,[(0,1,3),(1,2,5)]),(24,[(1,0,4),(0,3,5)]),(2,[(1,4,5),(0,1,3),(0,1,6)]),(24,[(1,0,4),(0,1,5)]),(2,[(1,4,5),(0,1,3),(0,2,6)]),(11,[(1,3,4),(0,1,5)]),(11,[(1,3,4),(0,2,5)]),(22,[(1,0,2),(0,4,5)]),(2,[(1,4,5),(0,0,3),(0,1,6)]),(2,[(1,4,5),(0,0,3),(0,2,6)]),(2,[(1,4,5),(0,1,6),(0,0,1)]),(2,[(1,4,5),(0,1,6),(0,3,7)]),(2,[(1,4,5),(0,1,6),(0,0,7)]),(2,[(1,4,5),(0,2,6),(0,3,7)]),(2,[(1,4,5),(0,2,6),(0,1,7)]),(2,[(1,4,5),(0,2,6),(0,0,7)]),(2,[(1,4,5),(0,2,6),(0,0,1)]),(3,[(0,3,4),(0,0,3)]),(16,[(0,1,4)]),(16,[(0,1,3)]),(3,[(0,0,3),(0,1,3)]),(4,[(1,0,2)]),(4,[(1,0,3)]),(4,[(1,1,3)]),(22,[(1,3,4)]),(22,[(1,0,4),(0,2,5)]),(16,[(0,3,4)]),(4,[(1,0,1),(0,4,5)]),(22,[(0,1,2),(1,0,5),(0,1,4)]),(22,[(0,1,2),(1,4,5)]),(11,[(0,2,3)]),(3,[(0,3,4),(0,2,4)]),(24,[(0,0,3),(0,1,3)]),(22,[(0,0,4),(1,0,4)]),(22,[(0,0,4),(1,0,1)]),(16,[(0,2,4)]),(3,[(0,2,4),(1,1,5)]),(22,[(0,0,3),(1,1,5)]),(22,[(1,2,4),(0,0,5)]),(14,[]),(22,[(0,0,4),(1,2,5)]),(1,[(0,2,4),(1,1,2)]),(2,[(0,0,1),(1,4,6),(0,5,7)]),(22,[(0,1,4),(1,0,1)]),(1,[(1,1,2),(0,5,6)]),(22,[(1,0,1),(0,2,5)]),(22,[(1,0,1),(0,4,5)]),(6,[(0,0,3)]),(3,[(0,0,3),(0,1,3),(1,2,6)]),(24,[(0,1,4),(1,0,5),(0,3,6)]),(11,[(0,2,4),(0,1,2)]),(16,[(0,3,4),(0,1,4)]),(23,[(0,0,1)]),(22,[(0,1,2),(1,4,5),(0,1,4)]),(7,[(1,1,3)]),(10,[(0,1,3),(0,2,3)]),(3,[(0,2,4),(0,0,3)]),(1,[(0,1,4),(0,2,4),(1,1,2)]),(22,[(0,0,4),(1,2,5),(1,0,4)]),(24,[(0,1,3),(1,2,5)]),(3,[(0,2,4),(0,0,3),(1,5,6)])]
def b20_t : Tabs := (b20_C.map (mkCut false b20_Z),[(30,93),(45,110),(51,118),(7,19),(30,122),(7,110),(60,117),(7,118),(27,43),(30,110),(60,93),(67,19),(27,93),(45,43),(7,93),(60,118),(57,43),(7,117),(51,19),(7,43),(57,117),(57,93),(45,117),(51,43),(30,118),(67,43),(45,93),(27,19),(57,122),(60,122),(60,110),(67,110),(45,105),(67,93),(67,105),(51,122),(67,122),(27,122),(67,117),(51,117),(57,105)],[(45,19,43,7,117,27),(51,110,118,7,43,30),(51,93,117,7,19,45),(30,43,122,7,110,51),(7,122,110,67,19,30),(45,19,43,7,93,51),(45,122,110,57,105,30),(27,118,122,51,19,30),(57,110,122,67,43,60),(27,110,122,67,43,30),(7,105,93,67,19,45),(45,118,110,7,117,30),(60,105,122,45,110,57),(30,105,93,67,122,45),(30,117,93,7,118,60),(60,19,118,27,93,51),(7,105,93,67,43,45),(45,122,110,27,43,60),(27,117,93,7,19,57),(51,110,118,67,43,30),(51,93,117,27,19,45),(45,122,110,7,117,30),(57,110,122,7,105,60),(57,110,122,7,117,30)],[[]])
theorem b20_W : TabsP false b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b20_D11 : List StD := [
([w0,w1,w2,w3,w10,w46,w118],[[210,211,275],[212,213,214,275],[215,216,275],[217,218,219,0,275],[215,220,1,275],[215,2,221],[222,223,275],[224,225,275],[224,226,0,275],[227,220,1,228,275],[2,221],[229,230,275],[213,218,219,0,275],[229,231,1,275],[2,214,275],[232,233,0,275],[234,228,231,1,275],[2,235],[218,0,236,275],[2,221],[2,235]])]
noncomputable def b20_D10 : List StD := [
([w47,w0,w1,w2,w3,w10,w46,w118],[[],[],[223,3,275],[234,237,4,5,275],[226,4,0,6,275],[236,228,1,4,7,275],[8,221],[210,211,3],[213,214,3,211,238],[216,4,275],[218,219,6,211,275],[220,7,275],[8,221],[223,3,210,9],[225,4,210,275],[226,6,4,275],[210,228,4,7,10],[8,221],[229,230,3,4],[213,3,219,6],[229,231,10,3],[8,214,275],[232,233,4,275],[234,4,228,275],[8,235],[218,236,10,275],[8,221],[8,235]]),
([w0,w1,w17,w2,w3,w10,w46,w118],[[210,9],[],[3,212],[3,215],[3,215],[3,215],[3,215],[],[3,213],[9,224],[9,224],[9,224],[9,224],[3,239],[3,216,275],[3,240,275],[3,220,275],[3,2],[3,229],[3,213],[3,229],[3,214],[232,233,11,275],[234,236,228,12],[9,235],[218,236,11,12],[9,221],[9,235]]),
([w132,w0,w1,w2,w3,w10,w46,w118],[[],[3,224,9],[],[3,232,5],[3,0],[3,1],[3,13,275],[3,238],[3,212],[3,212],[3,241],[3,241],[3,212],[3,214],[224,225,275],[224,226,14,275],[227,236,228,15,275],[224,16,221],[3,214],[3,214],[3,214],[16,214,3],[232,233,14,275],[234,236,228,15,275],[16,235],[218,236,15,275],[16,221],[16,235]]),
([w0,w1,w2,w119,w3,w10,w46,w118],[[3,211],[3,212],[],[3,215],[3,215],[3,215],[3,215],[3,213],[3,275],[224,225,275],[224,226,11,275],[227,236,228,17,275],[224,18,221],[],[3,229],[3,213],[3,229],[18,3,242],[3,275],[3,275],[3,275],[18,221],[232,233,11,275],[234,236,228,17,275],[18,235],[218,236,17,275],[18,221],[18,235]]),
([w4,w0,w1,w2,w3,w10,w46,w118],[[],[224,9,275],[229,3,275],[],[233,0,19,275],[220,1,20,275],[235,19,13,21],[210,215,3,275],[212,3,213,214],[215,3],[217,3,219,275],[215,220,20,275],[21,221],[222,223,3,275],[224,225,5,275],[224,226,19,275],[227,236,228,20,275],[21,221],[229,3,234,5],[213,3,219,19],[229,231,20,3],[21,214,275],[233,19,275],[234,5,228,275],[21,235],[218,236,20,275],[21,221],[21,235]]),
([w0,w1,w2,w3,w133,w10,w46,w118],[[3,211],[3,241],[215,3],[],[3,215],[3,215],[3,215],[3,213],[5,232],[5,275],[224,226,11,4],[227,4,228,12],[224,4,221,22],[5,237],[5,3,275],[3,213],[3,229],[22,214,3],[],[5,232],[5,237],[5,237],[5,275],[5,275],[5,2],[218,236,11,12],[22,221],[22,235]]),
([w49,w0,w1,w2,w3,w10,w46,w118],[[],[224,11,9,275],[213,3,11,275],[232,5,11,275],[],[236,1,11,275],[0,221],[210,211,3,275],[241,3,213,214],[215,216,3,275],[0],[215,220,3,275],[0,221],[222,223,3,275],[224,225,275],[0,240],[227,236,228,23,275],[0,221],[229,230,3,275],[0,213,3],[229,231,23,3],[0,214,275],[0,232,275],[234,236,228,23,275],[0,235],[0,219],[0,219],[0,235]]),
([w51,w0,w1,w2,w3,w10,w46,w118],[[],[227,12,9,275],[229,3,275],[216,12,5,275],[218,12,0,24,275],[],[235,24,13],[210,12,275],[241,3,213,214],[215,216,3,275],[217,3,219,275],[1],[215,3,24,25],[222,223,3,12],[224,225,12],[224,226,12,275],[1,220],[25,221],[229,230,3,12],[213,3,219,24],[1,213,3],[25,214,275],[232,233,12,275],[1,237,275],[25,235],[1,218,275],[25,221],[1,220]]),
([w0,w120,w1,w2,w3,w10,w46,w118],[[3,211],[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[],[],[3,234,5],[3,0],[3,1],[3,13,275],[222,9],[225,4,243],[226,243,4,9],[244,4,9],[222,4,221,26],[3,223],[3,239],[3,223],[26,242,3],[232,233,4,275],[234,4,228,275],[26,235],[218,236,7,275],[26,221],[26,235]]),
([w0,w1,w2,w121,w3,w10,w46,w118],[[9,210],[212,3,213,214],[9,238,275],[215,216,3,275],[217,3,219,275],[215,220,3,12],[9,221],[222,9],[],[9,224],[9,224],[9,224],[9,224],[],[229,230,3,12],[213,3,219,27],[229,231,3,28],[9,214,275],[9,230,275],[9,226,275],[9,231,275],[9,221,2],[232,233,12,275],[234,12,236,228],[9,235],[218,236,12,27],[9,221],[9,235]]),
([w0,w6,w1,w2,w3,w10,w46,w118],[[215,3,4,12,275],[211,224,4,12,275],[212,213,214,275],[215,216,5,275],[217,218,219,29,275],[215,220,12,7],[215,30,221],[],[229,3,4,12,275],[],[233,29,4,275],[236,1,12,275],[30,235],[223,243,4,12],[224,9],[224,226,4,12],[227,4,9],[30,221],[229,230,5,275],[213,218,219,29,275],[229,231,12,7],[30,214,275],[232,233,5,275],[236,228,12,232,275],[30,235],[218,236,12,7],[30,221],[30,235]]),
([w0,w1,w2,w3,w134,w10,w46,w118],[[9,210],[212,213,214,275],[5,234],[5,275],[217,218,219,27,275],[215,220,12,28],[9,221],[9,222],[224,9],[],[9,224],[9,224],[9,224],[5,237],[5,3,275],[213,218,219,27,275],[229,231,12,28],[9,214,275],[],[5,233,275],[5,237],[5,237],[5,275],[5,275],[5,2],[218,236,12,27],[9,221],[9,235]]),
([w0,w53,w1,w2,w3,w10,w46,w118],[[217,3,4,27,275],[211,224,4,27,275],[212,213,214,275],[215,216,4,275],[0,240],[215,220,7,275],[0,221],[],[213,3,4,27,275],[225,4,5,275],[],[236,228,7,1,275],[0,221],[223,243,4,27],[224,225,4],[0],[227,4,27],[0,221],[229,230,4,275],[0,226],[229,231,7,275],[0,214,275],[0,232,275],[234,4,228,275],[0,235],[0,236,275],[0,240],[0,235]]),
([w0,w55,w1,w2,w3,w10,w46,w118],[[215,3,4,28,275],[210,211,4,12],[212,213,214,275],[215,216,4,275],[217,218,219,31,275],[1,220],[215,32,221],[],[229,3,4,28,275],[234,4,5,275],[218,31,4,275],[],[32,235],[222,223,4,12],[224,225,4],[224,226,4,12],[1],[32,221],[229,230,4,275],[213,218,219,31,275],[1,231],[32,214,275],[232,233,4,275],[1,237,275],[32,235],[1,236],[32,221],[1,236]]),
([w0,w1,w8,w2,w3,w10,w46,w118],[[3,211],[3,215],[3,212],[3,215],[3,215],[3,215],[3,215],[3,224,9],[3,213],[224,237,230,5,275],[224,226,33,275],[227,236,228,34,275],[224,35,221],[],[],[3,0],[3,1],[35,3,275],[229,3],[3,213],[3,229],[35,3,275],[233,33,275],[237,236,34,228,275],[35,235],[218,236,34,275],[35,221],[35,235]]),
([w0,w1,w2,w3,w135,w10,w46,w118],[[210,211,3,4],[212,3,229,214],[5,234],[5,212,275],[217,3,219,275],[215,220,3,12],[215,3,4,36],[222,223,3,12],[5,232],[5,243,275],[224,226,4,12],[227,4,228,12],[36,221],[229,3],[],[229,219,3,214,37],[229,231,3,38],[36,214,275],[],[5,232],[5,234],[5,234],[5,233,275],[5,228,275],[5,2],[218,236,12,38],[36,221],[36,235]]),
([w0,w1,w11,w2,w3,w10,w46,w118],[[3,211],[3,217],[3,212],[3,215],[3,215],[3,215],[3,215],[3,224,9],[3,213],[224,225,275],[0,226],[227,236,228,39,275],[0,221],[],[3,234,5],[],[3,1],[3,0,275],[3,229],[0],[3,229],[3,242],[0,233],[234,236,228,39,275],[0,235],[0,218],[0,221],[0,235]]),
([w0,w1,w122,w2,w3,w10,w46,w118],[[3,211],[3,215],[3,212],[3,215],[3,215],[1,215,3],[3,215],[3,227,9],[3,213],[224,225,12],[224,226,12,275],[1,231],[224,12,40],[],[3,234,5],[3,0],[],[40,3,275],[3,229],[3,213],[1],[40,214,3],[232,233,12,275],[1,228],[40,235],[1,218,275],[40,221],[1,228]]),
([w0,w1,w2,w3,w10,w46,w136],[[210,211,3,275],[212,3,214,242],[215,216,3,275],[217,3,219,275],[215,220,3,275],[212,3,275],[222,239,3,275],[224,225,275],[224,226,0,275],[227,236,228,13,275],[222,221,13,275],[230,214,3,275],[218,219,0,242,3],[214,231,3,13],[],[232,233,0,275],[234,236,228,13,275],[230,235,13,275],[218,236,0,275],[221,13,218,275],[231,235,13]]),
([w0,w1,w2,w13,w3,w10,w46,w118],[[210,211,275],[212,213,214,275],[245,3,275],[215,232,5,275],[0,215,275],[215,220,41,275],[0,221],[222,223,275],[224,9,275],[224,232,5,275],[0,224,275],[227,236,228,41,275],[0,221],[213,214,3,275],[229,232,5,275],[0,233],[229,231,41,275],[0,214,275],[],[],[236,41,275],[0,275],[0],[236,228,41,275],[0,235],[0,236,275],[0,221],[0,235]]),
([w0,w1,w2,w59,w3,w10,w46,w118],[[210,211,12,275],[212,213,214,275],[215,3,12,38,275],[215,237,234,5,275],[217,218,219,42,275],[1,215,275],[215,43,221],[222,223,12,275],[244,12,9,275],[224,12,237,275],[224,226,12,275],[1,224,275],[43,221],[229,3,12,38,275],[229,237,234,5,275],[213,218,219,42,275],[1,228],[43,214,275],[],[218,42,12,275],[],[43,235],[233,42,275],[1],[43,235],[1,218,275],[43,221],[1,228]]),
([w0,w1,w2,w3,w61,w10,w46,w118],[[210,211,12,275],[212,213,214,275],[215,216,12,275],[217,3,12,275],[0,219],[1,215,275],[0,221],[222,223,12,275],[224,225,12],[227,12,9,275],[0,224,275],[1,236],[0,221],[229,230,12,275],[214,3,12,275],[0,218],[1,213,275],[0,214,275],[234,12,5,275],[0,232,275],[1,237,275],[0,235],[],[],[0,275],[1],[0,219],[1,236]])]
noncomputable def b20_D9 : List StD := [
([w47,w0,w1,w2,w137,w3,w10,w46,w118],[[],[],[3],[],[4,237,234],[226,4,44],[4,228,7],[4,221,45],[3],[3,213,238],[3,238],[216,4],[3,211],[220,7],[211,3],[223,3],[3],[225,4],[226,210,4],[4,228,7],[210,4],[],[229,230],[213,3],[229,231],[45,3,46],[230,4],[226,11,251],[231,7],[45,221],[232,233],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w137,w3,w10,w46,w118],[[3,211],[3,212],[3,238],[3,215],[3,215],[3,215],[45,221],[3,213],[3],[224,225,4],[224,226,4,44],[227,4,228,7],[45,221],[],[3,229],[3,213],[3,229],[45,3,275],[230,4,252,275],[226,44,11,275],[231,7,12,47],[45,221],[232,233,4,253],[234,4,228,252],[45,235],[218,236,251],[45,221],[45,235]]),
([w138,w0,w1,w2,w3,w10,w46,w118],[[],[],[4,229,275],[],[4,0],[4,1],[4,235],[4,224],[212,213,214,48],[4,234],[217,48,219,253],[7,220],[4,221],[4,224],[4,224],[4,224],[4,227],[4,224],[4,230],[213,48,219,49],[7,228],[4,46],[4,232],[4,234],[4,234],[7,236],[4,221],[4,235]]),
([w139,w0,w1,w2,w3,w10,w46,w118],[[],[],[4,213,275],[4,237,234],[],[4,1],[4,221],[4,224],[241,11,214,50],[4,234],[6,219],[7,220],[4,221],[4,224],[4,224],[4,224],[4,227],[4,224],[4,237],[6,226],[7,228],[4,46],[4,232],[4,237],[4,234],[7,236],[4,221],[4,235]]),
([w140,w0,w1,w2,w3,w10,w46,w118],[[],[],[4,229,275],[4,237,5],[4,0],[],[4,235],[4,224],[241,213,214,51],[4,234],[217,51,219,251],[10,220],[4,221],[4,224],[4,224],[4,224],[10,236],[4,224],[4,237],[213,51,219,52],[10,231],[4,46],[4,232],[10,237,4],[4,234],[10,236],[4,221],[10,236]]),
([w47,w4,w0,w1,w2,w3,w10,w46,w118],[[4,5],[],[],[223,3],[4,234,5],[226,11,4],[4,20],[4,221,21],[],[210,4],[229,3],[],[233,11,254],[220,10,12],[235,4],[3],[3,213,214],[3],[3,219,255],[220,3,12],[3,4],[223,3],[225,4],[226,210,4],[4,228,53],[210,4],[229,3],[213,3],[229,231],[214,3],[233,234,256],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w47,w4,w1,w2,w3,w10,w46,w118],[[4,5],[],[4,215],[4,215],[4,217],[4,215],[4,215],[4,210],[229,3,211,252],[],[233,211,238,252,54],[220,53,12],[4,235],[4,210],[4,225],[4,210],[4,228,53],[4,210],[4,213,3],[213,3,219,54],[229,231,53,3],[4,214,275],[4,233,275],[4,234],[4,234],[218,236,53,12],[4,221],[4,235]]),
([w47,w49,w0,w1,w2,w3,w10,w46,w118],[[6],[],[],[223,3],[237,234,253,55],[11,219],[251,236,228],[6,221],[],[210,11,4],[213,3],[232,254],[],[236,10,12],[221,6],[3],[3,213,214],[216,255],[3],[220,251],[211,3],[223,3],[225,210,253],[240,11],[210,228,236,56],[210,221,6],[229,230],[213,3],[229,231],[214,3],[232,256],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w47,w51,w0,w1,w2,w3,w10,w46,w118],[[10],[],[],[223,3],[12,234],[226,11,7],[10,220],[7,221,25],[],[12,210,9],[229,3],[216,12],[218,11,12],[],[235,7],[3],[3,213,214],[216,12],[3,219,251],[10],[3,7],[223,3],[225,12],[226,210,7],[10,220],[210,12],[229,230],[213,3],[229,3],[214,3],[232,233],[234,12],[234,235],[218,220,12],[219,221],[220,235]]),
([w47,w51,w1,w2,w3,w10,w46,w118],[[10],[],[7,215],[12,234],[7,217],[10,220],[7,215],[12,211],[12,211],[12,216],[12,238],[],[12,211],[12,7],[12,225],[12,7],[10,220],[12,210],[12,237],[213,3,219,57],[10,12],[7,214,275],[12,232],[10,237,12],[12,237],[10,12],[7,221],[10,220]]),
([w47,w0,w6,w2,w3,w10,w46,w118],[[],[4,224,5],[4,224],[4,224],[4,224],[4,227],[4,224],[4,210],[213,214,48,211,238],[4,216],[218,219,253,211,238],[7,220],[4,221],[4,210],[],[4,210],[4,10],[4,210],[4,230],[213,48,219,58],[7,228],[4,46],[4,232],[4,228,7],[4,232],[7,236],[4,221],[4,235]]),
([w47,w0,w53,w2,w3,w10,w46,w118],[[],[6],[4,224],[4,224],[4,224],[4,227],[4,224],[4,210],[213,214,50,211,238],[4,234],[6,240],[7,220],[4,221],[4,210],[4,225],[],[4,10],[4,210],[4,237],[6,226],[7,228],[4,46],[4,232],[4,237],[4,234],[7,236],[4,221],[4,235]]),
([w47,w0,w1,w2,w3,w10,w46,w136],[[],[],[3,46,275],[46,237,59],[46,0],[46,13],[46,221,275],[3],[3,214,242],[3,234,275],[3,211],[3,220,275],[3,238],[3,214],[46,210],[46,210],[46,228,60],[46,210,275],[3,214],[3,214],[3,214],[],[232,233,4,257],[234,4,228,257],[46,221],[218,236,257],[46,221],[46,221]]),
([w47,w0,w1,w2,w13,w3,w10,w46,w118],[[],[],[223,4,253],[4,256,275],[4,232,5],[4,0],[4,41],[4,221,0],[210,211],[213,214,211,238],[211,238,3,254],[4,256,275],[6,211,256],[220,211,12],[211,221,4],[223,210,4],[4,210],[4,210,232],[4,210],[4,228,61],[210,4],[213,214,3,275],[229,232,62],[213,233,6],[229,231],[214,257],[],[],[236,10,12],[4,46,256],[4],[4,228,257],[232,235],[236,233,12],[221,4],[236,235]]),
([w47,w0,w1,w2,w59,w3,w10,w46,w118],[[],[],[223,4,252],[4,38],[4,237,234],[226,4,42],[10,4],[4,221,43],[12],[213,214,211,238],[12,3],[4,234],[218,219,211,238],[10,12],[211,221,4],[223,210,4],[4,12,9],[4,237,7],[226,210,4],[10,4],[210,4],[229,254],[229,237,234],[213,218,219],[229,228,10],[214,257],[],[218,11,12],[],[235,4],[233,257],[10],[234,235],[218,228,12],[219,221],[235,4]]),
([w47,w0,w1,w2,w3,w61,w10,w46,w118],[[],[],[223,7,251],[12,234],[12,7,275],[7,0],[10,236],[7,221,0],[12],[213,214,211,238],[216,12],[12,3],[6,219],[10,12],[211,221,7],[223,210,7],[225,12],[12,210,9],[12,7],[10,236],[210,12],[229,230],[214,3,275],[213,218,219],[229,236,12],[214,257],[234,12],[232,12],[234,12],[234,235],[],[],[12,46],[10],[219,221],[236,235]]),
([w0,w1,w141,w2,w3,w10,w46,w118],[[3,211],[3,215],[3,212],[3,215],[3,215],[3,215],[3,215],[12,224],[3,213],[12,224],[12,224],[12,227],[12,224],[3,229],[],[12,233,275],[12,220],[12,2],[3,229],[3,213],[3,229],[3,214],[12,233,275],[12,236,228],[12,216],[12,236],[9,221],[12,236]]),
([w0,w1,w23,w2,w3,w10,w46,w118],[[3,211],[3,215],[3,212],[3,215],[3,215],[3,215],[3,215],[11,0],[3,213],[27,224],[11,240],[27,224],[27,224],[3,213],[11,232,275],[],[11,236,12],[11,2],[3,229],[3,213],[3,229],[3,214],[11,232,275],[234,12,236,228],[9,235],[11,236,12],[11,240],[9,235]]),
([w0,w1,w124,w2,w3,w10,w46,w118],[[3,211],[3,215],[3,212],[3,215],[3,215],[3,215],[3,215],[12,227],[3,213],[12,224],[12,224],[12,227],[12,224],[3,229],[12,234],[12,28],[],[12,28],[3,229],[3,213],[3,229],[3,214],[12,232],[12,234],[12,237],[12,220],[9,221],[12,220]]),
([w0,w1,w17,w2,w13,w3,w10,w46,w118],[[210,211],[],[212,62],[245,62],[215,62],[217,62],[215,220],[215,62],[],[222,223],[224,12],[224,12],[224,12],[227,12],[224,12],[239,62],[62,55,275],[62,12,275],[62,11,275],[220,12],[62,0],[62,214],[229,62],[213,62],[229,231],[214,62],[],[],[236,12],[253,221,275],[11],[12,236,228],[232,235],[236,12],[221,233,11],[236,235]]),
([w0,w1,w2,w3,w10,w46,w142],[[3,211],[3,212],[3,215],[3,215],[3,215],[16],[3,214],[224,225,46,59],[224,226,46,14],[13,236],[13,222,275],[3,214],[3,214],[3,214],[16],[232,233,59,275],[13,228],[13,221],[13,236],[13,221],[13,231]]),
([w132,w0,w6,w1,w2,w3,w10,w46,w118],[[],[48,12],[243,48,12],[],[230,5,48],[48,29],[231,48,7],[48,46],[245,48],[238,48],[212,48],[245,216],[48,241],[220,241],[212,48],[],[239,48],[],[233,253],[253,15,236],[235,16,63],[239,243],[224,225],[224,226],[227,236,228],[224,221,64],[230,214,48],[48,214],[214,231],[214,48],[232,233],[236,228,232,258],[232,235],[218,236],[219,221],[236,235]]),
([w132,w0,w1,w2,w3,w134,w10,w46,w118],[[],[222,4,12],[],[237,5,65],[65,5,3],[65,27],[231,12,7],[65,59],[210,238],[212,66],[245,66],[66,65,275],[66,241],[220,241],[212,66],[222,239],[224,225],[],[224,226],[244,236,228],[224,221,67],[66,214],[66,214],[66,214],[214,231],[214,66],[],[233,258],[234,65],[234,235],[67,258,275],[67,258,275],[67,221,16],[218,236],[219,221],[236,235]]),
([w132,w0,w53,w1,w2,w3,w10,w46,w118],[[],[50,27],[243,50,12],[],[230,50,4],[50,27],[231,50,7],[50,46],[238,50],[238,50],[212,50],[245,216],[50,241],[220,241],[212,50],[],[239,50],[225,65,253],[],[258,236,228],[221,14],[239,243],[224,225],[14],[227,236,228],[224,221,14],[230,214,50],[50,214],[214,231],[214,50],[232,226,259],[234,236,228],[234,235],[236,258],[240,221],[236,235]]),
([w132,w0,w55,w1,w2,w3,w10,w46,w118],[[],[51,28],[222,51,12],[],[230,51,4],[51,31],[231,15],[51,46],[238,51],[210,238],[212,51],[245,216],[51,241],[220,241],[212,51],[],[214,51],[234,65,253],[218,258],[],[235,16,63],[222,239],[224,225],[224,226],[15],[224,221,68],[230,214,51],[51,214],[214,231],[214,51],[232,233],[234,236,258],[234,235],[218,236],[219,221],[236,235]]),
([w132,w0,w1,w2,w13,w3,w10,w46,w118],[[],[222,62,12],[],[62,253,275],[62,5],[62,0],[231,41,62],[62,59,275],[210,238],[212,62],[245,62],[245,62],[62,241],[220,241],[212,62],[222,239],[224,67,253],[224,232,258],[224,259],[227,236,228],[224,221,14],[62,214],[62,214],[62,214],[214,231],[214,62],[],[],[236,15,253],[14,253,275],[14],[236,228,232,258],[232,235],[236,233,260],[221,14],[236,235]]),
([w132,w0,w1,w2,w59,w3,w10,w46,w118],[[],[222,4,12],[],[3,38,12,69],[69,5],[69,42],[15,228],[69,13],[210,238],[212,69],[245,69],[245,69],[69,241],[241,69],[212,69],[222,239],[244,67,253],[224,258],[224,226],[227,258],[224,221,70],[214,69],[69,214],[69,214],[214,69],[214,69],[],[218,253],[],[235,70],[233,258],[15],[234,235],[218,258],[219,221],[235,70]]),
([w132,w0,w1,w2,w3,w61,w10,w46,w118],[[],[222,12,7],[],[230,12,71],[71,72,275],[71,0],[15,71],[71,13],[210,238],[212,71],[245,216],[71,241],[71,241],[241,71],[212,71],[222,239],[224,225],[227,258],[224,258],[227,236,15],[224,221,14],[230,214,71],[214,71],[71,214],[214,71],[214,71],[234,65,253],[232,260],[234,236,258],[234,235],[],[],[14,258,275],[15],[219,221],[236,235]]),
([w0,w143,w1,w2,w3,w10,w46,w118],[[3,211],[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[],[3,213],[4,225],[4,0],[4,1],[4,221,2],[3,213],[4,225],[4,218,11],[4,228,7],[4,221,73],[3,229],[3,213],[3,229],[73,46],[4,232],[4,237],[73,235],[7,236],[73,221],[73,235]]),
([w0,w143,w2,w3,w10,w46,w118],[[3,211],[3,212],[3,215],[3,215],[3,215],[73,221],[3,213],[224,225,4],[224,226,11,4],[227,4,228,7],[73,221],[3,229],[3,213],[3,229],[73,242,3],[232,233,11,275],[234,4,228,275],[73,235],[218,236,11,275],[73,221],[73,235]]),
([w0,w6,w1,w2,w119,w3,w10,w46,w118],[[215,48],[211,48],[212,48],[],[215,216],[217,48],[215,220],[215,48],[],[229,48],[48,4],[],[233,253],[252,236,17],[235,18,74],[223,243],[48,4],[224,225],[224,226],[227,236,228],[224,221,75],[],[229,230],[213,48],[229,231],[242,48],[48,252,275],[48,253,275],[48,12],[75,221],[232,233],[252,236,228],[232,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w119,w3,w134,w10,w46,w118],[[210,211],[212,66],[],[215,66],[66,76,275],[217,66],[215,220],[215,66],[222,223],[66,4],[224,225],[],[224,226],[244,236,228],[224,221,77],[],[229,66],[76,3],[213,66],[229,231],[242,66],[76,66,275],[76,66,275],[66,55,275],[66,12],[66,4],[],[233,256],[234,76],[234,235],[76,251,275],[76,252,275],[76,18],[218,236],[219,221],[236,235]]),
([w0,w53,w1,w2,w119,w3,w10,w46,w118],[[217,50],[211,50],[212,50],[],[215,216],[217,50],[215,220],[215,50],[],[213,50],[50,4],[225,76,253],[],[251,236,228],[221,18,74],[223,243],[50,4],[224,225],[11],[227,236,228],[224,221,78],[],[229,230],[213,50],[229,231],[242,50],[50,256,275],[50,11,275],[50,12,275],[50,4],[232,256],[234,236,228],[234,235],[236,251],[240,221],[236,235]]),
([w0,w55,w1,w2,w119,w3,w10,w46,w118],[[215,51],[210,211],[212,51],[],[215,216],[217,51],[215,220],[215,51],[],[229,51],[51,4],[234,76,251],[218,251],[],[235,18,74],[222,223],[51,4],[224,225],[224,226],[17],[224,221,79],[],[229,230],[213,51],[229,231],[242,51],[51,252,275],[51,251,275],[17,51,12],[79,221],[232,233],[234,252],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w144,w3,w10,w46,w118],[[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[3,215],[3,213],[224,252,4,12],[224,252,275],[224,226,256],[227,252,236,228],[224,221,80],[3,229],[3,229],[3,213],[3,229],[80,242,3],[],[233,11,253,275],[236,228,252,1,12],[80,235],[233,11,253,275],[236,228,252,81,275],[80,235],[218,236,81,261],[80,221],[80,235]]),
([w0,w1,w2,w144,w10,w46,w118],[[3,211],[3,212],[3,215],[3,215],[3,215],[80,221],[3,213],[224,225,275],[224,226,11,275],[227,236,228,81,275],[80,221],[3,229],[3,213],[3,229],[80,242,3],[232,233,11,275],[234,236,228,81,275],[80,235],[218,236,81,275],[80,221],[80,235]]),
([w0,w1,w2,w145,w3,w10,w46,w118],[[3,211],[3,212],[78],[3,215],[3,215],[3,215],[3,215],[3,213],[11,224,4],[224,225,55,253],[11,224,275],[227,251,236,228],[78,221],[78],[3,229],[3,213],[3,229],[3,242],[11,232,275],[],[11,236,12],[11,2],[11,232,275],[234,55,228,261],[78,235],[11,236,275],[11,221,78],[78,235]]),
([w0,w1,w2,w145,w3,w46,w118],[[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[3,213],[224,226,11,275],[224,225,275],[227,236,228,82,275],[224,221,78,83],[3,213],[3,229],[3,229],[83,242,3],[232,233,11,275],[218,236,82,275],[83,221],[234,236,228,82,275],[83,235],[83,235]]),
([w0,w1,w2,w125,w3,w10,w46,w118],[[3,211],[3,212],[17],[3,215],[3,215],[17,12],[3,215],[3,213],[12,227],[12,224],[12,224],[17,224,12],[12,224],[17],[3,229],[3,213],[17,3],[3,214],[12,234],[12,0],[],[12,13],[12,232],[17,237,12],[12,237],[17,12],[219,221,11,47],[17,12]]),
([w0,w1,w2,w125,w3,w10,w118],[[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[3,213],[227,12,236,228],[224,225,12],[224,226,11,275],[224,12,84],[3,229],[3,229],[3,213],[84,214,3],[234,12,236,228],[218,236,11,12],[84,235],[232,233,11,275],[84,235],[84,221]]),
([w0,w1,w2,w119,w13,w3,w10,w46,w118],[[210,211],[212,62],[],[62,215],[215,62],[217,62],[215,220],[215,62],[222,223],[62,4,275],[224,77,253],[224,256],[224,256],[227,236,228],[224,221,78],[],[62,253,275],[229,62],[213,62],[229,231],[242,62],[62,55,275],[62,253,275],[62,11,275],[62,12,275],[62,0],[],[],[236,17,251],[78,253,275],[11],[261,236,228],[232,235],[236,261],[221,78],[236,235]]),
([w0,w1,w2,w119,w59,w3,w10,w46,w118],[[210,211],[212,69],[],[215,69],[215,69],[217,69],[215,69],[215,69],[222,223],[69,4,275],[244,77,251],[224,252],[224,226],[227,252],[224,221,85],[],[229,69],[229,69],[213,69],[229,69],[242,69],[69,12],[69,252,275],[69,261,275],[17,69,12],[85,221],[],[218,251],[],[235,85],[233,261],[17],[234,235],[218,261],[219,221],[235,85]]),
([w0,w1,w2,w119,w3,w61,w10,w46,w118],[[210,211],[212,71],[],[215,216],[217,71],[217,71],[215,71],[215,71],[222,223],[71,7,275],[224,225],[227,251],[224,251],[227,236,17],[224,221,78],[],[229,230],[71,251,275],[213,71],[229,71],[242,71],[71,261,275],[71,12],[71,11,275],[17,71,12],[71,0],[234,76,251],[232,261],[234,261],[234,235],[],[],[78,251,275],[17],[219,221],[236,235]]),
([w138,w4,w0,w1,w2,w3,w10,w46,w118],[[],[],[],[229,252],[],[233,11,4],[4,20],[235,4],[],[224,4],[229,252],[],[233,252,86],[220,12,7],[235,4],[210,4],[212,213,214],[4],[217,218,219],[215,220],[215,221,4],[223,243],[224,225],[224,226],[227,4],[224,4],[229,234,48],[213,218,219],[229,231],[214,252],[233,253],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w4,w0,w1,w146,w2,w3,w10,w46,w118],[[],[224,4],[],[229,252],[],[233,27,252],[220,12],[235,4,87],[210,12],[12,5],[212,213,214],[12],[217,218,219],[215,220],[215,221,87],[],[222,223],[224,225],[224,226],[244,12],[224,12],[239,3,12],[225,12],[240,255],[220,12],[12,21],[229,234,66],[213,218,219],[229,231],[214,252],[233,255],[234,12],[234,235],[218,236],[219,221],[236,235]]),
([w4,w0,w1,w2,w147,w3,w10,w46,w118],[[],[224,252],[3],[],[],[233,44,252],[220,252],[235,44,88],[210,252],[212,3],[212,3],[3],[217,3],[215,220],[215,3],[222,223],[243,4,12],[224,225],[224,226],[227,236,228],[224,221,88],[],[229,3],[3,219,89],[229,231],[242,3],[3],[233,253],[236,228,20,12],[235,88],[233,253],[234,236,228],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w147,w3,w10,w46,w118],[[3,211],[3,212],[3,212],[3,215],[3,215],[3,215],[88,221],[3,229],[243,252,4,12],[224,225,252],[224,226,44,262],[227,252,236,228],[88,221],[],[3,229],[3,219,89],[3,229],[88,242,3],[3],[233,44,11,275],[236,228,47,1,12],[88,235],[232,233,253],[234,76,228,252],[88,235],[218,236,262],[88,221],[88,235]]),
([w148,w4,w0,w1,w2,w3,w10,w46,w118],[[],[],[224,4,12],[252,213,275],[],[],[236,20,12],[19,252,275],[],[224,252],[229,252],[],[19],[220,252],[235,19],[210,252],[212,213,214],[215,216],[217,219,233],[215,220],[215,221,19],[222,223],[224,225],[224,240],[227,236,228],[224,221,19],[229,234,62],[213,219,233],[229,231],[214,252],[233,19],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w148,w0,w1,w2,w3,w10,w46,w118],[[],[224,252,4,12],[213,62,252,275],[],[],[236,1,12,55,90],[19,13,275],[210,211,254],[212,62,213,214],[215,216,62,19],[19,219],[215,220,254],[19,221],[222,223,252],[224,225,252],[19,240],[227,252,236,228],[19,221],[229,62,234,55],[19,233],[229,231,62,90],[19,214,275],[19,233],[234,55,228,252],[19,235],[19,219],[19,219],[19,235]]),
([w149,w4,w0,w1,w2,w3,w10,w46,w118],[[],[],[244,12],[229,252],[],[218,11,12],[],[235,21,59],[],[224,12],[229,252],[],[233,252,91],[20],[235,91,92],[210,12],[212,213,214],[12],[217,218,219],[215,220],[215,221,93],[222,223],[224,225],[224,226],[227,12],[224,12],[229,234,69],[213,218,219],[229,228,220],[214,252],[233,255],[234,12],[234,235],[218,228,12],[219,221],[220,235]]),
([w149,w0,w1,w2,w3,w10,w46,w118],[[],[12,244],[12,229,275],[],[12,0],[],[93,235],[12,210],[212,69,213,214],[12,234],[217,69,219,255],[20,220],[93,221],[12,222],[12,224],[12,224],[20,220],[93,221],[12,237],[213,69,219,91],[20,228],[93,214,275],[12,233,275],[20,228],[93,235],[20,12],[93,221],[20,228]]),
([w4,w49,w0,w1,w2,w3,w10,w46,w118],[[19],[],[224,27,253],[229,3],[],[11,219],[220,255],[235,19],[],[224,11,4],[213,3],[216,5,19],[],[236,20,12],[221,19],[210,255],[241,3],[3],[3],[215,220],[215,3],[222,223],[224,225],[224,240],[227,236,228],[224,221,19],[229,3],[213,3],[229,231],[214,3],[11,253,275],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w4,w51,w0,w1,w2,w3,w10,w46,w118],[[20],[],[224,12],[229,3],[],[233,11,254],[220,20],[235,25,13],[],[227,12],[229,3],[216,12],[218,11,12],[],[235,21,59],[210,12],[241,3],[3],[217,3],[20],[215,3],[222,223],[224,225],[224,226],[227,12],[224,12],[229,3],[213,3],[229,3],[214,3],[233,255],[234,12],[234,235],[218,220,12],[219,221],[220,235]]),
([w4,w0,w1,w2,w121,w3,w10,w46,w118],[[],[224,12],[229,3],[12,252,275],[],[233,27,252],[220,12],[235,87],[210,12],[212,3],[3,12,275],[3],[217,3],[215,220],[215,3],[3],[],[224,225],[224,226],[227,12],[224,12],[],[229,3],[213,3],[229,231],[214,3],[12,234,275],[226,253],[231,12],[12,21],[233,253],[234,12],[234,235],[218,236],[219,221],[236,235]]),
([w4,w0,w6,w1,w2,w3,w10,w46,w118],[[],[4,3],[224,4],[229,252],[],[233,27,252],[220,12],[235,4],[215,3,4],[4,224],[212,213,214],[5],[217,218,219],[215,220],[215,221,4],[],[229,3,12],[],[233,11,4],[4,20],[235,4],[223,243],[5],[224,226],[227,4],[224,4],[229,216,48],[213,218,219],[229,231],[214,252],[233,253],[5,228,12],[216,235],[218,236],[219,221],[236,235]]),
([w4,w0,w53,w1,w2,w3,w10,w46,w118],[[],[4,27,255],[224,4],[229,50,262],[],[19,240],[220,12,7],[235,4],[217,3,4],[4,224],[212,213,214],[4],[217,226,240],[215,220],[215,221,4],[],[213,253],[225,4],[],[4,20],[221,4],[223,243],[224,225],[19],[227,4],[224,4],[229,234,50],[213,226,240],[229,231],[214,221,263],[4,19,275],[234,4],[234,235],[236,226,12],[240,221],[236,235]]),
([w4,w0,w55,w1,w2,w3,w10,w46,w118],[[],[4,28,252],[224,4],[229,252],[],[233,27,252],[220,20],[235,4],[215,3,4],[210,4],[212,213,214],[4],[217,218,219],[215,220],[215,221,4],[],[229,252],[234,4],[218,11,4],[],[235,4],[222,223],[224,225],[224,226],[20],[224,4],[229,234,51],[213,218,219],[229,231],[214,252],[233,255],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w4,w0,w1,w2,w3,w10,w46,w136],[[],[224,252,46,9],[3,242],[],[233,19,252,275],[220,92,252,275],[235,59,252,94],[3,210,275],[3,212],[3],[3,215],[3,215],[3,212],[3,214],[224,225,252],[224,226,19,263],[227,252,236,228],[222,252,221,275],[3,214],[3,214],[3,214],[],[233,19,253,275],[234,59,228,252],[235,59,234,275],[218,236,19,264],[221,59,218,253],[231,235,92]]),
([w4,w0,w1,w2,w13,w3,w10,w46,w118],[[],[224,4,12],[229,253],[19],[],[233,19],[220,41,12],[235,19],[210,215,4],[212,213,214],[245,3,19],[5],[217,253],[215,220],[215,221,19],[222,223],[224,4,12],[224,5,253],[224,233,4],[227,236,228],[224,221,19],[213,214,3,252],[229,5,62],[213,233,19],[229,231],[214,253],[],[],[236,20,12],[19,253,275],[5],[5,228,255],[235,19],[236,233,12],[221,19],[236,235]]),
([w4,w0,w1,w2,w13,w10,w46,w118],[[],[224,255,232,27],[229,62,232,253],[19],[19,233],[220,255,232,275],[19,235],[210,256,215,275],[212,62,213,214],[245,216,62,19],[19,215,275],[215,220,255],[19,221],[222,223,62,253],[224,225,255],[19,224,275],[227,255,236,228],[19,221],[213,234,62,214,253],[19,233],[229,231,62,95],[19,214,275],[],[234,236,95,253],[19,234,275],[19,236,275],[19,221],[19,235]]),
([w4,w0,w1,w2,w59,w3,w10,w46,w118],[[],[224,12],[229,252],[20],[],[233,42,252],[20,228],[235,43,59],[210,12],[212,213,214],[215,20,3],[5],[217,218,219],[215,228,12],[215,221,96],[222,223],[244,12],[224,12],[224,226],[227,12],[224,12],[229,3,38],[229,234,69],[213,218,219],[229,228,20],[214,252],[],[218,11,12],[],[235,96],[233,255],[5],[234,235],[218,228,12],[219,221],[235,96]]),
([w4,w0,w1,w2,w3,w61,w10,w46,w118],[[],[224,12],[229,71,262],[],[12,252,275],[19,219],[20,12],[235,19],[210,12],[212,213,214],[12],[217,3,12],[217,218,219],[215,236,12],[215,221,19],[222,223],[224,225],[227,12],[224,12],[227,12],[224,12],[229,234,71],[214,3,265],[213,218,219],[229,236,71],[214,264],[234,12],[12,19,275],[234,12],[234,235],[],[],[12,59,275],[20],[219,221],[236,235]]),
([w0,w150,w1,w2,w3,w10,w46,w118],[[3,211],[3,211],[3,241],[5,216],[3,215],[3,215],[3,215],[],[3,213],[5,232],[4,12],[4,1],[4,221,2],[3,213],[5,232],[4,12],[4,228,12],[4,221,97],[5,237],[3,213],[3,229],[97,46],[5,232],[5,237],[5,237],[12,236],[97,221],[97,235]]),
([w0,w150,w2,w3,w10,w46,w118],[[3,211],[3,241],[5,216],[3,215],[3,215],[97,221],[3,213],[5,232],[224,226,11,4],[227,4,228,12],[97,221],[5,237],[3,213],[3,229],[97,214,3],[5,232],[5,237],[5,237],[218,236,11,12],[97,221],[97,235]]),
([w0,w1,w151,w3,w10,w46,w118],[[3,211],[3,241],[5,216],[3,215],[3,215],[3,215],[3,213],[5,232],[224,226,11,4],[227,4,228,12],[224,4,221,98],[5,237],[3,213],[3,229],[98,214,3],[5,232],[5,237],[5,237],[218,236,11,12],[98,221],[98,235]]),
([w0,w1,w2,w3,w152,w10,w46,w118],[[3,211],[3,241],[5,216],[3,215],[3,215],[3,215],[3,215],[3,213],[5,232],[11,224,4],[11,224,4],[227,4,228,12],[224,4,221,99],[5,237],[3,213],[3,213],[3,229],[3,214],[99],[5,232],[5,237],[5,237],[],[11,236,12],[11,2],[11,236,12],[11,221,4],[99,235]]),
([w0,w1,w2,w3,w152,w46,w118],[[3,211],[3,241],[5,216],[3,215],[3,215],[3,215],[3,213],[5,232],[224,226,11,4],[227,4,228,12],[224,4,221,100],[5,237],[3,213],[3,229],[100,214,3],[5,232],[5,237],[5,237],[218,236,11,12],[100,221],[100,235]]),
([w0,w1,w2,w3,w153,w10,w46,w118],[[3,211],[3,241],[5,234],[3,215],[3,215],[3,215],[3,215],[3,213],[5,232],[12,227],[12,224],[12,227],[12,224],[5,237],[3,229],[3,213],[3,229],[3,214],[5,237],[5,232],[5,237],[5,237],[12,38],[],[12,38],[12,38],[219,221,11,4],[12,38]]),
([w0,w1,w2,w3,w153,w10,w118],[[3,211],[3,241],[5,234],[3,215],[3,215],[3,215],[3,213],[5,232],[227,4,228,12],[224,226,11,4],[224,4,221,101],[5,237],[3,229],[3,213],[101,214,3],[5,237],[5,232],[5,237],[218,236,11,12],[101,235],[101,221]]),
([w139,w49,w0,w1,w2,w3,w10,w46,w118],[[],[],[],[213,253],[55,237,234],[],[55,23],[221,6],[],[11],[213,50,11],[232,55],[],[236,90],[221,6],[210,211],[241,11],[215,216],[6],[215,220],[215,11],[223,243],[224,225],[224,240],[227,236,228],[224,221,6],[229,230],[213,219,50],[229,231],[214,262],[232,55],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w154,w3,w10,w46,w118],[[3,211],[3,212],[78],[3,215],[3,215],[3,215],[3,215],[3,213],[11,243,4],[224,225,253,266],[11,240],[227,262,236,228],[78,221],[],[3,234,275],[3,213],[3,236,102],[3,78,275],[11,275],[3],[11,12,275],[11,2],[11,232,275],[234,236,228,102,275],[78,235],[11,219],[11,219],[78,235]]),
([w148,w49,w0,w1,w2,w3,w10,w46,w118],[[],[],[224,27,55],[55,253,275],[],[],[236,90],[55,19,275],[],[224,11,55],[213,62,11],[11],[],[236,90],[221,19],[210,211],[241,11],[215,216],[19],[215,220],[215,11],[222,223],[224,225],[224,240],[227,236,228],[224,221,19],[229,234,62],[213,219,62],[229,231],[214,253],[232,55],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w155,w49,w0,w1,w2,w3,w10,w46,w118],[[],[],[227,27,55],[55,262,275],[232,55],[],[],[55,24,275],[],[224,11,55],[213,71,11],[232,55],[],[23],[221,24],[210,211],[241,11],[215,216],[24],[215,220],[215,11],[222,223],[224,225],[224,240],[227,236,23],[224,221,24],[229,230],[213,219,71],[229,236,71],[214,262],[232,55],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w155,w0,w1,w2,w3,w10,w46,w118],[[],[12,227],[12,275],[12,232],[],[],[12,13],[12,210],[241,71,213,214],[12,234],[24,219],[23,220],[24,221],[12,222],[12,224],[12,224],[23,236],[12,224],[12,237],[24,218],[23,12],[24,214,275],[12,232],[23,237,12],[12,237],[23,236],[24,219],[23,236]]),
([w49,w51,w0,w1,w2,w3,w10,w46,w118],[[23],[],[224,11,7],[213,3],[232,254],[],[220,23],[221,24],[],[227,251],[229,3],[216,255],[11,219],[],[235,24],[210,251],[241,3],[215,216],[3],[23],[215,3],[222,223],[224,225],[224,240],[227,220,23],[224,221,24],[229,230],[213,3],[229,3],[214,3],[232,255],[234,255],[234,235],[219,11],[219,221],[220,235]]),
([w49,w0,w1,w2,w121,w3,w10,w46,w118],[[],[224,27],[213,3],[27,55,275],[232,4,252],[],[236,12,7],[221,4,46],[210,211],[241,3],[3,27,275],[215,216],[3],[215,220],[215,3],[3],[],[224,225],[224,240],[227,27],[224,27],[],[229,230],[213,3],[229,231],[214,3],[230,253],[27,219,275],[231,251],[27,0],[232,253],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w6,w1,w2,w3,w10,w46,w118],[[],[11,4,12,55],[224,4,12],[213,253],[232,5,252],[],[236,12,7],[221,29],[215,253],[211,253],[241,213,214],[215,216],[29],[215,220],[215,221,29],[],[229,253],[],[240,29],[253,23,236],[235,29],[223,243],[224,225],[224,240],[227,236,228],[224,221,29],[229,230],[213,219,48],[229,231],[214,253],[232,253],[255,236,228],[232,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w3,w134,w10,w46,w118],[[],[224,27],[213,266],[55,237,234],[27,55,275],[],[236,12,7],[221,4,46],[210,211],[241,213,214],[215,237,234],[27,256,275],[27],[215,220],[215,221,103],[222,223],[224,225],[],[224,240],[244,27],[224,27],[229,237,234],[27,3],[213,219,66],[229,231],[214,264],[],[27,55,275],[234,55],[234,235],[27,219,275],[27,255,275],[27,0],[219,236],[219,221],[236,235]]),
([w49,w0,w55,w1,w2,w3,w10,w46,w118],[[],[11,4,28,55],[224,4,12],[213,262],[232,4,252],[],[236,23],[221,31],[215,251],[210,211],[241,213,214],[215,216],[31],[215,220],[215,221,31],[],[229,262],[234,55,251],[219,31],[],[235,31],[222,223],[224,225],[224,240],[23],[224,221,31],[229,230],[213,219,51],[229,231],[214,262],[232,255],[234,255],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w3,w135,w10,w46,w118],[[],[224,4,12],[3,55,275],[232,55],[55,5,275],[],[236,12,47],[221,37],[210,211],[241,3],[215,216],[241,3],[3],[215,220],[215,3],[222,223],[224,225],[243,262],[224,240],[227,236,228],[224,221,37],[3],[],[3,214],[229,231],[214,3],[],[232,55],[234,55],[234,235],[55,219,275],[55,228,251],[235,37],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w3,w10,w46,w136],[[],[224,262,46,9],[3,104,275],[232,253,59,275],[],[236,262,13,275],[221,253,46,94],[3,211],[3,241],[3,215],[3],[3,215],[3,275],[3,214],[224,225,253,264],[0,240],[227,262,236,228],[222,262,221,275],[3,214],[3,214],[3,214],[],[0,232,275],[234,264,236,228],[230,235,253],[0,219],[0,221,275],[231,235,105]]),
([w49,w0,w1,w2,w13,w3,w46,w118],[[],[224,233,11,4,55],[213,62,11,275],[219,5,11,233,55],[232,233,55],[236,90,233,12],[0,221],[210,211,256],[241,62,213,214],[246,62,219,55],[215,62,253,275],[215,220,255],[0,221],[222,223,62,253],[224,240,255],[224,232,55,253,275],[227,255,236,228],[0,221],[213,219,62,214,253],[229,62,232,55],[229,231,62,90],[0,214,275],[],[219,236,90],[0,219,275],[236,228,90,255,275],[0,235],[0,235]]),
([w49,w0,w1,w2,w59,w3,w10,w46,w118],[[],[224,4,12],[213,69,275],[11,12,55,38],[237,234,5,252],[],[23,12,55],[221,42],[210,211],[241,213,214],[215,255],[215,237,234],[42],[215,255],[215,221,42],[222,223],[244,27,251],[224,255],[224,240],[227,255],[224,221,42],[229,3,253],[229,237,234],[213,219,69],[229,228,23],[214,264],[],[219,42],[],[235,42],[42,255,275],[23],[234,235],[219,42],[219,221],[235,42]]),
([w51,w0,w1,w2,w156,w3,w10,w46,w118],[[],[227,12],[3],[],[216,12],[218,12,44],[],[235,12,74],[210,12],[241,3],[17],[215,216],[217,3],[17],[215,3],[222,223],[222,12],[224,225],[224,226],[227,12],[224,12],[],[229,230],[3,219,106],[229,3],[242,3],[12,237],[218,251],[3],[235,25,13],[232,233],[234,12],[234,235],[218,220,12],[219,221],[220,235]]),
([w0,w1,w2,w156,w3,w10,w46,w118],[[3,211],[3,212],[17],[3,215],[3,215],[17,220],[3,215],[3,229],[222,12,4,252],[224,225,12],[224,226,258],[17,236],[224,12,44,107],[],[3,229],[3,219,106],[17,231],[107,242,3],[237,234,12,252,275],[218,44,11,275],[3],[107,235],[232,233,12,267],[17,237,275],[107,235],[17,236],[107,221],[17,236]]),
([w51,w0,w53,w1,w2,w3,w10,w46,w118],[[],[12,27],[227,12],[229,258],[216,12],[12,27],[],[235,7],[217,3,7],[12,7],[241,213,214],[215,216],[217,226,240],[7],[215,221,7],[],[213,3,255],[225,12],[],[12,1,7],[221,7],[223,243],[224,225],[12],[227,12],[224,12],[229,230],[213,226,240],[229,220,50],[214,263],[232,12],[234,12],[234,235],[12,220],[240,221],[220,235]]),
([w51,w0,w1,w2,w3,w10,w46,w136],[[],[227,46,9,108],[3,242],[216,108,59,275],[218,24,108,275],[],[13,221],[3,210,275],[3,241],[3,215],[3,215],[3],[3,247],[3,214],[224,225,108],[224,226,108,263],[13,220],[13,222,275],[3,214],[3,214],[3,214],[],[232,233,264],[13,237,275],[13,221],[13,218,275],[13,221],[13,235]]),
([w51,w0,w1,w2,w13,w3,w10,w46,w118],[[],[227,12],[229,62,267],[12,255,275],[12,232,275],[12,0],[],[235,24],[210,12],[241,213,214],[246,3,254],[215,255],[217,233,255],[41],[215,221,24],[222,223],[224,12],[224,12],[224,12],[227,12],[224,12],[213,214,3,265],[229,232,62],[213,233,24],[229,220,62],[214,264],[],[],[41,12],[24,13,255],[12],[41,12,275],[232,235],[41,12],[221,24],[220,235]]),
([w51,w0,w1,w2,w59,w3,w10,w118],[[],[12,227],[12,229,275],[12,228,5],[12,237,5],[12,228],[12,235,59],[12,210],[241,69,213,214],[12,220],[12,234],[217,69,219,255],[215,69,109],[12,222],[12,244],[12,224],[12,224],[12,224],[12,220],[12,237],[213,69,219,110],[109,214,275],[],[12,220],[12,220],[12,233,275],[12,237],[109,221]]),
([w51,w0,w1,w2,w3,w61,w10,w118],[[],[12,227],[12,236],[12,216],[24],[12,236],[12,236],[12,210],[241,71,213,214],[12,234],[12,220],[24,219],[24,221],[12,222],[12,224],[12,227],[12,224],[12,224],[12,237],[12,220],[24,218],[24,214,275],[12,234],[12,232],[12,237],[],[12,220],[24,219]]),
([w0,w1,w2,w3,w10,w46,w157],[[3,211],[3,212],[3,215],[3,215],[3,215],[3,247],[3,214],[224,225,4],[224,226,4,9],[13,236],[26],[3,214],[3,214],[3,214],[26],[232,233,4,275],[13,228],[13,221],[13,236],[13,221],[13,236]]),
([w0,w120,w1,w2,w13,w3,w10,w46,w118],[[211,62],[211,62],[212,62],[245,62],[215,62],[217,62],[215,220],[215,62],[],[],[62,253,275],[62,5],[62,0],[62,41],[62,4,275],[222,223],[243,4],[243,4],[243,4],[244,4],[222,4],[62,239],[62,223],[62,239],[231,223,62],[242,62],[],[],[236,12,7],[4,46,268],[4],[4,228,258],[232,235],[236,233,12],[221,4],[236,235]]),
([w0,w120,w1,w2,w59,w3,w10,w46,w118],[[211,69],[211,69],[212,69],[215,69],[215,69],[217,69],[215,69],[215,69],[],[],[69,38],[69,5],[240,69,42],[69,1],[69,13],[12],[244,4],[243,4],[226,243],[244,4],[222,4],[69,223],[69,223],[69,239],[69,223],[242,69],[],[218,12,27],[],[235,4],[233,258],[4],[234,235],[218,228,12],[219,221],[235,4]]),
([w0,w120,w1,w2,w3,w61,w10,w46,w118],[[211,71],[211,71],[212,71],[215,216],[217,71],[217,71],[215,71],[215,71],[],[],[225,12],[71,12,275],[71,0],[71,1],[71,13],[12],[225,243],[12,248],[243,12],[244,12],[222,12],[230,12],[71,239],[71,239],[71,223],[242,71],[234,12],[232,12],[234,12],[234,235],[],[],[12,46],[7],[219,221],[236,235]]),
([w158,w0,w1,w2,w3,w10,w46,w118],[[],[3],[3,213],[230,12,253,275],[226,27,251,275],[231,12,28],[9,221],[3,238],[3,213,214],[3,234,275],[3,219,275],[3,220,12],[3,238],[3,213],[9,224],[9,224],[9,224],[9,224],[3,229],[3,213],[3,229],[3,214],[232,233,253],[234,12,236,228],[9,235],[218,236,12,27],[9,221],[9,235]]),
([w0,w1,w2,w121,w3,w10,w46,w136],[[3,211],[3,212],[3,238],[3,215],[3,215],[3,215],[3,247],[3],[],[9,224],[9,224],[9,224],[9,222],[],[3,214],[3,214],[3,214],[],[9,230,275],[9,226,275],[9,231,275],[9,2],[232,233,253],[234,108,236,228],[230,235,108,94],[218,236,108,44],[221,46,94],[231,235,47]]),
([w0,w1,w2,w159,w3,w10,w46,w118],[[12,210],[212,48,213,214],[12,215,275],[12,215,275],[217,48,219,253],[12,236],[9,221],[12,222],[12,224],[12,224],[12,224],[12,227],[12,224],[12,5],[12,230],[213,48,219,27],[12,236],[9,214,275],[],[12,233,275],[12,231],[12,2],[12,233,275],[12,236,228],[12,230],[12,236],[9,221],[12,236]]),
([w0,w1,w2,w126,w3,w10,w46,w118],[[27,210],[212,50,213,214],[27,215,275],[215,216,253],[27,215,275],[215,220,50,12],[9,221],[27,222],[27,224],[27,224],[27,224],[27,224],[27,224],[27,3],[229,230,50,12],[27,226],[229,231,50,28],[9,214,275],[27,232,275],[],[27,236,12],[27,2],[27,232,275],[234,12,236,228],[9,235],[27,236,12],[27,226],[9,235]]),
([w0,w1,w2,w127,w3,w10,w46,w118],[[12,210],[212,51,213,214],[12,3],[12,234],[217,51,219,251],[12,231],[9,221],[12,222],[12,227],[12,224],[12,224],[12,227],[12,224],[12,28],[12,237],[213,51,47],[12,231],[9,214,275],[12,234],[12,28],[],[12,28],[12,232],[12,234],[12,237],[12,231],[9,221],[12,231]]),
([w0,w1,w2,w121,w13,w3,w10,w46,w118],[[210,211],[212,213,214],[238,253],[245,3,252],[215,253],[217,253],[215,220],[215,221,111],[222,223],[],[224,12],[224,12],[224,12],[227,12],[224,12],[],[213,214,3,44],[229,232,62],[213,233,27],[229,231],[214,253],[12,55,275],[12,232,275],[12,27,275],[231,12],[12,0],[],[],[236,12],[111,253,275],[12],[12,236,228],[232,235],[236,12],[221,111],[236,235]]),
([w0,w1,w2,w160,w3,w10,w46,w118],[[12,210],[212,48,229,214],[12,212,275],[12,234],[217,48,219,253],[12,236],[215,48,4,112],[12,222],[12,243],[12,224],[12,224],[12,227],[112,221],[],[12,230],[229,219,48,214,44],[12,236],[112,214,275],[12,230],[12,233,275],[12,231],[112,235],[12,232],[12,234],[112,235],[12,236],[112,221],[112,235]]),
([w0,w161,w1,w2,w3,w10,w46,w118],[[4,3],[4,224],[212,253,213,214],[4,216],[29,240],[7,220],[4,221],[],[4,214,275],[],[],[4,1],[4,221,13],[4,224],[4,224],[4,224],[4,227],[4,224],[4,230],[29,233],[7,228],[4,46],[4,232],[4,228,7],[4,232],[7,236],[4,221],[4,235]]),
([w0,w162,w1,w2,w3,w10,w46,w118],[[4,3],[4,224],[212,253,213,214],[4,234],[217,251,218,219],[12,236],[4,221],[],[4,229,275],[],[4,0],[],[4,235],[4,224],[4,224],[4,224],[4,227],[4,224],[4,237],[213,218,219,251,113],[12,236],[4,46],[4,232],[4,237],[4,234],[12,236],[4,221],[4,235]]),
([w0,w6,w1,w2,w3,w10,w163,w118],[[4,12],[4,224],[212,253,213,214],[4,216],[217,253,218,219],[12,220],[4,221],[],[4,12],[],[4,12],[],[4,235],[4,224],[4,224],[4,224],[4,227],[4,224],[4,230],[213,253,218,219],[12,228],[4,46],[4,232],[4,228,12],[4,232],[12,236],[4,221],[4,235]]),
([w0,w6,w1,w8,w2,w3,w10,w46,w118],[[215,48],[211,48],[215,48],[212,48],[215,48],[217,48],[215,220],[215,48],[],[48,12],[229,48],[],[233,4,12],[4,34],[235,4],[224,4],[243,4],[5],[224,226],[227,4],[224,4],[],[],[48,29],[231,12],[48,46],[5],[213,48],[229,231],[48,4,275],[233,253],[5,228,12],[230,235],[218,236],[219,221],[236,235]]),
([w0,w6,w1,w11,w2,w3,w10,w46,w118],[[215,48],[211,48],[217,48],[212,48],[215,216],[217,48],[215,220],[215,48],[],[48,12],[229,48],[],[233,29],[253,39,236],[235,29],[224,48,12],[223,243],[224,225],[224,226],[227,236,228],[224,221,29],[],[232,5,48],[],[236,48,7],[48,46],[229,230],[29],[229,231],[242,48],[232,233],[236,228,232,258],[232,235],[218,236],[221,29],[236,235]]),
([w0,w6,w1,w2,w3,w10,w46,w136],[[46,3],[46,224],[212,48,214,242],[215,216,48,252],[217,48,219,253],[215,220,48,108],[46,247,275],[],[46,214,275],[],[46,0],[46,13],[46,235],[46,224],[224,46],[46,224],[46,227],[46,249],[230,4,48,275],[218,219,29,242,48],[214,231,48,7],[],[232,233,253],[236,228,108,232,275],[46,221],[218,236,108,7],[46,221],[46,221]]),
([w0,w6,w1,w2,w13,w3,w10,w46,w118],[[215,62,4],[211,224,4],[212,213,214],[245,48,252],[215,253],[217,253],[215,220],[215,221,4],[],[229,62,12],[29],[],[233,29],[4,41],[235,4],[223,249],[224,4],[5],[224,4],[227,4],[224,4],[213,214,48,252],[229,253],[213,233,29],[229,231],[214,253],[],[],[236,12],[4,46,253],[5],[5,228,12],[232,235],[236,12],[221,4],[236,235]]),
([w0,w6,w1,w2,w59,w10,w46,w118],[[12,234],[12,7],[212,213,214,258,252],[12,232],[217,218,219,255,114],[12,228],[7,221],[],[12,237],[12,237,1],[12,7],[12,234],[12,237],[12,249],[12,225],[12,224],[12,227],[12,224],[12,232],[213,258,218,219],[12,7],[7,214,275],[12,232],[],[12,232],[12,228],[7,221],[12,235,7]]),
([w164,w0,w1,w2,w3,w10,w46,w118],[[],[9,210],[213,214,66,256,275],[5,234],[218,219,27,256,275],[220,12,28],[9,221],[9,210],[213,214,66,275],[5,234],[218,219,27,256,275],[220,12,28],[9,221],[9,222],[5,216],[9,224],[9,224],[9,224],[5,237],[213,66,219,27],[229,231,66,28],[9,214,275],[5,233,275],[5,237],[5,237],[218,236,12,27],[9,221],[9,235]]),
([w164,w1,w2,w3,w10,w46,w118],[[9,210],[212,213,214,275],[5,234],[217,218,219,27,275],[215,220,12,28],[9,221],[9,222],[5,216],[9,224],[9,224],[9,224],[5,237],[213,218,219,27,275],[229,231,12,28],[9,214,275],[5,233,275],[5,237],[5,237],[218,236,12,27],[9,221],[9,235]]),
([w0,w1,w165,w3,w10,w46,w118],[[3,211],[3,212],[5,234],[3,215],[3,215],[3,215],[3,213],[5,230],[9,224],[9,224],[9,224],[5,237],[3,213],[3,229],[3,214],[5,233,275],[5,237],[5,237],[218,236,12,27],[9,221],[9,235]]),
([w0,w1,w11,w2,w3,w134,w10,w46,w118],[[210,211],[217,66],[212,66],[215,66],[66,27,275],[217,66],[215,220],[215,66],[224,27],[222,223],[224,225],[],[224,226],[244,27],[224,27],[],[66,5],[66,5],[],[236,66,7],[66,59],[229,66],[66,213],[27],[229,231],[242,66],[],[233,27],[234,65],[234,235],[27,218,275],[27,258,275],[27,94],[218,236],[221,250],[236,235]]),
([w0,w1,w2,w3,w134,w10,w46,w136],[[9,210],[212,66,214,242],[59,234],[9,275],[217,66,219,264],[215,220,66,108],[59,247,275],[9,222],[224,46],[],[9,224],[9,224],[9,222],[59,237],[9,3],[218,219,214,242,66,115],[214,231,66,116],[],[],[59,233,275],[59,237],[59,235],[9,275],[9,275],[9,94,275],[218,236,108,115],[59,221],[59,221]]),
([w0,w1,w2,w13,w134,w10,w46,w118],[[27,210],[212,213,214,258,256],[245,256,237,234],[5,275],[27,215,275],[215,220,12,38],[111,221],[27,222],[27,224],[],[27,224],[27,224],[27,224],[213,234,237,214,55,275],[5,62,275],[27,233],[229,231,12,38],[111,214,275],[],[],[234,236,12,38],[111,234,275],[5,232],[5,275],[5,232],[27,236,12],[27,233],[111,235]]),
([w0,w1,w2,w3,w166,w10,w46,w118],[[27,210],[212,213,214,258,251],[5,234],[27,215,275],[27,215,275],[215,220,12,28],[9,221],[27,222],[5,232],[27,224],[27,224],[27,224],[27,224],[5,237],[27,3],[27,213,275],[229,231,12,28],[9,214,275],[5,232],[5,232],[5,237],[5,237],[],[27,236,12],[27,2],[27,236,12],[27,9],[9,235]]),
([w0,w1,w2,w3,w166,w46,w118],[[9,210],[212,213,214,275],[5,234],[217,218,219,27,275],[215,220,12,28],[9,221],[9,222],[5,232],[9,224],[9,224],[9,224],[5,237],[213,218,219,27,275],[229,231,12,28],[9,214,275],[5,232],[5,237],[5,237],[218,236,12,27],[9,221],[9,235]]),
([w0,w1,w2,w3,w167,w10,w46,w118],[[12,210],[212,213,214,258,252],[5,234],[12,3],[217,218,219,27,255],[12,28],[9,221],[12,222],[5,225],[12,244],[12,224],[12,227],[12,224],[5,237],[12,28],[213,258,218,219],[12,28],[9,214,275],[5,237],[5,233,275],[5,237],[5,237],[12,28],[],[12,28],[12,28],[9,221],[12,28]]),
([w0,w1,w2,w3,w167,w10,w118],[[9,210],[212,213,214,275],[5,234],[215,220,12,28],[217,218,219,27,275],[9,221],[9,222],[5,225],[9,224],[9,224],[9,224],[5,237],[229,231,12,28],[213,218,219,27,275],[9,214,275],[5,237],[5,233,275],[5,237],[218,236,12,27],[9,235],[9,221]]),
([w0,w1,w2,w168,w3,w10,w46,w118],[[27,210],[212,50,213,214],[27,238,275],[215,216,253],[27,219],[215,220,255],[215,50,4,117],[27,222],[117],[27,224],[27,224],[27,224],[27,224],[],[230,4,213,50],[27,226],[214,231,47],[117,214,275],[27,230,275],[27,219,226],[27,231,12],[27,2],[27,232,275],[234,4,228,255],[117,235],[27,219],[27,219],[117,235]]),
([w0,w169,w1,w2,w3,w10,w46,w118],[[4,3],[4,224],[212,213,214,258,251],[4,234],[31,219],[12,236],[4,221],[],[4,214,275],[4,234],[],[],[4,221,13],[4,224],[4,224],[4,224],[4,227],[4,224],[4,237],[31,218],[12,236],[4,46],[4,232],[4,237],[4,234],[12,236],[4,221],[4,235]]),
([w0,w53,w1,w8,w2,w3,w10,w46,w118],[[217,50],[211,50],[215,50],[212,50],[215,50],[217,50],[215,220],[215,50],[],[50,27],[213,50],[4,237,230],[],[4,34],[221,4],[224,4],[243,4],[224,4],[33],[227,4],[224,4],[],[],[50,27],[231,50,7],[50,46],[4],[213,50],[229,231],[50,4,275],[4,33,275],[4,237],[230,235],[236,226,12],[250,221],[236,235]]),
([w0,w53,w1,w122,w2,w3,w10,w46,w118],[[217,50],[211,50],[215,50],[212,50],[215,216],[217,50],[215,50],[215,50],[],[50,27],[213,50],[225,12],[],[12,228],[221,7],[227,12],[243,12],[224,225],[12],[227,12],[224,12],[],[234,12],[50,27],[],[50,46],[229,230],[213,50],[7],[214,50],[232,12],[234,12],[234,235],[12,228],[250,221],[231,235]]),
([w0,w53,w1,w2,w3,w10,w46,w136],[[46,3],[46,224],[212,50,214,242],[215,216,263],[0,240],[215,220,263],[46,247,275],[],[46,214,275],[46,237,59],[],[46,13],[46,221],[46,224],[46,224],[0],[46,227],[46,224,275],[230,4,50,275],[0,226],[214,231,50,7],[],[0,232,275],[234,4,228,257],[46,221],[0,236,275],[46,221],[46,221]]),
([w0,w53,w1,w2,w13,w3,w46,w118],[[4,233],[4,224],[212,213,214,259,256],[245,256,226,240],[4,215,275],[215,220,12,90],[4,221],[],[4,213,275],[4,5],[4,233],[4,233],[4,221],[4,224],[4,224],[4,224],[4,227],[4,224],[213,214,226,240,55,275],[4,213,275],[229,231,12,90],[4,214,275],[],[236,12,226,90],[4,250,275],[4,228,275],[4,232],[4,235]]),
([w0,w53,w1,w2,w59,w3,w10,w46,w118],[[217,69,4],[211,224,4],[212,213,214],[215,50,12],[215,237,234],[217,226,240],[215,228,12],[215,221,4],[],[213,69,255],[4,38],[4,237,7],[],[4,1],[221,4],[223,243],[244,4],[224,4],[12],[227,4],[224,4],[229,50,257],[229,237,234],[213,226,240],[229,228,7],[214,257],[],[12,27],[],[235,4],[4,90,275],[4],[234,235],[12,228],[250,221],[235,4]]),
([w0,w53,w1,w2,w3,w61,w46,w118],[[7,218],[12,7],[212,213,214,258,251],[12,234],[12,226],[12,236],[7,221],[],[7,219],[12,232],[12,9],[12,218,27],[7,219],[12,243],[12,224],[12,227],[12,227],[12,224],[12,237],[12,240],[12,236],[7,214,275],[12,234],[12,234],[12,237],[],[12,250],[12,236]]),
([w0,w1,w2,w128,w3,w10,w46,w118],[[28,210],[212,51,229,214],[28,247,275],[215,216,51,252],[217,51,219,262],[28,220],[215,51,4,118],[28,222],[28,222],[28,224],[28,224],[28,227],[118,221],[],[229,230,51,4],[229,219,51,214,44],[28,231],[118,214,275],[28,237,275],[28,218,275],[28,231],[118,235],[232,233,268],[28,237,275],[118,235],[28,236],[118,221],[118,235]]),
([w0,w55,w1,w8,w2,w3,w10,w46,w118],[[215,51],[210,211],[215,51],[212,51],[215,51],[217,51],[215,220],[215,51],[],[51,28],[229,51],[4,237,5],[218,4,33],[],[235,4],[224,4],[222,4],[224,4],[224,226],[34],[224,4],[],[],[51,31],[231,34],[51,46],[4],[213,51],[229,231],[51,4,275],[233,237,269],[34,237,4],[230,235],[218,236],[219,221],[236,235]]),
([w0,w55,w1,w11,w2,w3,w10,w46,w118],[[215,51],[210,211],[217,51],[212,51],[215,216],[217,51],[215,220],[215,51],[],[51,28],[229,51],[234,65,251],[218,31],[],[235,31],[224,51,12],[222,223],[224,225],[224,226],[39],[224,221,31],[],[232,51,4],[],[236,39],[51,46],[229,230],[31],[229,231],[242,51],[232,233],[234,236,258],[234,235],[218,236],[250,221],[236,235]]),
([w0,w55,w1,w2,w3,w10,w46,w136],[[46,3],[46,224],[212,51,214,242],[215,216,51,252],[217,51,219,262],[13,220],[46,247,275],[],[46,214,275],[46,234,59],[46,0],[],[46,235],[46,224],[46,224],[46,224],[13],[46,222],[230,4,51,275],[218,219,31,242,51],[13,231],[],[232,233,257],[13,237,275],[46,221],[13,236],[46,221],[46,221]]),
([w0,w55,w1,w2,w13,w3,w10,w46,w118],[[215,62,4],[210,211],[212,213,214],[245,51,252],[215,255],[217,233,255],[215,220],[215,221,4],[],[229,268],[4,28,255],[4,232,5],[4,0],[],[235,4],[222,223],[224,4],[224,4],[224,4],[41],[224,4],[213,214,51,252],[229,232,269],[213,233,31],[229,231],[214,257],[],[],[236,41],[4,46,255],[4],[41,4,275],[232,235],[236,41],[221,4],[236,235]]),
([w0,w55,w1,w2,w59,w3,w10,w118],[[4,228],[4,224],[212,213,214,258,252],[12,236],[4,234],[217,218,219,255,119],[4,221],[],[4,229,275],[4,5],[4,234],[4,228],[4,235],[4,224],[4,244],[4,224],[4,224],[4,224],[12,236],[4,237],[213,258,218,219],[4,214,275],[],[12,236],[4,235],[4,233,275],[4,234],[4,221]]),
([w0,w1,w2,w3,w10,w46,w170],[[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[3,213],[224,225,46,59],[224,226,46,33],[13,236],[13,224,275],[3,229],[3,213],[3,229],[35],[232,233,59,275],[13,228],[35],[13,236],[13,221],[13,231]]),
([w0,w1,w8,w3,w10,w46,w136],[[3,211],[3,215],[3,215],[3,215],[3,215],[3,247],[3,214],[224,237,230,59,275],[224,226,33,275],[227,236,228,120,275],[222,213,94,59,275],[],[3,214],[3,214],[],[233,33,275],[237,236,120,228,275],[229,230,59],[218,236,33,275],[213,250,94,59],[229,231,120]]),
([w0,w1,w8,w2,w13,w3,w10,w46,w118],[[210,211],[215,62],[212,62],[245,62],[215,62],[217,62],[215,220],[215,62],[224,62,12],[222,213,62],[224,4,12],[224,5,253],[224,233,4],[227,236,228],[224,221,33],[],[33],[],[62,0],[231,41,62],[62,59,275],[62,253,275],[5],[213,62],[229,231],[62,59,275],[],[],[236,34,12],[33,253,275],[5],[5,228,275],[235,33],[236,233,12],[221,33],[236,235]]),
([w0,w1,w8,w2,w13,w10,w46,w118],[[62,211],[62,215],[62,212],[62,215],[62,215],[62,215],[62,215],[62,224,27],[62,213],[224,237,230,253,275],[33,224,275],[227,236,228,269,121],[33,221],[],[33],[62,232],[62,232],[62,232],[62,230,275],[62,213],[62,229],[62,33,275],[],[236,121,237,253],[33,230,275],[33,236,275],[33,221],[33,235]]),
([w0,w1,w8,w2,w59,w3,w10,w46,w118],[[210,211],[215,69],[212,69],[215,69],[215,69],[217,69],[215,69],[215,69],[224,12],[222,12],[244,12],[224,12],[224,226],[227,12],[224,12],[],[34],[],[69,42],[34,228],[69,13],[229,69],[5],[213,69],[229,69],[69,59,275],[],[218,12,38],[],[235,35,38],[233,237,275],[5],[235,237,5],[218,228,12],[219,221],[235,228,34]]),
([w0,w1,w8,w2,w3,w61,w10,w46,w118],[[210,211],[215,71],[212,71],[215,71],[217,71],[217,71],[215,71],[215,71],[224,12],[222,12],[224,12],[227,12],[224,12],[227,12],[224,12],[],[],[71,12,275],[71,0],[34,71],[71,13],[12],[71,12,275],[213,71],[229,71],[71,33,275],[12,237,230],[12,33,275],[34,237,12],[230,235],[],[],[12,59,275],[34],[219,221],[236,235]]),
([w171,w0,w1,w2,w3,w10,w46,w118],[[],[210,4,12],[3,229],[3],[233,253,11,275],[220,12,38],[235,4,59],[3,210,4],[3,212],[5,234],[3,241],[3,241],[3,212],[3,229],[5,232],[224,226,4,12],[227,4,228,12],[224,4,221,122],[5,230],[3,214],[3,229],[122,214,3],[5,232],[5,234],[5,234],[218,236,12,38],[122,221],[122,235]]),
([w0,w172,w1,w2,w3,w10,w46,w118],[[4,3],[4,249],[212,48,229,214],[5,234],[217,48,219,262],[12,236],[4,221],[],[4,12],[5,232],[4,12],[4,1],[4,235],[4,249],[5,232],[4,249],[4,249],[4,249],[5,230],[229,219,48,214,123],[12,236],[4,46],[5,232],[5,234],[5,234],[12,236],[4,221],[4,235]]),
([w0,w1,w2,w3,w135,w10,w46,w136],[[3,211],[3,212],[3,215],[3,212],[3,215],[3,215],[3,247],[3,214],[59,232],[59,249,46],[224,226,4,108],[227,4,228,108],[59,222,4],[3],[],[3,214],[3,214],[],[],[59,232],[59,234],[59,230],[59,233,275],[59,228,275],[36],[218,236,108,44],[59,221],[59,221]]),
([w0,w1,w2,w3,w173,w10,w46,w118],[[210,211,62,4],[212,62,213,214],[5,234],[217,62,55,275],[37,215,275],[215,220,62,12],[37,221],[222,223,62,12],[5,232],[224,4,12],[37,224,4],[227,4,228,12],[37,221],[5,230],[37],[37,233],[229,231,62,44],[37,214,275],[37],[5,232],[5,234],[5,234],[],[236,12,38],[37,13,275],[37,236,12],[37,221],[37,235]]),
([w0,w1,w2,w3,w174,w10,w46,w118],[[12,210],[212,69,213,214],[5,234],[12,3],[217,69,219,251],[12,228],[109,221],[12,222],[5,232],[12,227],[12,224],[12,227],[12,224],[5,237],[12,38],[213,69,47],[12,38],[109,214,275],[5,237],[5,232],[5,237],[5,237],[12,38],[],[12,38],[12,228],[109,221],[12,38]]),
([w0,w1,w2,w3,w10,w46,w175],[[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[3,213],[224,225,46,59],[0,226],[13,236],[13,224,275],[3,229],[3,213],[3,229],[0],[0,233],[13,228],[13,221],[0,218],[0,218],[13,236]]),
([w0,w1,w11,w2,w59,w3,w10,w46,w118],[[210,211],[217,69],[212,69],[215,69],[215,69],[217,69],[215,69],[215,69],[224,69,12],[222,223],[244,27,251],[224,258],[224,226],[227,258],[224,221,42],[],[69,38],[69,5],[],[39,228],[69,13],[229,69],[229,69],[42],[229,69],[242,69],[],[218,42],[],[235,42],[233,42],[39],[234,235],[218,42],[250,221],[235,42]]),
([w0,w1,w2,w3,w10,w46,w176],[[3,211],[3,212],[3,215],[3,215],[3,215],[3,215],[3,213],[224,225,12],[224,226,12,46],[13,236],[13,224,275],[3,229],[3,213],[3,229],[40],[232,233,12,275],[13,228],[13,221],[13,236],[13,221],[40]]),
([w0,w1,w122,w2,w13,w3,w10,w46,w118],[[210,211],[215,62],[212,62],[245,62],[215,62],[217,62],[215,62],[215,62],[227,12],[222,12],[224,12],[224,12],[224,12],[227,12],[224,12],[],[62,253,275],[62,5],[62,0],[],[62,59,275],[62,214],[229,62],[213,62],[41],[214,62],[],[],[41,228],[255,221,13],[12],[41,228],[232,235],[41,12],[221,233,124],[231,235]]),
([w0,w1,w122,w2,w3,w61,w10,w118],[[71,211],[71,215],[71,212],[71,215],[71,215],[71,215],[71,215],[71,227,12],[71,213],[12,224],[12,227],[12,224],[12,224],[],[71,236],[124],[71,236],[71,236],[71,229],[71,214],[71,213],[71,214],[12,234],[12,232],[12,237],[],[12,231],[124,219]]),
([w177,w0,w1,w2,w3,w10,w46,w136],[[],[94,224,9],[16],[94,232,59],[94,0],[94,13],[],[3,238],[3,212],[3,212],[3,219,275],[3,247],[3],[3,214],[224,225,46,59],[224,226,46,14],[13,236],[94,13],[3,214],[3,214],[3,214],[],[232,233,253],[13,228],[94,13],[13,236],[94,13],[94,236,13]]),
([w177,w0,w1,w2,w3,w10,w46],[[],[222,221,94,275],[16],[230,235,94,275],[250,221,94,14],[231,235,94,13],[3,238],[3,212],[3,212],[3,219,275],[3,247],[3,214],[224,225,275],[224,226,14,275],[227,236,228,13,275],[3,214],[3,214],[3,214],[232,233,14,275],[234,236,228,13,275],[218,236,14,275]]),
([w0,w178,w1,w2,w3,w10,w46,w136],[[46,3],[46,222],[94,242],[215,216,4,252],[217,218,219,262,125],[13,220],[46,94],[],[26],[46,234,59],[46,0],[46,13],[],[46,222],[46,222],[46,222],[46,249],[13],[94,214],[94,214],[94,214],[],[232,233,257],[13,228],[46,94],[13,236],[46,94],[46,94]]),
([w0,w178,w1,w2,w3,w10,w46],[[247,125,4,275],[211,125,4,275],[212,125,214,223],[215,216,125,275],[217,125,219,275],[215,220,125,275],[],[26],[225,235,4],[240,221,4,126],[235,4,7,275],[222,223,26,9],[225,4,222,249],[226,126,4,275],[222,228,4,13],[230,4,125,275],[218,219,126,223,125],[214,231,125,7],[232,233,4,275],[234,4,228,275],[218,236,7,275]]),
([w0,w1,w2,w13,w3,w10,w46,w136],[[210,211,257],[212,62,214,242],[245,62,253,275],[215,62,253,275],[0,215,275],[215,220,264],[247,62,253,275],[222,239,62,253],[224,257,46,9],[224,232,59,253,275],[0,224,275],[227,257,236,228],[222,257,221,275],[214,242,62,253,275],[214,62,232,59,275],[0,233],[214,231,62,127],[],[],[],[236,127,253,275],[221,59,94,13,253,275],[0],[236,228,127,257,275],[235,59,232,275],[0,236,275],[0,233],[231,235,127]]),
([w0,w1,w2,w59,w3,w10,w46,w136],[[210,211,257],[212,69,214,242],[215,69,108,275],[215,69,234,252],[217,69,219,264],[13,215,275],[13,247,275],[222,239,69,108],[244,108,46,9],[224,108,237,275],[224,226,257],[13,224,275],[13,222,275],[214,69,128,275],[237,234,108,69,275],[218,219,42,242,69],[13,228],[],[],[218,42,108,275],[],[13,221],[233,42,257,275],[13],[13,221],[13,218,275],[13,221],[13,235]]),
([w0,w1,w2,w179,w3,w10,w46,w136],[[210,211,46,129],[94,242],[94,3],[59,215,275],[217,129,219,253],[13,220],[94,221],[94,214],[94,59],[59,230],[224,226,46,33],[13,236],[94,221],[35],[94,214],[94,214],[94,214],[],[],[94,59],[94,59],[],[59,233,275],[59,237],[13],[13,236],[94,221],[94,235]]),
([w0,w1,w2,w3,w61,w10,w46,w136],[[210,211,257],[212,71,214,242],[215,216,264],[217,71,108,275],[0,219],[13,215,275],[13,247,275],[222,239,71,108],[224,225,108],[227,108,46,9],[0,224,275],[13,236],[13,222,275],[230,108,71,275],[214,71,258,275],[0,218],[13,214,71],[],[234,108,59,275],[0,232,275],[13,237,275],[13,221],[],[],[13,221],[0],[0,218],[13,235]]),
([w0,w1,w2,w3,w180,w10,w46,w136],[[210,211,46,130],[94,242],[215,216,253],[94,3],[0,215,275],[13,220],[94,221],[94,214],[224,225,46,59],[94,224,9],[0,226],[13,236],[94,221],[94,214],[0],[94,214],[94,214],[],[94,234,59],[0,233],[13,228],[94,235],[],[94,13],[],[0,218],[0],[94,235]]),
([w148,w0,w1,w2,w13,w3,w10,w46,w118],[[],[224,4,12],[55,253,275],[],[],[],[236,90],[55,59,275],[210,211],[212,213,214],[245,62],[215,232,19],[217,233,55],[215,220],[215,221,19],[222,223],[224,55,252],[224,232,55],[224,233,55],[227,236,228],[224,221,19],[55,214,252],[229,232,62],[213,233,19],[229,231],[214,253],[],[],[236,90],[55,19,275],[19],[55,228,90],[232,235],[236,90],[221,19],[236,235]]),
([w0,w1,w2,w13,w3,w181,w10,w46,w118],[[210,238],[62,213,247],[245,62],[245,62],[],[246,62],[247,220],[247,62],[222,223],[224,253,251],[224,256],[62,4,275],[224,256],[227,236,228],[224,221,99],[62,214],[229,62],[62,213,275],[213,62],[229,231],[214,62],[],[],[],[236,251,131],[99,253,275],[99],[11],[261,236,228],[232,235],[62,5],[62,12,275],[62,0],[236,261],[221,99],[236,235]]),
([w0,w161,w1,w2,w13,w3,w10,w46,w118],[[245,62,4],[211,224,4],[212,213,214],[245,253],[215,253],[217,233,55],[215,220],[215,221,4],[],[239,253],[],[],[],[4,41],[4,221,275],[223,249],[224,4],[224,4],[224,4],[227,4],[224,4],[55,214,253],[229,253],[213,233,29],[229,231],[214,253],[],[],[236,90],[4,46,55],[4],[4,228,90],[232,235],[236,90],[221,4],[236,235]]),
([w0,w1,w2,w13,w3,w39,w10,w46,w118],[[210,211],[212,213,214],[245,252,251],[215,255],[211,256],[217,233,255],[215,220],[215,221,111],[222,223],[224,4],[224,12],[],[224,12],[12,224,228],[224,12],[213,214,251,252],[229,232,275],[223,62,12],[213,233,27],[229,231],[214,257],[],[],[],[236,12],[111,255,275],[12,232,5],[12],[12,236,228],[232,235],[12,5],[236,12],[12,0],[236,12],[221,111],[236,235]]),
([w0,w1,w33,w2,w13,w3,w10,w46,w118],[[210,211],[62,215,275],[212,62],[245,62],[215,62],[217,62],[215,220],[215,62],[224,62,12],[222,223],[224,55,251],[224,232,55],[224,233,55],[227,236,228],[224,221,33],[],[],[],[],[236,90],[62,59,275],[62,55,275],[229,62],[213,62],[229,231],[242,62],[],[],[236,90],[55,33,275],[33],[55,228,90],[232,235],[236,90],[221,33],[236,235]]),
([w0,w1,w2,w13,w3,w182,w10,w46,w118],[[210,211],[212,253],[245,62,252],[215,253],[212,253],[217,253],[215,220],[215,221,37],[222,239],[224,253,252],[224,232,275],[249,4,12],[224,233,275],[227,236,228],[224,221,37],[62,55,275],[253,214,275],[],[37,233],[214,231],[214,253],[],[],[],[236,252],[37,253,275],[37],[37],[236,228,232,275],[232,235],[37,233],[236,228,41,12],[37,253,275],[236,233,275],[221,37],[236,235]]),
([w0,w1,w2,w3,w182,w10,w46,w118],[[210,211,62,275],[212,62,214,275],[215,216,62,252],[212,62,253,275],[37,219],[215,220,265],[37,221],[222,239,62,44],[224,225,252],[249,252,4,12],[37,240],[227,252,236,228],[37,221],[230,37,62,275],[],[37,233],[214,231,47],[37,214,275],[37],[37,233],[234,252,236,228],[37,235],[37,233],[236,228,47,1,12],[37,13,275],[37,219],[37,219],[37,235]]),
([w0,w1,w2,w183,w13,w3,w10,w46,w118],[[210,211],[212,213,214],[247,62,12],[245,55,251],[215,253],[217,233,55],[215,236,12],[215,221,42],[222,223],[12,224,275],[224,12],[224,12],[224,12],[227,12],[224,12],[214,253],[55,214,252],[229,253],[213,233,42],[229,236,228],[214,253],[],[],[],[],[12,59,275],[],[],[41],[55,42,275],[12],[41,228],[232,235],[236,41],[221,42],[236,235]]),
([w0,w1,w2,w183,w3,w10,w46,w118],[[12,210],[212,253,213,214],[12,3],[12,234],[42,219],[41,12],[42,221],[12,222],[12,224,9],[12,224],[12,224],[41,236],[12,224],[12,214,275],[12,237],[42,218],[41,228],[42,214,275],[],[],[],[12,13],[12,232],[41,228],[12,237],[41,236],[42,219],[41,236]]),
([w0,w1,w2,w13,w3,w10,w46,w184],[[210,211,256],[212,253,213,214],[245,253,275],[215,253,232,275],[0,215,275],[215,220,255],[215,253,221,275],[222,223,268],[224,255,46,275],[224,232,55,253,275],[0,224,275],[227,255,236,228],[224,253,221,275],[213,214,253,275],[229,253,232,275],[0,233],[229,231,90,255],[242,253,221,275],[],[],[236,90,13,275],[],[0],[236,228,90,255,275],[0],[0,236,275],[0,233],[236,235,127]]),
([w0,w1,w2,w3,w10,w46,w184],[[210,211,46,275],[212,213,214,275],[215,216,59,275],[0,219],[13,220],[13,215,275],[222,223,46,275],[224,225,46,59],[0,250],[13,236],[13,224,275],[229,230,59,275],[0,233],[13,228],[13,221],[0,233],[13,228],[0],[0,219],[0,233],[13,236]]),
([w0,w1,w2,w13,w59,w3,w10,w46,w118],[[210,211],[212,213,214],[245,69,252],[215,62,12],[215,255],[217,233,255],[215,228,12],[215,221,42],[222,223],[224,12],[244,12],[224,12],[224,12],[227,12],[224,12],[213,214,69,252],[229,62,38],[229,5,275],[213,233,42],[229,228,41],[214,257],[41],[],[],[41,228],[42,13,255],[],[233,42],[],[235,42],[5],[5],[235,42],[41,12],[221,42],[235,42]]),
([w0,w1,w2,w13,w59,w10,w46,w118],[[210,211,257],[212,213,214,258,261],[245,261,237,234],[215,232,12,38,275],[42,215,275],[41,215,275],[42,221],[222,223,258],[224,12,7,90],[244,12,232,27],[42,224,275],[41,224,275],[42,221],[213,234,237,214,90,275],[229,232,62,12,38],[42,233],[41,228],[42,214,275],[41],[],[41,228],[42,234,275],[42,233],[],[42,235],[41,42,275],[42,221],[41,228]]),
([w0,w1,w2,w13,w3,w61,w46,w118],[[12,210],[212,213,214,260,261],[245,261,218,219],[12,215,275],[12,233],[41,12],[0,221],[12,222],[12,224],[12,224],[12,227],[41,236],[12,224],[213,219,218,214,55,275],[12,213,275],[12,214,275],[41,12],[0,214,275],[],[41],[41,236],[0,219,275],[12,232],[41,12,275],[12,232],[],[12,59,275],[41,236]]),
([w0,w1,w2,w3,w185,w10,w46,w118],[[210,211,254],[212,69,229,214],[38,234],[38,247,275],[217,69,219,253],[38,220],[215,69,44,132],[222,223,69,12],[38,232],[38,222,4],[224,226,257],[38,236],[132,221],[38,237],[],[229,219,69,214,44],[38,228],[132,214,275],[38,237,234],[38,232],[38,234],[132,235],[38,218,275],[38,236,228],[132,235],[38,236],[132,221],[132,235]]),
([w0,w1,w2,w59,w3,w61,w10,w118],[[12,210],[212,213,214,258,261],[12,236],[12,234],[12,228],[42,219],[42,221],[12,222],[12,244],[12,224],[12,227],[12,224],[12,224],[12,236],[12,237],[12,214,275],[42,218],[42,214,275],[],[42],[12,236],[12,236],[12,234],[12,42,275],[12,237],[],[12,59,275],[42,219]]),
([w0,w1,w2,w3,w61,w10,w186,w46,w118],[[210,238],[212,71],[245,216],[12],[217,71],[],[217,71],[217,71],[222,223],[224,225],[227,12],[224,12],[210,12],[227,12],[224,12],[229,230],[214,71],[213,71],[214,71],[229,71],[214,71],[234,12],[232,12],[234,12],[234,12],[234,235],[],[],[],[12,72,275],[71,1],[11],[219,221],[71,12],[71,0],[236,235]]),
([w0,w1,w2,w3,w61,w10,w187,w46,w118],[[210,211],[212,214,251],[215,216],[217,71,12],[217,218,219],[247,260],[215,236,12],[215,221,72],[222,239],[224,225],[227,12],[224,12],[222,12],[227,12],[224,12],[230,12],[12],[72,218],[],[214,236,71],[214,258],[234,12],[232,12],[12,237],[234,12],[234,235],[],[],[],[12,72,275],[72,218,219],[218,236],[219,221],[12,236],[72,221,13],[236,235]]),
([w0,w1,w2,w3,w10,w187,w46,w118],[[210,211,71,275],[212,71,214,275],[215,216,71,265],[217,71,219,133],[247,71,260,275],[215,220,71,12],[133,221],[222,239,71,12],[224,225,12],[133,240],[222,12,4,258],[227,12,236,134],[133,221],[230,12,71,275],[133,218],[],[134,231],[133,214,275],[133,232,275],[237,234,12,260,275],[134,237,275],[133,235],[134],[134,236],[133,219],[133],[133,13,275],[134,236]]),
([w0,w1,w2,w3,w61,w10,w46,w188],[[12,210],[212,213,214,258,251],[12,234],[12,217,275],[0,219],[12,236],[109,221],[12,222],[12,224],[12,227],[12,224],[12,227],[12,224],[12,237],[12,214,275],[0,218],[12,236],[109,13],[12,234],[12,232],[12,234],[12,237],[],[],[],[0],[0,218],[0]]),
([w0,w1,w2,w3,w10,w46,w188],[[210,211,12,46],[212,213,214,275],[215,216,12,275],[0,219],[13,220],[13,215,275],[222,223,12,46],[224,225,12],[0,250],[13,236],[13,224,275],[229,230,12,275],[0,218],[13,231],[13,221],[0,232,275],[13,237,275],[13,221],[0,218],[0,218],[0]])]
noncomputable def b20_D8 : List StD := [
([w0,w1,w137,w3,w10,w46,w136],[[3,211],[3,238],[3,215],[3,215],[3,215],[3,212],[3],[46,224],[46,224],[46,227],[46,222],[230,4,252,275],[226,44,214,242],[214,231,47],[45],[232,233,253],[234,4,228,252],[46,213],[218,236,251],[46,213],[46,213]]),
([w0,w1,w2,w189,w3,w10,w46,w118],[[210,211],[212,48],[215,48],[215,48],[217,48],[215,220],[215,48],[222,223],[48],[224,4],[224,226],[227,4],[224,4],[4],[229,230],[213,48],[229,231],[48,4,275],[],[233,11,55],[231,1,12],[235,4],[233,253],[4,228,252],[230,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w190,w3,w10,w46,w118],[[210,211],[212,50],[217,50],[215,216],[217,50],[215,220],[215,50],[222,223],[50],[224,225],[224,226],[227,236,228],[224,221,44],[213,50],[229,230],[213,50],[229,231],[242,50],[232,55],[],[236,90],[221,44],[232,55],[234,55],[234,235],[236,90],[250,221],[236,235]]),
([w0,w1,w2,w191,w3,w10,w46,w118],[[210,211],[212,48],[212,48],[215,216],[217,48],[215,220],[215,48],[222,223],[48],[224,225],[224,226],[227,4],[224,4],[],[229,230],[48,47],[229,231],[48,46],[48],[233,44],[231,7],[235,4],[232,233],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w192,w3,w10,w46,w118],[[210,211],[212,50],[241,50],[215,216],[217,50],[215,220],[215,50],[222,4],[50],[224,225],[224,226],[227,4],[224,4],[],[230,4],[213,50],[231,7],[50,46],[230,4],[50],[231,7],[221,4],[232,4],[234,4],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w193,w3,w10,w46,w118],[[210,211],[212,51],[241,51],[215,216],[217,51],[215,220],[215,51],[222,223],[51],[224,225],[224,226],[227,4],[224,4],[],[229,230],[51,47],[229,231],[51,46],[230,4],[218,44],[51],[235,4],[232,233],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w47,w4,w1,w2,w3,w10,w46,w136],[[4,59],[],[212,4],[215,4],[217,226],[215,4],[212,4],[210,211],[3,242],[],[233,211,238],[220,211,108],[238,235],[239,3],[225,4],[226,210,4],[4,228,135],[4,210],[3,214],[3,214],[214,231],[],[233,257],[234,4],[235,234,136],[218,236],[250,221],[231,235]]),
([w47,w4,w1,w2,w13,w10,w46,w118],[[4,5],[],[223,212],[245,4],[217,4],[215,4],[215,4],[210,211],[229,211,238],[54],[232,233],[220,211,12],[211,235],[223,210,62],[225,210,4],[4,210],[4,228,137],[210,4],[213,234,214,3],[213,233,54],[229,231],[214,257],[],[234,236],[234,255],[236,233,12],[221,4],[236,235]]),
([w47,w51,w1,w2,w3,w10,w46,w136],[[60],[],[241,7],[215,7],[217,226],[215,7],[247,7],[211,108],[3,242],[216,108],[218,211,238],[],[238,235],[239,3],[225,108],[226,210,7],[108,210,60],[108,7],[230,108],[3,214],[214,3],[],[232,233],[234,108],[230,235],[218,220,108],[250,221],[235,60]]),
([w194,w0,w1,w2,w3,w10,w46],[[],[],[125,2,4],[4,235],[4,221],[4,235],[125,211],[125,212],[125,212],[125,211],[125,247],[125,214],[4,225],[4,222],[4,249],[125,214],[125,214],[125,214],[4,232],[4,237],[7,236]]),
([w47,w0,w178,w2,w3,w10,w46],[[],[125],[125,223],[4,237,234],[4,222],[4,249],[125,211],[125,214,223],[125,234,4],[125,211],[125,220,7],[125,214],[4,225],[4,210],[4,235],[125,214],[125,214],[125,214],[4,232],[4,237],[7,236]]),
([w0,w1,w2,w3,w195,w10,w46,w118],[[210,211],[213,247,214,211],[245,251],[247,211,3,12],[246,251],[247,220],[247,221,4],[222,223],[224,4],[4,224],[224,226],[4,228,138],[224,4],[229,237,232],[223,3,44],[213,218,139],[229,231],[214,257],[139],[232,233],[4,237],[232,235],[4],[236,1,12],[4,221],[218,236],[221,4],[236,235]]),
([w47,w0,w1,w2,w3,w182,w10,w46,w118],[[],[],[214,44],[234,140],[4,44],[219,233],[236,228],[221,44],[210],[214,211],[216],[211,270],[219,233],[220],[211],[239],[225],[210,4],[240],[210,228],[210],[230],[],[219,233],[214],[214],[62],[232],[234],[234],[62],[236,228],[221,46],[219],[219],[236]]),
([w0,w1,w2,w3,w10,w196,w46,w118],[[210,211],[212,213,214],[245,216],[217,218,219],[12],[217,236,12],[217,221,7],[223,249],[225,12],[227,226],[12,210],[227,12],[227,12],[229,230],[213,218,219],[214,3,44],[229,236,228],[214,257],[232,233],[234,12],[234,12],[234,235],[7],[218,236],[219,221],[12,228],[7,221],[236,235]]),
([w47,w0,w1,w2,w3,w10,w187,w46,w118],[[],[],[214,44],[237,234],[218,219],[4,44],[236,134],[221,44],[210],[214,211],[216],[218,219],[260],[220],[211],[239],[225],[240],[210,4],[210,141],[210],[230],[218,219],[],[214],[214],[232],[237,234],[234],[234],[141],[218],[219],[71],[221,46],[236]]),
([w0,w1,w197,w2,w3,w10,w46,w118],[[210,211],[245,62],[212,62],[215,216],[217,62],[215,220],[215,62],[224,12],[222,223],[224,225],[224,240],[227,12],[224,12],[239,62],[],[],[236,12],[111,46,55],[229,62],[213,62],[229,231],[214,62],[232,233],[12,236,228],[232,235],[236,12],[240,221],[236,235]]),
([w0,w1,w141,w2,w13,w10,w46,w118],[[210,211],[215,62],[212,62],[245,216],[217,62],[215,220],[215,62],[224,12],[222,223],[224,225],[224,12],[227,12],[224,12],[229,62],[62],[232,233],[220,12],[232,235],[62,214],[213,62],[229,231],[214,62],[],[236,12],[216,253],[236,12],[221,111],[236,235]]),
([w0,w1,w23,w2,w13,w3,w46,w118],[[210,211],[217,62],[212,62],[245,62],[215,62],[215,220],[215,62],[224,12],[222,223],[224,240],[224,12],[227,12],[224,12],[213,62],[62],[232,233],[236,12],[221,111],[62,214],[229,62],[229,231],[214,62],[],[236,12],[240,55],[12,236,228],[232,235],[236,235]]),
([w0,w1,w17,w2,w3,w10,w46,w184],[[46],[],[212,213,214],[215,216],[217,219,233],[215,220],[215,221,142],[],[222,223],[224,225],[224,240],[227,46],[224,46],[239,142,143],[216,143,144],[240,142],[220,144],[143,46,275],[229,230],[213,143],[229,231],[242,143],[232,233],[234,144],[142],[219,236],[144],[236,235]]),
([w0,w198,w1,w2,w3,w10,w46],[[125,247],[125,211],[125,212],[125,215],[125,215],[125,215],[],[125,214],[4,234],[4,221],[4,235],[125,214],[4,225],[4,222],[4,249],[125,214],[125,214],[125,214],[4,232],[4,237],[7,236]]),
([w0,w1,w2,w13,w3,w10,w46,w142],[[210,211],[212,62],[245,62],[215,62],[217,62],[215,220],[14],[222,239],[224,46,67],[224,232,59],[224,233,145],[227,236,228],[222,221,4],[62,214],[62,214],[62,214],[214,231],[14],[],[],[236,127],[59,221],[59],[59,228,127],[235,59],[236,127],[221,59],[231,235]]),
([w132,w164,w1,w2,w3,w10,w46,w118],[[67],[222,67],[],[216,65],[66,27],[231,66,28],[66,59],[66],[212,214,256],[66],[246,218,219],[247,220],[247,221,67],[222,239],[224,225],[224,226],[244,67],[224,67],[66,214],[66,214],[214,231],[214,66],[233,258],[234,65],[234,235],[218,236],[219,221],[236,235]]),
([w132,w0,w1,w2,w3,w166,w46,w118],[[],[222,67],[],[65,237,232],[65,27],[231,12,28],[67,65,59],[210,238],[212,146],[245,146],[246,146],[247,220],[247,146],[222,239],[224,225],[224,226],[227,67],[224,67],[146,214],[146,214],[214,231],[214,146],[233,237,232],[234,65],[234,235],[218,236],[219,221],[236,235]]),
([w132,w0,w1,w2,w3,w167,w10,w118],[[],[222,67],[],[65,237,5],[231,12,28],[65,27],[67,65,59],[210,238],[212,147],[245,147],[247,220],[246,147],[247,147],[222,239],[224,225],[244,67],[224,226],[224,67],[147,214],[214,231],[147,214],[214,147],[234,65],[233,258],[234,235],[218,236],[236,235],[219,221]]),
([w0,w1,w2,w3,w199,w10,w46,w118],[[210,238],[212,62],[245,216],[245,62],[246,62],[247,220],[247,62],[222,239],[224,232,258],[249,4,12],[224,259],[227,236,228],[224,221,148],[230,214,62],[62,214],[62,214],[214,231],[214,62],[62],[232,233],[236,228,232,258],[232,235],[62],[236,228,1,12],[148,46,253],[236,260],[221,148],[236,235]]),
([w132,w0,w1,w2,w3,w10,w46,w184],[[],[222,143,144],[],[230,143,4],[143,0],[231,63],[143,46],[210,238],[212,143],[245,216],[246,143],[247,220],[212,143],[222,239],[224,225],[224,240],[227,236,228],[224,253],[230,214,143],[143,214],[214,231],[143,214],[232,233],[234,236,228],[14],[219,236],[221,63],[236,235]]),
([w0,w1,w2,w3,w10,w200,w46,w118],[[210,238],[212,71],[245,216],[217,71],[247,71],[217,220],[217,71],[222,239],[224,225],[224,258],[222,4,12],[227,236,72],[224,221,72],[230,214,71],[71,214],[214,71],[214,231],[214,71],[232,260],[234,252],[234,236,258],[234,235],[71],[218,236],[219,221],[71],[72,221,46],[236,235]]),
([w132,w0,w1,w2,w3,w10,w46,w188],[[],[222,12,7],[],[230,12,149],[149,0],[231,63],[149,46],[210,238],[212,149],[245,216],[246,149],[247,220],[247,149],[222,239],[224,225],[224,240],[227,236,63],[224,258],[230,214,149],[149,214],[214,231],[214,149],[232,260],[234,236,258],[234,235],[218,236],[219,221],[14]]),
([w0,w143,w2,w13,w3,w10,w46,w118],[[210,211],[212,62],[62,215],[215,62],[217,62],[215,220],[215,62],[222,223],[224,4],[224,4],[224,4],[227,4],[224,4],[62,239],[229,62],[213,62],[229,231],[242,62],[],[],[236,7,251],[4,46,253],[11],[4,228,261],[232,235],[236,261],[221,4],[236,235]]),
([w0,w143,w2,w59,w3,w10,w46,w118],[[210,211],[212,69],[215,69],[215,69],[217,69],[215,69],[215,69],[222,223],[244,4],[224,4],[224,226],[227,4],[224,4],[229,69],[229,69],[213,69],[229,69],[242,69],[],[218,251],[],[235,4],[233,261],[4],[234,235],[218,261],[219,221],[235,4]]),
([w0,w143,w2,w3,w61,w10,w46,w118],[[210,211],[212,71],[215,216],[217,71],[217,71],[215,71],[215,71],[222,223],[224,225],[227,7],[224,7],[227,7],[224,7],[229,230],[71,239],[213,71],[229,71],[242,71],[234,4,251],[232,261],[234,261],[234,235],[],[],[7,46,251],[11],[219,221],[236,235]]),
([w0,w6,w1,w2,w144,w10,w46,w118],[[215,48],[211,48],[212,48],[215,216],[217,48],[215,220],[215,48],[],[229,48],[48],[233,253],[252,236,81],[235,80,150],[223,249],[224,225],[224,226],[227,236,228],[224,221,151],[229,230],[213,48],[229,231],[242,48],[232,233],[236,228,232,12],[232,235],[218,236],[219,221],[236,235]]),
([w0,w6,w1,w2,w145,w3,w46,w118],[[215,48],[211,48],[212,48],[217,48],[215,216],[215,220],[215,48],[],[229,48],[233,11,55],[],[252,236,82],[235,83,152],[223,249],[224,226],[224,225],[227,236,228],[224,221,153],[213,48],[229,230],[229,231],[242,48],[232,233],[218,236],[219,221],[252,236,228],[232,235],[236,235]]),
([w164,w1,w2,w119,w3,w10,w46,w118],[[66],[212,213,66],[],[66],[217,218,219],[215,220],[215,221,77],[222,223],[66,4],[224,225],[224,226],[244,77],[224,77],[],[229,66],[213,66],[229,231],[242,66],[76,66,275],[66,55,275],[66,12],[66,4],[233,256],[234,76],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w144,w134,w10,w46,w118],[[210,211],[212,66],[76],[76,66,275],[217,66],[215,220],[215,66],[222,223],[224,225],[],[224,226],[244,236,228],[224,221,154],[76],[76,3],[213,66],[229,231],[242,66],[],[233,237,55],[234,236,228],[234,235],[76,251,275],[76,252,275],[76,80],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w201,w3,w10,w46,w118],[[210,211],[212,66],[76],[215,66],[217,66],[215,220],[215,66],[222,223],[66],[224,225],[224,226],[244,77],[224,77],[76],[229,66],[213,66],[229,231],[242,66],[66],[252,218,55,275],[252,236,12],[77,221],[233,256],[234,76],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w145,w3,w134,w46,w118],[[210,211],[212,66],[217,66],[215,66],[66,55,275],[215,220],[215,66],[222,223],[224,226],[224,225],[],[244,236,228],[224,221,155],[213,66],[229,66],[66,213],[229,231],[242,66],[233,55],[155,55,275],[218,236],[219,221],[],[234,55],[234,235],[155,252,275],[155,221,83],[236,235]]),
([w0,w1,w2,w119,w3,w166,w46,w118],[[210,211],[212,146],[],[215,146],[217,146],[215,220],[215,146],[222,223],[146,4],[224,225],[224,226],[227,77],[224,77],[],[229,146],[213,146],[229,231],[242,146],[76,146,275],[146,55,275],[146,12],[146,4],[233,237,232],[234,76],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w119,w3,w167,w10,w118],[[210,211],[212,147],[],[215,147],[215,220],[217,147],[215,147],[222,223],[147,4],[224,225],[244,77],[224,226],[224,77],[],[229,147],[229,231],[213,147],[242,147],[76,147,275],[147,12],[147,55,275],[147,4],[234,76],[233,256],[234,235],[218,236],[236,235],[219,221]]),
([w0,w53,w1,w2,w144,w10,w46,w118],[[217,50],[211,50],[212,50],[215,216],[217,50],[215,220],[215,50],[],[213,50],[225,253,252],[],[251,236,228],[221,80,150],[223,243],[224,225],[11],[227,236,228],[224,221,156],[229,230],[213,50],[229,231],[242,50],[232,256],[234,236,228],[234,235],[236,251],[250,221],[236,235]]),
([w0,w53,w1,w2,w145,w3,w46,w118],[[217,50],[211,50],[212,50],[78],[215,216],[215,220],[215,50],[],[213,50],[50],[225,55],[55,82],[221,78],[223,243],[224,226],[224,225],[227,236,228],[224,221,78],[78],[229,230],[229,231],[242,50],[232,55],[236,90],[250,221],[234,55],[234,235],[236,235]]),
([w0,w53,w1,w2,w125,w3,w10,w118],[[217,50],[211,50],[212,50],[215,220],[215,216],[217,50],[215,50],[],[213,50],[12,228],[225,12],[],[221,84,74],[223,243],[227,12],[224,225],[11],[224,12],[229,231],[229,230],[213,50],[214,50],[234,12],[236,12],[236,235],[232,12],[234,235],[250,221]]),
([w0,w55,w1,w2,w144,w10,w46,w118],[[215,51],[210,211],[212,51],[215,216],[217,51],[215,220],[215,51],[],[229,51],[234,252],[218,251],[],[235,80,150],[222,223],[224,225],[224,226],[81],[224,221,157],[229,230],[213,51],[229,231],[242,51],[232,233],[234,252],[234,235],[218,236],[219,221],[236,235]]),
([w0,w55,w1,w2,w145,w3,w46,w118],[[215,51],[210,211],[212,51],[217,51],[215,216],[215,220],[215,51],[],[229,51],[218,11,55],[234,55,251],[],[235,83,152],[222,223],[224,226],[224,225],[82],[224,221,158],[213,51],[229,230],[229,231],[242,51],[232,233],[218,236],[219,221],[234,252],[234,235],[236,235]]),
([w0,w1,w2,w202,w3,w10,w46,w118],[[210,211],[212,62],[62,215],[215,62],[217,62],[215,220],[215,62],[222,223],[224,4,12],[224,232,55],[224,233,55],[227,236,228],[224,221,156],[62,55,275],[229,62],[213,62],[229,231],[242,62],[],[],[236,90],[55,46],[232,233],[55,228,90],[232,235],[236,90],[221,156],[236,235]]),
([w0,w1,w2,w144,w13,w10,w46,w118],[[210,211],[212,62],[215,62],[245,62],[217,62],[215,220],[215,62],[222,223],[224,232,12],[224,154,253],[224,256],[227,236,228],[224,221,156],[229,62],[62,253,275],[213,62],[229,231],[242,62],[62],[232,233],[236,228,232,12],[232,235],[],[236,81,251],[156,253,275],[236,261],[221,156],[236,235]]),
([w0,w1,w2,w144,w59,w10,w46,w118],[[210,211],[212,69],[215,69],[215,69],[217,69],[215,69],[215,69],[222,223],[224,237,4],[244,154,251],[224,226],[227,252],[224,221,159],[229,69],[229,69],[213,69],[229,69],[242,69],[81],[233,237,90],[234,228,81],[234,235],[218,251],[],[235,159],[218,261],[219,221],[235,159]]),
([w0,w203,w1,w2,w144,w10,w46,w118],[[215,48],[211,48],[212,48],[215,216],[217,48],[215,220],[215,48],[],[229,48],[],[233,253],[252,236,81],[235,80,150],[223,249],[224,225],[224,226],[227,236,228],[224,221,160],[229,230],[213,48],[229,231],[242,48],[232,233],[252,236,228],[232,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w144,w204,w10,w46,w118],[[210,211],[212,66],[215,66],[66,154,275],[217,66],[215,220],[215,66],[222,223],[224,225],[],[224,226],[244,154],[224,154],[229,66],[66,213],[213,66],[229,231],[242,66],[],[233,256],[234,236,228],[234,235],[154,251,275],[154,252,275],[154,221,80],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w202,w144,w10,w46,w118],[[210,211],[212,62],[62,215],[215,62],[217,62],[215,220],[215,62],[222,223],[224,154,253],[224,256],[224,256],[227,236,228],[224,221,156],[62,253,275],[229,62],[213,62],[229,231],[242,62],[],[],[236,81,251],[156,253,275],[11],[261,236,228],[232,235],[236,261],[221,156],[236,235]]),
([w0,w1,w2,w205,w144,w10,w46,w118],[[210,211],[212,69],[215,69],[215,69],[217,69],[215,69],[215,69],[222,223],[244,154,251],[224,252],[224,226],[227,252],[224,221,161],[229,69],[229,69],[213,69],[229,69],[242,69],[],[218,251],[],[235,161],[233,261],[81],[234,235],[218,261],[219,221],[235,161]]),
([w0,w1,w2,w144,w61,w10,w46,w118],[[210,211],[212,71],[215,216],[217,71],[217,71],[215,71],[215,71],[222,223],[224,225],[227,251],[224,251],[227,236,81],[224,221,156],[229,230],[71,251,275],[213,71],[229,71],[242,71],[234,252],[232,261],[234,261],[234,235],[],[],[156,251,275],[81],[219,221],[236,235]]),
([w0,w1,w2,w145,w13,w3,w46,w118],[[210,211],[212,62],[78],[246,62],[215,62],[215,220],[215,62],[222,223],[224,233,4],[224,155,55],[224,232,55],[227,236,228],[224,221,78],[78],[62,55,275],[229,62],[229,231],[242,62],[62],[232,233],[236,90],[221,78],[],[236,90],[55,78,275],[55,228,90],[232,235],[236,235]]),
([w0,w1,w2,w145,w3,w61,w46,w118],[[210,211],[212,71],[78],[215,216],[217,71],[215,71],[215,71],[222,223],[224,218,7],[224,225],[227,155,55],[227,236,82],[224,221,78],[78],[229,230],[71,55,275],[229,71],[242,71],[232,55],[82],[218,236],[219,221],[234,55],[234,55],[234,235],[],[55,78,275],[236,235]]),
([w0,w206,w1,w2,w145,w3,w46,w118],[[217,50],[211,50],[212,50],[217,50],[215,216],[215,220],[215,50],[],[213,50],[],[225,55],[55,82],[221,83,152],[223,243],[11],[224,225],[227,236,228],[224,221,162],[213,50],[229,230],[229,231],[242,50],[232,55],[236,90],[250,221],[234,55],[234,235],[236,235]]),
([w0,w1,w2,w202,w145,w3,w46,w118],[[210,211],[212,62],[62,215],[217,62],[215,62],[215,220],[215,62],[222,223],[224,155,55],[224,233,55],[224,232,55],[227,236,228],[224,221,163],[62,55,275],[213,62],[229,62],[229,231],[242,62],[],[],[236,90],[163,55,275],[11],[236,90],[221,163],[55,228,90],[232,235],[236,235]]),
([w0,w1,w2,w207,w145,w3,w46,w118],[[210,211],[212,71],[217,71],[217,71],[215,216],[215,71],[215,71],[222,223],[227,155,55],[224,218,55],[224,225],[227,236,82],[224,221,164],[71,55,275],[213,71],[229,230],[229,71],[242,71],[],[234,55],[],[164,55,275],[232,55],[82],[219,221],[234,55],[234,235],[236,235]]),
([w0,w1,w2,w145,w59,w3,w46,w118],[[210,211],[212,69],[217,69],[215,69],[215,69],[215,69],[215,69],[222,223],[224,226],[244,155,251],[224,252],[227,252],[224,221,165],[213,69],[229,69],[229,69],[229,69],[242,69],[218,11,55],[233,237,90],[218,228,55],[219,221],[],[],[235,165],[82],[234,235],[235,165]]),
([w0,w1,w2,w125,w13,w3,w10,w118],[[210,211],[212,62],[215,220],[246,62],[215,62],[217,62],[215,62],[222,223],[227,12],[224,12],[224,12],[224,12],[224,12],[229,231],[62,214],[229,62],[213,62],[214,62],[236,12],[12,236,228],[236,12],[236,235],[],[],[253,221,275],[11],[232,235],[221,233,11]]),
([w0,w1,w119,w3,w182,w10,w46,w118],[[210,211],[],[215,216],[212,62],[217,62],[215,220],[215,62],[239,62],[224,225],[223,249],[224,240],[227,236,228],[224,221,44],[62,252,275],[62,44,275],[62,44,275],[214,62],[214,62],[62],[232,233],[234,236,228],[234,235],[62],[229,44],[242,44],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w119,w3,w10,w46,w184],[[210,211],[212,143],[],[215,216],[217,143],[215,220],[215,143],[222,223],[143,46],[224,225],[224,240],[227,236,228],[224,252],[],[229,230],[213,143],[229,231],[242,143],[143,252,275],[143,142,275],[143,144,275],[143,74,275],[232,233],[234,236,228],[142],[219,236],[221,74],[236,235]]),
([w0,w1,w119,w3,w10,w187,w46,w118],[[210,211],[],[215,216],[217,71],[241,71],[215,220],[215,71],[239,71],[224,225],[224,240],[222,223],[227,236,47],[224,221,44],[71,261,275],[71,44,275],[71,12],[214,71],[214,71],[232,261],[229,44],[234,261],[234,235],[71],[218,236],[219,221],[71],[242,44],[236,235]]),
([w0,w1,w2,w119,w3,w10,w46,w188],[[210,211],[212,149],[],[215,216],[217,149],[215,220],[215,149],[222,223],[149,46],[224,225],[224,240],[227,236,74],[224,251],[],[229,230],[213,149],[229,231],[242,149],[149,261,275],[149,55,275],[149,12],[149,109],[232,261],[234,261],[234,235],[218,236],[219,221],[78]]),
([w0,w1,w2,w208,w3,w10,w46,w118],[[210,211],[212,62],[217,62],[215,216],[217,62],[215,220],[215,62],[222,223],[224,4,12],[224,225],[224,233,55],[227,236,228],[224,221,44],[89],[229,230],[213,62],[229,231],[242,62],[62],[],[236,90],[44,221,46],[232,233],[234,55],[234,235],[236,90],[221,44],[236,235]]),
([w4,w0,w1,w209,w3,w10,w46,w118],[[],[224,252],[89],[],[233,89],[220,252],[235,89],[210,252],[212,213,214],[215,216],[217,219,233],[215,220],[215,221,89],[223,249],[224,225],[224,240],[227,236,228],[224,221,89],[229,252],[213,219,233],[229,236,228],[214,252],[233,89],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w4,w0,w1,w2,w3,w10,w46,w210],[[],[224,252],[229,252],[],[233,19],[220,92],[19],[210,215,136],[212,213,214],[59],[217,219,233],[215,220],[19],[222,223],[224,225],[224,240],[227,236,228],[224,221,4],[229,234,143],[213,219,233],[229,231],[214,221,59],[233,19],[234,59],[19],[219,236],[219,221],[236,235]]),
([w148,w0,w1,w209,w3,w10,w46,w118],[[],[224,252],[],[],[],[236,90],[55,89,275],[210,211],[212,213,214],[215,216],[217,219,233],[215,220],[215,221,89],[223,249],[224,225],[224,240],[227,236,228],[224,221,89],[229,252],[213,219,233],[229,236,228],[214,252],[232,233],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w209,w3,w10,w46,w118],[[210,211],[212,62],[212,62],[215,216],[217,62],[215,220],[215,62],[222,62,44],[249,4,12],[224,225],[224,240],[227,236,228],[224,221,44],[],[230,62,44],[62,47],[231,47],[62,44,275],[62],[62],[44,12],[44,221,46],[232,233],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w209,w3,w10,w46,w118],[[210,211,254],[212,62,214,253],[215,216,62,89],[89,219],[215,220,254],[89,221],[223,249,252],[224,225,252],[89,240],[227,252,236,228],[89,221],[229,44,252,275],[89,233],[229,44,228,47],[89,214,275],[89,233],[234,55,228,252],[89,235],[89,219],[89,219],[89,235]]),
([w148,w0,w1,w2,w3,w10,w46,w210],[[],[224,252],[55,252,275],[],[],[236,90],[],[210,211],[212,213,214],[215,216],[217,219,233],[215,220],[19],[222,223],[224,225],[224,240],[227,236,228],[224,252],[229,234,143],[213,219,233],[229,231],[214,252],[232,233],[234,55],[19],[219,236],[219,221],[236,235]]),
([w148,w0,w1,w2,w3,w10,w46,w136],[[],[224,4,108],[62,252,275],[],[],[236,108,7],[252,221,46],[210,211],[212,62],[215,216],[217,62],[215,220],[212,62],[222,239],[224,225],[224,240],[227,236,228],[222,252],[62,214],[62,214],[214,231],[],[232,233],[234,236,228],[235,252],[219,236],[221,219,233],[231,235]]),
([w0,w1,w2,w211,w3,w10,w46,w118],[[210,211],[212,69],[212,69],[215,216],[217,69],[215,220],[215,69],[222,223],[222,12],[224,225],[224,226],[227,12],[224,12],[],[229,230],[69,47],[229,231],[242,69],[69],[218,44],[69],[235,44],[232,233],[234,12],[234,235],[218,236],[219,221],[236,235]]),
([w149,w0,w1,w2,w3,w10,w46,w136],[[],[244,108],[69,242],[],[218,104,108],[],[235,92],[210,108],[212,69],[215,216],[217,69],[215,220],[247,69],[222,239],[224,225],[224,226],[227,108],[222,108],[69,214],[69,214],[214,69],[],[233,258],[234,108],[235,92],[218,228,108],[250,221],[235,92]]),
([w149,w0,w1,w2,w13,w10,w46,w118],[[],[244,12],[229,232,62],[91],[232,233],[],[232,235],[210,12],[212,213,214],[245,216],[217,233,255],[215,220],[215,221,91],[222,223],[224,225],[224,12],[227,12],[224,12],[213,234,237,214],[213,233,91],[229,228,220],[214,258],[],[234,228,220],[234,255],[95,12],[221,91],[220,235]]),
([w4,w49,w0,w1,w2,w13,w46,w118],[[19],[],[224,232,27],[229,62],[62],[220,255],[232,235],[],[224,233,4],[213,62],[62],[236,233,12],[221,19],[210,255],[241,62],[216,246],[215,220],[215,62],[222,223],[224,240],[227,236,228],[224,221,19],[62,214],[229,231],[214,62],[219,236],[219,253],[236,235]]),
([w212,w0,w1,w2,w3,w10,w46,w118],[[],[48],[229,48],[],[233,11,55],[231,12],[235,87],[210,238],[212,48],[215,216],[217,48],[215,220],[215,48],[222,223],[224,225],[224,226],[227,12],[224,12],[229,230],[213,48],[229,231],[214,48],[233,253],[234,12],[234,235],[218,236],[219,221],[236,235]]),
([w158,w4,w1,w2,w3,w10,w46,w118],[[12],[3],[212,213,214],[215,216],[217,226],[215,231],[215,221,87],[224,238],[229,3],[],[233,238,252],[220,12],[238,235],[222,223],[224,225],[224,226],[227,12],[224,12],[229,3],[213,3],[229,231],[214,3],[233,253],[234,12],[234,235],[218,236],[219,221],[236,235]]),
([w4,w0,w1,w2,w159,w10,w46,w118],[[],[224,12],[229,230],[48],[233,230,252],[220,12],[230,235],[210,12],[212,48],[215,216],[217,48],[215,220],[215,48],[222,223],[48],[224,226],[227,12],[224,12],[229,48],[213,48],[229,231],[214,48],[233,253],[234,231],[234,235],[218,236],[219,221],[236,235]]),
([w4,w0,w53,w1,w2,w13,w46,w118],[[],[233,4],[224,4],[229,232,166],[19],[220,232,12],[232,235],[217,233,4],[4,224],[212,213,214],[245,216],[215,220],[215,221,4],[],[213,253],[225,233,5],[4,233],[221,4],[223,243],[224,226],[227,4],[224,4],[213,234,214,226],[229,231],[214,263],[234,236],[234,255],[236,235]]),
([w4,w0,w178,w1,w2,w3,w10,w46],[[],[235,4],[4,222],[125,223],[],[233,115,252],[220,108,7],[212,125],[125,4],[212,125],[125],[217,125],[215,220],[],[239,125],[225,235],[240,221],[235,4],[222,223],[225,4],[226,222,4],[4,249],[125,214],[125,214],[214,231],[233,234,271],[234,4],[218,236]]),
([w4,w0,w1,w2,w13,w10,w46,w136],[[],[224,232,115],[62,242],[62],[232,233],[220,232,258],[235,232,167],[210,257],[212,62],[245,216],[217,62],[215,220],[212,62],[222,239],[224,225],[224,233,263],[227,236,228],[222,271],[62,214],[62,214],[214,231],[],[],[234,236],[253,234,221],[236,264],[221,233,59],[231,235]]),
([w4,w0,w1,w2,w179,w10,w46,w136],[[],[224,237,230],[230,214,242],[129],[233,237,252],[220,92],[230,235],[210,215,136],[212,129],[215,216],[217,129],[215,220],[212,129],[222,239],[224,225],[224,226],[227,236,228],[222,221,168],[129,214],[129,214],[214,231],[],[250,234,168],[234,231],[],[218,236],[250,221],[231,235]]),
([w4,w0,w1,w2,w3,w10,w46,w184],[[],[224,4,144],[229,252],[],[233,19],[220,92],[19],[210,215,4],[212,213,214],[59],[217,219,233],[215,220],[215,221,19],[222,223],[224,225],[224,240],[227,236,228],[224,221,4],[229,234,143],[213,219,233],[229,231],[242,221,59],[233,19],[234,59],[19],[219,236],[221,59],[236,235]]),
([w4,w0,w1,w2,w13,w10,w46,w184],[[],[224,232,111],[229,232,143],[19],[232,233],[220,255],[19],[210,255],[212,213,214],[245,216],[217,253],[215,220],[215,221,19],[222,223],[224,225],[224,255],[227,236,228],[224,253],[213,234,214,143],[213,233,19],[229,231],[242,253],[],[234,236],[],[236,255],[221,233,59],[236,235]]),
([w4,w0,w1,w2,w13,w61,w46,w118],[[],[224,12],[229,232,169],[19],[232,233],[95,12],[232,235],[210,12],[212,213,214],[245,216],[217,233,12],[215,236,12],[215,221,19],[222,223],[224,225],[227,12],[227,12],[224,12],[213,219,218,214],[214,265],[229,236,169],[214,264],[95],[218,236],[219,255],[],[12,59,275],[236,235]]),
([w0,w1,w2,w3,w10,w213,w46,w118],[[210,238],[212,213,214],[215,216],[217,218,219],[12],[215,220],[215,221,72],[222,223],[224,225],[224,226],[224,12],[227,12],[224,12],[229,230],[213,218,219],[229,3,44],[229,231],[214,252],[232,233],[234,12],[234,12],[234,235],[72,218,219],[218,236],[219,221],[12,236],[235,72],[236,235]]),
([w4,w0,w1,w2,w3,w10,w46,w188],[[],[224,12],[229,149,262],[],[19,219],[220,12],[235,59],[210,12],[212,213,214],[12],[217,218,219],[215,220],[215,261],[222,223],[224,225],[224,240],[227,12],[224,12],[229,234,149],[213,218,219],[229,231],[214,221,59],[12,19,275],[234,12],[234,235],[218,236],[219,221],[19]]),
([w0,w1,w154,w3,w135,w10,w46,w118],[[210,211],[241,3],[215,216],[212,3],[217,3],[215,220],[215,3],[223,243],[224,225],[249,262],[224,240],[227,236,228],[224,221,44],[229,44],[44,213,275],[3],[229,44],[214,221],[],[232,55],[234,55],[234,235],[213,44],[44,213],[235,44],[219,236],[219,221],[236,235]]),
([w0,w1,w154,w3,w10,w46,w136],[[3,211],[78],[3,215],[3,215],[3,215],[3,212],[104,242],[224,225,253,264],[104,240],[227,262,236,228],[222,262,213,275],[104,275],[3],[104,214],[78],[104,232,275],[234,264,236,228],[230,235,253],[104,219],[104,213,275],[231,235,47]]),
([w0,w1,w2,w214,w3,w10,w46,w118],[[210,211],[212,62],[215,62],[215,62],[217,62],[215,220],[215,62],[222,213,62],[224,4,12],[224,252],[224,240],[227,236,228],[224,221,156],[62,252,275],[229,62],[213,62],[229,231],[62,156,275],[],[62],[236,228,1,12],[156,46,252],[233,11],[252,236,228],[235,156],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w214,w10,w46,w118],[[62,211],[62,212],[62,215],[62,215],[62,215],[62,215],[62,213],[224,225,252],[11,240],[227,252,236,228],[156,221],[62,234,275],[62,213],[62,229],[62,156,275],[62],[234,252,236,228],[156,234,275],[11,219],[11,219],[156,235]]),
([w0,w1,w2,w215,w3,w10,w118],[[71,211],[71,212],[71,215],[71,215],[71,215],[71,215],[71,213],[12,227],[12,224],[11,240],[12,224],[71,236,12],[71,229],[71,213],[71,214],[12,234],[71],[12,236],[11,232,12],[12,237],[11,218]]),
([w0,w1,w2,w154,w13,w3,w46,w118],[[210,211],[212,62],[78],[246,62],[215,62],[215,220],[215,62],[222,213,62],[243,233,4],[224,240],[224,232,266],[227,236,228],[224,221,78],[],[62,219,253],[62,232,55],[231,213,90],[62,78,275],[62],[233,11],[11,12],[221,78],[],[219,236],[219,253],[236,228,232,275],[232,235],[236,235]]),
([w0,w1,w2,w154,w59,w3,w10,w46,w118],[[210],[212],[241],[215],[215],[217],[215],[215],[222],[243],[244],[224],[224],[227],[224],[],[213,44],[213,234],[213],[213,102],[264],[11,12],[252],[69],[228,12],[221],[],[219],[],[235],[237,275],[234],[234],[219],[219],[235]]),
([w49,w0,w1,w209,w3,w10,w46,w118],[[],[224,55,170],[213,170,55],[232,55],[],[236,90],[221,89],[210,211],[241,170],[215,216],[89],[215,220],[215,170],[223,249],[224,225],[224,240],[227,236,228],[224,221,89],[170],[213,219,55],[229,236,228],[214,253],[232,55],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w3,w10,w46,w210],[[],[224,142,46],[213,143,142],[232,55],[],[236,90],[19],[210,211],[241,142],[215,216],[19],[215,220],[19],[222,223],[224,225],[224,240],[227,236,228],[224,253],[229,230],[213,219,143],[229,231],[214,221,105],[232,55],[234,55],[142],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w216,w3,w10,w46,w118],[[],[224,12,55],[102],[232,55],[],[236,102],[221,106],[210,211],[241,213,214],[215,216],[106],[215,220],[215,221,106],[222,223],[224,225],[224,240],[227,236,102],[224,221,106],[229,237,234],[213,219,55],[229,236,171],[214,262],[232,55],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w3,w10,w46,w217],[[],[224,12,46],[213,149,172],[232,55],[],[236,90],[24],[210,211],[241,172],[215,216],[24],[215,220],[24],[222,223],[224,225],[224,240],[227,236,90],[224,251],[229,230],[213,219,149],[229,231],[214,221,105],[232,55],[234,55],[234,235],[219,236],[219,221],[172]]),
([w0,w1,w2,w216,w3,w10,w46,w118],[[210,211],[212,71],[241,71],[215,216],[217,71],[215,220],[215,71],[222,12],[222,12],[224,225],[224,240],[227,12],[224,12],[],[230,12],[71,47],[231,102],[71,44,275],[12,237],[71],[71],[44,221,46],[232,12],[234,12],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w216,w3,w10,w46,w118],[[12,210],[241,71,214,260],[12,234],[106,219],[102,220],[106,221],[12,222],[12,224],[12,224],[102,236],[12,224],[12,237],[106,218],[102,12],[106,214,275],[12,232],[102,109],[12,237],[102,236],[106,219],[102,236]]),
([w155,w0,w1,w2,w3,w10,w46,w136],[[],[227,108],[71,108,275],[232,108],[],[],[108,46],[210,211],[241,71],[215,216],[217,71],[215,220],[247,71],[222,239],[224,225],[224,240],[227,108],[222,108],[230,108],[71,214],[214,71],[],[232,108],[234,108],[230,235],[218,236],[221,105],[235,105]]),
([w218,w0,w1,w2,w3,w10,w46,w118],[[],[50],[213,50],[232,55],[],[236,90],[221,103],[210,211],[241,50],[215,216],[217,50],[215,220],[215,50],[222,223],[224,225],[224,226],[227,27],[224,27],[229,230],[213,50],[229,231],[214,50],[232,55],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w158,w49,w1,w2,w3,w10,w46,w118],[[27],[3],[241,213,214],[215,230],[217,219,27],[215,231],[215,221,103],[224,238],[213,3],[232,238,252],[],[236,238,12],[238,221],[222,223],[224,225],[224,240],[227,27],[224,27],[229,230],[213,3],[229,231],[214,3],[232,253],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w126,w3,w46,w118],[[],[224,226],[213,50],[50],[232,55],[236,90],[250,221],[210,211],[241,50],[217,50],[215,216],[215,220],[215,50],[222,223],[50],[224,225],[227,27],[224,27],[117],[229,230],[229,231],[214,50],[232,55],[219,236],[219,221],[234,55],[234,235],[236,235]]),
([w219,w0,w1,w2,w3,w10,w46,w118],[[],[224,27],[213,3,44],[55,237,234],[],[236,90],[221,103],[210,211],[241,213,214],[215,216],[217,219,146],[215,220],[215,221,103],[222,223],[224,225],[224,240],[227,27],[224,27],[229,237,234],[213,219,146],[229,231],[214,262],[232,55],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w164,w49,w1,w2,w3,w10,w46,w118],[[27],[210,211],[241,213,214],[215,237,234],[217,219,27],[215,220],[215,221,103],[224,27],[213,266],[216,55],[],[236,12,28],[221,103],[222,223],[224,225],[224,240],[244,27],[224,27],[229,237,234],[213,219,66],[229,231],[214,264],[27,55,275],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w13,w134,w46,w118],[[],[224,27],[213,266],[55,237,219],[232,27],[236,233,12],[221,233,145],[210,211],[241,213,214],[246,237,219],[27,256,275],[215,220],[215,221,173],[222,223],[224,240],[],[244,27],[224,27],[55,219],[27,62],[229,231],[214,264],[],[219,236],[219,55],[27,255,275],[232,27],[236,235]]),
([w49,w0,w1,w2,w3,w166,w46,w118],[[],[224,27],[213,262],[232,55],[103],[236,90],[221,103],[210,211],[241,213,214],[215,237,234],[217,219,3],[215,220],[215,221,103],[222,223],[224,225],[173],[227,27],[224,27],[229,237,234],[213,219,3],[229,231],[214,262],[173],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w3,w167,w10,w118],[[],[224,27],[213,266],[55,237,234],[236,12,28],[],[221,103],[210,211],[241,213,214],[215,237,234],[215,220],[27],[215,221,103],[222,223],[224,225],[244,27],[224,240],[224,27],[229,237,234],[229,231],[213,219,147],[214,264],[234,55],[27,55,275],[234,235],[219,236],[236,235],[219,221]]),
([w220,w0,w1,w2,w3,w10,w46,w118],[[],[224,4,12],[62,55,275],[62],[],[236,90],[55,46],[210,211],[212,62],[215,216],[217,62],[215,220],[215,62],[222,223],[224,225],[224,240],[227,236,228],[224,221,174],[229,230],[213,62],[229,231],[214,62],[232,233],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w49,w0,w1,w2,w3,w173,w46,w118],[[],[224,233,4],[213,62],[232,233],[62],[236,90],[221,37],[210,211],[241,62],[215,216],[217,62],[215,220],[215,62],[222,223],[224,225],[224,240],[227,236,228],[224,221,37],[229,230],[37],[229,231],[214,62],[62],[234,55],[234,235],[219,236],[219,55],[236,235]]),
([w49,w177,w1,w2,w3,w10,w46,w136],[[14],[224,238],[212,214,104],[232,245],[],[247,236],[247,104,14],[222,211],[14],[215,230],[217,219,14],[215,231],[],[222,239],[224,225],[224,240],[227,236,228],[222,105,175],[230,214,3],[3,214],[214,231],[],[232,253],[234,236,228],[230,175,105],[219,236],[175,14],[231,105]]),
([w49,w177,w1,w2,w3,w10,w46],[[14],[224,238,262],[3,212,104],[232,245,253],[],[247,236,262],[222,211,175,253],[14],[215,230,253],[14,219],[215,231,175,105],[3,214],[224,225,253,258],[14,240],[227,258,236,228],[3,214],[3,214],[3,214],[14,232,275],[234,236,228,105,258],[14,219]]),
([w49,w0,w178,w1,w2,w3,w10,w46],[[],[221,257],[262,222,4],[125,176,275],[232,4,252],[],[236,108,7],[211,125],[211,125],[241,125],[215,216],[125],[215,220],[],[126],[225,235],[240,221],[235,262],[222,223],[225,222,249],[240,126],[222,228,236,249],[230,214,125],[125,214],[214,231],[232,271],[234,236,228],[219,236]]),
([w49,w0,w1,w2,w13,w3,w46,w136],[[],[224,233,4],[62,104,275],[62],[232,233],[236,233,108],[221,233,145],[210,211],[241,62],[246,62],[215,62],[215,220],[62,253,275],[222,239],[224,240],[224,232,264],[227,236,228],[222,271],[62,214],[62,214],[214,231],[],[],[219,236],[253,219,221],[264,236,228],[235,253],[231,235]]),
([w49,w0,w1,w2,w3,w180,w46,w136],[[],[224,226],[130,104,275],[232,233],[130],[218,236],[250,221],[210,211],[241,130],[215,216],[217,130],[215,220],[130,175],[222,239],[224,225],[224,240],[227,236,228],[222,221,175],[230,214,130],[0],[214,231],[],[232,219,175],[234,236,228],[230,235],[219,236],[],[231,235]]),
([w49,w0,w1,w2,w13,w3,w46,w184],[[],[224,233,4],[213,253],[55,219,59],[232,233],[236,90],[221,233,145],[210,211],[241,213,214],[246,219,143],[215,253],[215,220],[215,253],[222,223],[224,240],[224,232,55],[227,236,228],[224,253],[55,219],[229,232,143],[229,231],[242,253],[],[219,236],[],[55,228,90],[0],[236,235]]),
([w49,w0,w1,w2,w13,w59,w46,w118],[[],[224,233,4],[213,233,275],[90,237,219],[232,233],[90,228,12],[221,42],[210,211],[241,213,214],[246,237,219],[215,255],[215,255],[215,221,42],[222,223],[224,240],[244,232,27],[227,255],[224,221,42],[90,219],[229,232,62],[229,228,90],[214,264],[42],[219,90],[219,90],[],[232,235],[235,42]]),
([w0,w1,w2,w221,w3,w10,w46,w118],[[210,211],[212,69],[215,69],[215,69],[217,69],[215,220],[215,69],[222,223],[224,12],[224,12],[224,226],[227,12],[224,12],[12],[229,69],[213,69],[229,231],[242,69],[],[218,11,55],[69],[235,2,46],[233,253],[81,228],[235,237,12],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w222,w3,w10,w46,w118],[[210,211],[212,71],[217,71],[215,216],[217,71],[215,220],[215,71],[222,223],[224,4,12],[224,225],[224,218,55],[227,236,82],[224,221,44],[106],[229,230],[213,71],[229,231],[242,71],[232,55],[],[71],[44,221,46],[232,55],[234,55],[234,235],[218,236],[221,44],[236,235]]),
([w0,w1,w2,w156,w59,w3,w10,w118],[[210,211],[212,69],[17],[215,220],[215,69],[217,69],[215,69],[222,223],[222,12],[244,12],[224,12],[224,226],[224,12],[],[229,231],[229,69],[69,219,177],[242,69],[69],[12,237],[218,228,55],[235,109],[],[218,236],[236,235],[233,258],[234,235],[219,221]]),
([w51,w0,w178,w1,w2,w3,w10,w46],[[],[235,7],[108,222,249],[125,223],[216,108],[218,108,115],[],[247,125],[125,7],[241,125],[215,216],[217,125],[125],[],[108],[225,235],[240,221],[235,7],[222,223],[225,108],[226,222,7],[108,222,249],[230,108],[125,214],[214,125],[232,233],[234,108],[218,220,108]]),
([w51,w0,w1,w2,w59,w3,w10,w136],[[],[227,108],[69,242],[69],[108,237,59],[218,228,108],[235,13],[210,108],[241,69],[215,220],[215,69],[217,69],[247,69],[222,239],[244,108],[224,108],[224,226],[222,108],[214,69],[69,214],[69,214],[],[],[218,220,108],[235,13],[233,264],[235,13],[250,221]]),
([w51,w0,w1,w2,w3,w61,w10,w136],[[],[227,108],[71,242],[216,108],[71],[218,236],[235,13],[210,108],[241,71],[215,216],[217,220],[217,71],[247,71],[222,239],[224,225],[227,108],[224,108],[222,108],[230,108],[214,71],[71,214],[],[234,108],[232,108],[230,235],[],[108,220],[221,13]]),
([w0,w1,w2,w3,w223,w10,w46,w118],[[210,238],[241,213,214],[215,216],[131],[217,218,255],[215,220],[215,221,178],[222,223],[224,12],[224,12],[224,226],[227,12],[224,12],[229,230],[229,3,44],[213,218,178],[229,231],[214,264],[178],[232,233],[131,12,275],[232,235],[12],[131,12],[235,178],[218,236],[250,221],[236,235]]),
([w51,w0,w1,w2,w13,w59,w10,w118],[[],[227,12],[229,258],[12,255,275],[12,232,228],[12,228],[235,110],[210,12],[241,213,214],[246,237,234],[215,220],[217,233,255],[215,221,110],[222,223],[224,12],[244,12],[224,12],[224,12],[213,234,237,214],[229,232,62],[213,233,110],[214,264],[41],[],[234,255],[232,233],[232,235],[221,110]]),
([w0,w1,w2,w13,w3,w10,w46,w157],[[210,211],[212,62],[245,62],[215,62],[217,62],[215,220],[247,62],[222,223],[224,4],[224,4],[224,4],[227,4],[126],[62,214],[62,214],[62,214],[214,231],[126],[],[],[236,127],[4,59],[4],[4,228,127],[232,235],[236,127],[221,4],[236,235]]),
([w0,w1,w2,w3,w224,w10,w46,w118],[[210,211],[212,62],[215,62],[211,62],[217,62],[215,220],[215,62],[222,223],[224,225],[243,4],[224,240],[244,4],[224,4],[62,214],[62,214],[62,214],[214,231],[214,62],[62],[232,233],[234,4],[234,235],[62],[236,1,12],[4,46,252],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w3,w10,w225,w46,w118],[[211,71],[212,71],[215,216],[217,71],[247,71],[215,71],[215,71],[222,223],[225,243],[227,240],[248,12],[227,12],[227,12],[230,12],[71,214],[12],[214,71],[214,71],[232,12],[232,12],[234,12],[234,235],[71],[218,236],[219,221],[71],[7,46,72],[236,235]]),
([w0,w1,w2,w159,w3,w10,w46,w136],[[210,211],[212,48],[215,48],[215,48],[217,48],[215,220],[247,48],[222,239],[48],[224,108],[224,226],[227,108],[222,108],[48,214],[230,108],[48,214],[214,231],[],[],[233,253],[231,108],[235,108,94],[233,253],[108,236,228],[230,235],[218,236],[250,221],[231,235]]),
([w0,w1,w2,w126,w3,w10,w46,w136],[[210,211],[212,50],[217,50],[215,216],[217,50],[215,220],[247,50],[222,239],[50],[224,225],[224,226],[227,115],[222,115],[117],[230,214,50],[50,214],[214,231],[],[232,253],[],[236,108,115],[117],[232,253],[234,236,228],[230,235],[236,226,108],[250,221],[231,235]]),
([w0,w1,w2,w127,w3,w10,w46,w136],[[210,211],[212,51],[215,51],[215,216],[217,51],[215,51],[247,51],[222,239],[51],[224,225],[224,226],[227,108],[222,108],[214,51],[230,108],[51,214],[214,231],[],[234,108],[218,104,108],[],[235,47],[232,233],[234,108],[230,235],[218,231,108],[250,221],[231,235]]),
([w0,w1,w2,w226,w3,w10,w46,w118],[[210,211],[212,213,214],[245,3,55],[215,253],[217,233,55],[215,220],[215,221,111],[222,223],[224,12],[224,12],[224,226],[227,12],[224,12],[55,4],[229,230],[213,233,27],[229,231],[214,253],[],[],[236,12],[111,46,55],[232,233],[12,236,228],[232,235],[236,12],[250,221],[236,235]]),
([w0,w1,w2,w159,w13,w10,w46,w118],[[210,211],[212,213,214],[215,253],[245,230,252],[217,253],[215,220],[215,221,111],[222,223],[224,12],[224,12],[224,12],[227,12],[224,12],[229,232,5],[230,213,214],[213,233,27],[229,231],[214,253],[27],[232,233],[231,12],[232,235],[],[236,12],[230,253],[236,12],[221,111],[236,235]]),
([w0,w1,w2,w126,w13,w3,w46,w118],[[210,211],[212,213,214],[217,233,55],[245,226,55],[215,253],[215,220],[215,221,111],[222,223],[117],[224,226],[224,12],[227,12],[224,12],[117],[55,214,44],[229,232,166],[229,231],[214,253],[12],[232,233],[236,12],[221,111],[],[236,12],[250,55],[12,236,228],[232,235],[236,235]]),
([w0,w1,w2,w121,w3,w10,w46,w184],[[210,211],[212,213,214],[238,253],[215,216],[217,219,233],[215,220],[215,252],[46],[],[224,225],[224,240],[227,144],[224,144],[],[229,230],[213,219,233],[229,231],[46,221],[230,144],[144,250,55],[231,144],[144,46,275],[232,233],[234,144],[111],[219,236],[144],[236,235]]),
([w227,w0,w1,w2,w3,w10,w46,w118],[[],[48],[48,229],[48],[233,11,55],[231,12],[235,2,46],[210,238],[212,48],[245,216],[246,48],[220,241],[212,48],[222,223],[224,225],[224,226],[227,12],[224,12],[229,230],[48,214],[229,231],[214,48],[232,233],[234,12],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w160,w3,w10,w46,w136],[[210,211],[212,48],[212,48],[215,216],[217,48],[215,220],[247,48],[222,239],[48],[224,225],[224,226],[227,108],[222,108],[],[230,108],[48,214],[214,231],[],[48],[233,44],[231,108],[112],[232,233],[234,108],[230,235],[218,236],[250,221],[231,235]]),
([w0,w1,w2,w228,w3,w10,w46,w118],[[210,211],[212,213,214],[217,3,55],[215,216],[217,233,55],[215,220],[215,221,44],[222,223],[224,12],[224,225],[224,226],[227,12],[224,12],[44,213,214],[229,230],[213,44],[229,231],[214,44],[232,12],[],[236,12],[44,221,46],[232,233],[234,12],[234,235],[236,12],[250,221],[236,235]]),
([w0,w1,w2,w229,w3,w10,w46,w118],[[210,211],[212,214,44],[212,253],[215,216],[217,219,233],[215,220],[215,221,4],[222,239],[249,4],[224,225],[224,226],[227,4],[224,4],[],[230,4],[44,219,233],[214,231],[214,44],[230,4],[44,219,233],[231,7],[4,46],[232,233],[234,4],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w230,w3,w10,w46,w118],[[210,211],[212,229,214],[247,253],[215,216],[217,218,219],[215,220],[215,221,4],[222,223],[222,4],[224,225],[224,226],[227,4],[224,4],[],[229,230],[44,229,219],[229,231],[214,44],[230,4],[218,44],[231,12],[235,4],[232,233],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w0,w6,w1,w8,w3,w10,w46,w136],[[215,48],[211,48],[215,48],[215,48],[217,48],[215,220],[247,48],[],[239,48],[],[233,4,108],[4,120],[229,59],[224,239],[59],[224,226],[227,4],[249,4],[],[48,214],[214,231],[],[233,253],[4,228,108],[229,230],[218,236],[213,250],[229,231]]),
([w177,w0,w6,w1,w2,w3,w10,w46],[[],[235,253],[249,46],[48,242],[230,235],[250,221],[231,235],[245,48],[238,48],[212,48],[245,216],[48,219,253],[247,220],[],[239,48],[],[233,104,46],[46,13],[249,239],[224,225],[224,226],[227,46],[230,214,48],[48,214],[214,231],[232,233],[236,228,232,258],[218,236]]),
([w0,w6,w1,w2,w59,w10,w46,w136],[[215,237,234],[211,224,7],[212,214,242],[215,216],[217,218,219],[215,228,108],[247,258],[],[239,237,234],[108,237,9],[233,237,7],[234,108],[235,237,234],[249,239],[225,244],[224,226],[227,108],[249,108],[214,230],[218,219,214,242],[214,228,7],[],[218,232],[],[230,235],[218,228,108],[250,221],[235,228,7]]),
([w0,w1,w2,w231,w3,w10,w46,w118],[[210,211],[212,66],[76],[215,216],[217,66],[215,220],[215,66],[222,223],[66],[224,225],[224,226],[227,77],[224,77],[],[229,230],[213,66],[229,231],[242,66],[66],[44,218,275],[44,12],[77,221],[232,233],[234,76],[234,235],[218,236],[219,221],[236,235]]),
([w164,w0,w1,w2,w3,w10,w46,w136],[[],[66],[66,242],[66],[218,219,104,262],[220,108,7],[59,94,263],[210,9],[66,214,242],[216,59],[66,219,264],[220,66,108],[66,59,275],[222,239],[224,225],[224,226],[244,9],[222,9],[66,214],[66,214],[214,231],[],[233,264],[234,59],[235,59],[218,236],[250,221],[231,235]]),
([w164,w0,w1,w2,w13,w10,w46,w118],[[],[210,27],[213,214,232,62],[256,237,234],[232,256],[220,232,12],[232,221,111],[210,27],[256,213,214,258],[216,256],[27,256,275],[220,12,38],[111,221],[222,223],[224,225],[224,27],[244,27],[224,27],[213,234,237,214],[213,233,27],[229,231],[214,264],[],[234,236],[234,256],[236,233,12],[221,111],[236,235]]),
([w232,w164,w1,w2,w3,w10,w46,w118],[[],[222,67],[],[66,5],[66,27],[231,66,28],[66,59],[66],[212,256],[66],[246,218,219],[247,220],[247,221,67],[222,239],[224,225],[224,226],[244,67],[224,67],[66,214],[66,214],[214,231],[214,66],[233,258],[234,65],[234,235],[218,236],[219,221],[236,235]]),
([w164,w1,w2,w231,w3,w10,w46,w118],[[210,211],[212,256],[],[215,237,234],[217,218,219],[215,220],[215,221,77],[222,223],[77,4,252],[224,225],[224,226],[244,77],[224,77],[],[229,237,234],[213,218,219],[229,231],[242,252],[76,252,275],[252,218,55,275],[252,236,12],[77,221],[233,256],[234,76],[234,235],[218,236],[219,221],[236,235]]),
([w219,w164,w1,w2,w3,w10,w46,w118],[[],[224,27],[213,266],[55,237,234],[],[236,12,28],[221,103],[210,211],[241,213,214],[215,237,234],[27],[215,220],[215,221,103],[222,223],[224,225],[224,240],[244,27],[224,27],[229,237,234],[213,219,55],[229,231],[214,264],[27,55,275],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w164,w1,w11,w2,w3,w10,w46,w118],[[66],[217,256],[212,213,66],[66],[217,218,55],[215,220],[215,221,179],[224,27],[222,223],[224,225],[224,226],[244,27],[224,27],[],[66,5],[],[236,66,28],[66,59],[229,66],[27],[229,231],[242,66],[233,27],[234,65],[234,235],[218,236],[250,221],[236,235]]),
([w164,w1,w2,w3,w10,w46,w136],[[9,210],[212,214,242,66,252],[59,234],[217,264,218,219],[215,220,108,116],[59,247,275],[9,222],[9,224],[9,224],[9,224],[9,222],[59,237],[218,219,115,242,66],[214,231,66,116],[],[59,233,275],[59,237],[59,235],[218,236,108,115],[59,221],[59,221]]),
([w164,w1,w2,w13,w10,w46,w118],[[27,210],[212,213,214,258,256],[245,256,237,234],[27,215,275],[215,220,12,38],[111,221],[27,222],[27,224],[27,224],[27,224],[27,224],[213,234,237,214,55,275],[27,233],[229,231,12,38],[111,214,275],[],[234,236,12,38],[111,234,275],[27,236,12],[27,233],[111,235]]),
([w0,w1,w165,w13,w10,w46,w118],[[62,211],[62,212],[62,215],[62,215],[62,215],[62,215],[62,213],[27,224],[27,224],[27,224],[27,224],[62,214],[62,213],[62,229],[62,214],[],[234,236,12,38],[111,234,275],[27,236,12],[27,233],[111,235]]),
([w0,w1,w11,w2,w3,w166,w46,w118],[[210,211],[217,146],[212,146],[215,146],[217,146],[215,220],[215,146],[224,27],[222,223],[224,225],[173],[227,27],[224,27],[],[232,65],[179],[236,90],[146,59],[229,146],[213,146],[229,231],[242,146],[173],[234,65],[234,235],[218,236],[250,221],[236,235]]),
([w0,w1,w11,w2,w3,w167,w10,w118],[[210,211],[217,147],[212,147],[215,147],[215,220],[217,147],[215,147],[224,27],[222,223],[224,225],[244,27],[224,226],[224,27],[],[147,5],[236,147,28],[],[147,59],[229,147],[229,231],[27],[242,147],[234,65],[233,27],[234,235],[218,236],[236,235],[250,221]]),
([w177,w0,w1,w2,w3,w134,w10,w46],[[],[222,67],[67],[235,237,59],[67,94],[250,221],[231,235],[210,238],[212,66],[245,66],[66,67,275],[66,219,258],[247,220],[222,239],[224,225],[],[224,226],[244,67],[66,214],[66,214],[66,214],[214,231],[],[233,258],[234,59],[67,258,275],[67,258,275],[218,236]]),
([w0,w1,w2,w13,w134,w10,w46,w136],[[210,211],[212,214,242],[245,237,234],[115,264,275],[217,264],[215,220],[247,258],[222,239],[224,225],[],[224,115],[244,115],[222,115],[237,234,214,242],[115,62],[115,233],[214,231],[],[],[],[234,236],[59,221],[232,115],[115,257,275],[115,167,275],[236,233,108],[221,59],[231,235]]),
([w0,w1,w2,w3,w166,w10,w46,w136],[[210,211],[212,214,242],[215,237,234],[217,3,262],[217,146,262],[215,220],[247,258],[222,239],[224,225],[173],[224,115],[227,115],[222,115],[59,237],[115,3],[115,242,146],[214,231],[],[173],[232,59],[234,59],[235,59],[],[236,108,115],[221,59],[236,108,115],[221,59],[231,235]]),
([w0,w1,w2,w3,w166,w46,w136],[[9,210],[212,146,214,242],[59,234],[217,146,219,262],[215,220,146,108],[59,247,275],[9,222],[9,224],[9,224],[9,224],[9,222],[59,237],[218,219,115,242,146],[214,231,146,116],[],[59,232],[59,237],[59,235],[218,236,108,115],[59,221],[59,221]]),
([w0,w1,w2,w3,w167,w10,w46,w136],[[210,211],[212,214,242],[215,237,234],[215,3,108],[217,218,219],[215,147,108],[247,258],[222,239],[224,225],[244,108],[224,226],[227,108],[222,108],[108,237],[214,3,116],[218,219,214,242],[214,147,116],[],[234,108],[233,257],[234,108],[235,59],[218,104,108],[],[235,59],[218,108,115],[250,221],[235,59]]),
([w0,w1,w2,w3,w167,w10,w136],[[9,210],[212,147,214,242],[59,234],[215,220,147,108],[217,147,219,264],[59,247,275],[9,222],[9,224],[9,224],[9,224],[9,222],[59,237],[214,231,147,116],[218,219,115,242,147],[],[59,237],[59,233,275],[59,235],[218,236,108,115],[59,221],[59,221]]),
([w0,w1,w2,w3,w233,w10,w46],[[9,210],[94,242],[59,234],[94,221],[217,253,218,219],[215,220,108,116],[9,222],[9,224],[9,222],[9,224],[9,224],[94,214],[9],[94,214],[94,214],[94,235],[59,233,275],[59,237],[94,221],[94,235],[218,236,108,115]]),
([w0,w1,w2,w13,w134,w182,w10,w46,w118],[[210],[212],[245],[215,275],[212],[217],[215],[215],[222],[224],[],[243],[224],[244],[224],[55],[214,62],[],[214,233],[214],[214],[],[],[],[234],[234],[232,62],[232],[236,275],[232],[140],[236,228],[221,59],[236],[221],[236]]),
([w0,w1,w2,w13,w134,w10,w46,w184],[[210,211],[212,213,214],[245,256],[111,256,275],[217,233,55],[215,220],[215,256],[222,223],[224,225],[],[224,111],[244,111],[224,111],[55,234],[111,143,275],[213,233,173],[229,231],[242,221,59],[],[],[234,236],[],[232,111],[111,255,275],[173],[236,233,144],[111],[236,235]]),
([w0,w1,w2,w13,w167,w10,w46,w118],[[210,211],[212,213,214],[245,237,234],[215,232,12],[217,233,255],[215,12,38],[215,221,111],[222,223],[224,225],[244,12],[224,12],[227,12],[224,12],[213,234,237,214],[229,232,62],[213,233,27],[229,12,38],[214,257],[234,232,38],[],[234,12,38],[234,255],[232,12],[],[232,235],[12,27],[221,111],[235,111]]),
([w0,w1,w2,w13,w167,w10,w118],[[27,210],[212,213,214,258,256],[245,256,237,234],[215,220,12,38],[27,215,275],[111,221],[27,222],[27,224],[27,224],[27,224],[27,224],[213,234,237,214,55,275],[229,231,12,38],[27,233],[111,214,275],[234,236,12,38],[],[111,234,275],[27,236,12],[111,235],[27,233]]),
([w219,w0,w1,w2,w3,w166,w46,w118],[[],[224,27],[213,262],[55,237,234],[],[236,90],[221,103],[210,211],[241,213,214],[215,237,234],[27],[215,220],[215,221,103],[222,223],[224,225],[224,240],[227,27],[224,27],[229,237,234],[213,219,146],[229,231],[214,262],[27,90],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w234,w2,w3,w166,w46,w118],[[210,211],[217,146],[212,146],[215,146],[217,146],[215,220],[215,146],[224,27],[222,223],[224,225],[224,226],[227,27],[224,27],[],[146,5],[],[236,90],[146,59],[229,146],[27],[229,231],[242,146],[233,27],[234,65],[234,235],[218,236],[250,221],[236,235]]),
([w235,w0,w1,w2,w3,w10,w46,w118],[[],[50],[50,213],[230,5,252],[50],[231,1,12],[221,2,46],[210,238],[241,50],[216,241],[246,50],[220,241],[238,50],[222,239],[224,225],[224,226],[227,27],[224,27],[230,213,214],[213,50],[214,231],[214,50],[232,253],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w168,w3,w10,w46,w136],[[210,211],[212,50],[238,50],[215,216],[217,50],[215,220],[247,50],[222,239],[50],[224,225],[224,226],[227,115],[222,115],[],[230,214,50],[50,214],[214,231],[],[230,252],[50],[231,47],[117],[232,253],[234,236,228],[230,235],[219,236],[250,221],[231,235]]),
([w0,w1,w2,w236,w3,w10,w46,w118],[[210,211],[212,213,214],[215,3,252],[215,230,252],[217,219,233],[215,220],[215,221,4],[222,239],[224,4],[224,4],[224,226],[227,4],[224,4],[4],[229,230],[213,219,233],[229,231],[214,252],[],[27,233],[231,1,12],[4,46,252],[233,27],[4,228,252],[230,235],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w168,w13,w3,w46,w118],[[210,211],[212,213,214],[238,253],[245,219,226],[215,253],[215,220],[215,221,4],[222,239],[117],[224,226],[224,4],[227,4],[224,4],[],[213,219,214,226],[4,213,166],[214,231],[214,253],[27,233],[233,27],[231,233,12],[221,4],[],[219,236],[219,253],[4,228,255],[232,235],[236,235]]),
([w0,w1,w2,w237,w3,w10,w46,w118],[[210,211],[212,214,44],[247,259],[215,216],[217,218,219],[215,220],[215,221,4],[222,239],[222,4],[224,225],[224,226],[227,4],[224,4],[],[230,4],[44,218,219],[214,231],[214,44],[230,4],[44,218,219],[231,12],[4,46],[232,4],[234,4],[234,235],[218,236],[219,221],[236,235]]),
([w0,w53,w1,w8,w3,w10,w46,w136],[[217,50],[211,50],[215,50],[215,50],[217,50],[215,220],[247,50],[],[239,50],[4,237,230],[],[4,120],[213,4,59],[224,239],[224,4],[33],[227,4],[4,224],[],[50,214],[214,231],[],[4,33,275],[4,237],[229,230],[236,226,108],[213,250],[229,231]]),
([w0,w53,w1,w8,w2,w13,w46,w118],[[217,166],[211,166],[215,166],[212,166],[245,166],[215,220],[215,166],[],[166,27],[213,166],[4,5],[4,233],[221,4],[224,4],[243,4],[224,226],[227,4],[224,4],[],[33],[231,232,166],[232,166],[230,213,272],[229,231],[166,4,275],[236,237,226],[250,221,273],[236,235]]),
([w177,w0,w53,w1,w2,w3,w10,w46],[[],[221,253],[46,224],[14],[230,235],[250,221],[231,235],[238,50],[238,50],[212,50],[245,216],[50,240,14],[247,220],[],[239,50],[225,46,59],[],[46,13],[239,243],[224,225],[14],[227,46],[230,214,50],[50,214],[214,231],[232,263],[234,236,228],[236,258]]),
([w0,w53,w178,w2,w3,w10,w46],[[4,222],[4,224],[212,214,223,180],[4,234],[126,240],[7,220],[126],[4,222],[4,225],[],[4,249],[126],[4,224],[4,224],[4,227],[4,237],[126,226],[7,228],[4,232],[4,237],[7,236]]),
([w0,w53,w1,w2,w13,w3,w46,w136],[[217,233,4],[211,224,4],[212,214,242],[245,226,240],[215,263],[215,220],[247,263],[],[239,253],[4,59],[233,4],[4,233],[221,145],[239,243],[224,226],[224,4],[227,4],[4,224],[214,242,226,240],[4,166,275],[214,231],[],[],[236,226,108],[250,221,145],[4,228,257],[235,145],[231,235]]),
([w0,w53,w1,w2,w3,w61,w46,w136],[[217,218,219],[211,224,7],[212,214,242],[215,216],[217,226,240],[215,236,108],[247,258],[],[239,218,219],[225,108],[108,9],[218,7],[221,218,219],[239,243],[224,225],[227,226],[227,108],[108,7],[230,108],[214,226,240],[214,236,108],[],[234,108],[234,108],[230,235],[],[250,108],[235,236,108]]),
([w0,w53,w1,w2,w13,w3,w182,w46,w118],[[217],[211],[212],[245],[215],[212],[215],[215],[],[239],[233,140],[233],[233,140],[236,228],[221],[239],[224],[224],[243],[227],[224],[55],[272],[],[214],[214],[],[],[236],[240],[37],[236,228],[232],[236,228],[221,145],[236]]),
([w0,w53,w1,w2,w13,w3,w46,w184],[[217,233,4],[211,224,4],[212,213,214],[245,250,240],[215,255],[215,220],[215,256],[],[213,253],[4,59],[233,4],[4,233],[221,145],[223,243],[224,240],[224,4],[227,4],[224,4],[55,240],[229,273],[229,231],[242,221,145],[],[236,90],[],[4,228,90],[0],[236,235]]),
([w0,w53,w1,w2,w13,w59,w46,w118],[[217,233,4],[211,224,4],[212,213,214],[245,237,234],[215,232,12],[215,228,12],[215,221,4],[],[213,233,255],[12],[233,4],[4,233],[221,4],[223,243],[224,226],[244,4],[227,4],[224,4],[90,234],[229,232,166],[229,228,90],[214,257],[42],[234,90],[234,90],[],[232,235],[235,4]]),
([w238,w0,w1,w2,w3,w10,w46,w118],[[],[51],[51,229],[230,5,252],[218,11,55],[51],[235,2,46],[210,238],[241,51],[216,241],[246,51],[247,220],[247,51],[222,223],[224,225],[224,226],[227,28],[224,28],[229,230],[51,214],[229,231],[214,51],[232,233],[234,254],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w128,w3,w10,w46,w136],[[210,211],[212,51],[247,51],[215,216],[217,51],[215,220],[247,51],[222,239],[51],[224,225],[224,226],[227,116],[222,116],[],[230,214,51],[51,214],[214,231],[],[230,252],[218,44],[51],[118],[232,233],[234,252],[230,235],[218,236],[250,221],[231,235]]),
([w0,w1,w2,w239,w3,w10,w46,w118],[[210,211],[212,213,214],[215,3,252],[215,237,252],[217,218,219],[215,220],[215,221,4],[222,223],[224,4],[224,4],[224,226],[227,4],[224,4],[4],[229,230],[213,218,219],[229,231],[214,252],[],[218,11,55],[231,12],[235,4],[233,253],[4,237],[230,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w240,w3,w10,w46,w118],[[210,211],[212,213,214],[217,3,55],[215,216],[217,218,55],[215,220],[215,221,44],[222,223],[224,28],[224,225],[224,226],[227,28],[224,28],[44,213,214],[229,230],[213,44],[229,231],[214,44],[232,55],[],[236,28],[44,221,46],[232,55],[234,55],[234,235],[218,236],[250,221],[236,235]]),
([w0,w1,w2,w128,w59,w3,w10,w118],[[210,211],[212,229,214],[247,254],[215,220],[215,237,234],[217,218,219],[215,221,4],[222,223],[222,4],[244,4],[224,4],[224,226],[224,4],[],[229,231],[229,237,234],[229,219,218,214],[214,252],[231,12],[4,237],[218,228,55],[235,4],[],[218,236],[236,235],[233,258],[234,235],[219,221]]),
([w0,w55,w1,w8,w3,w10,w46,w136],[[215,51],[210,211],[215,51],[215,51],[217,51],[215,220],[247,51],[],[214,51],[4,237,59],[218,4,33],[],[229,120],[224,239],[224,4],[224,226],[120],[222,4],[],[51,214],[214,231],[],[233,257],[4,237],[229,230],[218,236],[213,250],[229,231]]),
([w177,w0,w55,w1,w2,w3,w10,w46],[[],[235,258],[222,46],[51,242],[230,235],[250,221],[231,235],[247,51],[210,238],[212,51],[245,216],[51,219,258],[247,220],[],[214,51],[234,46,59],[218,104,46],[],[222,239],[224,225],[224,226],[13],[230,214,51],[51,214],[214,231],[232,233],[234,236,258],[218,236]]),
([w0,w55,w1,w2,w59,w3,w10,w136],[[215,228,4],[210,211],[212,214,242],[215,220],[215,237,234],[217,218,219],[247,258],[],[214,252],[4,59],[234,4],[218,228,4],[235,13],[222,239],[244,4],[224,4],[224,226],[222,4],[214,231],[4,237],[218,219,214,242],[],[],[218,236],[231,235],[233,257],[235,13],[250,221]]),
([w0,w55,w1,w2,w13,w59,w10,w118],[[215,228,4],[210,211],[212,213,214],[245,237,234],[215,220],[217,233,255],[215,221,4],[],[229,258],[234,255],[4,5],[4,228],[235,4],[222,223],[224,4],[244,4],[224,4],[224,4],[213,234,237,214],[229,231],[213,233,119],[214,257],[41],[],[234,255],[236,233],[236,235],[221,4]]),
([w0,w241,w1,w2,w3,w10,w46],[[125,215],[125,211],[125,212],[125,215],[125,215],[125,215],[],[125,214],[4,225],[4,221],[4,235],[125,213],[4,224],[4,224],[4,227],[125,229],[125,213],[125,229],[4,232],[4,237],[7,236]]),
([w0,w1,w2,w13,w3,w10,w46,w170],[[210,211],[212,62],[245,62],[215,62],[217,62],[215,220],[215,62],[222,239],[224,4,108],[224,232,59],[224,233,4],[227,236,228],[224,221,4],[62,214],[229,62],[213,62],[229,231],[33],[],[],[236,127],[33],[59],[59,228,127],[33],[236,127],[221,59],[231,235]]),
([w0,w178,w1,w8,w3,w10,w46],[[125,247],[125,211],[125,215],[125,215],[125,215],[125,215],[],[125,214],[4,229],[4,213],[4,229],[125,214],[4,237,249],[4,222],[4,249],[],[125,214],[125,214],[4,233,275],[4,237],[218,236,108,120]]),
([w0,w1,w8,w13,w3,w10,w46,w136],[[210,211],[215,62],[245,62],[215,62],[217,62],[215,220],[247,62],[224,239],[224,4,108],[224,59,253],[224,233,4],[227,236,228],[222,213,4],[33],[],[62,214],[214,231],[],[],[],[236,108,128],[59,213],[59],[59,228,257],[229,59],[236,233,108],[213,59],[229,231]]),
([w0,w1,w8,w13,w10,w46,w136],[[62,211],[62,215],[62,215],[62,215],[62,215],[62,247],[62,214],[224,257,237,230],[33,224,275],[227,257,236,228],[222,213,167,59,275],[33],[62,214],[62,214],[],[],[236,237,230,253,181],[230,33,59,275],[33,236,275],[33,233],[229,231,181]]),
([w0,w1,w8,w59,w3,w10,w46,w136],[[210,211],[215,69],[215,69],[215,69],[217,69],[215,69],[247,69],[224,239],[244,108],[224,108],[224,226],[227,108],[222,108],[120],[],[69,214],[214,69],[],[],[218,108,128],[],[229,59],[233,257],[59],[229,59],[218,228,108],[213,250],[229,59]]),
([w0,w1,w8,w3,w61,w10,w46,w136],[[210,211],[215,71],[215,71],[217,71],[217,71],[215,71],[247,71],[224,239],[224,108],[227,108],[224,108],[227,108],[222,108],[],[214,71],[71,214],[214,71],[],[108,237,230],[108,33,275],[108,237,236],[229,230],[],[],[108,59],[33],[213,120],[229,120]]),
([w0,w1,w8,w3,w182,w10,w46,w118],[[210,211],[215,62],[215,62],[212,62],[217,62],[215,220],[215,62],[224,239],[224,230,140],[249,213,4],[224,240],[227,236,228],[224,221,182],[],[],[62,214],[214,231],[214,62],[62],[233,182],[140,228,252],[230,235],[140],[229,236,228],[182,59,252],[219,236],[219,221],[236,235]]),
([w0,w1,w8,w2,w3,w10,w46,w184],[[210,211],[215,143],[212,143],[215,143],[217,143],[215,220],[215,143],[224,143,144],[222,213,143],[224,230,59],[224,240],[227,236,228],[224,221,4],[],[],[143,0],[231,120],[33],[59],[213,143],[229,231],[143,59],[233,33],[59,228,120],[33],[219,236],[221,59],[236,235]]),
([w0,w1,w8,w2,w13,w59,w10,w46,w118],[[210],[215],[212],[245],[215],[217],[215],[215],[224],[222],[224],[244],[224],[227],[224],[],[237,42],[121],[233,42],[228,41],[221,127],[213,252],[229],[213],[229],[257],[121],[],[237,34],[237,120],[233],[],[235],[228,12],[221],[235]]),
([w0,w1,w8,w2,w13,w39,w10,w46,w118],[[210],[215],[212],[245],[211],[217],[215],[215],[224],[222],[224],[],[224],[224,228],[224],[],[237,27],[232,12],[232],[231],[232],[213,252],[213,62],[213],[229],[257],[],[],[236],[252],[233,5],[236],[221,167],[236],[221],[236]]),
([w0,w1,w8,w13,w182,w10,w46,w118],[[210,211],[215,62],[245,62],[212,62],[217,62],[215,220],[215,62],[224,239],[224,230,252],[249,213,4],[224,272],[227,236,228],[224,221,182],[182],[],[232,62],[214,231],[214,62],[],[],[236,252],[230,253],[62],[229,236,228],[182,253,275],[236,272],[221,182],[236,235]]),
([w0,w1,w8,w2,w13,w10,w46,w184],[[210,211],[215,143],[212,143],[245,143],[217,143],[215,220],[215,143],[224,232,111],[222,213,143],[224,230,252],[224,233,273],[227,236,228],[224,253],[],[33],[232,143],[231,232,143],[33],[230,253],[213,143],[229,231],[143,59,275],[],[236,252],[],[236,233,274],[221,233,59],[236,235]]),
([w0,w1,w8,w2,w13,w61,w46,w118],[[210,211],[215,169],[212,169],[245,169],[217,169],[215,169],[215,169],[224,12],[222,12],[224,12],[227,12],[227,12],[224,12],[],[33],[232,169],[121,169],[232,169],[230,213,272],[169,12,275],[229,169],[169,33,275],[121],[218,236],[219,274],[],[12,59,275],[236,235]]),
([w0,w1,w2,w3,w10,w242,w46,w118],[[210,211],[212,71],[215,216],[217,71],[215,71],[215,220],[215,71],[222,239],[224,225],[224,240],[224,12],[227,12],[224,12],[229,230],[213,71],[12],[229,231],[214,71],[232,12],[12,237],[234,12],[234,235],[71],[218,236],[219,221],[71],[72,221,46],[236,235]]),
([w0,w1,w8,w3,w10,w187,w46,w118],[[210,211],[215,71],[215,71],[217,71],[247,71],[215,220],[215,71],[224,239],[224,12],[224,240],[222,12],[227,12],[224,12],[],[71,214],[],[214,231],[214,71],[12,183,275],[229,237,230],[12,237,236],[230,235],[71],[218,236],[219,221],[71],[183,59,260],[236,235]]),
([w0,w1,w8,w2,w3,w10,w46,w188],[[210,211],[215,149],[212,149],[215,149],[217,149],[215,220],[215,149],[224,12],[222,12],[224,12],[224,240],[227,12],[224,12],[],[],[149,0],[231,12],[149,46],[12],[213,149],[229,231],[149,59],[12,33,275],[12,237,236],[235,59],[218,236],[219,221],[33]]),
([w0,w1,w2,w3,w173,w10,w46,w136],[[210,211],[212,62],[215,216],[217,62],[217,62],[215,220],[247,62],[222,239],[224,225],[224,4,108],[224,233,4],[227,236,228],[222,221,4],[230,59],[37],[62,214],[214,231],[],[62],[232,233],[234,59],[230,235],[],[236,108,7],[37],[236,233,108],[221,44],[231,235]]),
([w0,w1,w2,w3,w174,w10,w46,w136],[[210,211],[212,69],[215,216],[215,69],[217,69],[215,69],[247,69],[222,239],[224,225],[227,108],[224,226],[227,108],[222,108],[230,108],[214,69],[69,214],[214,69],[],[69],[232,233],[234,108],[230,235],[218,104,108],[],[235,47],[218,228,108],[250,221],[235,47]]),
([w0,w1,w2,w3,w173,w10,w46,w243],[[210,211],[212,213,214],[215,216],[217,143,55],[217,233,55],[215,220],[215,253],[222,223],[224,225],[224,4,144],[224,233,4],[227,236,228],[224,221,4],[229,230],[37],[213,44],[229,231],[37],[37],[232,233],[234,55],[37],[],[236,90],[],[236,90],[221,44],[236,235]]),
([w0,w244,w1,w2,w3,w10,w46],[[125,215],[125,211],[125,212],[125,215],[125,215],[125,215],[],[126],[4,225],[4,221],[4,235],[125,213],[4,224],[4,224],[4,227],[125,229],[125,213],[125,229],[4,232],[4,237],[7,236]]),
([w0,w245,w1,w2,w3,w10,w46],[[125,215],[125,211],[125,212],[125,215],[125,215],[125,215],[],[125,214],[4,234],[4,221],[4,235],[125,213],[4,224],[4,224],[4,227],[125,229],[125,213],[125,229],[4,232],[4,237],[12,236]]),
([w0,w1,w2,w13,w3,w10,w46,w176],[[210,211],[212,62],[245,62],[215,62],[217,62],[215,220],[215,62],[222,239],[224,12],[224,12],[224,12],[227,12],[224,12],[62,214],[229,62],[213,62],[229,231],[124],[],[],[236,12],[59,221],[12],[12,236,228],[235,59],[236,12],[221,59],[124]]),
([w0,w1,w2,w3,w246,w10,w46,w118],[[210,211],[212,62],[215,216],[215,62],[217,62],[215,220],[215,62],[222,239],[224,225],[224,12],[224,240],[227,12],[224,12],[229,230],[62,214],[213,62],[229,231],[214,62],[62],[232,233],[234,12],[234,235],[62],[12,236],[47,221,46],[219,236],[219,221],[236,235]]),
([w177,w0,w1,w247,w2,w3,w10,w46],[[],[94],[],[67],[230,235],[250,221],[231,235],[210,238],[238,3,13],[212,214,242],[245,216],[253,218,219],[247,220],[],[222,239],[224,225],[224,226],[227,67],[239,94],[230,253],[226,253],[231,258],[230,214,94],[94,214],[214,231],[232,233],[234,236,228],[218,236]]),
([w177,w0,w1,w2,w3,w248,w10,w46],[[],[222,235,4],[94,214,242],[94],[],[250,235,148],[231,235],[210,238],[212,214,242],[245,216],[245,3,13],[253,218,219],[247,220],[222,239],[224,232,59],[249,46,67],[224,226],[227,236,228],[230,59],[94,214],[94,214],[214,231],[],[232,233],[59,228,258],[233,253],[59,228,258],[218,236]]),
([w177,w0,w1,w2,w13,w3,w10,w46],[[],[222,221,4],[14],[253,221,275],[235,232,167],[221,233,14],[231,235],[210,238],[212,62],[245,62],[245,62],[62,14,275],[247,220],[222,239],[224,46,67],[224,232,258],[224,233,263],[227,236,228],[62,214],[62,214],[62,214],[214,231],[],[],[236,13,253],[14],[236,228,232,258],[236,264]]),
([w177,w0,w1,w2,w59,w3,w10,w46],[[],[222,221,4],[70],[235,94,253],[235,258],[250,221],[235,228,13],[210,238],[212,69],[247,69],[245,69],[69,219,258],[247,69],[222,239],[244,46,67],[224,258],[224,226],[227,258],[214,69],[69,214],[69,214],[214,69],[],[218,253],[],[233,258],[13],[218,258]]),
([w177,w0,w1,w2,w3,w61,w10,w46],[[],[222,221,7],[14],[230,235],[258,221,275],[221,218,14],[235,236,184],[210,238],[212,71],[245,216],[247,71],[71,219,14],[247,71],[222,239],[224,225],[227,46,67],[224,258],[227,236,13],[230,214,71],[214,71],[71,214],[214,71],[234,59,253],[232,264],[234,236,258],[],[],[14]]),
([w0,w178,w1,w2,w3,w10,w249],[[4,235],[4,222],[94,223],[4,234],[217,218,219,262,185],[7,220],[],[4,214,94],[4,225],[4,219,186],[],[4,222],[4,225],[4,222],[4,249],[4,237],[94,214],[7,228],[4,232],[4,237],[7,236]]),
([w0,w178,w1,w2,w13,w3,w10,w46],[[247,221,4],[211,222,4],[212,214,223],[245,125,252],[215,271],[217,271],[215,220],[],[126],[4,253,275],[235,4],[221,4],[235,4],[222,223],[4,222],[4,222,232],[4,222],[4,249],[214,223,125,252],[4,167,275],[126,233],[214,231],[],[],[236,108,7],[4],[4,228,257],[236,233,108]]),
([w0,w178,w1,w2,w59,w3,w10,w46],[[247,221,4],[211,222,4],[212,214,223],[215,125,108],[215,237,234],[217,218,219],[215,228,108],[],[108],[235,4],[235,4],[240,221],[235,4],[222,223],[4,108,9],[4,237,249],[226,222,4],[4,249],[214,252],[4,237],[218,219,214,223],[214,228,7],[],[218,108,115],[],[233,257],[4],[218,228,108]]),
([w0,w178,w1,w2,w3,w61,w10,w46],[[247,221,7],[211,222,7],[212,214,223],[215,216],[217,125,108],[217,218,219],[215,236,108],[],[108],[225,235],[108,7,275],[221,7],[235,7],[222,223],[225,108],[108,222,249],[108,7],[108,222,249],[230,108],[214,258],[126,218],[214,236,108],[234,108],[232,108],[234,108],[],[],[7]]),
([w0,w1,w2,w3,w182,w10,w46,w136],[[210,211],[212,62],[215,216],[212,62],[217,62],[215,220],[247,62],[222,239],[224,225],[249,4,108],[224,240],[227,236,228],[222,252],[230,214,62],[],[62,214],[214,231],[],[62],[232,233],[234,236,228],[230,235],[62],[44,228,108],[37],[219,236],[221,44],[231,235]]),
([w0,w1,w2,w183,w3,w10,w46,w136],[[210,211],[212,214,242],[247,3,108],[215,237,234],[217,218,219],[215,236,108],[247,253],[222,239],[108,224,9],[224,108],[224,108],[227,108],[222,108],[214,3,44],[108,237],[42,218],[214,236,228],[],[],[],[],[108,46],[232,233],[234,108],[235,127],[218,236],[221,127],[235,127]]),
([w0,w1,w2,w13,w3,w10,w46,w250],[[210,211],[212,214,242],[245,143,252],[215,253],[217,253],[215,220],[212,253],[222,239],[224,46,252],[224,232,59],[224,233,145],[227,236,228],[249,221,4],[37,242,143],[59,143,275],[37,233],[214,231],[],[],[],[236,127],[],[59],[59,228,127],[37],[236,127],[221,59],[235,59]]),
([w0,w1,w2,w13,w59,w10,w46,w136],[[210,211],[212,214,242],[245,237,234],[215,232,258],[217,264],[215,264],[247,258],[222,239],[224,237,7],[244,232,115],[224,257],[227,257],[222,257],[237,234,214,242],[214,232,62],[42,233],[214,228,127],[],[42],[],[234,228,127],[127,221],[232,233],[],[235,127],[42,108,275],[221,127],[235,127]]),
([w0,w1,w2,w13,w179,w10,w46,w136],[[210,211],[212,214,242],[245,237,252],[215,232,167],[217,253],[215,220],[247,221,167],[222,239],[224,237,230],[224,232,115],[224,233,145],[227,236,228],[222,221,167],[230,214,242],[33],[167,214],[214,231],[],[33],[],[236,127],[230,221,59],[232,167],[231,127],[],[236,127],[221,167],[231,235]]),
([w0,w1,w2,w13,w3,w61,w46,w136],[[210,211],[212,214,242],[245,218,219],[215,264],[217,233,108],[215,236,108],[247,264],[222,239],[224,108],[224,108],[227,108],[227,108],[222,108],[218,219,214,242],[108,169,275],[214,260],[214,236,169],[],[],[127],[218,236],[127,221],[232,233],[108,236,275],[235,127],[],[108,59],[235,127]]),
([w0,w1,w2,w3,w185,w10,w46,w136],[[210,211],[212,69],[215,216],[247,69],[217,69],[215,220],[247,69],[222,239],[224,225],[222,4,108],[224,226],[227,236,228],[222,252],[230,128],[],[69,214],[214,231],[],[69],[232,233],[234,128],[230,235],[218,44],[69],[132],[218,236],[250,221],[231,235]]),
([w0,w1,w2,w59,w3,w61,w10,w136],[[210,211],[212,214,242],[215,236,108],[215,237,234],[217,228,108],[217,218,219],[247,258],[222,239],[244,108],[224,108],[227,108],[224,108],[222,108],[214,236,71],[108,237],[214,258],[42,218],[],[],[42],[218,236],[235,13],[234,108],[108,42,275],[235,13],[],[108,59],[221,13]]),
([w0,w1,w2,w3,w10,w187,w46,w136],[[210,211],[212,71],[215,216],[217,71],[247,71],[215,220],[247,71],[222,239],[224,225],[224,240],[222,4,108],[227,236,47],[222,258],[230,214,71],[71,214],[],[214,231],[],[232,260],[44,237,252],[234,236,258],[230,235],[71],[218,236],[221,44],[71],[133],[231,235]]),
([w0,w1,w209,w13,w3,w10,w46,w118],[[210,211],[212,213,214],[245,62,55],[215,232,89],[217,233,55],[215,220],[215,221,89],[223,249],[224,55,252],[224,232,55],[224,233,55],[227,236,228],[224,221,89],[55,214,44],[229,253],[213,233,89],[229,236,228],[214,253],[],[],[236,90],[55,89,275],[89],[55,228,90],[232,235],[236,90],[221,89],[236,235]]),
([w0,w1,w2,w13,w3,w10,w46,w210],[[210,211],[212,213,214],[245,143,55],[215,232,19],[217,233,55],[215,220],[19],[222,223],[224,46,252],[224,232,55],[224,233,145],[227,236,228],[224,221,4],[55,214,252],[229,232,143],[213,233,19],[229,231],[214,221,59],[],[],[236,90],[19],[59],[55,228,90],[19],[236,90],[221,59],[236,235]]),
([w148,w0,w1,w2,w3,w10,w46,w184],[[],[224,4,144],[55,252,275],[],[],[236,90],[],[210,211],[212,213,214],[215,216],[217,219,233],[215,220],[215,221,19],[222,223],[224,225],[224,240],[227,236,228],[224,252],[229,234,143],[213,219,233],[229,231],[242,252],[232,233],[234,55],[19],[219,236],[221,219,233],[236,235]]),
([w0,w251,w2,w13,w3,w10,w46,w118],[[210,238],[62,213,247],[245,62],[245,62],[246,62],[247,220],[247,62],[222,223],[224,4],[224,4],[224,4],[227,4],[224,4],[62,214],[229,62],[213,62],[229,231],[214,62],[],[],[236,7,251],[4,46,253],[11],[4,228,257],[232,235],[236,257],[221,4],[236,235]]),
([w0,w1,w252,w13,w3,w10,w46,w118],[[210,238],[62,213,247],[245,62],[245,62],[246,62],[247,220],[247,62],[222,223],[224,253,251],[224,256],[224,256],[227,236,228],[224,221,187],[62,214],[229,62],[213,62],[229,231],[214,62],[],[],[236,251,188],[187,253,275],[11],[261,236,228],[232,235],[236,261],[221,187],[236,235]]),
([w0,w1,w2,w3,w181,w10,w46,w184],[[210,238],[143,213,247],[245,216],[],[246,143],[247,220],[245,143],[222,223],[224,256],[143,46],[224,233,250],[227,236,228],[224,253],[229,230],[143,213,275],[213,143],[229,231],[242,143],[99],[232,233],[261,236,228],[142],[143,59],[143,144,275],[99],[236,261],[221,233,250],[236,235]]),
([w0,w1,w2,w13,w3,w253,w10,w118],[[210,238],[241,62],[245,62],[215,62],[247,220],[217,62],[215,62],[222,223],[224,12],[224,12],[227,12],[224,12],[224,12],[62,214],[229,62],[229,231],[213,62],[214,62],[],[236,12],[],[253,221,275],[12,236,228],[11],[232,235],[236,12],[236,235],[221,233,11]]),
([w0,w1,w2,w13,w3,w10,w46,w254],[[210,211],[212,213,214],[245,253],[215,253],[217,233,55],[215,220],[215,221,4],[222,223],[224,4],[224,4],[224,4],[227,4],[29],[55,214,252],[229,253],[213,233,29],[229,231],[242,221,59],[],[],[236,90],[29],[4],[4,228,90],[29],[236,90],[221,4],[236,235]]),
([w0,w1,w2,w3,w39,w10,w46,w184],[[210,211],[212,213,214],[215,234,232],[211,254],[217,219,233],[215,220],[215,252],[222,223],[224,225],[],[224,240],[144,224,228],[224,144],[229,252],[223,143,144],[213,219,233],[229,231],[242,252],[173],[232,233],[234,144],[111],[144,59],[236,144],[173],[219,236],[144],[236,235]]),
([w1,w2,w255,w13,w3,w10,w46,w118],[[222,223],[211,62],[224,55,251],[224,232,55],[224,233,55],[227,236,228],[224,221,189],[212,62],[62,55,275],[229,62],[213,62],[229,231],[242,62],[245,62],[215,62],[217,62],[215,62],[215,62],[],[],[236,90],[55,189,275],[11],[55,228,90],[232,235],[236,90],[221,189],[236,235]]),
([w0,w1,w2,w13,w3,w10,w46,w256],[[210,211],[212,62],[245,62],[215,62],[217,62],[215,220],[215,62],[222,223],[224,46,251],[224,232,55],[224,233,145],[227,236,228],[224,221,4],[62,214],[229,62],[213,62],[229,231],[33],[],[],[236,90],[33],[59],[55,228,90],[33],[236,90],[221,59],[236,235]]),
([w0,w1,w33,w3,w182,w10,w46,w118],[[210,211],[62,215,275],[215,62],[212,62],[217,62],[215,220],[215,62],[224,239],[224,232,55],[223,249],[224,233,55],[227,236,228],[224,221,182],[],[],[],[214,236],[214,62],[62],[232,233],[55,228,90],[232,235],[62],[229,236,228],[242,253],[236,90],[221,182],[236,235]]),
([w0,w1,w33,w2,w3,w10,w46,w184],[[210,211],[143,215,275],[212,143],[215,143],[217,143],[215,220],[215,143],[224,143,144],[222,223],[224,232,55],[224,233,250],[227,236,228],[224,253],[],[],[],[236,90],[],[229,230],[213,143],[229,231],[242,143],[232,233],[55,228,90],[33],[236,90],[221,233,250],[236,235]]),
([w0,w1,w2,w3,w182,w10,w46,w184],[[210,211],[212,214,252],[215,216],[212,253],[217,219,233],[215,220],[215,252],[222,239],[224,225],[249,4,144],[224,240],[227,236,228],[224,252],[230,252],[],[37,233],[214,231],[252,214,221],[37],[232,233],[234,236,228],[37],[37,233],[236,228,144,90],[37],[219,236],[221,219,233],[236,235]]),
([w0,w1,w2,w13,w59,w182,w10,w46,w118],[[210],[212],[245],[215],[212],[217],[215],[215],[222],[224],[244],[249],[224],[227],[224],[90],[214],[],[214,233],[214],[214],[234,44],[],[],[234],[234],[232,12],[232],[],[232],[233,42],[228,41],[221,127],[228,275],[221],[235]]),
([w0,w1,w2,w13,w3,w182,w61,w46,w118],[[210],[212],[245],[215],[212],[217],[215],[215],[222],[224],[224],[249],[227],[227],[224],[55],[272],[],[214],[214],[214],[],[],[219,140],[219],[219],[37],[232],[236,275],[232],[233,140],[236,12],[221,127],[],[233,275],[236]]),
([w257,w0,w1,w2,w3,w10,w46,w118],[[],[210,4,12],[62,253,275],[62],[62],[220,1,12],[174,46,253],[210,270],[212,62],[245,216],[246,62],[220,241],[212,62],[222,239],[224,225],[224,240],[227,236,228],[224,221,174],[230,214,62],[62,214],[214,231],[214,62],[232,233],[234,236,228],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w3,w182,w10,w46,w250],[[210,211],[212,214,44],[215,216],[212,253],[217,219,233],[215,220],[212,253],[222,239],[224,225],[249,46,44],[224,240],[227,236,228],[249,252],[230,252],[],[44,219,233],[214,231],[],[37],[232,233],[234,236,228],[37],[44,219,233],[44,228,47],[],[219,236],[221,44],[235,44]]),
([w0,w2,w13,w3,w258,w10,w46,w118],[[212,213,214],[245,55,251],[215,253],[210,211],[217,233,55],[215,236,12],[215,221,111],[55,214,252],[229,253],[222,223],[213,233,27],[229,236,228],[214,253],[],[224,12],[],[236,12],[111,55,275],[224,12],[12],[12,236,228],[232,235],[224,12],[227,12],[224,12],[236,12],[221,111],[236,235]]),
([w0,w1,w2,w13,w3,w10,w46,w259],[[210,211],[212,213,214],[245,55,251],[215,253],[217,233,55],[215,220],[215,253],[222,223],[224,12],[224,12],[224,12],[227,12],[224,12],[55,214,252],[229,253],[213,233,42],[229,231],[214,221,59],[],[],[236,12],[42],[12],[12,236,228],[42],[236,12],[221,59],[42]]),
([w0,w1,w2,w183,w3,w10,w46,w184],[[210,211],[212,213,214],[247,143,144],[215,234,232],[217,219,233],[215,236,144],[215,252],[222,223],[144,224,275],[224,144],[224,144],[227,144],[224,144],[214,252],[229,252],[213,219,233],[229,236,228],[242,221,127],[],[],[],[],[232,233],[234,144],[42],[219,236],[144],[236,235]]),
([w0,w1,w2,w3,w260,w10,w46,w118],[[210,211],[212,214,44],[215,216],[247,253],[217,218,219],[215,220],[215,221,44],[222,239],[224,225],[222,12],[224,240],[227,12],[224,12],[230,12],[],[44,218,219],[214,231],[214,44],[12,237],[232,233],[234,12],[234,235],[44,218,219],[12,236],[44,221,46],[218,236],[219,221],[236,235]]),
([w261,w0,w1,w2,w13,w3,w10,w46],[[],[224,221,4],[242,253],[19],[19],[221,233,19],[236,235],[210,211],[212,213,214],[245,143,19],[215,232,19],[217,253],[215,220],[222,223],[224,46,252],[224,256],[224,256],[227,236,228],[213,214,143,252],[229,232,143],[213,233,19],[229,231],[],[],[236,252],[19],[261,236,228],[236,261]]),
([w0,w262,w1,w2,w13,w3,w10,w46],[[215,221,4],[211,224,4],[212,213,214],[245,253],[215,253],[217,253],[215,220],[],[239,253],[29],[29],[221,4],[235,4],[223,249],[224,4],[224,4],[224,4],[227,4],[253,213,214],[229,253],[213,233,29],[229,231],[],[],[236,144,7],[4],[4,228,255],[236,233,144]]),
([w0,w1,w2,w13,w59,w10,w46,w184],[[210,211],[212,213,214],[245,261],[215,255],[217,233,90],[215,255],[215,261],[222,223],[224,234,90],[244,232,111],[224,233,90],[227,255],[224,255],[90,234],[229,232,143],[213,233,42],[229,228,90],[242,221,127],[42],[],[234,90],[],[232,233],[],[42],[90,228,275],[221,127],[235,127]]),
([w0,w1,w2,w13,w3,w61,w46,w184],[[210,211],[212,213,214],[245,261],[215,255],[217,233,144],[215,236,144],[215,261],[222,223],[224,144],[224,144],[227,144],[227,144],[224,144],[55,219],[229,274],[214,233,275],[229,236,144],[242,221,127],[],[127],[219,236],[],[232,233],[144,236,275],[0],[],[144,59],[236,235]]),
([w261,w0,w1,w2,w3,w10,w46],[[],[224,46,221,252],[242,143,252,275],[19],[19,219],[13,236],[210,211,143,46],[212,143,213,214],[215,216,143,19],[19,219],[13,220],[222,223,252],[224,225,46,59],[19,250],[13,236],[229,230,143,59],[19,233],[13,228],[19,233],[13,228],[19,219]]),
([w0,w262,w1,w2,w3,w10,w46],[[4,221],[4,224],[212,253,213,214],[4,234],[29,219],[7,220],[],[4,214,275],[29],[4,221],[4,235],[4,224],[4,224],[4,224],[4,227],[4,230],[29,233],[7,228],[4,232],[4,234],[7,236]]),
([w0,w1,w2,w13,w59,w61,w118],[[12,210],[212,213,214,258,261],[245,261,237,219],[12,236],[12,228],[42,221],[12,222],[12,224],[12,244],[12,227],[12,224],[213,219,237,214,55,275],[12,236],[12,214,275],[42,214,275],[41],[41],[42,219,275],[42],[12,236],[12,59,275]]),
([w0,w1,w2,w13,w3,w187,w46,w118],[[210,211],[212,214,261],[245,218,219],[215,232,265],[247,260],[215,220],[215,221,133],[222,239],[224,240],[224,12],[222,12],[227,12],[224,12],[218,219,214,55],[12,169,275],[],[214,231],[214,260],[],[218,219,233,190],[218,236],[219,221,275],[233,260],[190,12,275],[232,235],[133],[133,59,260],[236,235]]),
([w0,w1,w2,w13,w3,w46,w188],[[12,210],[212,213,214,260,261],[245,261,218,219],[12,215,275],[12,236],[59,215,275],[12,222],[12,224],[12,224],[12,227],[12,224],[213,219,218,214,55,275],[12,213,275],[12,236],[59,233],[],[12,236],[59,233],[12,236,275],[12,232],[0]]),
([w263,w0,w1,w2,w3,w10,w46,w118],[[],[222,4,12],[69,229],[69],[218,11,55],[69],[235,2,46],[210,254],[212,69],[245,216],[246,69],[247,220],[247,69],[222,223],[224,225],[224,226],[227,236,228],[224,221,191],[229,230],[69,214],[229,231],[214,69],[232,233],[234,38],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w3,w264,w10,w46,w118],[[210,211],[212,213,214],[215,216],[217,3,55],[217,218,55],[215,220],[215,221,44],[222,223],[224,225],[224,4,12],[224,218,55],[227,236,228],[224,221,44],[229,230],[44,213,214],[213,44],[229,231],[214,44],[232,55],[232,233],[234,55],[234,235],[],[236,38],[44,221,46],[218,236],[221,44],[236,235]]),
([w0,w1,w2,w59,w3,w10,w187,w118],[[210,211],[212,214,261],[215,220],[215,237,234],[217,218,219],[247,260],[215,221,109],[222,239],[244,12],[224,12],[224,240],[222,12],[224,12],[214,231],[12,237],[134,218,55],[],[214,258],[],[218,236],[12,236],[236,235],[12,192,275],[12,237],[234,235],[134],[219,221],[192,59,258]]),
([w0,w1,w2,w59,w3,w10,w188],[[12,210],[212,213,214,258,261],[12,236],[12,234],[42,219],[59,109],[12,222],[12,244],[12,224],[12,224],[12,224],[12,236],[12,237],[42,218],[59,228],[],[12,236],[42],[12,42,275],[12,237],[59,221]]),
([w0,w1,w2,w3,w10,w186,w46,w188],[[210,238],[212,149],[245,216],[217,149],[],[217,220],[217,149],[222,223],[224,225],[224,12],[210,12],[227,12],[224,12],[229,230],[213,149],[214,149],[229,231],[214,149],[232,12],[234,12],[234,12],[234,235],[149,13],[218,236],[219,221],[149,12],[149,0],[172]]),
([w0,w1,w2,w3,w10,w187,w46,w188],[[210,211],[212,214,251],[215,216],[217,218,219],[247,260],[215,220],[215,221,109],[222,239],[224,225],[224,240],[222,12],[227,12],[224,12],[230,12],[72,218],[],[214,231],[214,221,44],[232,12],[12,237],[234,12],[234,235],[72,218,219],[218,236],[219,221],[133],[133],[133]]),
([w265,w0,w1,w2,w3,w10,w46,w118],[[],[222,4,12],[71,12,260],[216,5,252],[71],[71],[260,221,46],[210,260],[241,71],[216,241],[246,71],[247,220],[247,71],[222,239],[224,225],[224,240],[227,236,193],[224,221,194],[230,214,71],[71,214],[214,231],[214,71],[232,260],[234,260],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w266,w3,w10,w46,w118],[[210,211],[212,213,214],[215,3,252],[215,237,252],[217,218,219],[215,220],[215,221,195],[222,239],[224,12],[224,12],[224,240],[227,12],[224,12],[12],[229,237,12],[213,218,219],[229,231],[214,252],[],[195,218],[12,236],[195,46,252],[233,195],[12,237,236],[235,195],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w3,w10,w187,w46,w267],[[210,211],[212,214,44],[215,216],[217,218,219],[247,260],[215,220],[247,265],[222,239],[224,225],[224,240],[222,108,46],[227,236,47],[222,258],[230,260],[44,218,219],[],[214,231],[],[232,260],[44,237,260],[234,236,258],[235,44],[44,218,219],[218,236],[221,44],[133],[],[133]]),
([w268,w0,w1,w2,w3,w10,w46],[[],[109,221],[109,242,275],[109,235],[24,218],[24],[210,211,149,46],[213,247,149,215,214],[215,216,261],[24,219],[109,236],[222,223,149,196],[224,225,196],[24,250],[109,13],[229,230,149,196],[24,218],[109,236],[24,232,275],[109,236],[24,218]]),
([w0,w269,w1,w2,w3,w10,w46],[[4,221],[4,224],[212,213,214,258,251],[4,234],[31,219],[12,236],[],[4,214,275],[4,234],[4,221],[31],[4,224],[4,224],[4,224],[4,227],[4,237],[31,218],[12,236],[4,232],[4,237],[12,236]])]
noncomputable def b20_D7 : List StD := [
([w0,w1,w189,w3,w10,w46,w136],[[210,211],[215,48],[215,48],[217,48],[215,220],[212,48],[48],[224,4],[224,226],[227,4],[222,223],[],[233,214,242],[214,231],[4],[233,253],[4,228,252],[229,230],[218,236],[213,250],[229,231]]),
([w0,w1,w270,w2,w3,w10,w46],[[210,211],[46],[212,143],[215,216],[217,143],[215,220],[224,144],[222,223],[224,225],[224,240],[227,144],[242,143],[142],[144],[236,235],[229,230],[213,143],[229,231],[232,233],[234,144],[219,236]]),
([w164,w1,w2,w144,w10,w46,w118],[[66],[212,213,66],[76],[217,218,219],[215,220],[215,221,154],[222,223],[224,225],[224,226],[244,154],[224,154],[76],[213,66],[229,231],[242,66],[233,237,55],[234,236,228],[234,235],[218,236],[219,221],[236,235]]),
([w164,w1,w2,w145,w3,w46,w118],[[66],[212,213,66],[217,218,219],[66],[215,220],[215,221,155],[222,223],[224,226],[224,225],[244,155],[224,155],[213,66],[229,66],[229,231],[242,66],[233,55],[218,236],[219,221],[234,55],[234,235],[236,235]]),
([w0,w1,w2,w144,w166,w46,w118],[[210,211],[212,146],[76],[217,146],[215,220],[215,146],[222,223],[224,225],[224,226],[227,154],[224,154],[76],[213,146],[229,231],[242,146],[233,237,232],[234,236,228],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w144,w167,w10,w118],[[210,211],[212,147],[76],[215,220],[217,147],[215,147],[222,223],[224,225],[244,154],[224,226],[224,154],[76],[229,231],[213,147],[242,147],[234,236,228],[233,237,55],[234,235],[218,236],[236,235],[219,221]]),
([w0,w1,w2,w271,w3,w46,w118],[[210,211],[212,146],[217,146],[215,146],[215,220],[215,146],[222,223],[224,226],[224,225],[227,155],[224,155],[213,146],[229,146],[229,231],[242,146],[233,55],[218,236],[219,221],[234,55],[234,235],[236,235]]),
([w0,w1,w2,w145,w3,w167,w118],[[210,211],[212,147],[217,147],[215,147],[215,220],[215,147],[222,223],[224,226],[224,225],[244,155],[224,155],[213,147],[229,147],[229,231],[242,147],[233,55],[218,236],[219,221],[234,55],[234,235],[236,235]]),
([w0,w1,w209,w3,w10,w46,w118],[[210,211],[212,62],[215,216],[217,62],[215,220],[215,62],[223,249],[224,225],[224,240],[227,236,228],[224,221,44],[62],[62],[229,44],[214,44],[232,233],[234,55],[234,235],[219,236],[219,221],[236,235]]),
([w0,w1,w144,w182,w10,w46,w118],[[210,211],[215,216],[212,62],[217,62],[215,220],[215,62],[224,225],[223,249],[224,240],[227,236,228],[224,221,44],[62],[232,233],[234,236,228],[234,235],[62],[229,44],[242,44],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w144,w10,w46,w184],[[210,211],[212,143],[215,216],[217,143],[215,220],[215,143],[222,223],[224,225],[224,240],[227,236,228],[224,252],[229,230],[213,143],[229,231],[242,143],[232,233],[234,236,228],[142],[219,236],[221,150],[236,235]]),
([w0,w1,w2,w144,w272,w46,w118],[[210,211],[212,146],[215,146],[217,146],[215,220],[215,146],[222,223],[224,225],[224,226],[227,154],[224,154],[229,146],[213,146],[229,231],[242,146],[233,237,232],[234,236,228],[234,235],[218,236],[219,221],[236,235]]),
([w0,w1,w2,w144,w273,w10,w118],[[210,211],[212,147],[215,147],[215,220],[217,147],[215,147],[222,223],[224,225],[244,154],[224,226],[224,154],[229,147],[229,231],[213,147],[242,147],[234,236,228],[233,256],[234,235],[218,236],[236,235],[219,221]]),
([w0,w1,w144,w209,w10,w46,w118],[[210,211],[215,216],[212,62],[217,62],[215,220],[215,62],[224,225],[223,249],[224,240],[227,236,228],[224,221,44],[62],[232,233],[234,236,228],[234,235],[62],[229,44],[242,44],[219,236],[219,221],[236,235]]),
([w0,w1,w2,w144,w10,w46,w274],[[210,211],[212,143],[215,216],[217,143],[215,220],[215,143],[222,223],[224,225],[224,240],[227,236,228],[224,252],[229,230],[213,143],[229,231],[242,143],[232,233],[234,236,228],[142],[219,236],[221,150],[236,235]]),
([w0,w1,w144,w10,w187,w46,w118],[[210,211],[215,216],[217,71],[241,71],[215,220],[215,71],[224,225],[224,240],[222,223],[227,236,47],[224,221,44],[232,261],[229,44],[234,261],[234,235],[71],[218,236],[219,221],[71],[242,44],[236,235]]),
([w0,w1,w2,w144,w10,w46,w188],[[210,211],[212,149],[215,216],[217,149],[215,220],[215,149],[222,223],[224,225],[224,240],[227,236,150],[224,251],[229,230],[213,149],[229,231],[242,149],[232,261],[234,261],[234,235],[218,236],[219,221],[172]]),
([w0,w1,w145,w3,w182,w46,w118],[[210,211],[217,62],[215,216],[212,62],[215,220],[215,62],[224,240],[224,225],[223,249],[227,236,228],[224,221,44],[232,233],[62],[219,236],[219,221],[62],[234,55],[234,235],[229,44],[242,44],[236,235]]),
([w0,w1,w2,w145,w3,w46,w184],[[210,211],[212,143],[78],[215,216],[215,220],[215,143],[222,223],[224,240],[224,225],[227,236,228],[224,252],[78],[229,230],[229,231],[242,143],[232,233],[219,236],[221,152],[234,55],[142],[236,235]]),
([w0,w1,w145,w3,w187,w46,w118],[[210,211],[217,71],[215,216],[241,71],[215,220],[215,71],[224,240],[224,225],[222,223],[227,236,47],[224,221,44],[232,55],[71],[218,236],[219,221],[229,44],[234,55],[234,235],[71],[242,44],[236,235]]),
([w0,w1,w2,w145,w3,w46,w188],[[210,211],[212,149],[78],[215,216],[215,220],[215,149],[222,223],[224,240],[224,225],[227,236,90],[224,251],[78],[229,230],[229,231],[242,149],[232,55],[218,236],[219,221],[234,55],[234,235],[172]]),
([w0,w1,w209,w145,w3,w46,w118],[[210,211],[212,62],[217,62],[215,216],[215,220],[215,62],[223,249],[224,240],[224,225],[227,236,228],[224,221,44],[62],[62],[229,44],[242,44],[232,233],[219,236],[219,221],[234,55],[234,235],[236,235]]),
([w0,w1,w2,w145,w3,w46,w274],[[210,211],[212,143],[217,143],[215,216],[215,220],[215,143],[222,223],[224,240],[224,225],[227,236,228],[224,252],[213,143],[229,230],[229,231],[242,143],[232,233],[219,236],[163],[234,55],[163],[236,235]]),
([w0,w1,w145,w216,w3,w46,w118],[[210,211],[217,71],[241,71],[215,216],[215,220],[215,71],[224,240],[222,223],[224,225],[227,236,47],[224,221,44],[71],[232,55],[218,236],[219,221],[229,44],[71],[242,44],[234,55],[234,235],[236,235]]),
([w0,w1,w2,w145,w3,w46,w275],[[210,211],[212,149],[217,149],[215,216],[215,220],[215,149],[222,223],[224,240],[224,225],[227,236,90],[224,251],[213,149],[229,230],[229,231],[242,149],[232,55],[218,236],[164],[234,55],[234,235],[164]]),
([w0,w1,w2,w125,w3,w10,w184],[[210,211],[212,143],[74],[215,216],[217,143],[215,143],[222,223],[227,144],[224,225],[224,240],[224,144],[74],[229,230],[213,143],[242,143],[234,144],[219,236],[236,235],[232,233],[142],[144]]),
([w0,w1,w2,w276,w3,w10,w46],[[210,211],[212,143],[74],[215,216],[217,143],[215,220],[222,223],[224,221,4],[224,225],[224,240],[227,236,228],[74],[229,230],[213,143],[229,231],[142],[221,219,233],[236,235],[232,233],[234,236,228],[219,236]]),
([w0,w1,w209,w3,w10,w46,w210],[[210,211],[212,213,214],[215,216],[217,219,233],[215,220],[89],[223,249],[224,225],[224,240],[227,236,228],[224,252],[229,252],[213,219,233],[229,236,228],[89],[232,233],[234,55],[89],[219,236],[219,221],[236,235]]),
([w0,w1,w209,w3,w10,w46,w136],[[210,211],[212,62],[215,216],[217,62],[215,220],[212,62],[249,239],[224,225],[224,240],[227,236,228],[222,252],[62],[62],[214,44],[89],[232,233],[234,236,228],[230,235],[219,236],[221,44],[231,235]]),
([w0,w1,w214,w209,w10,w46,w118],[[210,211],[215,216],[212,62],[217,62],[215,220],[215,62],[224,225],[249,252],[224,240],[227,236,228],[224,221,44],[],[62],[234,236,228],[234,252],[62],[229,44],[44,213,275],[219,236],[219,221],[236,235]]),
([w0,w1,w209,w3,w10,w46,w277],[[210,211],[212,214,242],[215,216],[217,219,233],[215,220],[212,253],[249,239],[224,225],[224,240],[227,236,228],[249,252],[44,252,275],[44,219,242],[214,44],[],[232,233],[234,236,228],[235,44],[219,236],[221,44],[235,44]]),
([w4,w0,w1,w2,w13,w46,w188],[[],[224,12],[229,232,197],[19],[220,12],[232,233],[210,12],[212,213,214],[245,216],[215,220],[215,261],[222,223],[224,240],[227,12],[224,12],[213,219,218,214],[229,231],[214,233,59],[218,236],[219,233,59],[19]]),
([w0,w178,w1,w154,w3,w10,w46],[[211,125],[211,125],[241,125],[215,216],[217,125],[215,220],[],[239,221],[225,235],[213,240],[235,262],[223,176],[225,222,249],[240,176],[222,228,236,249],[176,252,275],[125],[214,176],[232,271],[234,236,228],[219,236]]),
([w0,w1,w214,w3,w10,w46,w136],[[210,211],[215,62],[215,62],[217,62],[215,220],[212,62],[224,239],[224,252],[224,240],[227,236,228],[222,252],[],[62],[214,236,228],[252,213,214],[233,104],[252,236,228],[229,252],[219,236],[213,219,233],[229,231]]),
([w0,w1,w214,w10,w46,w136],[[62,211],[62,215],[62,215],[62,215],[62,212],[224,225,252],[104,240],[227,252,236,228],[222,252,213,275],[62],[234,252,236,228],[230,252,213,275],[104,219],[104,233],[229,231,47]]),
([w0,w1,w154,w13,w3,w46,w136],[[210,211],[78],[246,62],[215,62],[215,220],[212,62],[239,243],[224,240],[224,232,264],[227,236,228],[222,271],[62],[233,104],[214,104],[78],[],[219,236],[253,213,219],[264,236,228],[235,253],[231,235]]),
([w0,w1,w154,w3,w180,w46,w136],[[210,211],[175],[215,216],[217,130],[215,220],[212,130],[226,243],[224,225],[224,240],[227,236,228],[222,213,175],[233,104],[130],[218,104],[78],[232,219,175],[234,236,228],[230,235],[219,236],[],[231,235]]),
([w0,w1,w2,w214,w10,w46,w278],[[210,211],[212,143],[215,216],[217,143],[215,220],[215,143],[222,213,143],[224,225],[224,240],[227,236,228],[224,252],[230,252],[213,143],[229,231],[143,198,275],[143],[234,236,228],[],[219,236],[221,219,233],[235,236,228]]),
([w0,w1,w2,w154,w13,w59,w46,w118],[[210],[212],[241],[246],[215],[215],[215],[222],[243],[224],[244],[227],[224],[],[213,219],[213,232],[213,90],[264],[237,233],[233],[228,12],[221],[219],[219],[219],[],[232],[235]]),
([w0,w1,w216,w3,w10,w46,w136],[[210,211],[241,71],[215,216],[217,71],[215,220],[247,71],[222,239],[224,225],[224,240],[227,108],[222,108],[108,237],[71],[71],[108],[232,108],[234,108],[230,235],[218,236],[221,44],[231,235]]),
([w0,w1,w216,w3,w10,w46,w279],[[210,211],[241,214,242],[215,216],[217,218,219],[215,220],[247,264],[222,239],[224,225],[224,240],[227,108],[222,108],[108,237],[44,218,219],[214,44],[],[232,108],[234,108],[235,44],[218,236],[221,44],[235,44]]),
([w164,w49,w1,w2,w13,w46,w118],[[27],[210,211],[241,213,214],[246,237,219],[215,220],[215,221,199],[224,27],[213,266],[216,55],[236,233,12],[221,199],[222,223],[224,240],[244,27],[224,27],[55,219],[229,231],[214,264],[219,236],[219,55],[236,235]]),
([w49,w0,w1,w2,w13,w167,w118],[[],[224,27],[213,266],[55,237,219],[236,233,12],[221,199],[210,211],[241,213,214],[246,237,219],[215,220],[215,221,199],[222,223],[224,240],[244,27],[224,27],[55,219],[229,231],[214,264],[219,236],[219,55],[236,235]]),
([w49,w177,w1,w2,w13,w3,w46],[[14],[224,238],[212,214,104],[62],[232,233],[247,236],[222,211],[14],[246,253],[215,232,200],[215,231],[222,239],[224,240],[224,232,258],[227,236,228],[62,214],[62,214],[214,231],[],[219,236],[236,228,232,258]]),
([w0,w1,w2,w59,w223,w10,w118],[[210,238],[241,213,214],[215,220],[131],[217,218,255],[215,221,201],[222,223],[244,12],[224,12],[224,226],[224,12],[229,231],[229,237,234],[213,218,202],[214,264],[202],[218,236],[236,235],[12],[234,235],[250,221]]),
([w0,w1,w2,w280,w3,w10,w46],[[210,211],[212,213,214],[215,252],[215,216],[217,219,233],[215,220],[222,223],[224,144],[224,225],[224,226],[227,144],[46],[229,230],[213,219,233],[229,231],[111],[144],[236,235],[232,233],[234,144],[219,236]]),
([w0,w1,w2,w281,w3,w46,w118],[[210,211],[212,146],[217,146],[215,216],[215,220],[215,146],[222,223],[224,226],[224,225],[227,155],[224,155],[213,146],[229,230],[229,231],[242,146],[232,233],[218,236],[219,221],[234,55],[234,235],[236,235]]),
([w164,w177,w1,w2,w3,w10,w46],[[67],[66],[212,214,242],[66],[258,219,218],[247,220],[222,67],[67],[216,235],[250,221],[231,235],[222,239],[224,225],[224,226],[244,67],[66,214],[66,214],[214,231],[233,258],[234,59],[218,236]]),
([w164,w1,w2,w281,w3,w46,w118],[[210,211],[212,256],[217,218,219],[215,237,234],[215,220],[215,221,155],[222,223],[224,226],[224,225],[244,155],[224,155],[213,218,219],[229,237,234],[229,231],[242,252],[233,55],[218,236],[219,221],[234,55],[234,235],[236,235]]),
([w219,w164,w1,w2,w13,w46,w118],[[],[224,27],[213,266],[55,237,219],[236,233,12],[221,199],[210,211],[241,213,214],[246,237,219],[215,220],[215,221,199],[222,223],[224,240],[244,27],[224,27],[55,219],[229,231],[214,264],[219,236],[219,55],[236,235]]),
([w282,w164,w1,w2,w3,w10,w46],[[],[222,67],[67],[235,237,59],[250,221],[231,235],[210,238],[212,214,242],[245,237,234],[258,219,218],[247,220],[222,239],[224,225],[224,226],[244,67],[59,237],[218,219,214,242],[214,231],[233,258],[234,59],[218,236]]),
([w164,w1,w2,w13,w10,w46,w136],[[210,211],[212,214,242],[245,237,234],[217,264],[215,220],[247,258],[222,239],[224,225],[224,115],[244,115],[222,115],[237,234,214,242],[115,233],[214,231],[],[],[234,236],[59,221],[236,233,108],[221,59],[231,235]]),
([w164,w1,w2,w13,w182,w10,w46,w118],[[210],[212],[245],[212],[217],[215],[215],[222],[224],[243],[224],[244],[224],[55],[],[214,233],[214],[214],[],[],[234],[234],[140],[236,228],[221,59],[236],[221],[236]]),
([w164,w1,w2,w13,w10,w46,w184],[[210,211],[212,213,214],[245,256],[217,233,55],[215,220],[215,256],[222,223],[224,225],[224,111],[244,111],[224,111],[55,234],[213,233,203],[229,231],[242,221,59],[],[234,236],[],[236,233,144],[111],[236,235]]),
([w0,w1,w165,w13,w10,w46,w184],[[210,211],[212,143],[245,143],[217,143],[215,220],[215,143],[222,223],[224,225],[224,203],[244,203],[224,203],[143,214],[213,143],[229,231],[242,143],[],[234,236],[],[236,233,144],[111],[236,235]]),
([w177,w0,w1,w2,w3,w166,w46],[[],[222,67],[67],[235,237,232],[250,221],[231,235],[210,238],[212,146],[245,146],[146,219,258],[247,220],[222,239],[224,225],[224,226],[227,67],[146,214],[146,214],[214,231],[233,237,232],[234,59],[218,236]]),
([w177,w0,w1,w2,w3,w167,w10],[[],[222,67],[67],[235,237,59],[231,235],[250,221],[210,238],[212,147],[245,147],[247,220],[147,219,258],[222,239],[224,225],[244,67],[224,226],[147,214],[214,231],[147,214],[234,59],[233,258],[218,236]]),
([w0,w1,w2,w13,w167,w10,w136],[[210,211],[212,214,242],[245,237,234],[215,220],[217,264],[247,258],[222,239],[224,225],[244,115],[224,115],[222,115],[237,234,214,242],[214,231],[115,233],[],[234,236],[],[59,221],[236,233,108],[231,235],[221,59]]),
([w0,w1,w2,w13,w233,w10,w46],[[210,211],[212,214,242],[245,237,234],[247,232,167],[217,253],[215,220],[222,239],[224,225],[222,115],[224,115],[244,115],[230,214,242],[115],[115,233],[214,231],[167,59],[],[234,236],[232,167],[231,235],[236,233,108]]),
([w0,w1,w2,w13,w167,w182,w10,w118],[[210],[212],[245],[215],[212],[217],[215],[222],[224],[244],[243],[224],[224],[55],[214],[],[214,233],[214],[234],[],[],[234],[236,228],[236],[236],[140],[221,59],[221]]),
([w0,w1,w2,w13,w167,w10,w184],[[210,211],[212,213,214],[245,256],[215,220],[217,233,55],[215,256],[222,223],[224,225],[244,203],[224,203],[224,203],[55,234],[229,231],[213,233,203],[242,221,59],[234,236],[],[],[236,233,144],[236,235],[111]]),
([w0,w53,w1,w8,w13,w46,w136],[[217,166],[211,166],[215,166],[245,166],[215,220],[247,166],[],[239,166],[4,59],[4,233],[213,233,59],[224,239],[224,226],[227,4],[4,224],[33],[214,231],[],[236,237,226],[250,213,204],[229,231]]),
([w0,w178,w1,w8,w13,w10,w46],[[247,213,4],[211,222,4],[215,214,223],[245,237,205],[217,205],[215,220],[],[239,205],[4,253,275],[213,4],[229,4],[222,223],[4,222],[4,222],[4,249],[205,214],[232,205],[214,231],[],[236,237,230],[236,233,108]]),
([w0,w1,w8,w13,w10,w46,w250],[[210,211],[215,143],[245,143],[217,143],[215,220],[212,143],[224,239],[224,230,252],[224,233,204],[227,236,228],[249,213,4],[182],[232,143],[214,231],[],[],[236,181],[],[236,181],[213,59],[229,59]]),
([w0,w1,w8,w13,w61,w46,w136],[[210,211],[215,169],[245,169],[217,169],[215,169],[247,169],[224,239],[224,108],[227,108],[227,108],[222,108],[33],[214,169],[214,169],[],[181],[218,236],[230,213,181],[],[108,59],[229,181]]),
([w0,w1,w8,w13,w187,w46,w118],[[210,211],[215,169],[245,169],[247,169],[215,220],[215,169],[224,239],[224,240],[222,12],[227,12],[224,12],[183],[],[214,231],[214,169],[213,219,237,206],[218,236],[219,272],[169],[183,59,260],[236,235]]),
([w0,w1,w8,w2,w13,w46,w188],[[210,211],[215,197],[212,197],[245,197],[215,220],[215,197],[224,12],[222,12],[224,240],[227,12],[224,12],[],[33],[231,12],[232,197],[230,213,272],[229,231],[197,59],[218,236],[219,233,59],[33]]),
([w0,w1,w2,w3,w283,w10,w46],[[210,238],[212,143],[245,216],[245,143],[246,143],[247,220],[222,239],[224,232,258],[249,221,4],[224,233,250],[227,236,228],[230,214,143],[143,214],[143,214],[214,231],[148],[232,233],[236,228,232,258],[221,233,250],[235,236,228],[236,264]]),
([w0,w1,w2,w3,w10,w284,w46],[[210,238],[212,149],[245,216],[217,149],[247,149],[217,220],[222,239],[224,225],[224,218,250],[222,221,4],[227,236,72],[230,214,149],[149,214],[214,149],[214,231],[232,264],[234,235],[234,236,258],[221,72],[218,236],[235,72]]),
([w0,w1,w2,w3,w285,w10,w46],[[210,211],[212,214,223],[215,234,232],[211,253],[217,219,233],[215,220],[222,223],[224,225],[4,224],[224,240],[4,249],[4,167,275],[214,223,221,44],[219,223,214,233],[214,231],[235,234,232],[232,233],[234,4],[4],[236,235],[219,236]]),
([w0,w1,w2,w3,w10,w286,w46],[[211,227,7],[212,214,223],[215,216],[217,218,219],[247,265],[215,236,108],[222,223],[225,108],[227,240],[108,222],[227,108],[230,108],[72,218],[108],[214,236,108],[232,108],[232,235],[234,108],[7],[218,236],[186]]),
([w0,w1,w2,w13,w59,w61,w136],[[210,211],[212,214,242],[245,237,219],[215,236,108],[217,228,108],[247,258],[222,239],[224,108],[244,108],[227,108],[222,108],[237,219,214,242],[214,236,169],[214,258],[],[42],[127],[127,221],[42],[235,127],[108,59]]),
([w0,w1,w209,w3,w10,w46,w184],[[210,211],[212,213,214],[215,216],[217,219,233],[215,220],[215,221,89],[223,249],[224,225],[224,240],[227,236,228],[224,252],[229,252],[213,219,233],[229,236,228],[242,221,44],[232,233],[234,55],[89],[219,236],[221,219,233],[236,235]]),
([w0,w1,w252,w3,w10,w46,w184],[[210,238],[143,213,247],[245,216],[246,143],[247,220],[212,143],[222,223],[224,256],[224,233,250],[227,236,228],[224,253],[229,230],[213,143],[229,231],[242,143],[232,233],[261,236,228],[142],[236,261],[221,233,250],[236,235]]),
([w0,w1,w2,w3,w253,w10,w184],[[210,238],[241,143],[215,216],[247,220],[217,143],[215,143],[222,223],[224,144],[227,144],[224,144],[224,144],[229,230],[229,231],[213,143],[242,143],[144,234,236],[232,233],[142],[236,144],[236,235],[144]]),
([w1,w255,w3,w182,w10,w46,w118],[[211,62],[224,232,55],[223,249],[224,233,55],[227,236,228],[224,221,207],[215,62],[212,62],[217,62],[215,62],[215,62],[62],[232,233],[55,228,90],[232,235],[62],[229,236,228],[242,253],[236,90],[221,207],[236,235]]),
([w1,w2,w255,w3,w10,w46,w184],[[222,223],[211,143],[224,232,55],[224,233,250],[227,236,228],[224,253],[212,143],[229,230],[213,143],[229,231],[242,143],[215,143],[217,143],[215,143],[215,143],[232,233],[55,228,90],[142],[236,90],[221,233,250],[236,235]]),
([w0,w1,w2,w13,w59,w182,w61,w118],[[210],[212],[245],[215],[212],[217],[215],[222],[224],[244],[249],[227],[224],[55],[214],[],[214],[214],[219],[],[234],[219],[236,12],[232],[236],[228,140],[221,127],[228,275]]),
([w0,w1,w2,w13,w3,w182,w46,w188],[[210],[212],[245],[215],[212],[215],[215],[222],[224],[224],[249],[227],[224],[55],[272],[],[214],[214],[],[],[219],[219],[37],[236,275],[232],[236,12],[233,145],[236]]),
([w0,w2,w3,w258,w10,w46,w184],[[212,213,214],[215,234,232],[210,211],[217,219,233],[215,236,144],[215,252],[229,252],[222,223],[213,219,233],[229,236,228],[242,221,208],[224,144],[232,233],[234,144],[203],[224,144],[227,144],[224,144],[219,236],[144],[236,235]]),
([w0,w1,w2,w13,w59,w61,w184],[[210,211],[212,213,214],[245,261],[215,236,144],[217,228,144],[215,261],[222,223],[224,144],[244,144],[227,144],[224,144],[55,219],[229,236,144],[214,228,275],[242,221,127],[42],[127],[],[42],[42],[144,59]]),
([w0,w1,w2,w13,w3,w187,w46,w184],[[210],[212],[245],[215],[247],[215],[215],[222],[224],[224],[222],[227],[224],[219,55],[272],[],[214],[214,221],[],[219,233],[219],[],[233],[236,275],[232],[133],[233,145],[236]]),
([w0,w1,w2,w287,w3,w10,w46],[[210,211],[212,143],[74],[215,216],[217,143],[215,220],[222,242,44],[249,221,4],[224,225],[224,240],[227,236,228],[],[230,242,143],[143,47],[231,47],[235,44],[221,44],[235,44],[232,233],[234,236,228],[219,236]]),
([w0,w1,w2,w288,w3,w10,w46],[[210,211],[212,214,44],[212,253],[215,216],[217,219,233],[215,220],[222,239],[249,4],[224,225],[224,226],[227,4],[],[230,4],[44,219,233],[214,231],[230,235],[221,44],[231,235],[232,233],[234,4],[219,236]]),
([w0,w1,w2,w13,w59,w187,w118],[[210,211],[212,214,261],[245,237,219],[215,220],[247,260],[215,221,192],[222,239],[224,240],[244,12],[222,12],[224,12],[237,219,214,55],[214,231],[],[214,258],[190],[190],[219,221,275],[192],[236,235],[192,59,258]]),
([w0,w1,w2,w13,w59,w188],[[12,210],[212,213,214,258,261],[245,261,237,219],[12,236],[59,201],[12,222],[12,224],[12,244],[12,224],[213,219,237,214,55,275],[12,236],[59,228],[42],[59,228],[42]]),
([w268,w0,w1,w2,w13,w3,w46],[[],[224,196],[242,260],[201,4],[232,233],[24],[210,211],[213,247,215,214],[215,218,247,219],[215,261],[215,220],[222,223],[224,240],[224,196],[227,196],[213,219,218,214],[229,232,197],[229,231],[],[218,236],[196,236,201]]),
([w0,w1,w2,w289,w3,w10,w46],[[210,211],[212,149],[74],[215,216],[217,149],[215,220],[222,242,44],[222,221,4],[224,225],[224,240],[227,236,47],[],[230,242,149],[149,47],[231,47],[235,44],[221,44],[235,44],[232,260],[234,236,109],[218,236]]),
([w0,w1,w2,w290,w3,w10,w46],[[210,211],[212,214,44],[247,265],[215,216],[217,218,219],[215,220],[222,239],[222,4],[224,225],[224,226],[227,4],[],[230,4],[44,218,219],[214,231],[230,235],[221,44],[231,235],[232,4],[234,4],[218,236]])]
noncomputable def b20_D6 : List StD := [
([w0,w1,w214,w10,w46,w277],[[210,211],[215,216],[217,143],[215,220],[212,143],[224,225],[224,240],[227,236,228],[249,252],[143],[234,236,228],[],[219,236],[213,44],[229,44]]),
([w0,w178,w1,w214,w10,w46],[[211,205],[211,205],[215,216],[217,205],[215,220],[],[225,252],[213,240],[229,252],[223,222,249],[240,176],[222,228,236,249],[205],[234,236,228],[219,236]]),
([w0,w1,w8,w285,w10,w46],[[210,211],[215,234,223],[211,213,209],[217,209],[215,220],[224,223],[4,224],[224,240],[4,249],[209,234],[232,209],[234,231],[4],[229,236],[219,236]]),
([w0,w1,w2,w13,w59,w182,w188],[[210],[212],[245],[215],[212],[215],[222],[224],[244],[249],[224],[55],[214],[],[214],[219],[],[219],[236,12],[236],[228,59]]),
([w0,w1,w2,w13,w59,w187,w184],[[210],[212],[245],[215],[247],[215],[222],[224],[244],[222],[224],[219,55],[214],[],[214,221],[219],[219,228],[],[233],[236],[228,59]])]
def b20_D5 : List StD := []
theorem b20_I5 : LevelN false b20_T 5 b20_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C6x0 : levelOK false b20_T b20_t 5 (b20_D5.map Prod.fst) ((b20_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I6 : LevelN false b20_T 6 b20_D6 := levelStep b20_B b20_W b20_I5 (chunks 16 b20_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x0 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x1 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x2 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x3 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x4 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x5 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I7 : LevelN false b20_T 7 b20_D7 := levelStep b20_B b20_W b20_I6 (chunks 16 b20_D7 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C7x0
  · exact b20_C7x1
  · exact b20_C7x2
  · exact b20_C7x3
  · exact b20_C7x4
  · exact b20_C7x5
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x0 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x1 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x2 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x3 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x4 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x5 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x6 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x7 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x8 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x9 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x10 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x11 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x12 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x13 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x14 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x15 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x16 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x17 : levelOK false b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I8 : LevelN false b20_T 8 b20_D8 := levelStep b20_B b20_W b20_I7 (chunks 16 b20_D8 18 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C8x0
  · exact b20_C8x1
  · exact b20_C8x2
  · exact b20_C8x3
  · exact b20_C8x4
  · exact b20_C8x5
  · exact b20_C8x6
  · exact b20_C8x7
  · exact b20_C8x8
  · exact b20_C8x9
  · exact b20_C8x10
  · exact b20_C8x11
  · exact b20_C8x12
  · exact b20_C8x13
  · exact b20_C8x14
  · exact b20_C8x15
  · exact b20_C8x16
  · exact b20_C8x17
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x0 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x1 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x2 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x3 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x4 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x5 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x6 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x7 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x8 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x9 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x10 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x11 : levelOK false b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I9 : LevelN false b20_T 9 b20_D9 := levelStep b20_B b20_W b20_I8 (chunks 16 b20_D9 12 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C9x0
  · exact b20_C9x1
  · exact b20_C9x2
  · exact b20_C9x3
  · exact b20_C9x4
  · exact b20_C9x5
  · exact b20_C9x6
  · exact b20_C9x7
  · exact b20_C9x8
  · exact b20_C9x9
  · exact b20_C9x10
  · exact b20_C9x11
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C10x0 : levelOK false b20_T b20_t 9 (b20_D9.map Prod.fst) ((b20_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C10x1 : levelOK false b20_T b20_t 9 (b20_D9.map Prod.fst) ((b20_D10.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I10 : LevelN false b20_T 10 b20_D10 := levelStep b20_B b20_W b20_I9 (chunks 16 b20_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C10x0
  · exact b20_C10x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C11x0 : levelOK false b20_T b20_t 10 (b20_D10.map Prod.fst) ((b20_D11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I11 : LevelN false b20_T 11 b20_D11 := levelStep b20_B b20_W b20_I10 (chunks 16 b20_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C11x0
  ))
theorem b20_L : LowN false b20_R b20_T 12 := lowSearch b20_B b20_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b20_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b20_T
theorem graph_proper : proper graph := (baseOK_ok b20_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = gfun (sample r) := by unfold gfun; decide +kernel
theorem theEval (C : Circuit) (h : FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem fromOut (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (out : Repr u ((execute C.gates theInputs).map (nrm u)) graph) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok b20_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b20_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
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
theorem physical (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=gfun x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  exact fromOut u C legal mono out
theorem physicalN (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=!(gfun x)) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    refine (theEval C legal C.output r).trans ((computes (sample r)).trans ?_)
    rw [←theTable r]
    exact (bit_neg r graph).symm
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  refine fromOut true C legal (by simp) ?_
  unfold Repr at out ⊢
  rwa [nrm_neg] at out
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b20_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (7265797320043182614973235810455748479 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [16, 2]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.not, [18]⟩]
theorem wfits : FanInTwo ⟨wg, 19⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 19⟩ (List.ofFn x) = ffun x := by
  decide +kernel
theorem notmem (g : Gate) (h : isNot g = true) : g.op = GateOp.not := by
  obtain ⟨op, l⟩ := g
  cases op <;> simp_all [isNot]
theorem isNotOf (g : Gate) (h : g.op = GateOp.not) : isNot g = true := by
  simp [isNot, h]
theorem bc_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = GateOp.not) : gs.countP (fun q => !isNot q) < gs.length := by
  obtain ⟨g, mem, op⟩ := h
  rcases Nat.lt_or_ge (gs.countP (fun q => !isNot q)) gs.length with h | h
  · exact h
  · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g mem
    simp [isNotOf g op] at eq
theorem no_nots (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ¬ ∃ g ∈ gs, g.op = GateOp.not) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g m
  have k := (hg g m).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k
  rcases k with k | k | k
  · exact Or.inl k
  · exact Or.inr k
  · exact absurd ⟨g, m, k⟩ h
theorem mono_low (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = gfun x) : 12 ≤ gs.length := by
  obtain ⟨k,hk,run⟩ := physical false ⟨gs, o⟩ hg (fun _ g m => by
    rcases h g m with e | e <;> simp [isNot, e]) he
  have le := List.countP_le_length (p := fun g => !isNot g) (l := gs)
  by_contra! small
  exact excludes b20_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem mono_step (w v : List Bool) (hl : w.length = v.length)
    (h : ∀ i, w.getD i false = true → v.getD i false = true) (b c : Bool) (hbc : b = true → c = true) :
    ∀ i, (w ++ [b]).getD i false = true → (v ++ [c]).getD i false = true := by
  intro i
  have e : ∀ (u : List Bool) (d : Bool), (u ++ [d]).getD i false =
      if i < u.length then u.getD i false else if i = u.length then d else false := by
    intro u d
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs with a b
    · rfl
    · subst b; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  rw [e w, e v, hl]
  split_ifs with a b
  · exact h i
  · exact hbc
  · exact id

theorem gate_mono (w v : List Bool) (h : ∀ i, w.getD i false = true → v.getD i false = true) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    g.op.eval (g.inputs.map fun i => w.getD i false) = true → g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_map, List.all_eq_true, Function.comp, id_eq]
    intro k x hx
    exact h x (k x hx)
  · simp only [List.any_map, List.any_eq_true, Function.comp, id_eq]
    rintro ⟨x, hx, k⟩
    exact ⟨x, hx, h x k⟩

def wst (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem mono_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ w v : List Bool, w.length = v.length → (∀ i, w.getD i false = true → v.getD i false = true) →
    (gs.foldl wst w).length = (gs.foldl wst v).length ∧
    ∀ i, (gs.foldl wst w).getD i false = true → (gs.foldl wst v).getD i false = true := by
  induction gs with
  | nil => intro w v hl h; exact ⟨hl, h⟩
  | cons g gs ih =>
    intro w v hl h
    exact ih (fun q hq => hg q (by simp [hq])) (wst w g) (wst v g) (by simp [wst, hl])
      (mono_step w v hl h _ _ (gate_mono w v h g (hg g (by simp))))

def z7 : Fin 7 → Bool := fun _ => false
def o7 : Fin 7 → Bool := fun _ => true

theorem low7 (x : Fin 7 → Bool) : ∀ i, (List.ofFn z7).getD i false = true → (List.ofFn x).getD i false = true := by
  intro i hi
  exfalso
  revert hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, z7]
  split_ifs <;> simp

theorem high7 (x : Fin 7 → Bool) : ∀ i, (List.ofFn x).getD i false = true → (List.ofFn o7).getD i false = true := by
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, o7]
  split_ifs <;> simp

theorem f0 : ffun z7 = true := by decide +kernel
theorem f1 : ffun o7 = false := by decide +kernel
theorem compl : ∀ x : Fin 7 → Bool, gfun x = !(ffun x) := by decide +kernel

theorem no_not (gs : List Gate) (o : ℕ) (h1 : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : False := by
  have m := (mono_fold gs h1 (List.ofFn z7) (List.ofFn o7) (by simp) (low7 o7)).2 o
  have m2 := m ((he z7).trans f0)
  exact Bool.noConfusion (((he o7).trans f1).symm.trans m2)

theorem one_not (p q : List Gate) (g : Gate) (o : ℕ) (hn : g.op = GateOp.not)
    (h1 : ∀ g ∈ p, g.op = GateOp.and ∨ g.op = GateOp.or) (h2 : ∀ g ∈ q, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨p ++ g :: q, o⟩ (List.ofFn x) = ffun x) :
    ∃ i, ∀ x : Fin 7 → Bool, Circuit.eval ⟨p, i⟩ (List.ofFn x) = gfun x := by
  let W1 : (Fin 7 → Bool) → List Bool := fun x => p.foldl wst (List.ofFn x)
  let U : (Fin 7 → Bool) → Bool := fun x => (g.inputs.map fun i => (W1 x).getD i false).headD false
  let H : (Fin 7 → Bool) → Bool → Bool := fun x b => (q.foldl wst (W1 x ++ [b])).getD o false
  have hH : ∀ x, ffun x = H x (!(U x)) := by
    intro x
    rw [← he x]
    change ((p ++ g :: q).foldl wst (List.ofFn x)).getD o false = _
    rw [List.foldl_append, List.foldl_cons]
    change (q.foldl wst (W1 x ++ [g.op.eval (g.inputs.map fun i => (W1 x).getD i false)])).getD o false = _
    rw [hn]
    rfl
  have mW : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      (W1 x).length = (W1 y).length ∧ ∀ i, (W1 x).getD i false = true → (W1 y).getD i false = true :=
    fun x y h => mono_fold p h1 _ _ (by simp) h
  have mH : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      ∀ b, H x b = true → H y b = true := by
    intro x y h b
    have m := mW x y h
    exact (mono_fold q h2 _ _ (by simp [m.1]) (mono_step _ _ m.1 m.2 b b id)).2 o
  have mU : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      U x = true → U y = true := by
    intro x y h
    have m := mW x y h
    change (g.inputs.map fun i => (W1 x).getD i false).headD false = true → (g.inputs.map fun i => (W1 y).getD i false).headD false = true
    cases g.inputs with
    | nil => exact id
    | cons a l => exact m.2 a
  have key : ∀ x, U x = !(ffun x) := by
    intro x
    cases hu : U x
    · cases hf : ffun x
      · exfalso
        have u0 : U z7 = false := by
          cases h : U z7
          · rfl
          · exact absurd (mU z7 x (low7 x) h) (by simp [hu])
        have a : H z7 true = true := by
          have t := hH z7
          rw [f0, u0] at t
          exact t.symm
        have b := mH z7 x (low7 x) true a
        have c := hH x
        rw [hu, hf] at c
        exact Bool.noConfusion (c.trans b)
      · rfl
    · cases hf : ffun x
      · rfl
      · exfalso
        have u1 : U o7 = true := mU x o7 (high7 x) hu
        have a := hH x
        rw [hu, hf] at a
        have b := mH x o7 (high7 x) false a.symm
        have c := hH o7
        rw [f1, u1] at c
        exact Bool.noConfusion (c.trans b)
  cases hi : g.inputs with
  | nil =>
    exfalso
    have a := key z7
    have b : U z7 = false := by
      change (g.inputs.map fun i => (W1 z7).getD i false).headD false = false
      rw [hi]; rfl
    have c := key o7
    have d : U o7 = false := by
      change (g.inputs.map fun i => (W1 o7).getD i false).headD false = false
      rw [hi]; rfl
    rw [d, f1] at c
    exact Bool.noConfusion c
  | cons i l =>
    refine ⟨i, fun x => ?_⟩
    have a := key x
    have b : U x = (W1 x).getD i false := by
      change (g.inputs.map fun i => (W1 x).getD i false).headD false = _
      rw [hi]; rfl
    rw [compl x, ← a, b]
    rfl

theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 13 ≤ gs.length := by
  have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
    obtain ⟨k,hk,run⟩ := physicalN ⟨gs, o⟩ hg (fun x => by rw [he x, compl x, Bool.not_not])
    by_contra! small
    exact excludes b9_L k (lt_of_le_of_lt hk small) run
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hn
    obtain ⟨p, q, rfl⟩ := List.append_of_mem mem
    have e : (p ++ g :: q).countP (fun q => !isNot q) = p.countP (fun q => !isNot q) + q.countP (fun q => !isNot q) := by
      simp [List.countP_append, List.countP_cons, isNotOf g op]
    have l : (p ++ g :: q).length = p.length + q.length + 1 := by simp; omega
    have lp := List.countP_le_length (p := fun g => !isNot g) (l := p)
    have lq := List.countP_le_length (p := fun g => !isNot g) (l := q)
    by_cases hp : ∃ g ∈ p, g.op = GateOp.not
    · have := bc_lt p hp
      omega
    by_cases hq : ∃ g ∈ q, g.op = GateOp.not
    · have := bc_lt q hq
      omega
    have gp : ∀ i, FanInTwo ⟨p, i⟩ := fun i g m => hg g (by simp [m])
    have gq : FanInTwo ⟨q, 0⟩ := fun g m => hg g (by simp [m])
    have np := no_nots p 0 (gp 0) hp
    obtain ⟨i, hi⟩ := one_not p q g o op np (no_nots q 0 gq hq) he
    have := mono_low p i (gp i) np hi
    omega
  · exact (no_not gs o (no_nots gs o hg hn) he).elim

end PEqualNP.Outside.V_meta_97353__k13

theorem PEqualNP.Outside.V_meta_97353__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7265797320043182614973235810455748479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7265797320043182614973235810455748479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_97353__k13.wg, 19⟩, PEqualNP.Outside.V_meta_97353__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_97353__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_97353__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
