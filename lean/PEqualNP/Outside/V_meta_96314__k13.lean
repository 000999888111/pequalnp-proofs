import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96314__k13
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
  bif Nat.blt i 116 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 170 then (match t.seps[i-116]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 220 then (match t.kws[i-170]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-220]? with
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
      cases h1 : Nat.blt i 116
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 170
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 220
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-220]? with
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
            cases hg : t.kws[i-170]? with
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
          cases hg : t.seps[i-116]? with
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


def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P f y [] else frc (nth P (Nat.pred v)) fun h => rdS P f y (h :: acc)

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0xf000f000f000f000f000f000f000f000
def w6 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w7 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w8 : Nat := 0xff000000ff000000ff000000ff000000
def w9 : Nat := 0xff000000ff000000ff000000ff00
def w10 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w11 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w12 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w13 : Nat := 0xff000000ff000000ff000000ff0000
def w14 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w15 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w16 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w17 : Nat := 0x88888888888888888888888888888888
def w18 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w19 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w20 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w21 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w22 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w23 : Nat := 0x4444cccc4444cccc4444cccc4444cccc
def w24 : Nat := 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w25 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w26 : Nat := 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w27 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w28 : Nat := 0x22222222222222222222222222222222
def w29 : Nat := 0x44444444444444444444444444444444
def w30 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w31 : Nat := 0xfafafafafafafafafafafafafafafafa
def w32 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w33 : Nat := 0x50505050505050505050505050505050
def w34 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w35 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w36 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w37 : Nat := 0x55005500550055005500550055005500
def w38 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w39 : Nat := 0x55550000555500005555000055550000
def w40 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w41 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w42 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w43 : Nat := 0x30303030303030303030303030303030
def w44 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w45 : Nat := 0xffccffccffccffccffccffccffccffcc
def w46 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w47 : Nat := 0x33003300330033003300330033003300
def w48 : Nat := 0xffffccccffffccccffffccccffffcccc
def w49 : Nat := 0x33330000333300003333000033330000
def w50 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w51 : Nat := 0xf000f000f000f000f000f000f000f0
def w52 : Nat := 0xf000f000f000f000f000f000f000f00
def w53 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w54 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w55 : Nat := 0x70707070707070707070707070707070
def w56 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w57 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w58 : Nat := 0xecececececececececececececececec
def w59 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w60 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w61 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w62 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w63 : Nat := 0x55ff000055ff000055ff000055ff0000
def w64 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w65 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w66 : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w67 : Nat := 0x5500ff005500ff005500ff005500ff00
def w68 : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def w69 : Nat := 0x33332222333322223333222233332222
def w70 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w71 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w72 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w73 : Nat := 0x54545454545454545454545454545454
def w74 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w75 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w76 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w77 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w78 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w79 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w80 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w81 : Nat := 0xf030f030f030f030f030f030f030f030
def w82 : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w83 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w84 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w85 : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w86 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w87 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w88 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w89 : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w90 : Nat := 0x3300ff003300ff003300ff003300ff00
def w91 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w92 : Nat := 0x55554444555544445555444455554444
def w93 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w94 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w95 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w96 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w97 : Nat := 0xfffff000fffff000fffff000fffff000
def w98 : Nat := 0xfff00000fff00000fff00000fff0000
def w99 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w100 : Nat := 0x55505550555055505550555055505550
def w101 : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w102 : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w103 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w104 : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w105 : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w106 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w107 : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w108 : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w109 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w110 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w111 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w112 : Nat := 0x55555500555555005555550055555500
def w113 : Nat := 0x33333300333333003333330033333300
def w114 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w115 : Nat := 0x66666666666666666666666666666666
def w116 : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w117 : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w118 : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w119 : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w120 : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w121 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w122 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w123 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w124 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w125 : Nat := 0xcececececececececececececececece
def w126 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w127 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w128 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w129 : Nat := 0xeecceecceecceecceecceecceecceecc
def w130 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w131 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w132 : Nat := 0x50f050f050f050f050f050f050f050f0
def w133 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w134 : Nat := 0x33223322332233223322332233223322
def w135 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w136 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w137 : Nat := 0xbabababababababababababababababa
def w138 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w139 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w140 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w141 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w142 : Nat := 0x30f030f030f030f030f030f030f030f0
def w143 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w144 : Nat := 0x55445544554455445544554455445544
def w145 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w146 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w147 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w148 : Nat := 0x33303330333033303330333033303330
def w149 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w150 : Nat := 0xffffffff00000000ffffffff00000000
def w151 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w152 : Nat := 0xcccccccc00000000cccccccc00000000
def w153 : Nat := 0x33333333000000003333333300000000
def w154 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w155 : Nat := 0xff00ff0000000000ff00ff0000000000
def w156 : Nat := 0xffff000000000000ffff000000000000
def w157 : Nat := 0x77777777000000007777777700000000
def w158 : Nat := 0xa000a000a000a000a000a000a000a000
def w159 : Nat := 0xa0a00000a0a00000a0a00000a0a00000
def w160 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def w161 : Nat := 0xaa000000aa000000aa000000aa000000
def w162 : Nat := 0xaa00aa0000000000aa00aa0000000000
def w163 : Nat := 0x55ff55ff0000000055ff55ff00000000
def w164 : Nat := 0x5050f0f05050f0f05050f0f05050f0f0
def w165 : Nat := 0xaaaa000000000000aaaa000000000000
def w166 : Nat := 0x5555ffff000000005555ffff00000000
def w167 : Nat := 0x50505050f0f0f0f050505050f0f0f0f0
def w168 : Nat := 0x55005500ff00ff0055005500ff00ff00
def w169 : Nat := 0x55550000ffff000055550000ffff0000
def w170 : Nat := 0x3f3f3f3f000000003f3f3f3f00000000
def w171 : Nat := 0x3333ffff000000003333ffff00000000
def w172 : Nat := 0x33003300ff00ff0033003300ff00ff00
def w173 : Nat := 0xf0000000f0000000f0000000f0000000
def w174 : Nat := 0xf000f00000000000f000f00000000000
def w175 : Nat := 0xfff0fff000000000fff0fff00000000
def w176 : Nat := 0xf0f0000000000000f0f0000000000000
def w177 : Nat := 0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def w178 : Nat := 0xf000f00ff00ff000f000f00ff00ff00
def w179 : Nat := 0xf0f0000ffff00000f0f0000ffff0000
def w180 : Nat := 0xff00000000000000ff00000000000000
def w181 : Nat := 0xffffff0000000000ffffff00000000
def w182 : Nat := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w183 : Nat := 0xf000f0f0f0f0f000f000f0f0f0f0f0
def w184 : Nat := 0xff0000ffff000000ff0000ffff0000
def w185 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w186 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w187 : Nat := 0xff00ff00ff000000ff00ff00ff00
def w188 : Nat := 0xb3b3b3b300000000b3b3b3b300000000
def w189 : Nat := 0xa0000000a0000000a0000000a0000000
def w190 : Nat := 0x5fff00005fff00005fff00005fff0000
def w191 : Nat := 0xa000a00000000000a000a00000000000
def w192 : Nat := 0x5fff5fff000000005fff5fff00000000
def w193 : Nat := 0xececccccececccccececccccececcccc
def w194 : Nat := 0x5f00ff005f00ff005f00ff005f00ff00
def w195 : Nat := 0xa0a0000000000000a0a0000000000000
def w196 : Nat := 0x5f5fffff000000005f5fffff00000000
def w197 : Nat := 0xececececccccccccececececcccccccc
def w198 : Nat := 0x5f005f00ff00ff005f005f00ff00ff00
def w199 : Nat := 0x5f5f0000ffff00005f5f0000ffff0000
def w200 : Nat := 0xa000a0a0a0a0a000a000a0a0a0a0a0
def w201 : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a0
def w202 : Nat := 0xaf0f0000af0f0000af0f0000af0f0000
def w203 : Nat := 0xaf0faf0f00000000af0faf0f00000000
def w204 : Nat := 0x50f0f0f050f0f0f050f0f0f050f0f0f0
def w205 : Nat := 0xaa00000000000000aa00000000000000
def w206 : Nat := 0x55ffffff0000000055ffffff00000000
def w207 : Nat := 0xa000f0f0a000f0f0a000f0f0a000f0f0
def w208 : Nat := 0xaa00ffff00000000aa00ffff00000000
def w209 : Nat := 0x55ff0000ffff000055ff0000ffff0000
def w210 : Nat := 0x50f050f0f0f0f0f050f050f0f0f0f0f0
def w211 : Nat := 0xffffaa00ffff0000ffffaa00ffff0000
def w212 : Nat := 0xa000a000f0f0f0f0a000a000f0f0f0f0
def w213 : Nat := 0xaa000000ffff0000aa000000ffff0000
def w214 : Nat := 0xa000a00aa00aa000a000a00aa00aa00
def w215 : Nat := 0xaa00aa00aa000000aa00aa00aa00
def w216 : Nat := 0xaf000f00af000f00af000f00af000f00
def w217 : Nat := 0xafaf0f0f00000000afaf0f0f00000000
def w218 : Nat := 0xa0f000f0a0f000f0a0f000f0a0f000f0
def w219 : Nat := 0xaaff00ff00000000aaff00ff00000000
def w220 : Nat := 0x5500ff00ff00ff005500ff00ff00ff00
def w221 : Nat := 0x5050f0f0f0f0f0f05050f0f0f0f0f0f0
def w222 : Nat := 0xffaaff00ff00ff00ffaaff00ff00ff00
def w223 : Nat := 0xa0a00000f0f0f0f0a0a00000f0f0f0f0
def w224 : Nat := 0xaa000000ff00ff00aa000000ff00ff00
def w225 : Nat := 0xaaa00000aaa00000aaa00000aaa0000
def w226 : Nat := 0xa0a0000aaaa00000a0a0000aaaa0000
def w227 : Nat := 0xaa0000aaaa000000aa0000aaaa0000
def w228 : Nat := 0x50005000f000f00050005000f000f000
def w229 : Nat := 0xaf00af000f000f00af00af000f000f00
def w230 : Nat := 0x50500000f0f0000050500000f0f00000
def w231 : Nat := 0xafaf00000f0f0000afaf00000f0f0000
def w232 : Nat := 0xa0f0a0f000f000f0a0f0a0f000f000f0
def w233 : Nat := 0x55000000ff00000055000000ff000000
def w234 : Nat := 0xaaff000000ff0000aaff000000ff0000
def w235 : Nat := 0xa0a0f0f00000f0f0a0a0f0f00000f0f0
def w236 : Nat := 0xaa00ff000000ff00aa00ff000000ff00
def w237 : Nat := 0xfaaafaaaf000f000faaafaaaf000f000
def w238 : Nat := 0xaaa0aaa000000000aaa0aaa00000000
def w239 : Nat := 0xfcccfcccf000f000fcccfcccf000f000
def w240 : Nat := 0xf5550000f5550000f5550000f5550000
def w241 : Nat := 0xf555f55500000000f555f55500000000
def w242 : Nat := 0xf333f33300000000f333f33300000000
def w243 : Nat := 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa
def w244 : Nat := 0xccccccc0ccccccc0ccccccc0ccccccc
def w245 : Nat := 0xf000000000000000f000000000000000
def w246 : Nat := 0xfffffff000000000fffffff00000000
def w247 : Nat := 0xa000aaaaa000aaaaa000aaaaa000aaaa
def w248 : Nat := 0xfff0000000000000fff000000000000
def w249 : Nat := 0xf000ffff00000000f000ffff00000000
def w250 : Nat := 0xaaa0aaaaaaaaaaa0aaa0aaaaaaaaaaa
def w251 : Nat := 0xfff0000ffff00000fff0000ffff0000
def w252 : Nat := 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa
def w253 : Nat := 0xccc0ccccccccccc0ccc0ccccccccccc
def w254 : Nat := 0xfffff000ffff0000fffff000ffff0000
def w255 : Nat := 0xa000a000aaaaaaaaa000a000aaaaaaaa
def w256 : Nat := 0xccc0ccc000000000ccc0ccc00000000
def w257 : Nat := 0xf0000000ffff0000f0000000ffff0000
def w258 : Nat := 0xfffff000f000f000fffff000f000f000
def w259 : Nat := 0xf000f000f0000000f000f000f000
def w260 : Nat := 0xa0aaaaaaaaaaaaa0a0aaaaaaaaaaaaa
def w261 : Nat := 0xf00ff00ff00ff000f00ff00ff00ff00
def w262 : Nat := 0xf00000f0f0000000f00000f0f00000
def w263 : Nat := 0xf500f50055005500f500f50055005500
def w264 : Nat := 0xf5f5000055550000f5f5000055550000
def w265 : Nat := 0xa0aaa0aa00aa00aaa0aaa0aa00aa00aa
def w266 : Nat := 0xf000000ff0000000f000000ff000000
def w267 : Nat := 0xf0ff000000ff0000f0ff000000ff0000
def w268 : Nat := 0xa0a0aaaa0000aaaaa0a0aaaa0000aaaa
def w269 : Nat := 0xf000ff000000ff00f000ff000000ff00
def w270 : Nat := 0xf0505050f0505050f0505050f0505050
def w271 : Nat := 0xff55555500000000ff55555500000000
def w272 : Nat := 0xaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0a
def w273 : Nat := 0xff0f0f0f00000000ff0f0f0f00000000
def w274 : Nat := 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa
def w275 : Nat := 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
def w276 : Nat := 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f0
def w277 : Nat := 0xaa000000aaaaaaaaaa000000aaaaaaaa
def w278 : Nat := 0xf0000000f0f0f0f0f0000000f0f0f0f0
def w279 : Nat := 0xf050f05050505050f050f05050505050
def w280 : Nat := 0xff55000055550000ff55000055550000
def w281 : Nat := 0xaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0a
def w282 : Nat := 0xff0f00000f0f0000ff0f00000f0f0000
def w283 : Nat := 0xaa00aaaa0000aaaaaa00aaaa0000aaaa
def w284 : Nat := 0xf000f0f00000f0f0f000f0f00000f0f0
def w285 : Nat := 0xf0f0505050505050f0f0505050505050
def w286 : Nat := 0xff00550055005500ff00550055005500
def w287 : Nat := 0xaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0a
def w288 : Nat := 0xccccfcfcfcfcfcfcccccfcfcfcfcfcfc
def w289 : Nat := 0xcccc0c0c0c0c0c0ccccc0c0c0c0c0c0c
def w290 : Nat := 0xff000f000f000f00ff000f000f000f00
def w291 : Nat := 0xaaaa00aa00aa00aaaaaa00aa00aa00aa
def w292 : Nat := 0xf0f000f000f000f0f0f000f000f000f0
def w293 : Nat := 0x5fffffff000000005fffffff00000000
def w294 : Nat := 0x5fff0000ffff00005fff0000ffff0000
def w295 : Nat := 0x5f00ff00ff00ff005f00ff00ff00ff00
def w296 : Nat := 0xb3b33333a0a00000b3b33333a0a00000
def w297 : Nat := 0x5000ff00f000ff005000ff00f000ff00
def w298 : Nat := 0xfcccccccf0000000fcccccccf0000000
def w299 : Nat := 0xfccc0cccfccc0cccfccc0cccfccc0ccc
def w300 : Nat := 0xfcccfccc0ccc0cccfcccfccc0ccc0ccc
def w301 : Nat := 0xaaaaaaaaaaaaaaa0aaaaaaaaaaaaaaa
def w302 : Nat := 0xa0aaaaa0a0aaaa00a0aaaaa0a0aaaa
def w303 : Nat := 0xaaa0a0aaaaa0a0a0aaa0a0aaaaa0a0a
def w304 : Nat := 0xffffffffffffffff0000000000000000
def w305 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w306 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w307 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w308 : Nat := 0xffffffffffff0000ffffffffffff0000
def w309 : Nat := 0x80808080808080808080808080808080
def w310 : Nat := 0x88008800880088008800880088008800
def w311 : Nat := 0x88880000888800008888000088880000
def w312 : Nat := 0x88888888000000008888888800000000
def w313 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w314 : Nat := 0xfafa0000fafa0000fafa0000fafa0000
def w315 : Nat := 0xfafafafa00000000fafafafa00000000
def w316 : Nat := 0xffffffffaa00aa00ffffffffaa00aa00
def w317 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w318 : Nat := 0xffaaffaa00000000ffaaffaa00000000
def w319 : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w320 : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w321 : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w322 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w323 : Nat := 0xffffaaaa00000000ffffaaaa00000000
def w324 : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w325 : Nat := 0xffaaffaaff00ff00ffaaffaaff00ff00
def w326 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w327 : Nat := 0xcccccccc88888888cccccccc88888888
def w328 : Nat := 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w329 : Nat := 0xff00ff00aa00aa00ff00ff00aa00aa00
def w330 : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w331 : Nat := 0xc000c000c000c000c000c000c000c000
def w332 : Nat := 0xc0c00000c0c00000c0c00000c0c00000
def w333 : Nat := 0xc0c0c0c000000000c0c0c0c000000000
def w334 : Nat := 0xcc000000cc000000cc000000cc000000
def w335 : Nat := 0xcc00cc0000000000cc00cc0000000000
def w336 : Nat := 0xcccc000000000000cccc000000000000
def w337 : Nat := 0xffffffffcccc0000ffffffffcccc0000
def w338 : Nat := 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w339 : Nat := 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w340 : Nat := 0xffccffccff00ff00ffccffccff00ff00
def w341 : Nat := 0xffffccccffff0000ffffccccffff0000
def w342 : Nat := 0xfffffffff000f000fffffffff000f000
def w343 : Nat := 0xfff00000fff00000fff00000fff00000
def w344 : Nat := 0xfff0fff000000000fff0fff000000000
def w345 : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w346 : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w347 : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w348 : Nat := 0xfffff0f000000000fffff0f000000000
def w349 : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w350 : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def w351 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w352 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w353 : Nat := 0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w354 : Nat := 0xff00ff00f000f000ff00ff00f000f000
def w355 : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w356 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w357 : Nat := 0xffffffffff000000ffffffffff000000
def w358 : Nat := 0xffffff0000000000ffffff0000000000
def w359 : Nat := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w360 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w361 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w362 : Nat := 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w363 : Nat := 0xcccccccccc00cc00cccccccccc00cc00
def w364 : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def w365 : Nat := 0xffff0000ff000000ffff0000ff000000
def w366 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w367 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w368 : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w369 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w370 : Nat := 0xcccccccccccc0000cccccccccccc0000
def w371 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w372 : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w373 : Nat := 0xecececec00000000ecececec00000000
def w374 : Nat := 0xeccceccceccceccceccceccceccceccc
def w375 : Nat := 0xffa0ff00ffa0ff00ffa0ff00ffa0ff00
def w376 : Nat := 0xececececa0a0a0a0ececececa0a0a0a0
def w377 : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a000
def w378 : Nat := 0xa0a0a0a0a000a000a0a0a0a0a000a000
def w379 : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a00000
def w380 : Nat := 0xfa000000fa000000fa000000fa000000
def w381 : Nat := 0xfa00fa0000000000fa00fa0000000000
def w382 : Nat := 0xfffffffffa00fa00fffffffffa00fa00
def w383 : Nat := 0xfafa000000000000fafa000000000000
def w384 : Nat := 0xfafafafafa00fa00fafafafafa00fa00
def w385 : Nat := 0xfaf0faf000000000faf0faf000000000
def w386 : Nat := 0xcccc8800cccc8800cccc8800cccc8800
def w387 : Nat := 0xffffaa0000000000ffffaa0000000000
def w388 : Nat := 0xcccccccc88008800cccccccc88008800
def w389 : Nat := 0xf0f0f0f0a000a000f0f0f0f0a000a000
def w390 : Nat := 0xffff0000aa000000ffff0000aa000000
def w391 : Nat := 0xeeccaa00eeccaa00eeccaa00eeccaa00
def w392 : Nat := 0xeecceeccaa00aa00eecceeccaa00aa00
def w393 : Nat := 0xaa00a000aa00a000aa00a000aa00a000
def w394 : Nat := 0xfaf0faf0aa00aa00faf0faf0aa00aa00
def w395 : Nat := 0xaa00aa00a000a000aa00aa00a000a000
def w396 : Nat := 0xffffaa00aa00aa00ffffaa00aa00aa00
def w397 : Nat := 0xaa00aa00aa000000aa00aa00aa000000
def w398 : Nat := 0xf0a00000f0a00000f0a00000f0a00000
def w399 : Nat := 0xf0a0f0a000000000f0a0f0a000000000
def w400 : Nat := 0xffaa000000000000ffaa000000000000
def w401 : Nat := 0xffaaffaaffaa0000ffaaffaaffaa0000
def w402 : Nat := 0xf0a0f000f0a0f000f0a0f000f0a0f000
def w403 : Nat := 0xffaaff0000000000ffaaff0000000000
def w404 : Nat := 0xcccccccc88880000cccccccc88880000
def w405 : Nat := 0xf0f0f0f0a0a00000f0f0f0f0a0a00000
def w406 : Nat := 0xff00ff00aa000000ff00ff00aa000000
def w407 : Nat := 0xeeeeccccaaaa0000eeeeccccaaaa0000
def w408 : Nat := 0xfaaaf000faaaf000faaaf000faaaf000
def w409 : Nat := 0xaaa00000aaa00000aaa00000aaa00000
def w410 : Nat := 0xfafaf0f0aaaa0000fafaf0f0aaaa0000
def w411 : Nat := 0xaaaa0000a0a00000aaaa0000a0a00000
def w412 : Nat := 0xffaaff00aaaa0000ffaaff00aaaa0000
def w413 : Nat := 0xaaaa0000aa000000aaaa0000aa000000
def w414 : Nat := 0xcccc888800000000cccc888800000000
def w415 : Nat := 0xf000a000f000a000f000a000f000a000
def w416 : Nat := 0xf0f0a0a000000000f0f0a0a000000000
def w417 : Nat := 0xff00aa0000000000ff00aa0000000000
def w418 : Nat := 0xffffaaaaff00aa00ffffaaaaff00aa00
def w419 : Nat := 0xf8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0
def w420 : Nat := 0xfa00fa00f000f000fa00fa00f000f000
def w421 : Nat := 0xf0a0f0a0f000f000f0a0f0a0f000f000
def w422 : Nat := 0xcccc8888cccc0000cccc8888cccc0000
def w423 : Nat := 0xeeeeaaaacccc0000eeeeaaaacccc0000
def w424 : Nat := 0xaaa0aaa000000000aaa0aaa000000000
def w425 : Nat := 0xaaaaa0a000000000aaaaa0a000000000
def w426 : Nat := 0xffaaaaaaff000000ffaaaaaaff000000
def w427 : Nat := 0xaaaaaa0000000000aaaaaa0000000000
def w428 : Nat := 0xf000f000a000a000f000f000a000a000
def w429 : Nat := 0xf0f00000a0a00000f0f00000a0a00000
def w430 : Nat := 0xff000000aa000000ff000000aa000000
def w431 : Nat := 0xffffff00aaaaaa00ffffff00aaaaaa00
def w432 : Nat := 0xffffff00ffffaa00ffffff00ffffaa00
def w433 : Nat := 0xffffff00ffaaff00ffffff00ffaaff00
def w434 : Nat := 0xfcccf000fcccf000fcccf000fcccf000
def w435 : Nat := 0xfcfcf0f0cccc0000fcfcf0f0cccc0000
def w436 : Nat := 0xffccff00cccc0000ffccff00cccc0000
def w437 : Nat := 0xffccccccff000000ffccccccff000000
def w438 : Nat := 0xee00ee00aa00aa00ee00ee00aa00aa00
def w439 : Nat := 0xeeee0000aaaa0000eeee0000aaaa0000
def w440 : Nat := 0xeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa
def w441 : Nat := 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0
def w442 : Nat := 0xfc00fc00f000f000fc00fc00f000f000
def w443 : Nat := 0xfcfc0000f0f00000fcfc0000f0f00000
def w444 : Nat := 0xaa88aa88aa00aa00aa88aa88aa00aa00
def w445 : Nat := 0xf0c0f0c0f000f000f0c0f0c0f000f000
def w446 : Nat := 0xffcc0000ff000000ffcc0000ff000000
def w447 : Nat := 0xeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaa
def w448 : Nat := 0xfcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0
def w449 : Nat := 0xffccff00ff00ff00ffccff00ff00ff00
def w450 : Nat := 0xaaaa8888aaaa0000aaaa8888aaaa0000
def w451 : Nat := 0xf0f0c0c0f0f00000f0f0c0c0f0f00000
def w452 : Nat := 0xff00cc00ff000000ff00cc00ff000000
def w453 : Nat := 0xfcfcccccf0f00000fcfcccccf0f00000
def w454 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w455 : Nat := 0xcccccc0000000000cccccc0000000000
def w456 : Nat := 0xfaaafaaa00000000faaafaaa00000000
def w457 : Nat := 0xfcccfccc00000000fcccfccc00000000
def w458 : Nat := 0xfcccccccfcccccccfcccccccfccccccc
def w459 : Nat := 0xfcccfcccccccccccfcccfccccccccccc
def w460 : Nat := 0xaaaaaaaaa000a000aaaaaaaaa000a000
def w461 : Nat := 0xccccccccc000c000ccccccccc000c000
def w462 : Nat := 0xffff0000f0000000ffff0000f0000000
def w463 : Nat := 0xf000f000f0000000f000f000f0000000
def w464 : Nat := 0xfff0000000000000fff0000000000000
def w465 : Nat := 0xf0f00000f0000000f0f00000f0000000
def w466 : Nat := 0xff00f00000000000ff00f00000000000
def w467 : Nat := 0xfffff0f0ff00f000fffff0f0ff00f000
def w468 : Nat := 0xfa00fa00aa00aa00fa00fa00aa00aa00
def w469 : Nat := 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00
def w470 : Nat := 0xfff0f0f0ff000000fff0f0f0ff000000
def w471 : Nat := 0xf0f0f00000000000f0f0f00000000000
def w472 : Nat := 0xff000000f0000000ff000000f0000000
def w473 : Nat := 0xaaaaaaaaaa000000aaaaaaaaaa000000
def w474 : Nat := 0xcccccccccc000000cccccccccc000000
def w475 : Nat := 0xf0f0f0f0f0000000f0f0f0f0f0000000
def w476 : Nat := 0xffffffffaaaaaa00ffffffffaaaaaa00
def w477 : Nat := 0xffffffaaaaaaaaaaffffffaaaaaaaaaa
def w478 : Nat := 0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
def w479 : Nat := 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0
def w480 : Nat := 0xaaaaaa00aaaa0000aaaaaa00aaaa0000
def w481 : Nat := 0xcccccc00cccc0000cccccc00cccc0000
def w482 : Nat := 0xf0f0f000f0f00000f0f0f000f0f00000
def w483 : Nat := 0xfafafafafaf0faf0fafafafafaf0faf0
def w484 : Nat := 0xffffaaaaffffaa00ffffaaaaffffaa00
def w485 : Nat := 0xfafafafafaaafaaafafafafafaaafaaa
def w486 : Nat := 0xfffff0f0fffff000fffff0f0fffff000
def w487 : Nat := 0xffffaaaaffaaaaaaffffaaaaffaaaaaa
def w488 : Nat := 0xfffff0f0fff0f0f0fffff0f0fff0f0f0
def w489 : Nat := 0xcccc888888888888cccc888888888888
def w490 : Nat := 0xaaaaaa00aa00aa00aaaaaa00aa00aa00
def w491 : Nat := 0xcccccc00cc00cc00cccccc00cc00cc00
def w492 : Nat := 0xf0f0f000f000f000f0f0f000f000f000
def w493 : Nat := 0xffaaffaaffaaff00ffaaffaaffaaff00
def w494 : Nat := 0xffccffccffccff00ffccffccffccff00
def w495 : Nat := 0xffaaffaaffaaaaaaffaaffaaffaaaaaa
def w496 : Nat := 0xeccceccca000a000eccceccca000a000
def w497 : Nat := 0xececcccca0a00000ececcccca0a00000
def w498 : Nat := 0xffa0ff00a0a00000ffa0ff00a0a00000
def w499 : Nat := 0xffff0000fa000000ffff0000fa000000
def w500 : Nat := 0xf0a0f0a0f0a00000f0a0f0a0f0a00000
def w501 : Nat := 0xf0a0f000a0a00000f0a0f000a0a00000
def w502 : Nat := 0xf0f0f000a0a0a000f0f0f000a0a0a000
def w503 : Nat := 0xf0f0f000f0f0a000f0f0f000f0f0a000
def w504 : Nat := 0xf0f0f000f0a0f000f0f0f000f0a0f000
def w505 : Nat := 0xeeee000000000000eeee000000000000
def w506 : Nat := 0xa8a88888a0a00000a8a88888a0a00000
def w507 : Nat := 0xfcccfcccfcccf000fcccfcccfcccf000
def w508 : Nat := 0xf0f0f0f0a0a0a000f0f0f0f0a0a0a000
def w509 : Nat := 0xf0f0f0a0a0a0a0a0f0f0f0a0a0a0a0a0
def w510 : Nat := 0xcccc8888cccc8800cccc8888cccc8800
def w511 : Nat := 0xcccc8888cc888888cccc8888cc888888
def w512 : Nat := 0xf0a0f0a0f0a0f000f0a0f0a0f0a0f000
def w513 : Nat := 0xf0a0f0a0f0a0a0a0f0a0f0a0f0a0a0a0
def w514 : Nat := 0xfcccfc00f000f000fcccfc00f000f000
def b0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b0_R : List Nat := [0, 1, 2]
def b0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(3,2),(5,4),(3,1),(6,4),(5,1),(6,2)],[],[[]])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_P : List Nat := [116,117,118,119,120,121]
noncomputable def b0_D3 : List StD := ([
([w0,w1,w2],0x1034560125601234)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_L : LowN true b0_R b0_T 4 := lowSearch b0_B b0_I3 (by decide +kernel)
def b1_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(12,4),(12,8),(11,3)],[],[[]])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_P : List Nat := [116,118,121,123,117,119,120,122,124]
noncomputable def b1_D3 : List StD := ([
([w0,w1,w2,w3],0x102401319012407318026015)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C3x0 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 16 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
theorem b1_L : LowN true b1_R b1_T 4 := lowSearch b1_B b1_I3 (by decide +kernel)
def b2_T : Nat := 0xeee0c000eee0c000eee0c000eee0c000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0xf0f0f0f0,4,[0, 3, 1, 4]) := mkSlice (w:=4) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0xff00ff00,4,[0, 2, 1, 4]) := mkSlice (w:=8) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S3 : SliceN true b2_R b2_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b2_B b0_B b0_L (by decide +kernel)
def b2_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0xf0f0f0f0,4,[0, 3, 1, 4]),(0xff00ff00,4,[0, 2, 1, 4]),(0x88888888,4,[2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,b2_S3,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[(14,12),(15,13),(26,24),(22,20),(14,10),(21,17),(25,17),(25,9),(14,6),(21,5),(22,18),(26,18),(22,6),(29,13),(15,11),(26,10),(15,7)],[],[[]])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_P : List Nat := [116,119,120,124,121,122,125,0,118,123,117,1,2,130,128,3,220,132,126,127,131,129]
noncomputable def b2_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x1062847290351d1a290351d6282901812018120181190181c0181c0181c01811b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D5 : List StD := ([
([w0,w1,w5,w2,w3,w4],0x1071a0571a01d6072e04030120120119012071f062c052b0181c011b),
([w0,w1,w6,w2,w3,w4],0x104601d1a03460704282905012012011901201a2d046031e0181c011b),
([w7,w0,w1,w2,w3,w4],0x104601d1a046012012011901a2d046052b011b07046030120181c),
([w0,w1,w2,w8,w3,w4],0x1028701a06035035031d2901201201190119071f042a0181c031e011b),
([w9,w0,w1,w2,w3,w4],0x102870350350120120119071f062c031e011b01a040350120181c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D4 : List StD := ([
([w10,w0,w1,w2,w4],0x10350120119071f031e011b046035012042a),
([w11,w0,w1,w3,w4],0x1046012012071f042a011b0350350119031e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C4x0 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 16 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x0 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 16 b2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C6x0 : levelOK true b2_T b2_t 5 (b2_D5.map Prod.fst) ((b2_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 16 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_L : LowN true b2_R b2_T 7 := lowSearch b2_B b2_I6 (by decide +kernel)
def b3_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_P : List Nat := [0]
noncomputable def b3_D4 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P 900 p.2 [])
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3_C4x0 : levelOK true b3_T b3_t 3 (b3_D3.map Prod.fst) ((b3_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 16 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_L : LowN true b3_R b3_T 5 := lowSearch b3_B b3_I4 (by decide +kernel)
def b4_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b4_B b0_B b0_L (by decide +kernel)
theorem b4_S2 : SliceN true b4_R b4_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b4_B b0_B b0_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[(21,17),(14,12),(22,20),(14,10),(14,6),(24,16),(21,5),(24,8),(15,13),(15,7),(22,6),(21,13),(25,17),(25,9)],[],[[]])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_P : List Nat := [117,119,116,118,120,122,121,2,123,124,0,220,1,125,126,128,127,129]
noncomputable def b4_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10576191c01d2301d3201814018140181d301b1801b1801b1801b1d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D5 : List StD := ([
([w0,w1,w2,w8,w3,w4],0x10562901907023023021d1c01401401181c0123061f051e01b18023011a),
([w0,w1,w2,w3,w4,w12],0x10605071929021d1c02302301181c014014012301b180192a0728023011a),
([w9,w0,w1,w2,w3,w4],0x10671c0230230140140123061f0728023011a0190502301401b18),
([w13,w0,w1,w2,w3,w4],0x105191c02302301401401230192a051e023011a060702301401b18)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D4 : List StD := ([
([w14,w0,w2,w3,w4],0x1057023023061f051e0230140140123011a),
([w11,w0,w1,w3,w4],0x1057014014061f051e011a0230230123023),
([w0,w15,w2,w3,w4],0x10619023023014014012306190728023011a),
([w0,w1,w16,w3,w4],0x107192902302301401401230192a0728023011a),
([w9,w13,w0,w1,w2],0x10123023011a023014061f023014051e029)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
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
def b5_T : Nat := 0xfef08800fef08800fef08800fef08800
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xcccccccc,4,[0, 2, 4, 3]) := mkSlice (w:=2) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b5_B b0_B b0_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3]),(0xcccccccc,4,[0, 2, 4, 3]),(0xf000f00,4,[0, 1, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(11,10),(25,24),(26,24),(15,14),(20,16),(11,3),(26,18),(20,4),(22,18),(25,17),(11,9),(15,7),(23,19),(23,7),(25,9),(15,13),(26,10)],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_P : List Nat := [121,116,126,125,120,117,123,118,2,122,129,119,127,220,131,0,130,128,124,1,132]
noncomputable def b5_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101914019571e01911d072c1831e0191401952b0262871e01911a0191c28502628182c1e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
noncomputable def b5_D5 : List StD := ([
([w17,w0,w1,w2,w3,w4],0x101405729011d071b014052b071b011a052a02818071b014052a0302),
([w18,w0,w1,w2,w3,w4],0x10140572d011d03180314031f02870211a021c0231801b014052a032c1e06),
([w19,w0,w1,w2,w3,w4],0x10140572d011d03180314031f0287011a052a031801b01405191e031802),
([w0,w20,w1,w2,w3,w4],0x101405729011d02c70314031f01b011a052b0180260211a021c02602281e),
([w21,w0,w1,w2,w3,w4],0x101405729011d02c7014052b0260211a021c02601b01405191e03026),
([w22,w0,w1,w3,w4],0x101914031871b0191402671b01911a02631801901914031852b02652a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
noncomputable def b5_D4 : List StD := ([
([w23,w0,w2,w3,w4],0x101405729011d0260211a021c03180314031f026),
([w0,w1,w24,w3,w4],0x1014051901403180314031801c6011a021c50318),
([w25,w1,w2,w3,w4],0x101405729011d03180314031f0260211a021c026),
([w0,w1,w26,w3,w4],0x1014051901401f18014031f50260211a026026)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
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
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 16 b5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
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
theorem b5_L : LowN true b5_R b5_T 7 := lowSearch b5_B b5_I6 (by decide +kernel)
def b6_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[(11,10),(21,20),(11,9),(18,16),(12,8),(13,9),(11,3),(12,4),(18,2),(19,3),(14,10),(22,20),(21,5),(21,17),(26,10),(28,20),(19,17),(13,5),(14,6),(28,24),(22,6),(26,24),(12,10),(11,25),(11,7),(12,20),(18,25),(12,7),(12,25)],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_P : List Nat := [116,117,118,122,119,120,123,129,220,124,131,127,121,126,128,125,132,130,133,135,134,137,136,138,141,139,140,143,142,144]
noncomputable def b6_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x1041a2a1b1906181a1f19047618190351a1f1903547190361e1c190121a2819012471901261d190123519)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D5 : List StD := ([
([w17,w0,w1,w2,w3,w4],0x1041b0618047051a1f047061e01a28047061d0521901a2804706190301),
([w0,w1,w27,w2,w3,w4],0x1041b061804701a19047061d032903290361e05011a2801470161d0201319),
([w28,w0,w1,w2,w3,w4],0x1041b0618047051a1f047061e011a2801470161d0151901a1f042b061d0302),
([w29,w0,w1,w2,w3,w4],0x1041b0618047032903290361e01a28047061d0321901a28042d061e0501),
([w30,w0,w1,w2,w3,w4],0x1041b062c047035035031c011a28014701619013501a1f042b01d031902),
([w0,w1,w2,w31,w3,w4],0x1041b01a28041901d1804706035035035031c01a280470101d219035),
([w32,w0,w1,w2,w3,w4],0x1041b062c047035035031c01a280470621903501a2804701d03501),
([w33,w0,w1,w2,w3,w4],0x1041b01d18047035035031c011a280147011d19013501a2f04706031c02),
([w34,w0,w1,w2,w3,w4],0x1071b06180618035035031c01a2807219061d03501a1904061d03501),
([w0,w1,w2,w3,w35,w4],0x101a28041a2a0706180619042b035035035031c011a2802014190161d0135),
([w36,w0,w1,w2,w3,w4],0x1071b06180618035035031c011a28017190161d013501a28040618032902),
([w37,w0,w1,w2,w3,w4],0x1041a2a0618042b035035031c01a2804219061d03501a2a07061d032e01),
([w18,w0,w1,w2,w3,w4],0x1041b0618047035035031c011a1901470161d013502804190618032902),
([w0,w1,w2,w3,w4,w38],0x101a047041b061d06180470319035035031c01028219047061d035),
([w19,w0,w1,w2,w3,w4],0x1041b0618047035035031c01a219047061d035028047061d03501),
([w39,w0,w1,w2,w3,w4],0x1041b0618047035035031c01281901470161d013501a041b062c03502),
([w0,w40,w1,w2,w3,w4],0x1041b06180470350350363801a2f042d01e01c0120120120120119),
([w0,w1,w2,w41,w3,w4],0x1041b01a19041901e1a1f0470601a1f0470301e1c380120120119012012),
([w42,w0,w1,w2,w3,w4],0x1041b061804701a1f047061c1901201201201201a1f04701e03012),
([w43,w0,w1,w2,w3,w4],0x1041b01e1a1f047035035031e1901201201201201a1f0470601c012),
([w0,w44,w1,w2,w3,w4],0x1071b06180618051a1f07519061e01a2a04061e03012012012012012),
([w0,w1,w2,w3,w45,w4],0x101a1f041a2a0706180618042d032e05034190361e012012012012012),
([w46,w0,w1,w2,w3,w4],0x1071b06180618032e037190361e01201201201201a1f040619050119),
([w47,w0,w1,w2,w3,w4],0x1041a2a0618042d051a1f04519061e01201201201201a1907061e030119),
([w0,w20,w1,w2,w3,w4],0x1041b0618047031f3a03470361e01a04190619050120120120120119),
([w0,w1,w2,w3,w4,w48],0x101f047041b061e061804703051a3a047061e0119012012012012),
([w21,w0,w1,w2,w3,w4],0x1041b0618047051f19047061e01201201201201a047061e03012),
([w49,w0,w1,w2,w3,w4],0x1041b0618047031a1903470361e01201201201201f041b061805012),
([w0,w1,w5,w2,w3,w4],0x1041a2a01a1f04183b01a190706035035031c03190120120120119012),
([w0,w1,w2,w3,w50,w4],0x101a1f071b04062c0180673b035035035031c0120119012012012),
([w51,w0,w1,w2,w3,w4],0x1041a2a062c04619035035031c01201201201201a1f07018031c012),
([w52,w0,w1,w2,w3,w4],0x1071b01a1f071819035035031c01201201201201a2a0406035012),
([w0,w1,w6,w2,w3,w4],0x1041b061a1904701f041b018035035031c031c012012012012012),
([w0,w1,w2,w3,w4,w53],0x101a047041b060181f19047035035035031c012012012012012),
([w7,w0,w1,w2,w3,w4],0x1041b01a1819047035035031c01201201201201f0470603190119),
([w22,w0,w1,w2,w3,w4],0x1041b061f19047035035031c01201201201201a04190180350119),
([w0,w1,w2,w8,w3,w4],0x1041a3902a01b0618047062c035035032e031c0120120119012012),
([w0,w1,w2,w3,w4,w12],0x101a0402a1b390619061806180319035035031c0119012012012012),
([w9,w0,w1,w2,w3,w4],0x101a1b1906180618035035031c01201201201202a040618035012),
([w13,w0,w1,w2,w3,w4],0x1042a190618047035035031c01201201201201a01b0618035012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D4 : List StD := ([
([w0,w1,w54,w3,w4],0x1041b061804618051a1f047033801a280470161d05219),
([w55,w0,w1,w3,w4],0x1041b0350350120120120618047031c012),
([w17,w27,w2,w3,w4],0x1041b0618047051a19047061d0129012901619019),
([w0,w1,w56,w2,w3],0x1047041a2a061803290361e032901470161d011a2801319),
([w57,w0,w1,w2,w3],0x1047035031c012012012047061d035012),
([w28,w29,w2,w3,w4],0x1041b0618047015015011c03290329032019),
([w0,w58,w2,w3,w4],0x1041b062c047035035031c011a280147016190135),
([w59,w0,w2,w3,w4],0x1041b0618047012012012035035031c012),
([w30,w1,w31,w3,w4],0x1041b012c0141903503501601d2042b019031d19),
([w0,w1,w2,w60,w4],0x1041b01d18047035035031c01a28014701d219035),
([w61,w0,w1,w2,w4],0x10618035031c012012012041b0470329012),
([w32,w33,w1,w3,w4],0x1041b035035062047031c01180118011d019),
([w0,w1,w2,w3,w62],0x10439061d0618031a1f035031c011a2807219061d035),
([w63,w0,w1,w2,w3],0x1047035031c012012012041b0618035012),
([w34,w1,w2,w35,w4],0x1072061806719035035031c011a19019012b012b),
([w0,w1,w64,w3,w4],0x1041a2a0618042b0350350361e011a28014190161d0135),
([w65,w0,w1,w3,w4],0x1041b0350350120120120618047035012),
([w36,w37,w1,w2,w4],0x10618035031c011b017017042042b0329019),
([w0,w1,w2,w66,w4],0x1041b0618047035035031c011a1901470161d0135),
([w67,w0,w1,w2,w4],0x10618035031c012012012041b047035012),
([w18,w1,w2,w3,w38],0x1011a012f04701319035031c01904281906180329),
([w0,w68,w2,w3,w4],0x1041b0618047035035031c028219047061d0135),
([w69,w0,w2,w3,w4],0x1041b0618047012012012035035031c012),
([w19,w39,w1,w2,w3],0x1047035031c041b062c0350128011f011f019),
([w1,w70,w2,w3,w4],0x1041b061804701201201203503503638012),
([w71,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w72,w1,w2,w3,w4],0x1041b062c047051a1f047061e012012012012),
([w73,w1,w2,w3,w4],0x1041b01d1804703290329031c012012012012),
([w0,w1,w2,w74,w4],0x1041b01e18047051a1f034701e18012012012012),
([w75,w0,w1,w2,w4],0x1062c031c031c012012012041b047031c012),
([w0,w1,w2,w76,w3],0x1041b047061a1f031c031c031c012012012012),
([w77,w0,w1,w2,w3],0x104704701e18012012012041b061e1a0351a012),
([w42,w43,w0,w3,w4],0x1041b0120120618047012035035012038),
([w0,w44,w2,w45,w4],0x107506180618032e019032d012012012012),
([w78,w1,w2,w3,w4],0x1041b0618047032903290361e012012012012),
([w79,w1,w2,w3,w4],0x1071b06180618035035031c012012012012),
([w0,w1,w80,w3,w4],0x1071b06180467031c031c031c012012012012),
([w0,w1,w81,w3,w4],0x1041b06180470350350361e012012012012),
([w46,w47,w0,w2,w4],0x10618012012032e0370137045042d0142d019),
([w82,w1,w2,w3,w4],0x1041a2a0618042b035035031c012012012012),
([w83,w1,w2,w3,w4],0x1041b0618047051a1f047061e012012012012),
([w0,w1,w2,w3,w84],0x1041b061e042d0351a041b061e012012012012),
([w0,w1,w85,w2,w3],0x1047041a2a0618035031c035012012012012),
([w1,w86,w2,w3,w4],0x1041b0618047012012012032903290361e012),
([w25,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w0,w1,w87,w3,w4],0x1041b0618047031c031c031c012012012012),
([w88,w0,w1,w3,w4],0x1041b03503501201201206180470361e012),
([w0,w1,w2,w89,w4],0x1041b0618047032e03470361e012012012012),
([w90,w0,w1,w2,w4],0x10618035031c012012012041b047035012),
([w91,w1,w2,w3,w4],0x1041b0618047051a3a047061e012012012012),
([w92,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w21,w49,w0,w2,w3],0x1047012012041b0618012031a032f01203a),
([w1,w2,w93,w3,w4],0x1041a2a01201201d18042b012035035012031c),
([w94,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w0,w2,w95,w3,w4],0x1041a2a03503501e18042d031c012012012012),
([w96,w0,w2,w3,w4],0x1041b0618047012012012035035031c012),
([w0,w1,w2,w3,w97],0x1041b061a18041b035035031c012012012012),
([w98,w0,w1,w2,w3],0x1047035031c012012012041a2a0618035012),
([w99,w1,w2,w3,w4],0x1071b062c0673b035035031c012012012012),
([w100,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w51,w52,w0,w1,w4],0x1035012012042c0350120718031c01203b),
([w0,w1,w6,w3,w53],0x1047019041b035035031c012012012012),
([w101,w1,w2,w3,w4],0x1041b01d18047035035031c012012012012),
([w102,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w0,w103,w2,w3,w4],0x1041b01e18047035035031c012012012012),
([w0,w104,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w7,w22,w0,w1,w3],0x1035012012041a2a035011a280470361e0161d019),
([w105,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w106,w1,w2,w3,w4],0x1041b062c047035035031c012012012012),
([w0,w1,w2,w107,w4],0x1041b062c047035031c031c012012012012),
([w0,w1,w108,w2,w4],0x10618041b047035031c035012012012012),
([w1,w2,w3,w109,w4],0x1012041a390120618012047035012035031c),
([w110,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w111,w1,w2,w3,w4],0x1071b06180618035035031c012012012012),
([w112,w1,w2,w3,w4],0x1041b0618042b035035031c012012012012),
([w0,w15,w2,w3,w4],0x1071b06180618035035031c012012012012),
([w113,w0,w2,w3,w4],0x1041b0618042d012012012035035031c012),
([w0,w1,w16,w3,w4],0x1041b0618041b035035031c012012012012),
([w114,w0,w1,w3,w4],0x1071b03503501201201206180467031c012),
([w9,w13,w0,w1,w2],0x1031c0120120618035012047035012039)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D3 : List StD := ([
([w27,w54,w3,w4],0x1041b01290129051a19047016),
([w115,w2,w3,w4],0x1041b0618047015015012),
([w17,w56,w2,w3],0x1047043d06180129016190129),
([w58,w31,w3,w4],0x1041b012c01419035035016),
([w116,w1,w3,w4],0x1041b035035012012016),
([w30,w1,w60,w4],0x1012c03501601d2012b031d19),
([w1,w2,w35,w62],0x1011a012b06719012b035031c),
([w117,w1,w2,w4],0x10618035031c012017017),
([w34,w1,w64,w4],0x1062035033c011a19012b012b),
([w1,w2,w66,w38],0x1011a012f04701319035031c),
([w118,w1,w2,w3],0x1047035031c011a012012),
([w18,w68,w2,w3],0x1047015011c04281906180129),
([w119,w0,w2,w4],0x10618012012035037013c),
([w120,w0,w1,w3],0x1035012012047035013e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D2 : List StD := ([
([w56,w54,w3],0x10129043d0129),
([w58,w60,w4],0x1012c035016),
([w1,w64,w62],0x1012b012b033c),
([w68,w2,w66],0x1047015011c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
def b6_D1 : List StD := []
theorem b6_I1 : LevelN true b6_T 1 b6_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C2x0 : levelOK true b6_T b6_t 1 (b6_D1.map Prod.fst) ((b6_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I2 : LevelN true b6_T 2 b6_D2 := levelStep b6_B b6_W b6_I1 (chunks 16 b6_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C3x0 : levelOK true b6_T b6_t 2 (b6_D2.map Prod.fst) ((b6_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := levelStep b6_B b6_W b6_I2 (chunks 16 b6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x0 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x1 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x2 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x3 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x4 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  · exact b6_C4x1
  · exact b6_C4x2
  · exact b6_C4x3
  · exact b6_C4x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x0 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x1 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x2 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 16 b6_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
  · exact b6_C5x1
  · exact b6_C5x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C6x0 : levelOK true b6_T b6_t 5 (b6_D5.map Prod.fst) ((b6_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN true b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 16 b6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  ))
theorem b6_L : LowN true b6_R b6_T 7 := lowSearch b6_B b6_I6 (by decide +kernel)
def b7_T : Nat := 0xe800e800e800e800e800e800e800e800
def b7_R : List Nat := [0, 1, 2, 3]
def b7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b7_B b0_B b0_L (by decide +kernel)
def b7_Z : List SliceD := [(0xff00,4,[0, 1, 2])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],[[]])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_P : List Nat := [0]
noncomputable def b7_D4 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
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
theorem b7_L : LowN true b7_R b7_T 5 := lowSearch b7_B b7_I4 (by decide +kernel)
def b8_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b8_R : List Nat := [0, 1, 2, 3]
def b8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[(7,6),(9,8),(7,5),(10,8),(7,3),(12,8),(9,1),(10,2),(12,4),(11,3),(13,5),(10,3),(14,6),(9,3),(9,5)],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_P : List Nat := [116,117,118,119,120,121,122,123,220,124,125,126,128,127,129,130]
noncomputable def b8_D5 : List StD := ([
([w0,w1,w2,w3],0x105671a190347181903456190127181901256190123419)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D4 : List StD := ([
([w17,w0,w1,w2,w3],0x105607180560271805602419071b0560301),
([w0,w1,w27,w2,w3],0x1056071a056037180356040171801560201319),
([w28,w0,w1,w2,w3],0x1056071805601718015601419071805190302),
([w29,w0,w1,w2,w3],0x10560371803560271805603219071805190401),
([w30,w0,w1,w2,w3],0x1071a0340340271802619034071c0503401),
([w0,w1,w2,w31,w3],0x107180571a060340340340171802015190134),
([w32,w0,w1,w2,w3],0x1071a03403401718016190134071805031902),
([w33,w0,w1,w2,w3],0x10571a0340340271805219034071a06031901),
([w34,w0,w1,w2,w3],0x105603403401181e01560134070519031902),
([w0,w1,w2,w3,w35],0x101805190560319034034010271e056034),
([w36,w0,w1,w2,w3],0x10560340340218190560340705603401),
([w37,w0,w1,w2,w3],0x1056034034017190156013401805603402),
([w0,w40,w1,w2,w3],0x1071a071804619071d0503012012012012),
([w0,w1,w2,w41,w3],0x107180571a06037180403519012012012012),
([w42,w0,w1,w2,w3],0x1071a0371803619012012012071805040119),
([w43,w0,w1,w2,w3],0x10571a071805419012012012071a06030119),
([w0,w44,w1,w2,w3],0x10560371f03560180519040120120120119),
([w0,w1,w2,w3,w45],0x10705190560304181f0560119012012012),
([w46,w0,w1,w2,w3],0x10560741905601201201201805603012),
([w47,w0,w1,w2,w3],0x105603181903560120120120705604012),
([w0,w1,w5,w2,w3],0x10572801a0603403403190120120119012),
([w0,w1,w2,w3,w50],0x10705061a2803190340340119012012012),
([w51,w0,w1,w2,w3],0x10761903403401201201201a05034012),
([w52,w0,w1,w2,w3],0x1051a190340340120120120706034012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D3 : List StD := ([
([w17,w27,w2,w3],0x10560271a0560171b0156019),
([w0,w1,w121,w3],0x10560340340171801560134),
([w0,w1,w122,w3],0x105607180354012012012),
([w28,w29,w2,w3],0x1056014014032032019),
([w0,w1,w123,w3],0x1056037180356012012012),
([w0,w124,w1,w3],0x1034056034027180340152),
([w30,w1,w31,w3],0x1027180340340171c0190134),
([w0,w125,w2,w3],0x10560340340171801560134),
([w0,w126,w2,w3],0x1071a034034012012012),
([w32,w33,w1,w3],0x10340160160520352019),
([w0,w127,w2,w3],0x10571a034034012012012),
([w128,w0,w2,w3],0x1056027180560340340132),
([w0,w129,w2,w3],0x105603403401181b01560134),
([w130,w0,w2,w3],0x1056012012034034012),
([w0,w1,w131,w3],0x105603403401181c01560134),
([w132,w0,w1,w3],0x1034012012056034012),
([w0,w133,w2,w3],0x10560340340271a0560132),
([w134,w0,w2,w3],0x1056012012034034012),
([w0,w1,w64,w3],0x1056034034027180152034),
([w65,w0,w1,w3],0x1034012012056034012),
([w36,w37,w1,w2],0x103405603401701701e),
([w0,w40,w41,w3],0x107180371d019012012012),
([w135,w1,w2,w3],0x1056037180356012012012),
([w136,w1,w2,w3],0x1071a034034012012012),
([w42,w43,w0,w3],0x101203601360540154019),
([w137,w1,w2,w3],0x10571a034034012012012),
([w138,w1,w2,w3],0x10560718056012012012),
([w1,w139,w2,w3],0x10560120120371b0356012),
([w140,w1,w2,w3],0x1056034034012012012),
([w0,w1,w141,w3],0x10560371d0356012012012),
([w142,w0,w1,w3],0x1034012012056034012),
([w143,w1,w2,w3],0x105604181a056012012012),
([w144,w1,w2,w3],0x1056034034012012012),
([w0,w1,w145,w3],0x105607180354012012012),
([w146,w0,w1,w3],0x1034012012056034012),
([w46,w47,w0,w2],0x1012056012031801201f),
([w1,w2,w93,w3],0x10120571c012034012034),
([w94,w1,w2,w3],0x1056034034012012012),
([w0,w2,w95,w3],0x10340571d034012012012),
([w96,w0,w2,w3],0x1056012012034034012),
([w99,w1,w2,w3],0x10181a034034012012012),
([w100,w1,w2,w3],0x1056034034012012012),
([w0,w147,w2,w3],0x1071a034034012012012),
([w148,w0,w2,w3],0x1056012012034034012),
([w51,w52,w0,w1],0x1012034012034012028)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D2 : List StD := ([
([w115,w2,w3],0x1056012012),
([w116,w1,w3],0x1034012012),
([w149,w0,w3],0x10120340134)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
def b8_D1 : List StD := []
theorem b8_I1 : LevelN true b8_T 1 b8_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C2x0 : levelOK true b8_T b8_t 1 (b8_D1.map Prod.fst) ((b8_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I2 : LevelN true b8_T 2 b8_D2 := levelStep b8_B b8_W b8_I1 (chunks 16 b8_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C3x0 : levelOK true b8_T b8_t 2 (b8_D2.map Prod.fst) ((b8_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C3x1 : levelOK true b8_T b8_t 2 (b8_D2.map Prod.fst) ((b8_D3.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C3x2 : levelOK true b8_T b8_t 2 (b8_D2.map Prod.fst) ((b8_D3.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := levelStep b8_B b8_W b8_I2 (chunks 16 b8_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C3x0
  · exact b8_C3x1
  · exact b8_C3x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x0 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x1 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 16 b8_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  · exact b8_C4x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x0 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 16 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_L : LowN true b8_R b8_T 6 := lowSearch b8_B b8_I5 (by decide +kernel)
def b9_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b9_R : List Nat := [0, 1, 2, 3]
def b9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b9_B b0_B b0_L (by decide +kernel)
def b9_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[[]])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_P : List Nat := [0]
noncomputable def b9_D4 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
def b9_D3 : List StD := []
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C4x0 : levelOK true b9_T b9_t 3 (b9_D3.map Prod.fst) ((b9_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := levelStep b9_B b9_W b9_I3 (chunks 16 b9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C4x0
  ))
theorem b9_L : LowN true b9_R b9_T 5 := lowSearch b9_B b9_I4 (by decide +kernel)
def b10_T : Nat := 0xfcecf800a0000000fcecf800a0000000
def b10_R : List Nat := [0, 1, 2, 3, 4, 5]
def b10_E : List (Nat × Nat × Nat) := [(0,28,29),(1,41,43),(2,25,29),(3,21,29),(4,13,29),(5,11,43)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]) := mkSlice (w:=4) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xffff0000ffff0000,7,[0, 3, 1, 2, 5]) := mkSlice (w:=16) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S3 : SliceN true b10_R b10_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S4 : SliceN true b10_R b10_T (0x2222222222222222,5,[3, 4, 5, 2]) := mkSlice (w:=1) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S5 : SliceN true b10_R b10_T (0x2020202020202020,4,[3, 4, 5]) := mkSlice (w:=5) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S6 : SliceN true b10_R b10_T (0xaa00aa00aa00aa00,4,[1, 4, 2, 5]) := mkSlice (w:=9) b10_B b1_B b1_L (by decide +kernel)
theorem b10_S7 : SliceN true b10_R b10_T (0xaaaa0000aaaa0000,4,[1, 3, 2, 5]) := mkSlice (w:=17) b10_B b1_B b1_L (by decide +kernel)
theorem b10_S8 : SliceN true b10_R b10_T (0xcc00cc00cc00cc00,6,[0, 2, 4, 5]) := mkSlice (w:=10) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S9 : SliceN true b10_R b10_T (0x3333000033330000,5,[0, 3, 5, 2]) := mkSlice (w:=16) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S10 : SliceN true b10_R b10_T (0xf0f00000f0f00000,5,[1, 0, 3, 5]) := mkSlice (w:=20) b10_B b9_B b9_L (by decide +kernel)
theorem b10_S11 : SliceN true b10_R b10_T (0xff000000ff000000,4,[0, 1, 5, 2]) := mkSlice (w:=24) b10_B b1_B b1_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]),(0xffff0000ffff0000,7,[0, 3, 1, 2, 5]),(0xffffffff00000000,7,[0, 1, 2, 3, 4]),(0x2222222222222222,5,[3, 4, 5, 2]),(0x2020202020202020,4,[3, 4, 5]),(0xaa00aa00aa00aa00,4,[1, 4, 2, 5]),(0xaaaa0000aaaa0000,4,[1, 3, 2, 5]),(0xcc00cc00cc00cc00,6,[0, 2, 4, 5]),(0x3333000033330000,5,[0, 3, 5, 2]),(0xf0f00000f0f00000,5,[1, 0, 3, 5]),(0xff000000ff000000,4,[0, 1, 5, 2])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,b10_S6,b10_S7,b10_S8,b10_S9,b10_S10,b10_S11,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(8,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(9,[]),(10,[]),(8,[(0,0,1)]),(3,[(0,0,2)]),(6,[]),(2,[(0,0,1)]),(3,[(0,0,3)]),(8,[(0,0,2)]),(7,[]),(3,[(0,0,4)]),(8,[(0,0,3)]),(2,[(0,0,4)]),(0,[(3,0,4)]),(1,[(3,0,4)]),(2,[(3,2,4)]),(3,[(0,2,3)]),(8,[(0,1,2)]),(3,[(0,2,4)]),(8,[(0,1,3)]),(0,[(0,2,3)]),(11,[]),(3,[(0,3,4)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(2,[(0,1,4)]),(8,[(0,2,3)]),(0,[(0,3,4)]),(8,[(3,0,3)]),(3,[(0,0,2),(2,1,5)]),(10,[(3,0,3)]),(8,[(3,0,1)]),(8,[(3,0,2)]),(3,[(0,0,3),(2,4,5)]),(3,[(0,0,4),(2,3,5)]),(3,[(3,0,2)]),(0,[(2,2,4)]),(3,[(3,0,3)]),(2,[(0,0,4),(2,1,5)]),(0,[(2,3,4)]),(3,[(3,0,4)]),(8,[(0,0,3),(2,2,4)]),(8,[(3,1,3)]),(8,[(3,2,3)]),(3,[(3,1,3)]),(9,[(0,1,3)]),(10,[(0,0,3)]),(8,[(2,0,1)]),(3,[(0,2,3),(2,0,5)]),(3,[(0,2,3),(2,1,5)]),(8,[(3,1,2)]),(3,[(0,2,3),(2,4,5)]),(1,[(3,3,4)]),(8,[(0,1,3),(2,0,4)]),(3,[(2,0,2)]),(1,[(2,3,4)]),(3,[(3,2,3)]),(3,[(3,2,4)]),(8,[(0,1,3),(2,2,4)]),(3,[(0,3,4),(2,0,5)]),(8,[(2,0,2)]),(8,[(2,1,2)]),(3,[(2,0,3)]),(8,[(2,0,3)]),(1,[(0,3,4),(2,1,5)]),(2,[(0,1,4),(2,0,5)]),(3,[(2,2,3)]),(8,[(2,1,3)]),(3,[(3,3,4)]),(0,[(0,2,4),(2,3,5)]),(8,[(2,2,3)]),(1,[(0,3,4),(2,2,5)]),(8,[(0,2,3),(2,0,4)]),(2,[(2,0,4)]),(3,[(2,0,4)]),(8,[(0,2,3),(2,1,4)]),(3,[(2,2,4)]),(0,[(0,3,4),(2,2,5)]),(3,[(2,3,4)]),(2,[(2,1,4)]),(3,[(0,2,3),(1,1,5)]),(8,[(0,1,3),(1,0,4)]),(8,[(0,1,3),(1,2,4)]),(9,[(3,2,3)])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[(29,28),(31,30),(50,48),(43,42),(44,40),(53,52),(44,36),(50,34),(44,12),(31,27),(31,23),(43,41),(29,13),(43,11),(53,49),(43,35),(50,18),(31,15),(60,56),(54,52),(60,52),(51,49),(51,19),(51,35),(46,14),(29,25),(53,37),(46,42),(53,21),(45,41),(58,56),(58,26),(29,21),(58,42),(45,13),(45,37),(59,57),(59,27),(54,38),(54,22),(60,28),(29,57),(43,27),(47,15),(55,23),(61,57),(43,15),(62,30),(53,57),(43,39),(43,57),(46,38),(50,42),(50,30)],[],[[]])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_P : List Nat := [116,141,127,119,128,148,131,129,123,120,220,124,118,121,6,132,130,122,126,117,133,125,1,135,8,5,144,4,11,0,2,136,145,142,7,3,25,139,32,140,149,15,14,134,27,31,22,17,9,23,29,33,30,138,150,16,143,137,18,28,13,52,24,146,12,51,10,26,48,156,59,151,19,20,21,64,55,153,49,56,34,57,78,154,65,39,54,147,36,53,70,47,40,42,83,44,71,152,75,45,77,58,69,61,73,72,63,68,74,164,158,62,35,60,66,67,86,41,82,85,84,76,79,80,43,46,162,38,155,166,159,160,37,161,157,81,50,169,165,167,168,163,87,88,89]
noncomputable def b10_D9 : List StD := ([
([w0,w1,w2,w3,w4,w150],0x105194c183c1b02b72f283c1b05194c72f1b02e1a3f183c1b05194c1a3f1b02e3f2972f1b032f1c3c181b031d2f54c1b02a2f1d2b301a3f1d2f2e1b0143e1c3c1b0143e194c1b013e1e2a2f1b013e41a3f1b012c3e1d2f1b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
noncomputable def b10_D8 : List StD := ([
([w17,w0,w1,w2,w3,w4,w150],0x104b51902f2b702f4b701f2e1a01f4b1a01f2f703a2f03a2f03a2b2f03a2f03e11e03e4b1903e2f2a03e11a1f03e2f03a183c1b03a4c2d4b03a2f2b03a2e3f1f03e02f),
([w30,w0,w1,w2,w3,w4,w150],0x10519391818b1b02b7692818b1b0519397691b03f181a1b03f1a5c03f71a1b01f3181b01f2d31d01f2b31d03f31f03e41c1b03e4193903e42a1b03e3f03e41d1f01f183c1b01f194c1b01f72f1b03e01f32f1b03f),
([w34,w0,w1,w2,w3,w4,w150],0x10519189187d1b02f2a281b02f2a4802e1a1f187d1b05191891a1f1b02f2a291b02f31c1b02f531d02f31d02f33803e1c1e1b03e191e1b03e2f03e1a1e1b03e2f1d0181c3c3d7d1b05194c3d1891b03e02e1a1f3d1b02f31d02f),
([w18,w0,w1,w2,w3,w4,w150],0x104c18191b02b75b28781b04c7195b02e1a1f18781b04c1a191f02e291f75b1b033a5b181c1b04c3193a02b2a5b31d02e1a1f33803e41c1b03e4c03e42a1b03e41a3903e41d4b0185a3c6e781b03e02b75b5a1b02e1a1f5a1b033a2f7a5b04c),
([w151,w0,w1,w2,w3,w4,w150],0x103c51c2803c2b1c2805197b7681b03c2e1c2805197b1a1f1b02e291f7681b03c1c28052d7b33a6802b2a6831d02e1a1f33803e3c03e1191b03e12a1b03e11a1b03e12c03e054c4e7b1b02b7681b02e291f1b031d3a2f6803c),
([w0,w40,w1,w2,w3,w4,w150],0x104b51902f2b702f4b703f181a203f4b1a03f2f703a2f03a2f03a2b2f03f2f03a3c581b03a2d4b03a2f2b02f03f03a1403a4b403a2f2a03f3a403a12c03a12c),
([w0,w20,w1,w2,w3,w4,w150],0x104c54a02f2b704c2f701f21a04c1f1a01f2f703a2f04c2f03a2b2f03a2f03a283c1b02f03a2f2b03a2e1f04c03a1404c3a403a2f2a03a1403a12c03a12c),
([w0,w152,w1,w2,w3,w4,w150],0x103c4b503c2f2b02f4b703c1f201f4b1a01f2f703c2f03a2f03a2b2f03a2f02f03a194b03a2f703a3f1f7903c03c3a103a4b403a2f2a03a1403a12c03a14),
([w0,w152,w2,w3,w4,w150],0x103c51c3b03c2b1c3b05194b72f1b03c21c1b021a1f194b1b02291f72f1b02f05194b31d02b72f1d3a1b02791f33803c11c3a0143a194b1b011e3a2a2f1b0143a1a1f0143a31d),
([w153,w0,w2,w3,w4,w150],0x103c5182803c2f2b02f2b703c21858021a19a1919b1b02f2b703c118580141991919b1b02f2b2a01421a19919a1b03c1c2f02f31d02f2b2a02f33802f31d),
([w0,w1,w5,w2,w3,w4,w150],0x1051939185f1b02f7281b02f7193903f18291b03f19291b03f2f0181c5f1b0519391b03f02f02f31c1b02f531d02f31d03f2f302f31b0141f1c5f1b0141f19391b02f71e1b03f4291b0141f1b02f131d),
([w0,w1,w6,w2,w3,w4,w150],0x104c18191b02b76a287f1b04c7196a03f181a1b03f4c03f71a1b039183c1b03f03972f1b04c031f6a181c1b04c3191f02b2a6a31d03f31a7903933a2f0141f1c7f1b04c4194e011e1f2a6a1b03f41a4903943e1b012c1f31d),
([w0,w1,w154,w2,w3,w4,w150],0x103c5182803c2b182805193974d1b03f3c03f2191b03f271b03f054a391b02b2a4d1b03c03c181f1b052d3931f4d02b2a4d31d03f22e03381f4d03c118280141f19391b011e1f2a4d1b03f241b011e1f1b012c1f31d),
([w0,w1,w2,w8,w3,w4,w150],0x104c18191b02f7281b04c2f0187c5d1b81b02f04c021a39187c1b04c1a194a02f72a021a395d1b02f31c1b04c2f302f31d02f318802f233801418c1c7c1b04c4194e02f72a01418c5d1b01421a3918c1b02f131d),
([w0,w1,w2,w155,w3,w4,w150],0x103c5281b03c2f02f6191b02f055e591b03c03c2283b021a6d195e1b02f6291b021a6d1b03c2f3b02f531d02f2b602f31d02f233803c1286e0146b195e1b02f2b1e1b0146b1b01421a6b6d1b02f131d),
([w0,w1,w2,w3,w156,w4,w150],0x104c3c04c03c03c6181b04c571b06484f1b03c2181c04c51a1b0229391b02293974f1b03c181c04c52d031d4f4b062b4f31d022e3934f4b03c1181c04c541b011e6c1b011e6c2a4f1b01421a396c1b012c31d4b4f)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
noncomputable def b10_D7 : List StD := ([
([w157,w0,w1,w2,w3,w4,w150],0x104b51901a96701a94b701f21a01f4b1a01f1a9703a1a903a1a903a2b1a903a1a9019911e01994b1901991a92a019911a1f01991a9103a04b519062a3d1a901f21a01991d3c019911e),
([w59,w0,w2,w3,w4,w150],0x104b51906769281e91b04b51901f21a01f4b1a01f22903a1403a4b403a11e03a1403a3181b03a31d03a31d03a33803a14),
([w158,w0,w1,w2,w3,w4,w150],0x1051918280697281b06974801f181a1b01f1a2901f69701f6901f6901f31d01f33801f41c1b01f41e01f692a01f41e01f41e0183c6f1b05194c1b01f03d01f69011f1b),
([w159,w0,w1,w2,w3,w4,w150],0x103918191b06718280397195901f181a1b01f1a5c01f71a1b01f3181b01f39301f2b31d01f33801f41c1b01f39401f42a1b01f43901f431d0183b3c1b01f0673d1b05a01f32f1b039),
([w160,w0,w1,w2,w3,w4,w150],0x1018b51828018b61828067519018b1f201f21a01f271b018b1f1801f2d31d01f2b31d01f22e018b1f101f1401f12a1b01f1401f12c01f054a4c1b062f1981b0491f1b01f32f1b01e1f1b),
([w30,w34,w1,w2,w3,w4,w150],0x1051918280692a281b0692a4801f181a1b01f1a5c01f691b01f6901f6901f31d01f33804181c1b051943903e01f41a3d01f6901f181e1b01f191e1b01f692a03e01f31e2f0691f),
([w30,w151,w1,w2,w3,w4,w150],0x1018b51c28018b61c28067519018b1f2801f1a5c01f71a1b018b1f5801f2d31d01f2b31d01f33803e054e43906741b01f41a1b01f431d018b1f101f1191b01f171b03e01f12c018b1f),
([w153,w30,w0,w2,w3,w4,w150],0x1018b51828018b69606967019a18b18019a1a5c019a697019918b5801994191b90199692a019919a018b1f1801f1919b1b01f6970199019a03a06931d06962a019a6930199691d01f693),
([w30,w0,w1,w5,w3,w4,w150],0x1051918280697281b069719390181c1a1b05191a5c03f01f6901f6901f31d01f6901f41c1b01f4193901f691b01f41a1b01f431d01f18291b01f19291b01f6970691f01f3292f03f),
([w30,w0,w1,w154,w3,w4,w150],0x1018b51828018b6182806751903f054a1a5c062a1a1b018b1f1801f2d31d01f2b31d01f338018b1f2801f4193901f42a1b01f41a1b01f431d018b1f201f2191b01f271b018b1f01f22e03f),
([w30,w0,w1,w2,w8,w3,w4,w150],0x101828071828069190181b805060181c01a5c072a01a5c03181c031d031d03188033804181c04390472a043e1b018c1a0431d0186f0194a0719801f5d1b02032f4b01),
([w30,w0,w1,w2,w155,w3,w4,w150],0x10519018b60651901805590701a283b0519061a1b01a3f1b03283b052d062b031d033804286e05190641b043e1b06b1a0431d0283b0519062f1b01f1b02032f1b01),
([w30,w0,w1,w2,w3,w156,w4,w150],0x1018b502801906706706480181c051a5c01a5c06703181c052d031d062b033804181c05439043e1b062a06c1a0431d0186f054c1b01f1b06702034f4b01),
([w158,w34,w0,w1,w2,w3,w4,w150],0x105190182805190181c051901a2903181c052d031d03380181c051901f2a01a29031d0181c05190701f3d031d040186f051901f02033a2f01b03f),
([w132,w0,w1,w2,w3,w4,w150],0x10519182803d7281b03d74801f24901f24901f3d701f31828d01f2d31d01f3d701f22e01f41c1b01f41e01f41e01f241e01f41e03d1c3c1b03d4a4c1b01f01a1f3d01f3d3801f41e),
([w161,w34,w0,w1,w2,w3,w4,w150],0x1018280182802a48021a021a022903181c031d031d022e0181c0194e018c2a021a031d0181c01893d07021a031d0401819e0505a021a031ca05d04c),
([w161,w0,w1,w2,w3,w4,w150],0x1018918191b05b7281b01895b7021a181c01891a194a05b72a05b31c1b01895b305b31d05b2338018c41c1b018c1894018c5b2a018c41e018c5b1d01819e3c1b03d05a021a3f1b05b31ca05d),
([w63,w0,w1,w2,w3,w4,w150],0x101895181ae03d7281b01893d7021a181c018951a1b03d72a03181c2881b018952d03d72a022e33803d41c1b01893d403d41e03d41e03d41e03d283c1b0191893d01895a03d293f1b03d1d3a2f01895d),
([w162,w34,w0,w1,w2,w3,w4,w150],0x1051902a1c280519021a021a0229031c58052d031d022e01c6e051906b2a021a031d07d3d051906021a031d01018051891b01b0249031d01b03c),
([w162,w0,w1,w2,w3,w4,w150],0x107d51c2807d68606862a07d21c28021a5190686291b07d681c068531d06862b068233806b7d106b1191b06b682a06b11a1b06b68103d054c1b07681b02493f1b06831d046b1b),
([w163,w0,w1,w2,w3,w4,w150],0x107d51819e07d3d603d62a07d2186f021a51903d6291b07d1a96f01a9531d03d62b01a9233807d3d103d1191b03d11e03d11a1b03d1a9101c7d3d03d194c1b07d63e03d1a3f1b03d1a91d07d1a9),
([w34,w18,w1,w2,w3,w4,w150],0x1018918191b05b2a281b01895b2a021a181c01891a191f05b2a291b05b31c1b01895b305b31d05b23380186e1e1b03e05b2a1e5a021a1e1b05b37a04181c1b01894193d03e021a41f05b31d01895b),
([w34,w151,w1,w2,w3,w4,w150],0x107d51c2807d68280682a4807d21c28021a5190682a291b07d681c068531d06831d068233803e054e1e1b0682a1e1b02491e1b06831d07d11c3d015191b03e0121a1b068131d07d68),
([w34,w0,w152,w2,w3,w4,w150],0x107d51c3b07d2f3b02f2a4807d1f201f21a01f2f2902f03a31d03a2f1d03a33807d3a1c03a191e1b03a2f03a1a1f03a31d07d1c6f05194b1b03a01f21a03a31d02f),
([w34,w0,w1,w5,w2,w4,w150],0x10519182801f18291b01f19291b0181c2a1b05192a4803d01f2f01f2f01f33801f2f01f1c1e1b01f191e1b01f1e291b01f2a1e1b01f31d07181c1b051973901f7293d01f01f2f02f),
([w34,w0,w1,w6,w2,w3,w4,w150],0x1018280182802a480181c01891a01a2a1b0183b0502a480203181c031d031d033803380181c0194e01f2a01a4901e3e1b031d0181c0194c1b0601a4903d391b031d01),
([w34,w0,w1,w154,w2,w3,w4,w150],0x1051901828051907d202519022a1b01c054a02a3d1b01a03181f052d031d022e033801828051901f2a021e1b01e3e1b031d01828051906023f1b03d1b031d01),
([w34,w0,w1,w2,w155,w4,w150],0x107d5281b03d05592a4807d2283b021a519021a2a1b07d2f3b02f531d02f31d02f233806b7d2806b191e1b06b2a1e1b06b1a1e1b06b2f1d07d6283d065191b06b7d021a61b02f631d02f),
([w34,w0,w1,w2,w3,w156,w4,w150],0x10189180280190182a1b052a4802a48021a021a0229022903181c052d031d031d022e0181c051e1b01e3e1b06c2a021a031d0181c054c1b03d1b06021a031d01),
([w159,w18,w0,w1,w2,w3,w4,w150],0x1018280670670181c01a5c06703181c031d062b033804181c01f19062a04390431d0186e04e06701f5a037a0390183b01f06702033a5b03903f),
([w164,w0,w1,w2,w3,w4,w150],0x105a18191b067182805a7195901f22901f5a1901f22901f3181b01f5a301f2b31d01f22e01f41c1b01f39401f42a1b01f243901f431d05a1c3c1b01f05a2a3d1b01a1f5a01f5a38039),
([w161,w18,w0,w1,w2,w3,w4,w150],0x1018280718280748021a021a022903181c031d031d022e04181c018c190472a021a0431d0186e04e05a7021a037a01e01819e03d06021a031ca05d03d),
([w67,w0,w1,w2,w3,w4,w150],0x105a18191b05b6281bd05a5b19021a181c05a1a194a05b6291b05b31c1b05a5b305b62b05b233805a41c1b05a41e05a5b1e05a41e05a5b1d05a183c1b05b3d075a5b05a1a3f1b05a5b305b5d),
([w165,w18,w0,w1,w2,w3,w4,w150],0x101828067067021a021a022903181c031d062b022e04181c06c19062a021a0431d0785a05067021a037a0106e01b065b1b0229037a01b03c),
([w165,w0,w1,w2,w3,w4,w150],0x107b7850786182807b5190782181c07b519022967078181c07b52d062b31d022e33806c78106c7b406c12a1b06c1406c12c05a04e7b1b062f1b02293f1b037a3a2f01e6c1b),
([w166,w0,w1,w2,w3,w4,w150],0x10785a507866e19e05a51907826e3b05a5190229670786e3b05a52d062b31d022e3380785a105a1405a12a1b05a1405a12c018785a07853e05a73d1b05a1a3f1b05a33a2f07814c),
([w18,w151,w1,w2,w3,w4,w150],0x107b781c07861c2807b7195907821c2807b1a191f0229670781c5807b3193a062b31d022e33803e07b4191b06741b024941f044b31d07811c5a03e01671b0121a1b012c37a07b78),
([w18,w0,w152,w2,w3,w4,w150],0x10784b1c07861c3b04b719590781f201f4b1a01f22905b03a31d03a31d03a3380783a1c03a4b03a42a1b03a41a1f03a44b0781c3b03a0672f1b01f21a03a37a04b),
([w153,w18,w0,w2,w3,w4,w150],0x1019b78180785b6019b5b707821858019b1a191f05b6701997858019919b01995b2a019941a1b9078186e019905b67021a19a1b019b03a019b5b305b62a05b33801995b1d05b37a),
([w18,w0,w1,w5,w2,w3,w4,w150],0x10182807182807390181c0191f01f70181c0194c1b060203181c031d031d0338033a5b04181c01f190471b0439043e1b0431d0186e05072f1b0293f1b05a1b037a01),
([w18,w0,w1,w154,w2,w3,w4,w150],0x101828067067078202191ac026701c0191ac062a01a03181f031d062b022e033804182801f19062a02439043e1b0431d0186e05067023f1b05a1b037a01),
([w18,w0,w1,w2,w155,w3,w4,w150],0x1019281b07860619590180195907021a021a0229021a03283b031d062b031d022e04286e06b190641b043e1b021a0431d0286e05062f1b05a1b021a037a01),
([w18,w0,w1,w2,w3,w156,w150],0x104c0786181b064819590782181c0229191ac022967078181c031d193a062b31d022e33806c781c06c4191b06c42a1b06c41a3906c41d4b0785185a06c7806751b021a51b052d37a04c),
([w160,w151,w0,w1,w2,w3,w4,w150],0x10519067067021a021a0267031c58052d062b022e018b1015190162a0121a012c018054e06701f1b031d0401f054a06198049033a6801b03f),
([w167,w151,w0,w1,w2,w3,w4,w150],0x1051906706701c280519067031c58052d062b033801f1c015190162a01491b012c018054e06701f1b031d0401f0519067020338013e3c03f),
([w167,w0,w1,w2,w3,w4,w150],0x101ee5182801ee6182806751901ee1f1801f492901f7492901f3181ee01f2d31d01f2b31d01f33801f1401f1401f12a1b01f1401f12c01f05194c1b0673d1b021f1b01f33801f14),
([w162,w151,w0,w1,w2,w3,w4,w150],0x10519062a062a021a021a0229031c58052d062b022e06b1c015190162a0121a012c06e054e0681b0249031d01e03d057b1b070249031d01b03d),
([w168,w151,w0,w1,w2,w3,w4,w150],0x10519071c280519021a021a0229031c58052d031d022e011c1be015190171b0121a012c06e054e0681b0249031d01e068280519060249031880683c03d),
([w168,w0,w1,w2,w3,w4,w150],0x101fd51c2801fd68280687191c801fd21c28021a519068719806831c1fd068531d06831d068233801be11e01be1191b01be681e01be11a1b01be68101be3d05194c1b06681b02493f1b06831880681e1be),
([w165,w151,w0,w1,w2,w3,w4,w150],0x10519067067021a021a0229031c58052d062b022e06c1c015190162a0121a012c01807b1b0670249031d0405a04e06681b0229037a01b04c),
([w169,w151,w0,w1,w2,w3,w4,w150],0x101c28067067021a021a0229031c58031d062b022e011c1cc014e1b0162a0121a012c01807b1b0670249031d0407b1c05067021a031d07b3c04c),
([w169,w0,w1,w2,w3,w4,w150],0x107b1fe1801fe6182807b74e1bc01fe2181c07b1a4e4a02296703181c1fe07b34e4a062b31d022e33801cc1401cc7b401cc12a1b01cc1401cc12c01cc7b057b1b0673d1b021a3f1b031d3a2f07b41cc),
([w151,w0,w1,w5,w2,w3,w4,w150],0x10519071c28051901c28051901f701c2805190602031c58052d031d0338033a6805f1015190171b01291b013e1b012c018054e072f1b0293f1b01b031d04),
([w151,w0,w1,w6,w2,w3,w4,w150],0x101c2806706701a1c2807b1a06701c2890506702031c58031d062b0338033807f101194e0162a011a49013e1b012c0180194e06701a490391b031d04),
([w151,w0,w1,w2,w8,w3,w4,w150],0x101c28071c2807b701c1b80506021a021a0229021a031c58031d031d03188022e018c1c01194e0172a013e1b0121a012c0180194e072a05d1b0249031d04),
([w170,w0,w1,w2,w3,w4,w150],0x104b519018d67018d4b7019a21a019a4b1a019a18d703a18d03a18d03a2b18d019a3a2e03a1403a4b403a18d2a019a3a403a12c03a04b5190673d18d019a21a019a33c03a14),
([w171,w0,w1,w2,w3,w4,w150],0x1019b54a019f67019b19f701f21a019b1f1a01f19f703a19f019b3a2d03a2b19f03a19f03a14019b3a403a19f2a03a1403a12c03a019f19b0673d19f01f21a019b33c03a14),
([w172,w0,w152,w2,w3,w4,w150],0x102994b502f73b29902f4b701f21a01f4b1a01f2f702f03a1d194b03a2f03a791f03a1403a4b403a2f1e03a1403a1402f04b51903a01f27902f03a14),
([w0,w152,w5,w2,w3,w4,w150],0x105f51c3b05f2f3b02f71918a05f1f1b01f19291b01f2f05f1c3b05194b1b01f02f02f01f31d01f2f701f33801f31b05f1f101f1401f2f1e01f1401f1401f14),
([w0,w152,w6,w2,w3,w4,w150],0x107f4b1c07f61c3b04b7195907f1f1b01f4b01f71a1b07f7e1c01f0672f7e1b04b06a01f31d01f31d01f33801f33807f1f101f4b401f11e01f1401f1401f14),
([w0,w152,w154,w2,w3,w4],0x10674d197e1b01f2191b01f271b054a7e1c1b062a4d3b1b03c01f31d01f31d01f233801f33801f1401f11e01f1401f11e01f14),
([w0,w152,w2,w8,w3,w4,w150],0x107c4b1c07c2f3b02f4b07c1c18e02f04b07c21c1b04b1a194a02f72a021a1f1b02f04b31d02f4b704b318804b33807c11c6f04b4194e02f72a0143a1b01421a04b431d),
([w153,w0,w6,w2,w3,w4,w150],0x1019b7f1807f6a6019b6a7019a7f18019a19b019a6a707f1b918019a06a1b97019b07f11858019b4194e06a62a019a41a4901b941991b01f019b6a306a62a019a6a306a1b9306a31d),
([w158,w0,w1,w5,w2,w3,w4,w150],0x1051907182805190181c051901f70181c051902a01a03181c052d031d0338031f6904181c0519041e041e01f1b041e0186f051901f03d03e031f2f01),
([w94,w0,w1,w5,w2,w3,w4,w150],0x1051907182805190181c051901f70181c051902a01a03181c052d031d0338031f1ba01181c015190171b01291b01f1b012c0181c054e01f0293f3d03e031d04),
([w94,w0,w1,w2,w3,w4,w150],0x10519182801ba7281b01ba74801f181a1b01f1a2901f1ba701f1ba01f1ba01f31d01f33801f11c1af01f1191b01f1ba2a01f11a2901f12c0181c3c1b054e4c1b01f01ba1f01f1ba041f1b),
([w96,w0,w5,w2,w3,w4,w150],0x10519182802f7281b02f71918a01f18291b01f19291b01f2f0181c19d1b05194b1b01f02f01f1401f1401f2f1e01f1401f1401f3181b01f31d01f2f702f02f01f14),
([w96,w0,w2,w3,w4,w150],0x104b51902f6702f4b701f21a01f4b1a01f2f703a1403a4b403a2f2a03a1403a3181b03a31d03a2f702f03a14),
([w0,w1,w173,w5,w2,w3,w4,w150],0x10182807182807390181c0194a06a290181c0391b02a01a01818e0503905d04c03181c031d031d0338036a1b031f2f014014011e014014014012c),
([w0,w1,w173,w2,w3,w4,w150],0x103918191b06a7281b06a397039181a1b0391a2906a39701818e3c1b05391b03905d06a31c1b06a39306a31d06a39306a33a1b014181c0394194e06a72a03941a490143e1b06a131d),
([w98,w0,w1,w5,w2,w3,w4,w150],0x1051828071828057390181c05291b01a8290181c0391b02a01a03181c052d031d0338031a81b014014011e014014012c018280190390293f3d04c031d011e),
([w98,w0,w1,w2,w3,w4,w150],0x10395181aa01a87281b01a8397039181a1b03951a2901a839701a831c1b01a839501a831d01a8393014181c039541b01a872a03941a4901a8131d018283c1b019391b03901a818a01a831d011e3e1b),
([w0,w1,w174,w5,w2,w3,w4,w150],0x1051907182805190183b051906d705f1b0519060201c05391b01b01b03c03183b052d031d0338034d1b031f2f014014011e014014011f1b012c),
([w0,w1,w174,w2,w3,w4,w150],0x105f5182805f4d604d6706d5f206d2191b06d4d701c5f1b054c1b02a4d1b01a6d1b05f4d3b04d531d04d62b06d4d204d33a1b05f1182801451904d61e1b06d241b013e1b04d131d),
([w175,w0,w1,w5,w2,w3,w4,w150],0x10519071c1b051901c291b0519018d2905f1b05190602031c58052d031d03380318d1b014014011e014014012c018051905f3f05f3d03c031f2f014),
([w175,w0,w1,w2,w3,w4,w150],0x105f51c18e05f18d6018d6701ce5f201ce2191b01ce18d705f18d1c018d531d018d62b01ce18d205f11c6f014519018d61e1b01421ce1b018d131d0185f1b05194c1b05f63f05f18d018d33a1b0143e1b),
([w0,w1,w5,w6,w3,w4,w150],0x103918191b06a7281b06a39703918291b03f06a3970181c1a1b0391a191b03f06a18a06a31c1b06a39306a31d06a39306a31a1b014181c0394194e06a71e1b0394291b0141a4906a131d),
([w0,w1,w5,w154,w3,w4,w150],0x105f5182805f4d2804d7193903f054a291b04d7291b05f2181b025191b03f05f4d05f4d1b04d531d04d31d04d33804d231b05f1182801451904d71e1b011e291b01421b04d131d),
([w0,w1,w5,w2,w155,w4,w150],0x105f5281b02f0559718a06d5f2806d19291b06d7291b05f6281b065191b06d5f02f05f2f3b02f531d02f31d06d2f302f631b05f1286e01451901471b06d4291b01461b02f131d),
([w0,w1,w5,w2,w3,w156,w4,w150],0x105f502801907181b05739072f1b0181c05291b0293f1b04f290181c054c1b01b060203181c052d031d031d0338034f4b014014011e011e014014012c),
([w0,w1,w176,w2,w3,w4,w150],0x107f39507f6182803951907f39203921a039271b03904a391b06483d1b029391b07f181c03952d062b31d03922e03383a2f07f1181c039519011e62a03921a011e3e1b012c31d),
([w0,w1,w6,w154,w3,w4,w150],0x107f391807f618280397195903f0391a191b062a1a1b07f39203f039271b07f3907f181f1b0393191f062b31d03381a7903922e07f118280394194e011e62a011e1a49039241b012c31d),
([w0,w1,w6,w2,w155,w3,w4,w150],0x1019281b07f6061959018019590701a283b06d19061a1b01a3f1b0283b05062f1b0391b0203283b031d062b031d03380338014014011e014014014012c),
([w0,w1,w6,w2,w3,w156,w150],0x104c07f6181b0648195907f39180391a191b03971a1b07f39507f39039571b04c07f181c031d191f062b31d03931a7903952d07f1181c011e194e011e62a03941a49039541b012c31d),
([w160,w0,w1,w154,w2,w3,w4,w150],0x10519067067018b202519026701c054a062a01a03181f052d062b022e03380140140162a01401f1b012c01f054a0619801b03e031f4d01e),
([w177,w0,w1,w154,w2,w3,w4,w150],0x1051906706701f1802519026701c054a062a01a03181f052d062b022e0338018280519062a021e1b01f1b031d01f0519062a023f3c03e031d01),
([w177,w0,w1,w2,w3,w4,w150],0x101ea5182801ea6182806751901ea1f201f21a01f271b01ea1f1801f2d31d01f2b31d01f22e01f1c1e1ea01f191e1b01f2a1e18f01f21a01f31d01f05194c1b062a3d1b01f21a01f31d011f1b),
([w0,w1,w174,w154,w2,w3,w4,w150],0x1051906706706d1802519026703b054a04d1b02901b05391b02a01b03d03181b052d062b022e0338031f4d014014011e014011e011f1b012c),
([w178,w0,w1,w154,w2,w3,w4,w150],0x10519018280519021828f02519022a1b03b054a04d1b02903181b052d031d022e0338014014011e014011e012c04d2805190604d3c03d031d011e),
([w178,w0,w1,w2,w3,w4,w150],0x101e85182801e84d2804d2a4801d81e8201d82191b01d84d2904d33b1e804d531d04d31d01d84d2014182801451904d2a19801421d81b04d131d04d283f05194c1b064d1b04d293c04d31d011e3e1b),
([w0,w1,w176,w154,w2,w3,w4,w150],0x1051906706707f202519026701c0391b062a01a03904a064801b04c03181b052d062b022e03380338014014011e014011e011e012c),
([w179,w0,w1,w154,w2,w3,w4,w150],0x10182806706703918024a1b026701c0391b062a01a03181b031d062b022e0338014014011e014011e012c03905067023f3c04c031d014),
([w179,w0,w1,w2,w3,w4,w150],0x101db391801db6182803974a19c01db39203921a039271b03181c1db03934a1ac062b31d03922e014181c03944a1ac011e62a03921a012c31d03905391b0673d1b03921a031d3a2f0143e1b),
([w0,w1,w154,w2,w8,w3,w4,w150],0x10182807182804d190181b8050607c202194a0272a023f1b01c0194a072a05d1b01a03181b031d031d03188022e0338014014011e014014011e012c),
([w161,w0,w1,w2,w8,w3,w4,w150],0x101828071828018970181b8059048021a021a0229021a03181c031d031d03188022e04181c041e041e018c5d021a041e01819e03d05a03e021a031ca01),
([w110,w0,w1,w2,w3,w4,w150],0x105d18191b01eb7281b01eb748021a181c05d1a194a01eb72a03181c1eb1b05d3194a05d72a022e338018c11c1ad018c5d19018c5d2a018c11a1b018c12c05d183c1b018c3d018c5a05d493f1b05d33a2f0418c5d),
([w0,w1,w173,w2,w8,w3,w4,w150],0x10182807182806a190181b8059018a0181c01a29072a0395d01818e01b03903f0203181c031d031d031880338032f4b014014011e014014014012c),
([w11,w0,w1,w2,w3,w4,w150],0x103918191b01ec7281b01ec39703925c0392194a01ec39703181c1ec1b0393194a05d72a03922e014181c0394194e05d72a03925c012c31d05d1c3c1b039194a03901a395d05d383a2f05d1e3e1b),
([w0,w1,w2,w180,w8,w3,w4,w150],0x10182807182805e707c5d050601b801b01b03c021a021a0229021a025c03181c031d031d0318803188022e014014011e0140118c1b014012c),
([w0,w1,w2,w180,w3,w4,w150],0x105e7c507c4f605e4f705d0595e1b0484f1b07c2181c05e51904f67025c3f1b07c4f1c05e4f504f62b04f318804f233807c1181c05e51904f62a013e1b01421a04f131d),
([w181,w0,w1,w2,w3,w4,w150],0x107c5d507c19f6019f6707c21b818e05d519019f6707c19f18e019f5d5019f62b019f233807c11b819e05d519019f62a01421a019f131d0187c5d07c19f07c64c05d1a3f1b019f5d305d43e1b),
([w0,w1,w2,w8,w155,w4,w150],0x105e7c1b02f05e7191b07c6285d02f05e7c07c2283b05e1a194a021a72a021a61b07c2f3b05e2f302f31d02f6318802f233807c1286e05e4194e01472a01461b01421a02f131d),
([w0,w1,w2,w8,w3,w156,w150],0x104c07c4f1b04f7191b07c5185d07c4f04c07c2181c0229194a04f72a021a51b07c4f1c04f31d04f31d04f5318804f233807c1181c011e194e04f72a01451b01421a04f131d),
([w162,w0,w1,w2,w155,w3,w4,w150],0x1051907d60651901c055902a021a021a0229021a03283b052d062b031d022e011e01519011e06b1b0121a012c03d055e1b01b03e0249031d04),
([w182,w0,w1,w2,w155,w3,w4,w150],0x1051906281dc0651901c055902a021a021a0229021a03283b052d062b031d022e04286e05190641b06b1b021a0431d06b28051906b3c03e021a037a01),
([w182,w0,w1,w2,w3,w4,w150],0x101dc51c2801dc1cf601cf62a01dc21c28021a51901cf6291b01dc1cf1c01cf531d01cf62b01cf233806b1dc1c06b4191c906b1cf2a06b41a1bb06b41d1cf06b3d05194c1b06b1dc021a3f1b037a3a2f016b1b),
([w0,w1,w174,w2,w155,w3,w4,w150],0x1051905f606519018055907022902519022906d1b01b055e1b01b03f01a03283b052d062b031d022e032f1b014014011e014014016b1b012c),
([w183,w0,w1,w2,w155,w3,w4,w150],0x1051906281da0651901805590701a283b0519061a1b06d1b03283b052d062b031d0338014014011e014014012c06d28051906d3c03f020338014),
([w183,w0,w1,w2,w3,w4,w150],0x101da5182801da1d9601d96706d1da1806d1a5c06d1d9701da1d93b01d9531d01d962b06d1d9301da11828014519011e61d91b06d41a49012c31d06d181da05194c1b06d1da026d1b03383a2f0143e1b),
([w0,w1,w2,w180,w155,w3,w4,w150],0x1051907c60651901805e1b0705d05901b04c021a021a0229021a025c03283b052d062b031d03188022e014014011e014016b1b014012c),
([w184,w0,w1,w2,w155,w3,w4,w150],0x1028591b06281dd06591b01805e1b07021a021a0229021a03283b031d062b031d022e014014011e014014012c05e3d0505e3c04c021a031d014),
([w184,w0,w1,w2,w3,w4,w150],0x105e1dd1801dd1fa605e1fa701dd2181c05e1a591cd01fa6701dd1fa1c05e3591fa062b31d022e33801dd1181c05e4591cb011e62a01421a012c31d05e5d055e1b05e1dd021a3f1b031d3a2f0143e1b),
([w0,w1,w2,w155,w3,w156,w4],0x103c05e4f1b04f6281b05e5181b05e4f03c05e51a1b0229283b04f6291b021a181c05e4f504f31d04f62b04f31d04f233805e541b011e286e04f61e1b014181c01421a04f131d),
([w165,w0,w1,w2,w3,w156,w4,w150],0x107b180280190670670648021a021a0229022903181c052d031d062b022e01401406c1b0162a014012c05a01b03e064f1b0229037a01e),
([w185,w0,w1,w2,w3,w156,w4,w150],0x105181df0280190670670648021a021a0229022903181c052d031d062b022e0181c051e1b06c1b062a021a031d06c1c06c3c03e062a021a031d01),
([w185,w0,w1,w2,w3,w4,w150],0x101fb1fc501fc6182801fb51901fc2181c01fb51902296701fc181c01fb52d062b31d022e33806c1c1e1fc06c191e1fb06c2a1e1ab06c1a1e1b06c1d1e1ab06c5a06c193c062a3d1b021a3f1b031d3a2f016c1b),
([w0,w1,w176,w2,w3,w156,w4,w150],0x107f50280190670670648021a021a0391b026703901b03f064802903181c052d031d062b022e0338014014011e011e014011e012c),
([w186,w0,w1,w2,w3,w156,w4,w150],0x10391802801906706706480181c05291b0391b06703181c052d031d062b0338014014011e011e014012c039054c3c03f06702034f4b014),
([w186,w0,w1,w2,w3,w4,w150],0x101ef39501ef6182803951901ef39180395190397295c03181c1ef03952d062b31d039329298014181c039519011e62a0394295c012c31d0390395190673d1b02391b033a2f1b0143e1b),
([w0,w1,w2,w180,w3,w156,w4,w150],0x105e1802801906706704f1b05d01b03d048021a021a02290229025c03181c052d031d062b03188022e014014011e011e016c1b014012c),
([w187,w0,w1,w2,w3,w156,w4,w150],0x105181df028019018481b05481b04f1b021a021a0229022903181c052d031d031d022e014014011e011e014012c04f4c04f3c03d060229031d011e),
([w187,w0,w1,w2,w3,w4,w150],0x101f81f9501f94f2804f19481f801f92181c021a51904f29481b04f31c1f904f531d04f31d04f2338014181c01451904f1e481bf01421a04f131d04f5d04f193c064f1b02293f1b04f31d011e3e1b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
noncomputable def b10_D6 : List StD := ([
([w0,w188,w2,w3,w4,w150],0x101e94b501e96182804b51901e91f201f4b1a01f22903a04b54a062a31d01f21a01e93a103a4b403a11e03a1403a11e),
([w59,w0,w2,w155,w3,w4,w150],0x1051901e9606519018055907021a021a0229021a014014011e01401403283b05190631d031d06920691),
([w94,w158,w1,w2,w3,w4,w150],0x1051907182805190181c0519072a03181c052d031d033801186f0151901f03d012c04181c054e01f041e041e03e),
([w189,w0,w1,w2,w3,w4,w150],0x10182807182807480181c01a29072a03181c031d031d033804181c041e041e041e041e0183c1b050602033a2f01),
([w190,w0,w1,w2,w3,w4,w150],0x1051828071828057480181c051a29072a03181c052d031d033804181c0541e041e041e041e0182801906748021a29031d0141e),
([w191,w0,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e014014011e014012c06f054c1b0198049033a2f01b),
([w192,w0,w1,w2,w3,w4,w150],0x10519067067021a021a0229036f28b052d062b022e014014011e014012c0180519067021a033a2f014),
([w158,w151,w1,w2,w3,w4,w150],0x10519071c28051901a1c280519072a031c58052d031d0338018054e041e041e041e013c015190602012c013c),
([w158,w0,w1,w154,w3,w4,w150],0x10519071828051901c054a072a03181f052d031d03380418280519041e041e041e023c0251906023c022e01),
([w158,w0,w1,w2,w155,w4,w150],0x10519018055901a283b0519072a03283b052d031d033804286e0519041e041e041e063c06519063c02062b01),
([w159,w0,w193,w2,w3,w4,w150],0x1018280670670181c01a5c06703181c01f062a033804181c04194e062a041a490431d0183b02d06702e03a02c),
([w194,w0,w1,w2,w3,w4,w150],0x1018280618280619590181c01a29061a2903181c031d062b033804181c041e0641e041e041e0182805195907021a29031d0141e),
([w195,w0,w1,w2,w3,w4,w150],0x10519067067021a021a026703181c052d062b022e0140140162a014012c03b04a063d1b029033a2f01e),
([w196,w0,w1,w2,w3,w4,w150],0x10519067067021a021a0267033b28c052d062b022e0140140162a014012c0180519067021a033a2f014),
([w159,w34,w1,w2,w3,w4,w150],0x1018280182802a480181c01a5c01a2a1b03181c031d031d033804181c043906041f041f0183b0502a1e3d02031e2f0143d),
([w159,w151,w1,w2,w3,w4,w150],0x101c2806706701a1c2801a5c067031c58031d062b03380180439067041f041f013c05016702012c013c),
([w153,w159,w0,w2,w3,w4,w150],0x1018280670670185801a5c067041858041b9062a041b901828c05067020101c031d062a03380431d032f1b),
([w159,w0,w1,w5,w3,w4,w150],0x10182807182807390181c01a5c0603181c031d031d031a7904181c04390471b041a490431d0183b0507293d021a3d03292f01),
([w159,w0,w1,w154,w3,w4,w150],0x10182806706701c01a5c062a03181f031d062b03380418280439062a041a490431d023c050267023c022e01),
([w159,w0,w1,w2,w3,w156,w150],0x102806706480181c01a5c06703181c031d062b033804181c04194e062a04390431d053c053c06702052d01),
([w177,w160,w1,w2,w3,w4,w150],0x10519067067021a021a026703181c052d062b022e01f054a0619801b031e1b01f0140162a014012c03e),
([w160,w0,w197,w2,w3,w4,w150],0x10519067067021a021a026701f052d062b022e0140140162a014012c028b054a0619801b03a01b),
([w167,w160,w0,w1,w3,w4,w150],0x1051906706703181c052d062b0140140162a012c01f054a0619803491b01b01f021a0267022e01403e),
([w198,w0,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e014014011e014012c018280519060229031d011e),
([w199,w0,w1,w2,w3,w4,w150],0x101828067067021a021a026703181c031d062b022e0140140162a014012c0182805067021a031d014),
([w160,w34,w1,w2,w3,w4,w150],0x10519018280519021a021a022a1b03181c052d031d022e01401406014012c06f054a02a1e3d049031e2f011e3d),
([w160,w0,w1,w5,w3,w4,w150],0x105190718280519021a021a0603181c052d031d022e0140140171b014012c06f054a07293d02493d03292f01e),
([w30,w162,w1,w2,w3,w4,w150],0x10519062a062a01a1c280519061a1b031c58052d062b03380180543907043f043a011e01519011e02012c0143f),
([w163,w30,w1,w2,w3,w4,w150],0x10519062a062a0186f0519061a1b03186f052d062b0338011e01519011e02012c01c0519062a043f043a011e),
([w30,w34,w1,w5,w4,w150],0x1051918280181c1a1b05191a5c01f6901f6901f6904181c1b051943901f01f6901f181e1b01f191e1b0691f01f31e2f0691f),
([w30,w34,w1,w154,w3,w4,w150],0x1051901828051901c054a01a2a1b03181f052d031d0338041828051906041a3d041f021e02519021e021e022e0124),
([w30,w34,w1,w2,w155,w4,w150],0x10519018055901a283b051901a2a1b03283b052d031d033806406406b4064062b0283b051902a1f02031e2f0691),
([w167,w30,w151,w1,w3,w4,w150],0x10519067067031c58052d062b018054e067041f014901490129012c014901f0519067033803f01ee1),
([w168,w30,w1,w2,w3,w4,w150],0x10519071c28051901a1c28051907198031c58052d031d0338011e01519011e02012c01be4051906043f043a011e),
([w30,w151,w1,w5,w3,w4,w150],0x10519071c28051901a1c28051906031c58052d031d031a79018054e0471b041a1b041f01290151901290129012c0129),
([w94,w30,w1,w5,w3,w4,w150],0x1051907182805190181c051902a03181c052d031d031a7901290151901290129012c04181c054e01f03e041f01ba4),
([w30,w0,w1,w174,w3,w4,w150],0x1051906706701c051a5c02a03183b052d062b031a7904182805190641b041a3e0431d0229025190229021a3e022e01),
([w175,w30,w0,w1,w3,w4,w150],0x10519067067031c58052d062b041c6f05190641b0431d0229025190229022e01018051901ce7031a79041a3e0229),
([w30,w0,w1,w5,w155,w4,w150],0x105190180559061a061a06d703283b052d031d062b04286e05190471b061a0431d0283b0519071f069203292f01),
([w177,w30,w1,w154,w3,w4,w150],0x1051906706701c054a062a03181f052d062b0338021e02519021e021e022e01f0519062a03e041f01ea1),
([w178,w30,w0,w1,w3,w4,w150],0x1051901828051903183b052d031d0418280519042a1980431d0229025190229022e0101d818051906031d041a3e0229),
([w110,w30,w1,w2,w3,w4,w150],0x10182807182807480181c01a5c072a03181c031d031d0338011ad01194a01719802012c04181c018c5018c6043f043a0143f),
([w200,w0,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b033804181c0519062a041bb0431d0183b051906702033a2f01),
([w201,w0,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b033804181c0519062a041e041e0186f051906702033a2f01),
([w185,w30,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b03380186f051906702031e1ab06c1c06c4062a043f043a0143f),
([w94,w34,w1,w2,w3,w4,w150],0x105190182805190181c051901a2903181c052d031d033801181c0151907011a3d012c0181c054e01f03d031d01f),
([w0,w202,w1,w2,w3,w4,w150],0x1018280718280748021a021a0272a03181c031d031d022e01828050673f021a031d04181c041e041e021a041e0143e),
([w0,w203,w1,w2,w3,w4,w150],0x10519067067024902490267031c58052d062b022e018051906702490338014014011e014012c014),
([w132,w151,w1,w2,w3,w4,w150],0x10519071c280519024902490272a031c58052d031d022e018054e041e0249041e013c0154a01f01a012c0141e),
([w132,w0,w1,w2,w155,w4,w150],0x10519018055902490249024903283b052d031d022e04286e0519041e0241e041e063c0654a0672a01a062b028d1),
([w204,w0,w1,w2,w3,w4,w150],0x10182807182807480228e02194a0272a03181c031d031d022e04181c041e041e0241e041e0181c05194a0672a01a03380141e),
([w205,w0,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e014014011e014012c019e01b01b0228e031ca01b),
([w206,w0,w1,w2,w3,w4,w150],0x10519067067021a021a02290319e1b052d062b022e014014011e014012c0180519067021a031ca014),
([w161,w151,w1,w2,w3,w4,w150],0x101c28071c280748021a021a0229031c58031d031d022e018041e041e0249041e013c05060121a012c013c),
([w161,w0,w152,w2,w3,w4,w150],0x101c3b071c3b0748021a021a0229018031d031d0279041c6f041e041e021a041e01c3c1b0506021a031ca01),
([w161,w0,w1,w2,w155,w4,w150],0x1019281b0180748021a021a021a03283b031d031d022e04286e041e041e021a041e063c05063c021a062b01),
([w161,w0,w1,w2,w3,w156,w150],0x102807181b0748021a0229022903181c031d031d022e04181c041e041e021a041e053c053c06021a052d01),
([w207,w0,w1,w2,w3,w4,w150],0x1051907182805190181c0519072a03181c052d031d033804181c0519041e041e041e0181c05190672a02033a2f0143e),
([w208,w0,w1,w2,w3,w4,w150],0x1051ae067067021a021a022903283b052d062b022e014014011e014012c01801ae5067021a031d014),
([w63,w151,w1,w2,w3,w4,w150],0x1051ae071c2805748021a021a0229031c58052d031d022e0180541e041e0249041e013c019013e01229012c0141e),
([w63,w0,w152,w2,w3,w4,w150],0x1051ae071c3b05748021a021a02290180531d031d0279041c6f0541e041e021a041e01c3b019067480229031d02881),
([w63,w0,w1,w6,w2,w3,w150],0x10718280181c072a051ae057480203181c031d0338052d04181c041e041e0541e041e018280189601a193f05193f031d01891),
([w63,w0,w1,w2,w155,w4,w150],0x1051ae01805748021a021a021a03283b052d031d022e04286e0541e041e021a041e063c019067480229062b02881),
([w182,w34,w1,w2,w3,w4,w150],0x1051902a1c280519021a021a0229031c58052d031d022e041c3d051906021a0431d03d051906b2a021a037a06b4),
([w168,w34,w0,w1,w2,w4,w150],0x10519021a021a031c58052d022e01c6e0519021a031d071c3d0519021a031d0103d05190249031880682a07d6),
([w209,w34,w0,w1,w2,w3,w150],0x101828021a022903181c031d022e0181c01cb2a021a031d0181c06021a031d0105190519021a052d051901ae5),
([w182,w162,w1,w2,w3,w4,w150],0x10519062a062a021a021a0229031c58052d062b022e03d0541b01b02490431d06b10151906b2a0121a012c03e),
([w210,w0,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b0338014014011e014012c0181c0519067020338014),
([w168,w162,w0,w1,w2,w4,w150],0x10519021a021a031c58052d022e011e015190121a012c03d0571b0249031d01b0686062a0249062b0682a03e),
([w162,w0,w1,w2,w3,w211,w150],0x10519062a062a021a021a0229031c58052d062b022e011e01519011e0121a012c019e01b01b0249031d01b),
([w209,w162,w0,w1,w2,w3,w150],0x1062a021a0229031c58062b022e011e011e0121a012c018070249031d040519062a021a052d0151904c),
([w209,w0,w1,w2,w3,w4,w150],0x101828067067021a021a022903181c031d062b022e014014011e014012c0182805067021a031d014),
([w209,w0,w1,w2,w3,w150],0x101ae1bc601ae2181c01bc6701ae1bc1c01bc62b01bc233801cb1ae101cb1bc2a01cb1401cb1bc101ae5182801bc67021a51901bc531d01cb14),
([w162,w18,w1,w2,w3,w4,w150],0x101c28062a062a021a021a0229031c58031d062b022e011e05011e0121a012c018044c070249043a0144c),
([w162,w0,w1,w5,w2,w4,w150],0x1051901c280519062a062a02031c58052d0338062b011e0151901291b011e012c01805718a073f0673f031d04),
([w212,w0,w1,w2,w3,w4,w150],0x105190670670186f051906703186f052d062b0338014014011e014012c0186f051906702033a2f014),
([w213,w0,w1,w2,w3,w4,w150],0x101819e067067021a021a022903181c031d062b022e014014011e014012c01819e05067021a031ca014),
([w163,w18,w1,w2,w3,w4,w150],0x101819e062a062a021a021a022903186f031d062b022e011e05011e0121a012c01c044c062a021a043a011e),
([w163,w0,w1,w5,w2,w4,w150],0x105190186f0519062a062a0203186f052d0338062b011e0151901291b011e012c01c0519073f062a031d01a94),
([w164,w34,w1,w2,w3,w4,w150],0x1018280182802a48022902191ac022903181c031d031d022e04181c045a060229041f0181c01f02a5a01a03380141e),
([w34,w165,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e06e04e02a1e3d0229037a01401406014012c011e3d),
([w166,w34,w1,w2,w3,w4,w150],0x1051902a6e19e0519021a021a0229036e3b052d031d022e01401406014012c018051902a5a021a037a014),
([w34,w18,w152,w2,w3,w4,w150],0x101c3b02a1c3b02a48021a021a0229018031d031d027901c3b0502a1e2f021a037a041c6f044b06021a043a05b1),
([w34,w18,w1,w5,w2,w4,w150],0x1018280181c0191ac0181c02a480203181c031d0338032a5b0186e0501e291b02a5a037a04181c0418a041f01f041f05b1),
([w34,w18,w1,w2,w155,w4,w150],0x1019281b01802a48021a021a021a03283b031d031d022e0286e0502a5a021a037a06406406b4021a062b05b1),
([w34,w18,w1,w2,w3,w156,w150],0x10280182a1b02a48021a0229022903181c031d031d022e051e06c19051e021a052d04181c04193d06021a044b01891),
([w167,w34,w1,w2,w3,w4,w150],0x105190182805190181c051902a492903181c052d031d033801401406014012c01f051902a1e3d020338014),
([w168,w34,w151,w1,w2,w4,w150],0x10519021a021a031c58052d022e06e054e0249031d017017017012c068701be2a051902490318803d01be1),
([w169,w34,w1,w2,w3,w4,w150],0x1018280182802a48021a021a022903181c031d031d022e01401406014012c01cc280502a48021a031d014),
([w34,w151,w1,w5,w2,w4,w150],0x1051901c28051902a1c28051902031c58052d0338032a68018054e01e291b02a1e1b031d01701701701f012c0684),
([w94,w34,w1,w5,w2,w4,w150],0x105190181c05190181c051901a03181c052d0338032a1ba01701701701f012c0181c054e01ba1e03e031d01f),
([w34,w0,w1,w174,w2,w4,w150],0x1051902290251901c052a4801a03183b052d022e032a2f018280519021e1b02a3e031d0670670229062a3e062b01),
([w175,w34,w0,w1,w2,w4,w150],0x10519022902519031c58052d022e01c6f0519021e1b031d0670670229062b010180519018d1a032a2f02a3e067),
([w34,w0,w1,w5,w6,w4,w150],0x1018280183b050181c01a4806a203181c031d0338031a790181c0194e01e291b01a49031d07181c0718a073901f031d01),
([w34,w0,w1,w5,w154,w4,w150],0x1051901c054a022a022a04d1a03181f052d0338022e01828051901e291b022a031d071828051907293d01f031d01),
([w214,w0,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e0181c051902a198021a031d0181c051906021a031d01),
([w182,w34,w1,w2,w155,w4,w150],0x1051901c0559021a021a021a03283b052d031d022e06406406b4021a062b06b28051903e021a037a06b4),
([w183,w34,w0,w1,w2,w4,w150],0x105190183b051903183b052d033801828051901a49031d067067067062b0101d92a051902033802a3e067),
([w34,w0,w1,w2,w155,w156,w4],0x101905184804f28021a0229021a052d031d031d022e051e1b0286e0182a021a031d0651b06283d07d6021a062b01),
([w215,w0,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e0181c051902a1bf021a031d0181c051906021a031d01),
([w0,w216,w1,w2,w3,w4,w150],0x1018280182802a48022902194a022903181c031d031d022e0181c051959060229031d04181c041e041e0241e041e0141e),
([w0,w217,w1,w2,w3,w4,w150],0x105190670670229025190229031c58052d062b022e0180519067022903380140140162a014012c014),
([w164,w151,w1,w2,w3,w4,w150],0x101c28067067022902191ac0229031c58031d062b022e018045a0670229041f013c01f0162a01a012c0141e),
([w153,w164,w0,w2,w3,w4,w150],0x101828067067022902191ac0229041858041b9062a0241b90185801f062a01a01b901c031d062a02290431d0338),
([w164,w0,w1,w2,w3,w156,w150],0x1028067064802290229022903181c031d062b022e04181c04194e062a024390431d053c05194a062a01a052d039),
([w218,w0,w1,w2,w3,w4,w150],0x1018280670670181c01a5c06703181c031d062b033804181c041e0641e041e041e0183b05194a0670203380141e),
([w0,w219,w1,w2,w3,w4,w150],0x10519061bd06519021a021a022903181c052d062b022e028051901bd60229031d014014011e014012c011e),
([w67,w151,w1,w2,w3,w4,w150],0x101c28061bd061959021a021a0229031c58031d062b022e018041e0641e0249041e013c013e070121a012c0141e),
([w67,w0,w152,w2,w3,w4,w150],0x101c3b061bd061959021a021a0229018031d0631d0279041c6f041e0641e021a041e01c3b05b507021a031d05b1),
([w67,w0,w1,w5,w2,w4,w150],0x1018280181c0194a061bd06191b0203181c031d0338062b04181c041e041e0641b041e07182805b5073f0673f031d05b1),
([w67,w0,w1,w2,w3,w156,w150],0x1028061bd061959021a0229022903181c031d062b022e04181c041e0641e021a041e053c05195907021a052d0154),
([w185,w18,w1,w2,w3,w4,w150],0x101828067067021a021a022903181c031d062b022e0185a05067021a037a05a06c4062a021a043a06c4),
([w220,w18,w0,w1,w2,w4,w150],0x101828021a021a03181c031d022e04181c01bf19021a0431d0186e05021a037a010670670229062b062a01bd6),
([w169,w18,w0,w1,w2,w3,w150],0x1067021a022903181c062b022e04181c062a021a0431d0185a067021a037a0105a067021a031d07b407b19),
([w185,w165,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e05a01b061e1b0229037a06c106c40162a014012c03e),
([w221,w0,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b03380140140162a014012c0181c0519067020338014),
([w165,w0,w1,w2,w222,w4,w150],0x10519067067021a021a026703181c052d062b022e0140140162a014012c019e01b01b0229037a01b),
([w220,w165,w0,w1,w2,w4,w150],0x10519021a021a03181c052d022e014014014012c06e04e0229037a01e0670670229062b0162a03d),
([w220,w0,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e014014011e014012c018280519060229031d011e),
([w220,w0,w1,w2,w4,w150],0x101c81bd501bd2181c01c851901bd181c01c852d022e33801bf1bd101bf1c8401bf1401bf12c01bd6182801c8519022967062b31d01bf11e),
([w169,w165,w0,w1,w2,w3,w150],0x1067021a022903181c062b022e0140162a014012c05a064e1b0229037a01b07b5067021a052d07b403e),
([w223,w0,w1,w2,w3,w4,w150],0x105190670670183b051906703183b052d062b03380140140162a014012c0183b051906702033a2f014),
([w224,w0,w1,w2,w3,w4,w150],0x10519072819e0519021a021a022903283b052d031d022e014014011e014012c0182819e051906021a031ca014),
([w168,w18,w1,w2,w3,w4,w150],0x101c28071c28071c8021a021a0229031c58031d031d022e011e05011e0121a012c01be4044c060249043a011e),
([w169,w18,w151,w1,w2,w3,w150],0x1067021a0229031c58062b022e01806702490431d014e014e014e012c07b401cc19067021a031d04c01cc1),
([w225,w0,w1,w2,w3,w4,w150],0x1051907182805190181c0519072a03181c052d031d03380140140172a014012c0186e04e0673f021a29037a01e),
([w94,w18,w1,w2,w3,w4,w150],0x10182807182807480181c01a29072a03181c031d031d0338011af050171b011a29012c04181c044c01f0241a043a0144c),
([w98,w18,w0,w1,w2,w3,w150],0x10718280181c072a03181c031d033804181c0472a04390431d051aa0571b051a29052d0101828039021a19031d04193e05193e),
([w226,w0,w1,w2,w3,w4,w150],0x101828067067021a021a026703181c031d062b022e04181c041e062a021a041e0186e05067021a037a01),
([w177,w18,w1,w2,w3,w4,w150],0x101828067067021a021a026703181c031d062b022e0186e05067021a037a01f044c062a021a043a0144c),
([w227,w0,w1,w2,w3,w4,w150],0x101828067067021a021a022903181c031d062b022e04181c041c9062a021a0431d0186e05067021a037a01),
([w18,w0,w1,w2,w155,w3,w156],0x106195905e180702290229021a031d062b031d022e04196e0641b04181c021a0431d07850651b05181df021a052d01),
([w185,w18,w1,w2,w3,w156,w150],0x10280670648021a0229022903181c031d062b022e051e06c19067021a052d06c1c03e062a021a044b06c4),
([w177,w151,w1,w2,w3,w4,w150],0x10519067067021a021a0267031c58052d062b022e018054e067021e1b031d01f015190162a013c012c01f),
([w228,w0,w1,w2,w3,w4,w150],0x1051907182805190181c05190719803181c052d031d0338014014011e014012c0181c05190602033a2f014),
([w0,w229,w1,w2,w3,w4,w150],0x10519062a062a0181c051906492903181c052d062b03380181c055907024929031d014014011e014012c014),
([w230,w0,w1,w2,w3,w4,w150],0x1018280670670181c01a2906703181c031d062b03380140140162a014012c01828905067020338014),
([w0,w231,w1,w2,w3,w4,w150],0x1051ac0670670181c051a2906703181c052d062b033801828019063d1b021a29031d0140140162a014012c011e3e),
([w182,w151,w1,w2,w3,w4,w150],0x10519062a062a021a021a0229031c58052d062b022e06e054e0641b02490431d06b10151906b70121a012c06b1),
([w209,w151,w0,w1,w2,w3,w150],0x1067021a0229031c58062b022e01cb1c0162a0121a012c0180670249031d040519067021a052d0151901bc4e),
([w232,w0,w1,w2,w3,w4,w150],0x105190718280519021a021a02719803181c052d031d022e014014011e014012c0183b054a0671980490338011e),
([w233,w0,w1,w2,w3,w4,w150],0x101828071828071c8021a021a022903181c031d031d022e014014011e014012c0181b80506021a03188014),
([w0,w234,w1,w2,w3,w4,w150],0x105590718280571c8021a021a022903181c052d031d022e0182801901c860229031d014014011e014012c011e),
([w185,w151,w1,w2,w3,w4,w150],0x10519067067021a021a0229031c58052d062b022e018051e1b0670249031d06c106c190162a0121a012c06c1),
([w220,w151,w0,w1,w2,w4,w150],0x10519021a021a031c58052d022e01bf1c015190121a012c018054e0249031d040670670229062b0162a01c87),
([w235,w0,w1,w2,w3,w4,w150],0x101828067067025c02194a026703181c031d062b022e0140140162a014012c0181c05194a062a01a033a2f011e3e),
([w236,w0,w1,w2,w3,w4,w150],0x101828064806191bc021a021a022903181c031d062b022e014014011e014012c0182801bc507021a031d014),
([w0,w1,w2,w237,w3,w4,w150],0x10519071c2805190181c2805190673f01c2805190719802493d031c58052d031d031d0338011c6f015190171b0143c01491b012c),
([w238,w0,w1,w2,w3,w4,w150],0x10519067067021a021a0229031c58052d062b022e011af015190162a0121a012c018054e0670229031d04),
([w0,w5,w2,w239,w3,w4,w150],0x10519071c3b0519032f054a01f01c291b051901f7033801c3b051901f03a079014014011e011e014014),
([w0,w2,w239,w3,w4,w150],0x101ed51c3b01ed1c3b0519718a01ed1c3b054a31d01f01f791ff1ed01f792901f7792901f3792901f1401f1401f11e01f11e01f14),
([w0,w152,w173,w2,w3,w4,w150],0x101c3b071c3b0718a01a1c1b01a29072a01c18e050602018031d031d0338033a1b014014011e014014014),
([w98,w0,w152,w2,w3,w4,w150],0x1051aa071c3b05718a01a1c1b051a29072a0180531d031d0338014014011e01401401c3b01907e01a82031d011e),
([w0,w152,w5,w6,w3,w4,w150],0x101c3b071c3b0718a01c3b05077e01a1c3b01a4b0606a2018031d031d0338031a79014014011e014014014),
([w0,w152,w5,w154,w3,w4],0x104d7197e054a1c2904d7291b025191b01f05f4d01f31d01f4d704d1f01f31ff1b01f1401f4d1e01f11e01f1401f14),
([w0,w152,w6,w154,w3,w4],0x107e7195907e1a191b062a1a3b01f07e271b07f7e01f7e301f31d07e37901f7e301f7e401f11e01f11e01f7e401f14),
([w0,w152,w174,w154,w2,w3,w4],0x1067025190267054a04d3b029057e1b02a01b01c05190670233804d3b04d1f014011e014011e011f1b014),
([w178,w0,w152,w154,w2,w3,w4],0x1051902519022a1b054a04d3b0290519031d0233804d3b014011e014011e01405190601e8201c04d1d011e),
([w0,w152,w176,w154,w2,w3,w4],0x106702519026707e1c062a01a04a064801b03b05190670233807e307e3014011e014011e011e014),
([w179,w0,w152,w154,w2,w3,w4],0x1067024a1b026707e1c062a01a031d0670233807e3014011e014011e0140506701db203b07e1d014),
([w0,w152,w154,w2,w8,w3,w4],0x104d19050602194a0272a021f1b01c3b072a01c18e01a031d031d031880233804d1c014011e014014011e014),
([w110,w0,w152,w2,w3,w4,w150],0x101c3b071c3b0748021a021a0229018031d031d0279011ad01194e0172a0121a0131d01c6f01eb50672a0249031d04),
([w11,w0,w152,w2,w3,w4,w150],0x101c3b071c3b077e025c02194a0272a018031d031d02338014014011e01401401c18e01ec507e01a0338011e),
([w0,w1,w2,w240,w3,w4,w150],0x10182807182807480182805067480181c01a29072a021a5c03181c031d031d031d03380140140172a014014012c),
([w0,w1,w2,w241,w3,w4,w150],0x1051906706701c0519062a021a021a0229021a03183b052d062b031d022e011af015190162a01af10121a012c),
([w94,w0,w1,w154,w3,w4,w150],0x10519071828051901c054a072a03181f052d031d0338011af015190172a011a29012c023c0254e01f021a49022e04),
([w94,w0,w1,w2,w155,w4,w150],0x10519018055901a283b0519072a03283b052d031d0338011af015190172a011a29012c063c0654e0672a01ba2062b04),
([w0,w5,w2,w242,w3,w4,w150],0x10519071828051901c054a031d018289051901f704d301819d1b051906019d2f02014014011e011e014014),
([w96,w0,w173,w2,w3,w4,w150],0x1018280718280718a0181c01a29072a01818e050602014014011e01401403181c031d031d06a01b014),
([w96,w98,w0,w2,w3,w4,w150],0x105182807182805718a0181c051a29072a014014011e01401828019018a601a82011e03181c0531d031d01a801401a81d),
([w96,w0,w174,w2,w3,w4,w150],0x10519067067022902519022901c054b1b02a01a014014011e014013a1b03183b051906704d01b014),
([w96,w175,w0,w2,w3,w4,w150],0x105190670670229025190229014014011e0140180519019d6019d2014031c1b0519067018d014019d2f),
([w96,w0,w5,w6,w3,w4,w150],0x1018280718280718a0183b0507292f0181c01a4b0606a2014014011e01401403181c031d031d06a38079014),
([w96,w0,w5,w154,w3,w4,w150],0x10519071828051901c054a07292f0219d0251906019d2014014011e011e01403181f0519031d04d3802e014),
([w96,w0,w5,w2,w155,w4,w150],0x1051901805590283b0519071f0619d06519019d60201401401401401403283b0519031d02f02b014),
([w0,w2,w242,w3,w4,w150],0x1019d4b5019d4d604d4b703a04b54a04d62a019d1f201f4b1a01f4d704d31a019d3a103a4b403a4d2a03a11e03a14),
([w98,w0,w1,w173,w2,w3,w150],0x10718280181c072a051aa03905d03181c031d0338052d014011e014014012c0182803901a2903e031d011e),
([w243,w0,w1,w2,w3,w4,w150],0x10182807182807480181c01a29072a03181c031d031d033801181c01194e0172a011a49012c0181c05194e0672a021a49031d04),
([w244,w0,w173,w2,w3,w4,w150],0x1018280718280718a0181c01a29072a01818e050602014014011e01401403181c06a3031d06a302f014),
([w0,w1,w245,w2,w3,w4,w150],0x10519067067021a021a0229018e01b04805c03181c052d062b022e033a2f014014011e014013e1b012c),
([w246,w0,w1,w2,w3,w4,w150],0x10519067067021a021a02290318e29e052d062b022e014014011e014012c0180519067021a033a2f014),
([w0,w1,w173,w154,w3,w4,w150],0x101828071828073901c01a29072a023c0506023c03181b031d031d0338022e014014011e011e014012c),
([w0,w1,w173,w2,w155,w4,w150],0x1019281b0180718a01a283b01a29072a063c05063c0203283b031d031d0338062b014014014014014012c),
([w0,w1,w173,w2,w3,w156,w150],0x102807181b0719590181c01a29072a053c053c060203181c031d031d0338052d014011e011e014014012c),
([w98,w0,w1,w5,w6,w3,w150],0x1071828052905290181c02a052903181c031d052d031a79014011e014014012c0182803901a81904c031d011e),
([w247,w0,w1,w2,w3,w4,w150],0x1051907182805190181c0519072a03181c052d031d03380181c0519072a01a49031d0181c05190672a021a49031d01),
([w248,w0,w1,w2,w3,w4,w150],0x1051aa067067021a021a022903181c052d062b022e014014011e014012c02801906483f0229031d011e),
([w0,w1,w249,w2,w3,w4,w150],0x1051aa067067021a021a022901801aa5067021a03283b052d062b022e031d014014011e014014012c),
([w98,w0,w1,w154,w3,w4,w150],0x1051aa0718280573901c051a29072a03181b052d031d0338014014011e011e012c023c019039021a29022e011e),
([w98,w0,w1,w2,w155,w4,w150],0x1051aa01805718a01a283b051a29072a03283b052d031d0338014014014014012c063c0190674801a82062b011e),
([w250,w1,w5,w2,w3,w4,w150],0x1051907182805190181c051901bb70181c0519060203181c052d031d03380318f1b014014011e01401af1012c),
([w183,w0,w1,w5,w3,w4,w150],0x1051907182805190181a1b05190603183b052d031d031a79014014011e014012c06d18051906d706d1a0338014),
([w178,w0,w1,w5,w2,w4,w150],0x105190183b05190182a1b05190203183b052d0338032a4d014014014014012c04d1c051904d705f6031d011e),
([w251,w0,w1,w5,w2,w3,w150],0x10718280181c01cd70181c060203181c031d03380319c1b014011e014014012c05190519051901aa5052d014),
([w175,w0,w1,w174,w2,w3,w4],0x1067025190229051c18e01b01b052d062b022e031c58014011e014011c6f012c051905f605f203e03183b014),
([w1,w174,w2,w252,w3,w4,w150],0x10519067067014014011e022902519022901406f055a1b019801b04903183b052d062b012c022e033a29f),
([w250,w0,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e0181c0519062a021a031d0181c0519062a021a031d01),
([w250,w1,w174,w2,w3,w4,w150],0x10519067067022902519022901c051b02a01a03183b052d062b022e0318f1b014014011e01403e012c),
([w250,w1,w2,w3,w4,w150],0x101af5182801af18f6018f6701bb1af201bb21a01bb18f701af18f1c018f531d018f62b01bb18f201af1181c014519018f62a01bb21a018f131d),
([w253,w0,w174,w2,w3,w4,w150],0x10519067067022902519022901c054b1b02a01a014014011e014013a1b04d3b052d062b04d202f012c),
([w183,w0,w1,w174,w3,w4,w150],0x1051906706701b051a5c01b03183b052d062b031a79014014011e011a49012c06d20251906d703e022e014),
([w178,w0,w1,w174,w2,w4,w150],0x1051902290251901b052a4801b03183b052d022e032a4d014014014012a198012c04d606704d703e062b011e),
([w0,w1,w174,w2,w3,w254,w150],0x105190670670229025190229018e01b04805c03183b052d062b022e034b2a8014014011e014015a1b012c),
([w251,w0,w1,w174,w2,w3,w150],0x10670229022901c02a01a03183b062b022e0319c1b014011e014011b012c05190670251904c052d014),
([w251,w0,w1,w2,w3,w4,w150],0x101828067067021a021a022903181c031d062b022e014014011e014012c0182805067021a031d014),
([w251,w0,w1,w2,w3,w150],0x101aa19c601cd1aa201cd19c701aa19c1c019c62b01cd19c201aa1181c019c62a01cd21a019c131d01aa51828019c6701cd21a019c531d014519),
([w0,w1,w174,w6,w3,w4,w150],0x101828067067022905022901c01a4c02a021a4c03183b031d062b022e031a79014014011e014011a49012c),
([w175,w0,w1,w5,w154,w3,w4],0x10519054a071c29025190605f2052d031d0338022e014011e011e014012c051901ce701ce18028f03181f014),
([w175,w0,w1,w5,w2,w155,w4],0x105590519071c0651905f602052d031d0338062b014014014014012c051901ce705f2803c03283b014),
([w255,w0,w1,w2,w3,w4,w150],0x10519067067021a021a0229031c58052d062b022e041c6f0519062a021a041e0181c6f0519067021a033a2f01),
([w256,w175,w0,w2,w3,w4,w150],0x105190670670229025190229014014011e01403b0519019d6019d201401b0519067018d3801402f),
([w0,w1,w257,w2,w3,w4,w150],0x101818e067067021a021a022901818e05067021a03181c031d062b022e033a2f014014011e014014012c),
([w175,w0,w1,w6,w3,w4,w150],0x101c18e0670670229050229031c58031d062b022e014014011e014012c01801a4c01ce70229031a79014),
([w0,w1,w5,w176,w3,w4,w150],0x10519071828051903b04a07293d021a021a0602293d03181c052d031d0338022e014014011e011e014012c),
([w0,w1,w5,w6,w155,w4,w150],0x1019281b0180718a0283b050739061a061a06d706a203283b031d031d0338062b014014014014014012c),
([w0,w1,w5,w6,w3,w156,w150],0x102807181b0719590529052905290181c01a191b060251a03181c031d031d052d031a79014011e011e014014012c),
([w177,w0,w1,w5,w3,w4,w150],0x105190718280519021a021a0603181c052d031d022e0181c0519071e18f021a031d01f051907293d021a031d01),
([w178,w0,w1,w5,w154,w4,w150],0x1051903b054a022a022a04d2a03181b052d0338022e014014011e014012c01d87051903d01d82031d011e),
([w179,w0,w1,w5,w3,w4,w150],0x1018280718280739021a021a0603181c031d031d022e014014011e014012c0390507293d021a031d014),
([w182,w0,w1,w5,w2,w4,w150],0x1051901c280519062a062a02031c58052d0338062b041c6e0519041bb062a0431d01cf70519073f062a037a01),
([w183,w0,w1,w5,w155,w4,w150],0x105190180559061a061a06d703283b052d031d062b014014014014012c06d28051903f06d1a0338014),
([w0,w1,w5,w2,w155,w156,w4],0x10190571df04f2805291b0283b071c0651b06281b05f602052d031d031d0338062b014011e014014014012c),
([w0,w1,w2,w3,w4,w258,w150],0x10181c051818e05193c07181b06748057480181c02293d05291b074803181c031d052d031d0338014014014011e014012c),
([w259,w0,w1,w2,w3,w4,w150],0x1051907182805190181c0519074803181c052d031d0338014014011e014012c0181c05190602033a2f014),
([w187,w0,w1,w5,w2,w4,w150],0x105190181c05190181c05190203181c052d033803484f014014014014012c04f2804f7073f0673f031d011e),
([w260,w0,w1,w2,w3,w4,w150],0x10519067067021a021a026703181c052d062b022e0181c0519062a021a031d0181c0519062a021a031d01),
([w186,w0,w1,w176,w3,w4,w150],0x1051906706703901b064803181c052d062b0338014014011e011e012c039021a026703e022e014),
([w261,w0,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e014014011e014012c018280519060229031d011e),
([w179,w0,w1,w176,w2,w3,w150],0x1067021a0267039064801b03181c062b022e0338014011e014011e012c039067021a03e052d014),
([w178,w0,w1,w6,w3,w4,w150],0x1018280182802a48022905022903183b031d031d022e014014011e014012c01d81801a4c060229031d011e),
([w179,w0,w1,w6,w154,w3,w150],0x106701c062a024a024a024a03181b062b0338022e014011e011e014012c03906704c01db2031d014),
([w262,w0,w1,w2,w3,w4,w150],0x1018280670670181c01a5c06703181c031d062b0338014014011e014012c0183b05067020338014),
([w0,w1,w6,w2,w155,w3,w156],0x106195905e180701a193b061a1b0181c07f50651b05183902031d062b031d0338052d011e011e014014014012c),
([w186,w0,w1,w6,w3,w156,w150],0x102806706480529052906703181c031d062b052d014011e011e014012c03903f06701ef2031a79014),
([w167,w0,w1,w154,w3,w4,w150],0x1051906706701c054a062a03181f052d062b03380140140162a01491b012c01f02519026701f022e014),
([w0,w1,w2,w263,w3,w4,w150],0x105190670670181c055902a021a021a0229021a03181c052d062b03188022e0181c0519061e18f018f1021a031d),
([w0,w1,w2,w264,w3,w4,w150],0x1054e067067018280190648021a021a0267025c03181c052d062b031d022e04181c0541e062a0141e021a041e),
([w250,w1,w154,w2,w3,w4,w150],0x1051906706701bb1802519026701c054a062a01a03181b052d062b022e0338014014011e014018f1e012c),
([w183,w0,w1,w154,w3,w4,w150],0x1051906706703b054a061a1b03181b052d062b0338014014011e011e012c06d20251906d706d2022e014),
([w251,w0,w1,w154,w2,w3,w150],0x106701cd18026701c062a01a03181b062b022e0338014011e014011e012c051906702519019c4a052d014),
([w175,w0,w1,w154,w2,w3,w4],0x1067025190267054a061c1b029052d062b022e0338014011e014011e012c051905f605f205f1803181f014),
([w265,w0,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e014014012a198014012c0186e054e062a1980229037a01e),
([w266,w0,w1,w2,w3,w4,w150],0x1018280718280748021a021a022903181c031d031d022e014014011e014012c0181b80506021a03188014),
([w0,w1,w2,w267,w3,w4,w150],0x10559071828057480182801906748021a021a0229022903181c052d031d031d022e014014011e011e014012c),
([w186,w0,w1,w154,w3,w4,w150],0x1051906706701c05291b062a03181b052d062b0338014014011e011e012c039023c0267039022e014),
([w268,w0,w1,w2,w3,w4,w150],0x101828067067021a021a026703181c031d062b022e01181c01194a0162a0121a012c0181c05194a0670249031d04),
([w0,w1,w269,w2,w3,w4,w150],0x101828061828061919c021a021a022901828019c507021a03181c031d062b022e031d014014011e014014012c),
([w0,w1,w270,w2,w3,w4,w150],0x10182807182807480181c04929072a0181c05191ac0672a0203181c031d031d033803380140140172a014014012c),
([w0,w1,w2,w3,w271,w4,w150],0x1051901c0519067067062a021a021a021a022903186f052d031d062b022e011ad0151901ad10162a0121a012c),
([w110,w0,w1,w2,w155,w4,w150],0x1019281b0180748021a021a021a03283b031d031d022e011ad01194e0172a0121a012c063c01eb60672a0249062b04),
([w110,w0,w1,w2,w3,w156,w150],0x102807181b0748021a0229022903181c031d031d022e011ad01194e0172a0121a012c053c05194e06570249052d04),
([w98,w0,w1,w2,w8,w3,w150],0x107182805181b8018a0181c072a051a5d03181c031d052d0338014011e014014012c0182803903905d031d011e),
([w272,w0,w1,w2,w3,w4,w150],0x1018280718280748021a021a0272a03181c031d031d022e0181c0194e072a021a031d0181c05194e0672a021a031d01),
([w0,w1,w2,w3,w273,w4,w150],0x105190180519067067067025c02519025c0267031c58052d0338062b022e014014014011e014012c),
([w11,w0,w1,w2,w155,w4,w150],0x1019281b0180739025c02194a025c03283b031d031d022e014014014014012c063c01ec60672a01a062b011e),
([w11,w0,w1,w2,w3,w156,w150],0x102807181b071959025c025c0272a03181c031d031d022e014011e011e014012c053c05194a03901a052d011e),
([w274,w1,w2,w8,w3,w4,w150],0x10182807182801c970181b80506021a021a0229021a03181c031d031d03188022e014014011e01ad1014012c),
([w187,w0,w1,w2,w8,w4,w150],0x1018280185d05021a021a021a03181c031d03188022e014014014014012c05d04f707c60229031d011e),
([w184,w0,w1,w2,w8,w3,w150],0x10718280185d06021a0229021a03181c031d03188022e014011e014014012c05d05e705e19021a031d014),
([w1,w2,w180,w3,w275,w4,w150],0x10519014014067067011e019e01b01b01b021a021a0140229025c03181c052d012c062b03188022e),
([w274,w0,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e0181c0519062a021a031d0181c0519062a021a031d01),
([w274,w1,w2,w180,w3,w4,w150],0x1051906706701b8059048021a021a0229025c03181c052d062b03188022e014014011e03e014012c),
([w274,w1,w2,w3,w4,w150],0x101c91ad501ad1ab601c91ab701ad2181c01c951901ab6701ad1ab1c01c91ab501ab62b01ab233801ad1181c01c951901ab62a01421a01ab131d),
([w276,w0,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b0338014014011e014012c0181c0519067020338014),
([w187,w0,w1,w2,w180,w4,w150],0x1051905d01b021a021a025c03181c052d03188022e01401401481b014012c04f604f703e0229062b011e),
([w184,w0,w1,w2,w180,w3,w150],0x106705d01b021a0229025c03181c062b03188022e014011e01591b014012c05e505e703e021a052d014),
([w277,w0,w1,w2,w3,w4,w150],0x10519067067021a021a0229031c58052d062b022e041c19e0519062a021a041e0181c19e0519067021a031ca01),
([w0,w1,w278,w2,w3,w4,w150],0x1051906706701818e051906701818e051906702031818e052d062b0338033a2f014014011e014014012c),
([w184,w0,w1,w2,w8,w155,w150],0x1018065905e7021a021a021a03283b031d062b022e014014014014012c05e3d04c05e19021a031d014),
([w0,w1,w2,w8,w155,w156],0x105e4f07c4f05e7c0229194a021a72a021a61b04f31d04f31d04f6318804f2338011e194e01472a01461b01421a04f131d),
([w187,w0,w1,w2,w8,w156,w150],0x1028054804f19021a0229021a03181c031d052d022e014011e014014012c01f8703d01f860229031d011e),
([w168,w0,w1,w2,w155,w4,w150],0x1051901c0559021a021a021a03283b052d031d022e011e015190171b0121a012c06860651906b70249062b0684),
([w209,w0,w1,w2,w155,w3,w150],0x101ae601807021a0229021a03283b062b031d022e014011e014014012c05190651901cb59021a052d014),
([w0,w1,w279,w2,w3,w4,w150],0x1051906706702290251902290181c051ac062a01a03181c052d062b022e033804181c0519062a0241bb01bb10431d),
([w0,w1,w2,w3,w280,w4,w150],0x1054e018280190670670648021a021a025c022903181c052d031d062b022e04181c0541c901c91062a021a0431d),
([w250,w1,w2,w155,w3,w4,w150],0x1051901af606519018055907021a021a0229021a03283b052d062b031d022e014014011e01bb4014012c),
([w253,w0,w2,w155,w3,w4,w150],0x10519019d606519018055907021a021a0229021a014014011e01401404d3b052d062b04d1d04d2012c),
([w178,w0,w1,w2,w155,w4,w150],0x105190180559022902519022a1b03283b052d031d022e014014014014012c04d60651906d704d1a062b011e),
([w251,w0,w1,w2,w155,w3,w150],0x101aa601807021a0229021a03283b062b031d022e014011e014014012c05190651901cd59021a052d014),
([w175,w0,w1,w2,w155,w3,w4],0x106519055907025190229021c1b052d062b031d022e014011e014014012c051905f606d1805f203283b014),
([w281,w0,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b0338011e01519011e011a49012c0181c054e067021a49031d04),
([w0,w1,w2,w3,w282,w4,w150],0x1054a0182801906706706483f0181c051a5c021a5c06703181c052d031d062b0338014014013e1b011e014012c),
([w274,w1,w2,w155,w3,w4,w150],0x1051901ad606519018055907021a021a0229021a03283b052d062b031d022e014014011e01c94014012c),
([w187,w0,w1,w2,w155,w4,w150],0x1051901805481b021a021a021a03283b052d031d022e014014014014012c04f604f1905e70229062b011e),
([w184,w0,w1,w2,w155,w3,w156],0x106285905e180702290229021a031d062b031d022e011e011e014014012c05e505e3c01df021a052d014),
([w283,w0,w1,w2,w3,w4,w150],0x101828067067021a021a022903181c031d062b022e011e01191cb011e0121a012c0181c01cb50670249031d04),
([w0,w1,w284,w2,w3,w4,w150],0x101828067067022902191cd02290181c01cd5062a01a03181c031d062b022e033a2f014014011e014013e1b012c),
([w187,w0,w1,w2,w155,w156,w4],0x101905184804f28021a0229021a052d031d031d022e014011e014014012c01f9603d01f860229062b011e),
([w220,w0,w1,w2,w156,w4,w150],0x101c818028019021a021a022903181c052d031d022e014014011e014012c06706701bf480229062b011e),
([w169,w0,w1,w2,w3,w156,w150],0x10280670648021a0229022903181c031d062b022e014014e1b0162a014012c07b506c19067021a052d07b4),
([w0,w1,w285,w2,w3,w4,w150],0x105190670670249024902670181c051ac062a01a03181c052d062b022e033804181c0519062a0241e0141e041e),
([w0,w1,w2,w286,w3,w4,w150],0x105190670670181c055902a021a021a0229021a03181c052d062b03188022e0181c0519061e1ab01ab1021a031d),
([w179,w0,w1,w2,w3,w156,w150],0x10280670648021a024a1b026703181c031d062b022e014011e011e014012c039039067021a052d014),
([w287,w0,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b033801181c015190162a011a29012c0181c054e067021a29031d04),
([w186,w0,w288,w2,w3,w4,w150],0x105190670670181c051906701b92a90531d06480338014014011e014011e01b9051906702e03a014),
([w186,w0,w289,w2,w3,w4,w150],0x105190670670181c051906707e1805190670338014014011e01401407e05190670202f014),
([w0,w1,w2,w290,w3,w4,w150],0x10519062a062a0181c0559070181c051906295c0298203181c052d062b031d0338014014011e014014012c),
([w274,w1,w2,w3,w156,w4,w150],0x101c9180280190670670648021a021a0229022903181c052d031d062b022e01401401ab1e011e014012c),
([w184,w0,w1,w2,w3,w156,w150],0x102806706591b021a0229022903181c031d062b022e014011e011e014012c05e505e505e7021a052d014),
([w291,w0,w1,w2,w3,w4,w150],0x10519018280519021a021a022903181c052d031d022e014014012a1bf014012c0186e054e01bf60229037a01e),
([w0,w1,w292,w2,w3,w4,w150],0x105190718280519021a021a027480183b054a0674802903181c052d031d022e0338014014011e014011e012c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
noncomputable def b10_D5 : List StD := ([
([w293,w0,w1,w2,w3,w4],0x1067021a0229052d062b022e014011e014012c0519067021a03181c014),
([w250,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e014014011e014012c),
([w294,w0,w1,w2,w3,w150],0x1067021a022903181c062b022e014011e014012c0519067021a052d014),
([w295,w0,w1,w2,w4,w150],0x10519021a021a03181c052d022e014014014012c0670670229062b011e),
([w159,w34,w1,w5,w4,w150],0x1018280181c01a5c03181c031d031a7904181c043901f041f0183b05021a3d031e2f011de),
([w0,w296,w2,w3,w4,w150],0x1018280670670185801a29067033a0531d0670231a041858041e062a041e0143),
([w177,w197,w2,w3,w4,w150],0x10519067067021a021a026701f052d062b022e01f0140162a01401f),
([w177,w167,w1,w3,w4,w150],0x1051906706703181c052d062b01f021a021e022e01f0140129012c01f),
([w167,w0,w197,w3,w4,w150],0x1051906706701f052d062b0140140162a012c01f021a026701f014),
([w160,w34,w1,w5,w4,w150],0x10519021a021a03181c052d022e01401401f012c06f054a02493d031e2f011e1de),
([w30,w162,w1,w5,w4,w150],0x10519061a061a031c58052d062b018054390643f041f011e01519011e012c0141de),
([w163,w30,w1,w5,w4,w150],0x10519061a061a03186f052d062b011e0151903d012c01c0519061a041f011e),
([w30,w34,w1,w174,w4,w150],0x1051901c051a5c03183b052d031a79064064061a3e062b021e02519021a3e022e011de),
([w175,w30,w34,w1,w4,w150],0x10519031c58052d064064062b021e02519022e011de0180519031a79064021e),
([w30,w1,w237,w3,w4,w150],0x10519071c280519043e05190643f031c58052d031d041a0149014901290124012c),
([w274,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e014014011e014012c),
([w220,w0,w1,w2,w4,w150],0x10519021a021a03181c052d022e014014014012c0670670229062b011e),
([w209,w0,w1,w2,w3,w150],0x1067021a022903181c062b022e014011e014012c0519067021a052d014),
([w206,w0,w152,w2,w3,w4],0x1067021a022905190670279014011e0140140519067021a031ca014),
([w161,w0,w1,w2,w155,w156],0x107480229021a031d031d022e041e041e021a041e063c063c021a062b01),
([w182,w168,w1,w2,w4,w150],0x10519021a021a031c58052d022e0640640249062b017017017012c06b4),
([w182,w1,w2,w3,w211,w150],0x1054062a062a021a021a0229031c58052d062b022e011e0154011e0121a012c),
([w168,w0,w1,w2,w211,w150],0x1057021a021a031c58052d022e011e015190121a012c062a062a0249062b011e),
([w34,w18,w1,w2,w155,w156],0x1018480229021a031d031d022e051e05181df021a052d06193d064021a062b0164),
([w34,w1,w2,w237,w4,w150],0x105190182a28051901c280519022a3d031c58052d031d03380170170162a017012c),
([w94,w67,w1,w2,w4,w150],0x1018280181c01a2903181c031d0338017017017012c0640640264062b017),
([w98,w67,w0,w1,w2,w150],0x10181c03181c033804181c041e041e057057052d0154061902619062b06190659),
([w185,w1,w2,w222,w4,w150],0x10519067067021a021a026703181c052d062b022e0140140162a014012c),
([w185,w169,w1,w2,w3,w150],0x1067021a022903181c062b022e0519067021a052d014014e014012c06c4),
([w169,w0,w1,w2,w222,w150],0x1067021a026703181c062b022e0140162a014012c0519067021a052d014),
([w297,w0,w1,w2,w4,w150],0x105190181c051903181c052d0338014014014012c0670670229b062b011e),
([w0,w5,w154,w239,w3,w4],0x10519054a01f054a071c290338051901f0201ed1c014011e011e011e014),
([w0,w2,w298,w3,w4,w150],0x101c3b071c3b0718a032f0528a018a601a1c1b01a29072a018a2014014011e011e014),
([w0,w152,w173,w154,w3,w4],0x1077e01a29072a0506023c031d031d07e30231b014011e011e014014),
([w98,w0,w152,w154,w3,w4],0x10577e051a29072a0531d031d07e3014011e011e01401907e021a290231d011e),
([w178,w0,w152,w5,w154,w4],0x1054a022a04d2a051904d290229c014011e014014051901c01e8204d1d011e),
([w179,w0,w152,w6,w154,w3],0x1062a024a024a06707e3021ac011e011e01401406703b01db207e1d014),
([w250,w152,w154,w2,w3,w4],0x1067025190267054a062a01a051906702338018f1c014011e014018f6f014),
([w183,w0,w152,w154,w3,w4],0x1067054a061a3b05190670338014011e011e01402519023c04d1a02338014),
([w251,w0,w152,w154,w2,w3],0x10267062a01a06702338019c1c011e014011e01406702519019c4a0519014),
([w186,w0,w152,w154,w3,w4],0x1067051c29062a051906707e3014011e011e014023c026707e07e1ff014),
([w175,w0,w2,w242,w3,w4],0x1067054a0631d0251902290229014011e011e0140519019d6019d18019d2014),
([w0,w2,w299,w3,w4,w150],0x10182802b702b703181c0528a018a602e1a02e1a02e29018a2014014011e011e014),
([w0,w2,w300,w3,w4,w150],0x10519067067032f05190670279027902290279014014011e014014),
([w250,w96,w2,w3,w4,w150],0x10519067067021a021a022903181c0519067018f014014011e014014),
([w96,w251,w0,w2,w3,w150],0x1067021a0229014011e0140519067021a01403181c067019c0140519),
([w301,w1,w2,w3,w4,w150],0x10519067067021a021a022903181c052d062b022e014014011e014012c),
([w251,w0,w1,w2,w3,w150],0x1067021a022903181c062b022e014011e014012c0519067021a052d014),
([w0,w1,w173,w2,w155,w156],0x10718a01a29072a063c063c02031d031d0338062b011e014014014012c),
([w183,w175,w0,w1,w3,w4],0x1067052d062b014011e012c051906703181a014021c0229022e01406d2),
([w178,w175,w0,w1,w2,w4],0x102519052d022e014014012c0519022903182a0140670229062b011e05f6),
([w251,w1,w2,w252,w3,w150],0x1067014011e0249022901403186f062b012c022e05190670140249052d),
([w250,w253,w2,w3,w4,w150],0x10519067067021a021a0229018f1c052d062b018f2014014011e014018f1),
([w250,w1,w2,w3,w254,w150],0x10519067067022902519022903183b052d062b022e014014011e014012c),
([w250,w251,w1,w2,w3,w150],0x1067021a022903181c062b022e0519067021a052d014011e014012c014),
([w253,w251,w0,w2,w3,w150],0x1067021a0229014011e0140519067021a014019c1c062b019c2012c019c5),
([w183,w178,w0,w1,w4,w150],0x1051903183b052d014014012c067067062b011e022a022a022e01406d7),
([w0,w1,w5,w6,w155,w156],0x10718a05290571de06191b061a0261a031d031d052d062b011e014014014012c),
([w0,w1,w6,w3,w258,w150],0x10181c07181b0629d05290251a052903181c031d031d052d014014011e014012c),
([w0,w1,w2,w155,w4,w258],0x1063c0671c057480262805291b071c062b052d031d0338014014014014012c),
([w186,w179,w0,w1,w3,w150],0x106703181c062b014011e012c039067052d014039024a022e014039),
([w110,w0,w1,w2,w155,w156],0x105d0229021a031d031d022e01194e0172a0121a012c06194e0672a0249062b04),
([w11,w0,w1,w2,w155,w156],0x105d025c025c031d031d022e011e014014012c06194a0672a01a062b011e),
([w187,w1,w2,w275,w4,w150],0x10519014014021a021a01403181c052d012c022e067067011e0229062b),
([w184,w1,w2,w3,w275,w150],0x1014067011e021a014022903181c012c062b022e0519014067021a052d),
([w187,w184,w0,w1,w2,w150],0x1021a03181c022e014014012c0519021a052d0140670229062b011e05e7),
([w302,w1,w2,w3,w4,w150],0x105190670670181c051906703181c052d062b0338014014011e014012c),
([w303,w1,w2,w3,w4,w150],0x101828067067021a021a022903181c031d062b022e014014011e014012c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
noncomputable def b10_D4 : List StD := ([
([w0,w154,w298,w3,w4],0x10729a023021d01a29072a0238014011e011e011e),
([w0,w1,w6,w155,w258],0x1061a0261a055c062b031d052d014014014012c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
def b10_D3 : List StD := []
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C4x0 : levelOK true b10_T b10_t 3 (b10_D3.map Prod.fst) ((b10_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 16 b10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C5x0 : levelOK true b10_T b10_t 4 (b10_D4.map Prod.fst) ((b10_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C5x1 : levelOK true b10_T b10_t 4 (b10_D4.map Prod.fst) ((b10_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C5x2 : levelOK true b10_T b10_t 4 (b10_D4.map Prod.fst) ((b10_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C5x3 : levelOK true b10_T b10_t 4 (b10_D4.map Prod.fst) ((b10_D5.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C5x4 : levelOK true b10_T b10_t 4 (b10_D4.map Prod.fst) ((b10_D5.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 16 b10_D5 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  · exact b10_C5x1
  · exact b10_C5x2
  · exact b10_C5x3
  · exact b10_C5x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x0 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x1 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x2 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x3 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x4 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x5 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x6 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x7 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x8 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x9 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x10 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x11 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x12 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x13 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x14 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x15 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x16 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x17 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x18 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 16 b10_D6 19 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  · exact b10_C6x1
  · exact b10_C6x2
  · exact b10_C6x3
  · exact b10_C6x4
  · exact b10_C6x5
  · exact b10_C6x6
  · exact b10_C6x7
  · exact b10_C6x8
  · exact b10_C6x9
  · exact b10_C6x10
  · exact b10_C6x11
  · exact b10_C6x12
  · exact b10_C6x13
  · exact b10_C6x14
  · exact b10_C6x15
  · exact b10_C6x16
  · exact b10_C6x17
  · exact b10_C6x18
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x0 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x1 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x2 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x3 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x4 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x5 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x6 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x7 : levelOK true b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 16 b10_D7 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  · exact b10_C7x1
  · exact b10_C7x2
  · exact b10_C7x3
  · exact b10_C7x4
  · exact b10_C7x5
  · exact b10_C7x6
  · exact b10_C7x7
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C8x0 : levelOK true b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN true b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 16 b10_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C8x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C9x0 : levelOK true b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I9 : LevelN true b10_T 9 b10_D9 := levelStep b10_B b10_W b10_I8 (chunks 16 b10_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C9x0
  ))
theorem b10_L : LowN true b10_R b10_T 10 := lowSearch b10_B b10_I9 (by decide +kernel)
def b11_T : Nat := 0xeae0c8c0a8a08800eaa0c880a8a08800
def b11_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,17,21),(3,3,11),(4,5,21),(5,7,39),(6,38,102)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xffffffffffffffff,10,[5, 4, 1, 3, 2, 0]) := mkSlice (w:=0) b11_B b10_B b10_L (by decide +kernel)
def b11_Z : List SliceD := [(0xffffffffffffffff,10,[5, 4, 1, 3, 2, 0])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],[[]])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_P : List Nat := [0]
noncomputable def b11_D10 : List StD := ([
([w0,w1,w2,w3,w4,w150,w304],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
def b11_D9 : List StD := []
theorem b11_I9 : LevelN true b11_T 9 b11_D9 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C10x0 : levelOK true b11_T b11_t 9 (b11_D9.map Prod.fst) ((b11_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I10 : LevelN true b11_T 10 b11_D10 := levelStep b11_B b11_W b11_I9 (chunks 16 b11_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C10x0
  ))
theorem b11_L : LowN true b11_R b11_T 11 := lowSearch b11_B b11_I10 (by decide +kernel)
def b12_T : Nat := 0xffe08000ffe08000ffe08000ffe08000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,5,21)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0xcccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0xf0f0f0f0,6,[0, 1, 3, 4]) := mkSlice (w:=4) b12_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b12_B b0_B (lower_down b0_L) (by decide +kernel)
def b12_Z : List SliceD := [(0xcccccccc,5,[0, 2, 3, 4]),(0xf0f0f0f0,6,[0, 1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,0,2)]),(1,[(0,0,3)]),(1,[(0,1,2)]),(1,[(0,1,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(1,2,3),(0,0,4)]),(1,[(1,2,3),(0,1,4)])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[(15,13),(21,20),(22,20),(22,19),(24,19),(15,14),(22,7),(21,19),(21,7),(15,11),(21,13),(15,7),(22,14),(24,11)],[(21,11,19,15,13,24),(22,13,20,15,7,24),(22,13,20,15,7,21),(22,11,19,15,14,24),(21,14,20,15,7,22),(15,20,14,21,13,22)],[[]])
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_P : List Nat := [121,116,117,118,120,123,1,119,125,126,170,129,0,220,8,2,172,175,3,4,127,5,6,7,9,10,122,124,174,171,128,173]
noncomputable def b12_D7 : List StD := ([
([w0,w1,w2,w3,w4],0x101a52d1e02819028603c241d1e05241d1e028603b1371e053711e028180231d47)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D6 : List StD := ([
([w34,w0,w1,w2,w3,w4],0x101a52902b1902b603c240524062b03b33e070182b072301a1b00196282b0740),
([w18,w0,w1,w2,w3,w4],0x103f2d502c1902c60720524062c07053e0182c07240051b018282c0720),
([w0,w44,w1,w2,w3,w4],0x101a53d02e1902e603c41b01d062e03f1b48002e6003b13051301812e01d4073),
([w0,w20,w1,w2,w3,w4],0x101a2d502f1902f601d051b062f0051b062f0071051301812f01d37071),
([w0,w1,w2,w8,w3,w4],0x101a2a000381903860381903c2403d2d40291d2063803b130292d30291701813802314),
([w0,w1,w2,w3,w4,w12],0x10001a2a01f1b1e01f1901f601b21e01c240524061f01b11e01c13051301811f02314)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D5 : List StD := ([
([w111,w1,w2,w3,w4],0x101a52903919039601c240524063901c13051301813902314),
([w0,w15,w2,w3,w4],0x101a53d03a1903a601c240524063a01c13051301813a02314),
([w0,w1,w16,w3,w4],0x101a2a01f01f01c240524062a01c1305130182a02314)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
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
theorem b12_L : LowN false b12_R b12_T 8 := lowSearch b12_B b12_I7 (by decide +kernel)
def b13_T : Nat := 0xfcecf800a0000000fcecf800a0000000
def b13_R : List Nat := [0, 1, 2, 3, 4, 5]
def b13_E : List (Nat × Nat × Nat) := [(0,28,29),(1,41,43),(2,25,29),(3,21,29),(4,13,29),(5,11,43)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN false b13_R b13_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S1 : SliceN false b13_R b13_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b13_B b12_B b12_L (by decide +kernel)
theorem b13_S2 : SliceN false b13_R b13_T (0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]) := mkSlice (w:=4) b13_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b13_S3 : SliceN false b13_R b13_T (0xffff0000ffff0000,7,[0, 3, 1, 2, 5]) := mkSlice (w:=16) b13_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b13_S4 : SliceN false b13_R b13_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b13_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b13_S5 : SliceN false b13_R b13_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S6 : SliceN false b13_R b13_T (0x2020202020202020,4,[3, 4, 5]) := mkSlice (w:=5) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S7 : SliceN false b13_R b13_T (0xaa00aa00aa00aa00,4,[1, 4, 2, 5]) := mkSlice (w:=9) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S8 : SliceN false b13_R b13_T (0xaaaa0000aaaa0000,4,[1, 3, 2, 5]) := mkSlice (w:=17) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S9 : SliceN false b13_R b13_T (0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5]) := mkSlice (w:=6) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S10 : SliceN false b13_R b13_T (0xcc00cc00cc00cc00,6,[0, 2, 4, 5]) := mkSlice (w:=10) b13_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b13_S11 : SliceN false b13_R b13_T (0x3333000033330000,5,[0, 3, 5, 2]) := mkSlice (w:=16) b13_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b13_S12 : SliceN false b13_R b13_T (0xf0f00000f0f00000,5,[1, 0, 3, 5]) := mkSlice (w:=20) b13_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b13_S13 : SliceN false b13_R b13_T (0xff000000ff000000,4,[0, 1, 5, 2]) := mkSlice (w:=24) b13_B b1_B (lower_down b1_L) (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,8,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]),(0xffff0000ffff0000,7,[0, 3, 1, 2, 5]),(0xffffffff00000000,7,[0, 1, 2, 3, 4]),(0x8888888888888888,5,[2, 3, 4, 5]),(0x2020202020202020,4,[3, 4, 5]),(0xaa00aa00aa00aa00,4,[1, 4, 2, 5]),(0xaaaa0000aaaa0000,4,[1, 3, 2, 5]),(0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5]),(0xcc00cc00cc00cc00,6,[0, 2, 4, 5]),(0x3333000033330000,5,[0, 3, 5, 2]),(0xf0f00000f0f00000,5,[1, 0, 3, 5]),(0xff000000ff000000,4,[0, 1, 5, 2])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,b13_S4,b13_S5,b13_S6,b13_S7,b13_S8,b13_S9,b13_S10,b13_S11,b13_S12,b13_S13,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(6,[]),(2,[]),(10,[]),(3,[]),(5,[]),(4,[]),(11,[]),(1,[(0,0,1)]),(0,[]),(12,[]),(1,[(0,0,3)]),(1,[(0,0,4)]),(9,[]),(1,[(0,1,3)]),(1,[(0,1,4)]),(1,[(0,3,4)]),(1,[(1,3,4)]),(4,[(0,0,1)]),(10,[(0,0,1)]),(10,[(0,0,2)]),(4,[(0,2,3)]),(10,[(0,1,2)]),(4,[(0,2,4)]),(10,[(0,1,3)]),(13,[]),(4,[(0,3,4)]),(2,[(0,3,4)]),(3,[(0,1,4)]),(10,[(0,2,3)]),(4,[(0,0,2)]),(1,[(0,0,1),(0,3,5)]),(1,[(0,0,1),(0,4,5)]),(1,[(0,0,1),(0,0,4)]),(1,[(0,0,1),(0,1,4)]),(4,[(1,3,4)]),(2,[(1,3,4)]),(11,[(0,0,3)]),(8,[]),(10,[(1,0,1)]),(12,[(0,0,3)]),(4,[(1,0,2)]),(7,[]),(0,[(0,2,3)]),(0,[(0,2,4)]),(0,[(0,3,4)]),(3,[(0,0,1)]),(4,[(0,0,3)]),(10,[(0,0,3)]),(3,[(0,0,4)]),(4,[(0,1,2)]),(4,[(0,1,4)]),(4,[(1,2,4)]),(10,[(1,2,3)]),(4,[(1,0,3)]),(4,[(0,0,4)]),(1,[(0,0,3),(0,1,5)]),(4,[(0,1,3)]),(4,[(1,2,3)]),(10,[(1,1,3)]),(10,[(1,0,2)]),(4,[(1,0,4)]),(1,[(0,0,4),(0,1,5)]),(1,[(0,0,4),(1,3,5)]),(10,[(1,1,2)]),(11,[(0,1,3)]),(1,[(0,1,3),(0,4,5)]),(1,[(0,1,3),(0,1,4)]),(1,[(0,1,3),(0,3,4)]),(1,[(0,1,4),(0,0,5)]),(1,[(0,1,4),(0,3,5)]),(1,[(0,1,4),(1,3,5)]),(11,[(0,2,3)]),(1,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,2,5)]),(4,[(0,0,2),(1,1,5)]),(12,[(1,0,1)]),(4,[(1,3,4),(0,0,5)]),(4,[(1,3,4),(0,2,5)]),(2,[(1,3,4),(0,1,5)]),(2,[(1,3,4),(0,2,5)]),(4,[(1,0,2),(0,3,5)]),(4,[(0,0,3),(1,4,5)]),(10,[(0,0,3),(1,2,4)]),(12,[(1,0,2)]),(10,[(1,2,3),(0,0,4)]),(10,[(1,2,3),(0,1,4)]),(4,[(1,0,3),(0,2,5)]),(4,[(0,0,4),(1,3,5)]),(1,[(0,0,3),(0,0,4)]),(1,[(0,0,3),(0,3,4)]),(4,[(1,2,3),(0,0,5)]),(10,[(1,1,3),(0,0,4)]),(10,[(1,1,3),(0,2,4)]),(4,[(1,0,4),(0,1,5)]),(10,[(0,0,3),(1,1,4)]),(4,[(0,2,3),(1,0,5)]),(4,[(0,3,4),(1,0,5)]),(4,[(1,0,1),(0,4,5)]),(5,[(0,0,2)]),(4,[(0,2,3),(1,1,5)]),(4,[(0,2,3),(1,4,5)]),(10,[(1,1,2),(0,1,2)]),(10,[(0,1,3),(1,2,4)]),(10,[(0,2,3),(1,1,4)]),(4,[(1,3,4),(0,1,5)]),(1,[(0,3,4),(1,0,5)]),(1,[(1,3,4),(0,2,5),(0,0,6)]),(10,[(0,0,2),(1,0,2)]),(10,[(0,2,3),(1,0,4)]),(1,[(1,3,4),(0,2,5),(0,1,6)]),(4,[(1,1,4),(0,0,5)]),(11,[(0,1,3),(0,2,3)]),(11,[(0,0,3),(0,1,3)]),(1,[(1,3,4),(0,2,5),(0,0,6),(0,1,6)])]
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[(29,30),(50,57),(44,57),(43,42),(44,39),(53,52),(50,39),(44,15),(29,27),(50,52),(29,15),(43,57),(43,39),(53,57),(29,57),(43,15),(44,52),(50,42),(50,27),(29,23),(43,27),(44,42),(50,23),(44,30),(53,39),(53,23),(50,30),(29,39),(29,52)],[(43,52,42,53,57,50),(53,30,52,29,23,50),(29,52,30,53,23,44),(53,42,57,44,39,50),(44,27,42,29,15,43),(44,27,42,29,15,50),(43,23,39,29,15,50),(53,27,57,29,23,43),(50,15,39,29,23,43),(43,52,57,50,39,44),(29,42,30,43,27,44),(29,39,23,44,15,50),(50,15,39,29,23,44),(50,15,39,29,27,43),(44,23,52,29,15,50),(44,23,52,29,15,53),(50,15,39,29,30,43),(50,15,42,29,23,43),(53,27,57,29,23,50),(44,27,57,29,15,43),(53,15,39,29,23,44),(43,30,42,29,27,44),(29,42,27,44,15,50),(29,39,23,43,15,50),(43,30,42,29,15,50),(53,30,52,29,23,44),(29,42,30,43,15,50),(29,42,23,43,15,50),(29,42,23,44,15,50),(43,23,42,29,15,44),(44,23,42,29,15,43),(53,15,52,29,23,43),(53,30,57,29,23,43),(53,15,57,29,23,43),(43,23,42,53,57,50),(53,42,23,44,39,50),(29,57,30,53,23,44),(53,15,52,29,23,44),(29,42,23,43,27,44),(29,39,30,43,15,50),(53,42,52,43,57,44),(29,39,27,44,15,50),(43,30,39,29,15,44),(43,52,57,50,15,44),(53,42,57,44,23,50),(53,15,57,44,39,29),(43,30,57,50,39,44),(53,27,52,29,23,44),(29,42,23,43,57,44),(44,27,39,29,15,53)],[[]])
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_P : List Nat := [1,122,220,116,117,119,127,118,123,128,126,170,120,135,121,125,131,132,129,133,130,3,138,124,136,134,10,137,7,139,6,179,171,174,173,141,176,140,9,4,2,42,178,24,19,172,38,21,55,5,47,23,26,29,30,20,22,142,175,0,28,180,25,46,48,72,44,40,45,65,13,35,49,61,11,181,15,182,41,59,27,53,54,52,188,193,14,64,16,82,177,78,43,12,88,79,101,95,36,196,208,37,8,85,60,86,186,198,184,87,197,192,195,201,185,191,17,94,199,113,93,39,200,76,194,67,187,80,31,204,81,73,209,75,89,214,203,74,58,77,34,144,143,103,104,51,83,114,190,183,84,217,216,100,219,99,97,32,33,92,18,68,202,205,189,211,213,215,98,66,109,206,207,212,63,71,102,107,50,110,218,108,96,57,115,111,112,210,90,91,105,106,56,62,69,70]
noncomputable def b13_D10 : List StD := ([
([w0,w1,w2,w3,w4,w150],0x10391b2303a1a1e302a2c302d2930182301a2b301977c301b77c301d57c3038287c30194630246301d41f30184630457c3)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D9 : List StD := ([
([w17,w0,w1,w2,w3,w4,w150],0x10391b23d303a1e1a2e302a2c2e302d291301821301a2b1307c19307c1b307c2807c2801941f6a30246a301d2e1f301814307c0196a13f301b1586a301e12e3038159300),
([w30,w0,w1,w2,w3,w4,w150],0x10391b2303a1e1a302a2c30293c593018259301a3c59301971cf1301b71cf101e511cf02813c0196130261301d61301859051630293f1302581301a12e30077c130),
([w0,w1,w2,w31,w3,w4,w150],0x10391b23b303a1e1a302a2c3b304f3a304f2304f305938059180592b001976a1301b76a101e56a104f2830593804f404f2301d4f1f0018590456a),
([w34,w0,w1,w2,w3,w4,w150],0x10391b2303a1d2e302a2c2e302d2930182302b1d2e301972e301b72e301d52e038282e30191f4f3021f4f301d2e0181f4f3052e1f30193f301b25830018593052e30),
([w0,w1,w2,w3,w35,w4,w150],0x10391b2304f3a304f2302e1e02e1a002d291301821304f302e1a02e19302e704f282e02e1e02e704f404f6001d2e04f604f4),
([w18,w0,w1,w2,w3,w4,w150],0x1039258303a1e1a302a2c58302d293018258301a2b3019719b30719b301e519b30382819b301964f3025801d64f301864f30519b30393f3001e1a2e3018593077c19b30),
([w0,w1,w2,w3,w4,w38,w150],0x104f1930581b003a1e1a304f1d3058202d291304f3c3058201a2b1301976a1304f30581b01e56a103828104f40025804f1f04f3c304f4),
([w151,w0,w1,w2,w3,w4,w150],0x103e3f1b303a3f1e302a2c302d2f3f30182301a2b30193f301b71be301e51be3038281be30193f0244f301d44f301844f30454f300258301d2e302d593057c1be30),
([w0,w1,w2,w3,w4,w150,w305],0x1004f303f2904f303f2f02a2c304f303f2901821301a2b1304f303f1901b76a101e56a103828100193f04f604f1f04f604f1f),
([w0,w40,w1,w2,w3,w4,w150],0x10391b23d303a1e1a2e302a2c2e302d29593018259301a2b59307c19307c707c2807c0293f118f301b3d58301e2e13000194613023d6301d2e1f3018596107c280414f3),
([w0,w44,w1,w2,w3,w4,w150],0x10391b23d302e1e02e1d02d291301821302e2b307c19307c1b307c07c2802e19302e1b3002e38300194613023d6302e1d01814607c2802e43),
([w0,w20,w1,w2,w3,w4,w150],0x10391b4e58303a1e1a2e302a2e4e302d29130181301a2b1307c19307c07c1e307c70393f13001e2e1303815930019461301b658301d2e1f301814607c430414f3),
([w0,w152,w1,w2,w3,w4,w150],0x103e3f1b301e1a2e4c302a2c2e302d1301821301a2b1307c07c1b307c1e307c383004e3d58301d2e1303c159300193f43023d6301d2e1f301814607c4304614f3),
([w0,w152,w2,w3,w4,w150],0x103e3f1b301e1a194c3f302a2c302d193f30182301a2b30074e301d5303c2830193f430246301d41f301846305463),
([w0,w1,w5,w2,w3,w4,w150],0x10391b2303a1a2e302c1a2e30292b593022b59301a2e0293f301b25830001972e301b72e3052e1a30282e2b3077c2e301946302463041f1a2e30462b5930464f30452e3),
([w0,w1,w2,w3,w50,w4,w150],0x10391b23b30592f30592302e1e02e1a0059380593c001a2e02e19302e7059282e02e1e059380194613023b63059302e1d0593c02e28),
([w0,w1,w6,w2,w3,w4,w150],0x1039258303a1e1a302a2c5830293c5930185901a3c59303e3f3b3002a2e3b3001971af3071af301e51af303c281af30281af301946302586301d41f301859630464f3b30451af3),
([w0,w1,w2,w3,w4,w53,w150],0x10592930581b003a1e1a30591a30582059380018590592b0197118f3059730581b01e5118f05938019461305963058201d41f13059180451),
([w0,w1,w154,w2,w3,w4,w150],0x10393f1b303a3f1e302a2c302d59023859301a3859300258301a2e300293f301b719d301e519d30382819d302819d302f3f430246301d41f30386593041f4f304519d3),
([w0,w1,w2,w3,w4,w150,w306],0x10059303f29059303f2f02a2c3b3002d590593c0592b059303f1901b7118f01e5118f0592d059303f19023b6301d41f130593c0451),
([w0,w1,w2,w8,w3,w4,w150],0x1039258303a1a2e302a2e0393f30002d293018258301a2b2e301859301972e3074e58301d52e072e3038282e301946302586301d2e1f30464f30184630452e3),
([w0,w1,w2,w3,w4,w12,w150],0x105830581b002e1e002a2e02d293b305830582c02e2b302e1930582e30581b02e1e02e701946305830582c02e2a0183b6302e28),
([w0,w1,w2,w155,w3,w4,w150],0x101b2f3f303a3f02c1e2e3002c583002d2f3f30182302b1e2e302d59304c3f301b72e301e52e052e3038282e302f3f430246301e1f2e30464f30184630452e3),
([w0,w1,w2,w3,w4,w150,w307],0x1003f303f29003a3f02e1a03f303f290182302e1a03f2e303f1902e702e1d02e703f303f190246302e1d01846302e28),
([w0,w1,w2,w3,w156,w4,w150],0x10393f0001e293f302a1b58302a2e302d293f30181b58302d59301a2b30193f301b71b93071b9301e51b93038281b930193f4301b6583041f4f301d41f30184630451b93),
([w0,w1,w2,w3,w4,w150,w308],0x1000393f058303f2f0582058303f39058201a2b3b3058303f3e0584e01e51ed3d038281ed3d058303f3e058201d41f30183b630453d1ed)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D8 : List StD := ([
([w309,w0,w1,w2,w3,w4,w150],0x103d1b03a1e1a1c03d20138013c012b01cf101cf701cf2801cf7014016011f011801cf28013f0158012e000),
([w310,w0,w1,w2,w3,w4,w150],0x103d1b02e1e02e1d0138013c012b0128012801501380140123d011f0118014013f01580013800),
([w311,w0,w1,w2,w3,w4,w150],0x103d1b03a1c1e1a03d20138013c012b019b1019b7019b28019b7014016011f0118019b28013f0012e013800),
([w312,w0,w1,w2,w3,w4,w150],0x103d1b03a1e1a2c94903d20138013c012b01be101be101be2801be280140123d011f011801be2800158012e01385900),
([w17,w30,w1,w2,w3,w4,w150],0x10391b25e03a1e1a495d02a2c4901293013c011a301cf101cf101cf2801cf280140123011f001cf28016011b3b01601659001cf),
([w17,w34,w0,w1,w2,w3,w4,w150],0x10391b203a4b02a2c02d29018202b101928101b28101d5038280194b021f4a04f018104f0192c94901b23d4b00181056a00196a101b6a101d2e03810002e),
([w17,w18,w0,w1,w2,w3,w4,w150],0x103924a03a1e1a02a2c02d29018201a2b019281019b101e5038280194f7b04f01d4a018104f0392c94a001e1a2e4b01810519b00196a1023d01e6a1038100019b),
([w17,w18,w1,w2,w3,w4,w150],0x103d29303a1e1a497803d202d295e03d201a2b49019b3d019b3d3019b28019b2803941f4a1bb001e1a4a41f01814d3019b2803d603d203d603d383b0019b),
([w17,w151,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b01928101b28101e50382804f027b01d4b018104f0024a01d2e4902d1051be00191be3f01b6a101e6a103810001be),
([w17,w0,w20,w2,w3,w4,w150],0x103d1b03a1e1a2e4903d4e0138013c012b012800150138014013d3011f011801401701701701380174f0),
([w17,w0,w152,w2,w3,w4,w150],0x103d1b01e1a2e4c4b03d20138013c012b00128015013c0140123d011f0118015013f011b3d011e2e013801284f0),
([w17,w0,w1,w5,w2,w3,w4,w150],0x10391b203a1a4902c1a2e0292b5b0249010292c9490491b20001928101b2810510281012e01941f0249011f0143011f02e01916801b13b012e012b59016a4900),
([w17,w0,w1,w6,w2,w3,w4,w150],0x10395e03a1e1a02a2c0295e0101a4903e5e002a49001928101af101e503c280281af01941f023d01d41f01810149301af01916c023d01e179013c59013b00),
([w17,w0,w1,w154,w2,w3,w4,w150],0x10391b203a1e1a02a2c01025e01a5b0025e01a2e490019d101b28101e50382802819d02f41f025e01d41f01383014019d02f3f101b13b01e15c0381016a5e00),
([w17,w0,w1,w2,w8,w3,w4,w150],0x10394b03a1a4902e0392c9490002d29018201a2b01849019283d04e3d01d5052e0382801941f023d01d2e04b41f0184902e0193d6d023d01d2e03d6a7f0383d3b00),
([w17,w0,w1,w2,w155,w3,w4,w150],0x10491b2f02e02c49002c49002d2f018202b4902d4904c4b01b4901e5052e0382802f41f024902e1f4b0494f40184902e02f3f4901b1c7d01e2e0496a10381c1a900),
([w17,w0,w1,w2,w3,w156,w4,w150],0x103d0001e291a4902a1b4b02a2e4902d290185e02d5e01a2b019283d01b3d01b93d01e50382801941f03d4a304a41f01d41f0185e01b90193f3d01b3d03d6a5e01e3d6e0383d3b00),
([w30,w0,w58,w2,w3,w4,w150],0x1039481b203a1e1a5d302a2c5d4801293013c011a301cf19301cf701cf2801cf701193016011d3011801cf28012930123011a3000),
([w158,w30,w0,w1,w2,w3,w4,w150],0x10391b203a4802a2c0295b018201a5b0197101b701d503c2801948026101d5b01810510295b0248010017300294d6f0481b200011cf5b00),
([w158,w0,w1,w2,w3,w4,w150],0x10391c1b203a1c1a302a2c1c0291c3c301821c01a2b1c019715d301b715d01d55d03c2810194b63024861f01d5d1f4b018161f05161f0291c3f301b21c58300077c15d30),
([w159,w30,w0,w1,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a3c30197107101e503c2801948026101d6301810510294d0101a14800173002f6f4d00481e1a5d0011cf4d00),
([w159,w0,w1,w2,w3,w4,w150],0x1039482303a1e1a48302a2c3b480294d3c301823b01a3c1301972891307289101e5289103c2810194863023b64d01d613018163b052891302f483f3001e1a2e4830077c128930),
([w160,w30,w0,w1,w2,w3,w4,w150],0x10391b203a1e1a02a2c0294d018201a5b0197101b701e503c2801948026101d5b018105101024d01a5b0017300024d01a5d4d0011cf4d00),
([w160,w0,w1,w2,w3,w4,w150],0x10396f1b4a03a6f1e7e02a2c4a02d294d01824d01a5b3830196f1301b72be101e52be10382810196f47b024a4601d4a4301814604510024a58301a4a2e30077c12be30),
([w30,w34,w0,w1,w2,w3,w4,w150],0x10391b203a1d302a2c0295b0182015b30197101b701d503c280194f19e024f304f04f0510196f19c01b23b4800181051002914a021301d4b00172e0014b3),
([w30,w34,w1,w2,w3,w4,w150],0x10391b2303a1d5d302a2c5d30295b3c301821301d5d5b3019715d301b715d01d55d03c281019619e2ae301b623b30018165b0515d0295b1f3021f1301d5d1f5b00712e1f306595b1f2e),
([w30,w18,w0,w1,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a3c30197107101e503c280194804f01d6304f0510396f4d00481e1a5d0181071002914a024d01a148001719b0014d3),
([w30,w1,w2,w3,w4,w38,w150],0x104f19303b1b003a1e1a494804f1d303b20129304f6013c011a301704f13017017013c01400123b011f0014),
([w30,w151,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02f48018201a19e0197101b701e503c2804f024801d19e04f0510023b4d01d5d19c018105100193f7b024801a4b00171be0017b3),
([w30,w151,w1,w2,w3,w4,w150],0x103e6f1b4803a6f1e302a2c481dd02f6f48301824801a19e3c30196f1301b72bf101e52bf103c2810024863b01d19e63018164805162bf0196f44802484301a4148300417304594863f),
([w30,w0,w152,w2,w3,w4,w150],0x103e6f1b4801e1a194c6f302a2c481eb013013c011a30017017013c01193016011d30118015011930123011a3001730),
([w30,w0,w1,w5,w2,w3,w4,w150],0x10391b203a1a302c1a3b0295b025930590296f4d01b248000197101b70510281011cf5b01919e0261015b30590160510295b021301a11c0011c30172e0),
([w30,w0,w1,w5,w3,w4,w150],0x10391b2303a1a5d302c1a5d30293c5b1db30181b230019715d301b715d0511a5d03c715d301919e630261301a5d5b30185b63051630295b2b3022b1301a2b5b03c4f5b2b2e0712e2b30),
([w30,w0,w1,w6,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d05901a3c303e6f4d002a5d4800197107101e503c28028101948023b01d630590160510294d023b01a11c0013b30171af0),
([w30,w0,w1,w154,w2,w3,w4,w150],0x10391b203a1e1a02a2c059024d01a5b0024d01a5d4d001701b701e50281028102f48026101d5b0590160510294d024d01a11c0014d301719d0),
([w30,w0,w1,w154,w3,w4,w150],0x10396f1b4803a6f1e302a2c481ff001824d01a5b3c30296f1301b729d101e529d103c28129d02f6f483024d6301d5b630184d630516302d294d024d38301a5b3830384f4d3c3f0381730),
([w30,w0,w1,w2,w8,w3,w4,w150],0x10394803a4802a2c0396f4d0002948018201a3c30184801948074e01d5071cf103c28019480263b01d6304864f0183b056490296d4a024801a2e1c0481300482e70),
([w30,w0,w1,w2,w3,w4,w12,w150],0x105d30391b2c003a1e2a002a2c0291ff05d3b30183b05d3b30191eb05d7101b701e503c280191dd05d5b303b2c05d2a03b055d0294a19805d4d303b2c05d2a005d70),
([w30,w0,w1,w2,w155,w3,w4,w150],0x101b2f2303a6f02c1e48002c3b4d002f3c3018201e3c303c4d1ad304c7301b701e5051cf103c2802f630264901e630619c4930181a90564902f3f7e027d301e2e481c3014b4d30072e1c30),
([w30,w0,w1,w2,w3,w4,w150,w307],0x1006f4830396f003a6f02a2c06f5b30296f018201a5d06f10196f01b701d503c2806f5b30196f024801d5d0181cb055d06f5b30296f024801a5d005d70),
([w30,w0,w1,w2,w3,w156,w4,w150],0x10396f0001e291a302a1b4802a5d4d02948018480184d01a3c30194801b7071cf101e503c28019480481b604864f01d630183b0565e0293f4a0481b3014d4a1c301a6e1c00481b970),
([w30,w0,w1,w2,w3,w4,w150,w308],0x1000396f06f303a6f02a2c06f3b302f6f018201a3c306f103e6f074e01e503c2806f48302f6f023b01d6303b0561ce06f4d302f6f023b01a7f1c00481ed70),
([w18,w1,w2,w31,w3,w4,w150],0x103b29303a1e1a494803b204f2f304f604f303b3803b1803b2b001976a1303b7101e56a104f283d03b3803941f4d5f001e1a1bb41f003b180476a1),
([w0,w313,w1,w2,w3,w4,w150],0x103d1b03a1e1a491fa03d2059380593c0592b06a106a106a280593806a106a106a105938004f404f23d04f1f04f3c5904f404f4),
([w0,w152,w2,w31,w3,w4,w150],0x103e19f1b5e01e1a194c19f302a2c4818c013012301301380118012b00017017012801280140123011f00118015),
([w0,w1,w2,w60,w3,w4,w150],0x10391b23b2cd03a5a49302c3b49303a3f495a301b23b493005938059180592b0592b01976a1301b76a1056a1056a10593804f404f2304f1f04f1f04f185904f4),
([w0,w1,w2,w60,w4,w150],0x10391b23b303a1e1a302a1b23b305938059180592b01976a1301b76a101e56a10593804f404f2304f1f04f185904f4),
([w0,w1,w2,w314,w3,w4,w150],0x103b29303a1c1e1a03b203b293003b1a3059380593c0592b0593c01976a1303b7101e56a103b710593804f404f604f1f04f604f604f4),
([w0,w1,w2,w315,w3,w4,w150],0x101b2f19f5e303a19f1e302a2c3b480023b5e301e1a2e48305938059180592b05938076a1301b76a101e56a10286a10593804f404f2304f1f04f404f185904f4),
([w0,w1,w2,w31,w8,w3,w4,w150],0x10394803a1a4903b03919f490002f48023b01bd49301bd1c302d29018201a2b0183b001948074e01d5076a10281bd3d0382801941f023b01d41f041f4f1bd00183b045),
([w0,w1,w2,w31,w155,w3,w4,w150],0x10491b2f03a19f02c49002c49002f18b30218b1c018b493018b49302d2f018202b1a902d1a9004c7301b701e5056a1028490382802f41f0249018b1f044f18b00181a9045),
([w0,w1,w2,w31,w3,w4,w150,w307],0x10019f48303919f003a19f02a2c01cb19f303a19f021cb1c01cb5a301cb19f302d29018201a2b0019f101919f01b701d50281fa03828019f5a301919f024801d5a00181cb045),
([w0,w1,w2,w31,w3,w156,w4,w150],0x103b0001e291a4902a1b4802a5a49018d5e3018d3b3018d1c3018d2cd302d290183b02d3b01a2b00195e01b7076a101e502818d3d0382801941f018d3b3041f4f18d01d41f00183b045),
([w310,w34,w0,w1,w2,w3,w4,w150],0x10391b203a4b02a2c02d29018202b101928101b28101d5038280194b024a0101810510194b04b3d20018102e001916b01b118800381000),
([w158,w34,w0,w1,w2,w3,w4,w150],0x10391b203a4b02a2c0294b018202b5b0194b01b701d503c280194b021f301d5d0185b051f5d0194b01b21c3001810515d00294b04b1b21880004b72e00),
([w34,w0,w1,w2,w131,w3,w4,w150],0x10391b203a1d1ad02a2c02f6b3021884a014f02d29018202b100197101b701d502810382801919e021bb01011f2e01810510195a4905a21bb0001810510),
([w161,w34,w0,w1,w2,w3,w4,w150],0x10394b03a4b02a2c02d29018202b1d30194b074e01d5038280194b024a01d780181f3051f780194b01885a300181c1bb054b00394b0001814b076a100),
([w161,w0,w1,w2,w3,w4,w150],0x10391c2303a1c1a302a2c1c02d291c01821c01a2b1c0194b73074e4a01d57803828781c0194b630218864a01d781f4b0184861f05781f4b0391c3f3000181c593077811c0),
([w34,w0,w1,w2,w3,w4,w62,w150],0x101918830391b188003a1d1ad02a5a02a5a02d290185b0181b302b1d30197301881301b701d5038280197b01882e01885a301d5a0181f3051f5a0195a49001885a300185a3055a3d0),
([w162,w34,w0,w1,w2,w3,w4,w150],0x103e1b203a4b02a2c02d2f018202b19e0194b01b701d5038280194b027b01d18901819e051f1890196b04b1b24900184b4905490004b1b1883002d14b056a100),
([w162,w0,w1,w2,w3,w4,w150],0x103e6b1b5e03a6b1e4902a2c4902d2f5e01824902b491e30196b5e301b74901e518903828490196b44b027b4301d1891f4b01819c4304518b49001b58493002d49593051891490),
([w34,w0,w1,w2,w3,w4,w150,w316],0x1006b4a30396b06b4f03a6b02a2c06b5b302d29018202b2ae06b130196b01b701d50382806b2e0196b024a01d5a0182ae051f5a00196b05a21c00185a1c054b0),
([w34,w18,w0,w1,w2,w3,w4,w150],0x103924a03a1d1ad02a2c02d29018202b1d301973072101d5038280197b04f04f0184f3054a0396b4a001d2e5f4b01813076a100197b04a2580018480519b1004a583),
([w34,w18,w1,w2,w3,w4,w150],0x103921884a303a1d781ad302a2c4a02d2930182188302b1d783019778307784a301d578038284a0391f4a1bb3001d2e4a1f30181f1bb307781f4a0197b6306584a23001863b1bb305783d4a06584a1f2e),
([w34,w151,w0,w1,w2,w3,w4,w150],0x103e1b203a4b02a2c02d2f018202b19e0194b01b701d50382804f027b04f01819e054b0024a01d4b02d14a056a100194b04b1b2199001814b051be1004b3f3),
([w34,w151,w1,w2,w3,w4,w150],0x103e6b1b303a6b4b302a2c1894b02d2f6b3018219e302b19e1d30196b4b301b77b01d5189038281894b0027b1f301d1891f4b02d19e1f3051891f4b0196b44b01b27b43001819e430454b043f4b1f2e),
([w34,w0,w40,w1,w2,w3,w4,w150],0x10391b203a4b02a2c02d29018202b10197101b701d502e0296b101b188101d2e000194b024a010181051011f4f019492eb01b23d1c00181051015a18f0),
([w34,w0,w20,w1,w2,w3,w4,w150],0x10391b4e03a1d1ad02a2e02d29018102b10197102e01d2e03810396b10012e038100197b014a30101810171f011f4f019492aa04a1b4e00181017015a30),
([w34,w0,w152,w1,w2,w3,w4,w150],0x103e1b202e4c4b02a2c02d1018202b102e01b12e01d2e0381004e188101d2e03c100194b021f3010181011f2e011f4f0193f5e04b3d200181012e015a30),
([w34,w0,w152,w2,w3,w4,w150],0x103e6b1b30194c6b4b302a2c2e4b02d1301821302b12ad30074e14b01d512e03c2810196b4b3021f1301d2e01811f30511f30196b4b301b23d4b3001814b30514b30),
([w34,w0,w1,w5,w2,w3,w4,w150],0x10391b203a2e302c2e30295b022b302e0296b1bb01b21884b000192ad01b7052e0282e02e701919e021f302e05b1f305b1f4f052e019684901b23b1c002b591c04f594b1c3052e0),
([w34,w0,w1,w5,w2,w4,w150],0x10391b230295b2b3022b130291db1d302a1b230019712e301b712e02812b2e01d712e301919e1f3021f1301f12b301d5b1f30511f2e0191a19e2ae301b1a23b301a2b5b01a4f5b1d590512e0),
([w34,w0,w1,w6,w2,w3,w4,w150],0x10392303a1d302a2c0293c3018201d3c303e6b4a002a5a4b001973072101d503c280286a10191f3021f301d790181f301f4f3051f790196c4902581c30018591c03b5a4b1c3051af10),
([w34,w0,w1,w2,w3,w4,w53,w150],0x102918830391b2003a1d1ad01881bb302a1b202d290018202b10197107101b701d50382801919e01881302188010181051019491ac01884b301882001810510),
([w34,w0,w1,w154,w2,w3,w4,w150],0x10391b203a1d302a2c02d290238305b3830021884a01d5a4d1bb3002971301b701d5038280286a102f1f3021f301d5c05b38305b1f3051f5c03a3f5e01b23b1c0038594b1c305b30519d10),
([w34,w0,w1,w2,w3,w4,w150,w306],0x1006b303e6b06b4b306b2f02a2c002d29018202b106b130196b01b701d503c2806b130196b021f301018105106b4b30196b01b23b1c001810510),
([w34,w0,w1,w2,w8,w3,w4,w150],0x10394b03a4b02e0394b0002d29018202b1d301814b0194b074e01d5072e038280194b024a02e04b1f4f0181f3052e0196d4902585a1c004b4f30183b1c052e0),
([w34,w0,w1,w2,w155,w3,w4,w150],0x101b2f24a02e02c2e4b002c1884b002d2f018202b2e302d11bb04c4b01b7052e052e0382802f4b021ad02e04b1f4f0181f3052e03a3f4901b27d1c004b4f30181a91c052e0),
([w34,w0,w1,w2,w155,w4,w150],0x101b2f6b3002a2c1ad02d2f6b301821ad302d1d1ad4b304c6b4b301b71ad01d54b038282e4b02f6b4b3021ad1f301d4b1f30181f18b3052e1f4b03a6b1e4b01b21ad1e301e4f4b1d3f0181e4b1ad301e54b0),
([w34,w0,w1,w2,w3,w156,w4,w150],0x10396b0004a29302a1b4b02a5a4b02d290181b302d14a02b1d30197301b7076a101d5038280191f304a1b304a1f301d6e0181f3051f6e0193f5e01b584b1c304a300183b1c051b93d0),
([w34,w0,w1,w2,w3,w4,w150,w308],0x1000396b01884b303a6b02a2c0188302d2f018202b1d301881303e6b074e01d50382801884b302f6b0218801d1aa0181f3051f1aa01884b303a6b0188200183b1c051ed3d0),
([w0,w152,w2,w3,w35,w4,w150],0x103e7e1b2013012302e1e02e1a00138013c01383012b0017015017013c014016001d2e0118015),
([w0,w1,w64,w2,w3,w4,w150],0x10391b21ec02e1e02e1a012930123011a2e0129301230159001701701701280177c04f404f604f1d2e04f604f604f4),
([w0,w1,w64,w3,w4,w150],0x10391b2302e1e02e1a02d291301821302e1a02e19302e702e1e02e704f404f604f1d2e04f604f4),
([w0,w1,w6,w2,w3,w35,w4,w150],0x10391ec02f6c3024d03a1e1a02c1e1a00294d01013c301a7903e4a1ab0014d30791a00197107105101e503c280281019460246001d790181016045),
([w0,w1,w154,w2,w3,w35,w4,w150],0x10391b202f19c024d03a1e1a02c1e1a001024d0138301a5c0025f4a014d301a5c001701b705101e503828028102f460246001d5c01386014045),
([w0,w1,w2,w3,w317,w4,w150],0x103925f4a30393f5f4a3002e1e02e1a02e1a02d294d01824d01814d302e1a02e19302e702e702e1e02e704f404f604f604f1d2e04f604f4),
([w0,w1,w2,w3,w318,w4,w150],0x101b2f1ab7e30027e58302e1e02e1a02e1e02d2f19c01821302d119c302e1a02e302e702e2802e1e02e704f404f604f404f1d2e04f604f4),
([w0,w1,w2,w3,w35,w156,w4,w150],0x10391ab00018d7e3018d4a3018d4a306e1e06e1a06e1e002d290181ec02d14a018d1ec301a2b0197e01b7076e056e01e50382801946018d6018d4001d6e01846045),
([w0,w1,w2,w3,w35,w4,w150,w308],0x1000391ab01ab5f302f1ab025f01ab1aa303a1ab02c5f001ab4d302d2f018205f1ec301a2b01ab103e1ab074e051aa01e50382801ab5f302f1ab025f001d1aa01846045),
([w311,w18,w0,w1,w2,w3,w4,w150],0x103924a03a1e1a02a2c02d29018201a2b019710719b01e5038280197b0101d4a01810519b0394a1c001e1a781c0181019b0039169001e1780381000),
([w159,w18,w0,w1,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a3c301948072101e503c2801948023b01d6301863b054d0394800481e1a30181071389002f694a00481e1a78004d719b00),
([w18,w0,w1,w2,w319,w3,w4,w150],0x10394803a1e1a02a2c0294d025f01a1bb02d29018201a2b00197107101e507103828019480101d1bb0164f01810510395f4d005f1a1c001810710),
([w161,w18,w0,w1,w2,w3,w4,w150],0x103924a03a4802a2c02d29018201a2b01948074a01d5038280197b0218801d4a01861bb054a0394a1c005f7830184807781c0039694a00018480719b100),
([w18,w0,w1,w2,w3,w66,w4,w150],0x103924a02f69302c5f03a1e7802c5f002d29018205f4d302b1e3019730778057801e5038280197b025f05f65805f78301865f05780395f4a0005f7830185f307780),
([w165,w18,w0,w1,w2,w3,w4,w150],0x103924a03a1e1a02a2c02d29018201a2b01948074a01e5038280197b0219901d4a0184d054a03969004a1e1a0184d074a00004a1e302d14a0719b100),
([w165,w0,w1,w2,w3,w4,w150],0x1039691b4a03a691e7e02a2c4a02d294d01824d01a2b5b019697e301b74a01e54a038284a0196947b0219964a01d4a430184d460454a0001e2e4a302d4d593074a7c10),
([w18,w0,w1,w2,w3,w4,w150,w320],0x100694f039690691bb303a6902a2c0694d302d2f018201a2b0691304c69071bb01e5038280695802f69025f01d1bb01865f051bb003969005f1a1c01848075f1c0),
([w18,w151,w0,w1,w2,w3,w4,w150],0x103e4803a1e1a02a2c02d2f018201a2b01948072101e50382804f04f01d7b01848057b0024a01d7b02d14a0519b1002f3f7b001e1a1894b01848071be1007b583),
([w18,w151,w1,w2,w3,w4,w150],0x103e6948303a691e302a2c7b02d2f4801824801a2b7b3019693077b2301e57b038287b00219967b01d7b6302d4863b057b63d02f6947b001e1a7b4301848430477b04587b63f),
([w18,w0,w40,w1,w2,w3,w4,w150],0x103924a03a1e1a02a2c02d29018201a2b019710719b01e5019b029691023d01e178000197b0101d4a01810519b0164f0392eb4a001e1a2e1c01810719b015f18f0),
([w18,w0,w44,w1,w2,w3,w4,w150],0x103924a03a1e1d02a2c02d29018202b1019281019b1019b0382801969102c3d0038100197b0101d7801810519b0163d0394a2f800781d01810519b01780),
([w18,w0,w20,w1,w2,w3,w4,w150],0x1039584a03a1e1a02a4a02d29018101a2b01971019b01e710381039691001e178038100197b05801d4a0181019b3d0164f0392aa4a004a1e1a01810719b019b0),
([w18,w0,w20,w1,w2,w3,w150],0x103a1e1a781ad0138012b019b1019b1019b7012012c0138001193011d30118019b130120391b4e4a1bb01b1a4a1e4e013c019b7019b0),
([w18,w0,w152,w1,w2,w3,w4,w150],0x103e2301e1a194c02a2c02d1018201a2b019b019b101e19b103810015801d17803c10019630101d630181019b3d0163d0194c3f7e001e1a2e4b0181019b1015f30),
([w18,w0,w152,w2,w3,w4,w150],0x103e6948301e1a194c69302a2c3d4802d148301824801a2b13007123d01d51303c28101969483023d01d61301816305163d0194c69483001e1a2e48301814830711eb30),
([w18,w0,w1,w5,w2,w3,w4,w150],0x10392303a1a302c1a3b0292b3022b301a2b029694d025848300019730721051a10282b780719b1301963023b01a63062b3b3064f48305649039685b001a2e1c302b59305f481c5b307118f0),
([w18,w0,w1,w2,w3,w50,w4,w150],0x103924a02f48023b03a1e1a02a2c002d290182001a2b01971071028101e5038280197b01016301d7801810510394a29b0014a30781a01810710),
([w18,w0,w1,w6,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d05801a3c303e694a002a7848001948072101e503c2802819b10194805801d630183b03b64d0563d0396c4d001e1a791c0183b03b4d3071af10),
([w18,w0,w1,w154,w2,w3,w4,w150],0x10394803a1e1a02a2c02d29024d01a383002584a01a784d00482913072101e50382802819b102f48023b01d6304d38604d64f0565e0393f4d001e1a5c1c04d38304d30719d10),
([w18,w0,w1,w2,w3,w4,w150,w306],0x100693b303e6906930692f02a2c002d29018201a2b069130196907101e503c2806913019690101d6301810510694d302f69001e1a1c1a801810710),
([w18,w0,w1,w2,w8,w3,w4,w150],0x103924a03a48058039694a0002d29018201a2b0184801948074a01d50719b1038280197b05801d4a04a64f01863b0563d0396d4a001a2e5f1c04a4f301848072e3d0),
([w18,w0,w1,w2,w155,w3,w4,w150],0x102f24a303a6902c1e48002c584a002d2f018202b1e302d4d04c73071ad01e50519b10382802f63027d01ad1e3067b4930186490564902f3f7e001e2e481c301ad30181a93072e1c0),
([w18,w0,w1,w2,w3,w4,w150,w307],0x100694a303969003a6902a2c06948302d29018201a2b0691301969077801d5038280694a301969027f01d780184805780694a30396900781a0184807780),
([w18,w0,w1,w2,w3,w156,w4,w150],0x10580004a1e2902a4a02a4a02d290184802d14a01a2b01948074a0719b101e5038280194805804a64f01d4a01863b0563d0393f4a004a4f301e1a6e1c01848071b93d0),
([w18,w0,w1,w2,w3,w156,w150],0x1001e2969302a2c4a02d294802d24801a2b4a3019693074a2101e54a038284a01969483024a6301d4a630184863054a63039691b4a01b4f4a23f01b1a4a1e3018481b301b74a0),
([w0,w68,w1,w2,w3,w4,w150],0x10581b03a1e1a491d9058201380582012b06a10581b06a106a3d06a10581b06a106a3d004f404f25804f1f04f3c104f404f4),
([w0,w68,w2,w3,w4,w150],0x10581b03a1e1a3058202d2913058201a2b1301976a130581b01e56a103828104f404f25804f1f04f3c304f4),
([w0,w152,w2,w3,w4,w38,w150],0x10119303d1b001e1a194c19a3011d303d201380118013c012b00173017017013c0140023d011f0118015),
([w0,w1,w5,w2,w3,w4,w38,w150],0x10196830391b2003a1a490149303b20295b012b3023b0102919a49011c303b20001971017301b70510281016a4901941f0023b011f0143011f045),
([w0,w1,w321,w2,w3,w4,w150],0x10581b03a1c1e1a0582012930582011a3012930582011a300170581b017013c012804f404f604f1f04f604f604f4),
([w0,w1,w154,w2,w3,w4,w38,w150],0x1015e30391b2003a1e1a01d5b02a1b20101383023b01a5b0011c3023b01a5a490017017301b701e503828028102f41f0023b01d41f01383014045),
([w0,w1,w2,w322,w3,w4,w150],0x10581b03a1d5a49305820193f5a4930582002d295b058202b1493018149301976a130581b01d51d9056a103828104f404f25804f1f04f1f04f3c304f4),
([w0,w1,w2,w155,w3,w4,w38,w150],0x1018b307d1b003a19a018b49307d20018b49307d1b002d2f01818b1c018202b4902d4904c73018b49301b701e5056a10382802f41f0027d018b1f018b401849045),
([w0,w1,w2,w3,w4,w38,w150,w307],0x10019a5a301919a019a7f303919a0003a19a01d5a02a5a019a5b302d290181cb1c018201a2b019a101919a05a1d9301b701d503828019a5a301919a0027f01d5a01848045),
([w0,w1,w2,w3,w4,w323,w150],0x100581b0581b01e1a1919a301d2e5e483058202d15e302d15e3058201a2b1301919a13076a130581b01e56a103828104f404f404f25804f1f04f3c304f4),
([w312,w151,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b01928101b28101e50382801027b01d4b01810450027b01d1894902d101be0002199101d118901383000),
([w160,w151,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a7b0194801b701e5038280196f027b01d7b018480450024a01d7b02d105138a00027b01a4b007b71be00),
([w151,w0,w1,w2,w324,w3,w4,w150],0x103e1b203a1e1a02a2c02f4f3f02480119e302d2f018201a2b00197101b701e50281028101024801d19e0143f01810450023b4d01d495b002d10510),
([w162,w151,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1d02a2c02d2f018202b19c0194b01b701e5038280196b027b01d4b01819c0450027b01d18902d7b4905189490004b1b1993002d14b051be100),
([w151,w0,w1,w2,w3,w325,w4,w150],0x103e1b203a4f3f027b03a4b02c1a189002d2f0182018919e301a2b0194b01b70518901d5038280191ab027b01893f01d18901819e0450024a001d18902d5b051890),
([w165,w151,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b0194801b701e50382801969027b01d7b0184804500219901d7b02d4d057b00007b1e302d17b071be100),
([w151,w0,w1,w2,w3,w4,w326,w150],0x103e4f19903e48003a1e1a01d4b02a219902d2f01848018201a2b01948019913074e01e50382801919a01993f0219901d7b01848045000219901d7f4902d3b4a053d2df0),
([w151,w0,w40,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b0197101b701e501be0193f101b199101e11890001027b01d4b01810450410024a01d2e4902d1051be0118f4b0),
([w151,w0,w44,w1,w2,w3,w4,w150],0x103e1b203a1e1d02a2c02d2f018202b101928101b28101be038280193f101b199100381001027b01d18901810450410024a01d18902d1051be011890),
([w151,w0,w20,w1,w2,w3,w4,w150],0x103e1b4e03a1e1a02a1b4e02d2f018101a2b0197101be01e71038103e3f1001e11890381001017b301d7b0181041041001b4e4a01d2e4902d101be1017b30),
([w151,w0,w152,w1,w2,w3,w4,w150],0x103e3f03f1e4b02a2c02d1018201a2b01be01b1be101e1be10381004e199101d118903c1003f024301d4b01810410144f0023d7e01d2e5e02d101be101be0),
([w151,w0,w152,w2,w3,w4,w150],0x103f1903f1e302a2c4b1e803f38301824801a2b130074e14b01d54b03c28103f02484301d4b4301814305143002483d301d4b2e302d14830517c4b0),
([w151,w0,w1,w5,w2,w3,w4,w150],0x103e1b203a1a302c1a1dd02f2b3022b301a2b07a3f1ae01b21994b000197301b7051a10282b189019e71be019680243019e43019e43044f4b1c30450023b5b01a2e19c49302b5b7b3019e305118f0),
([w151,w0,w1,w2,w3,w50,w4,w150],0x103e1b202f4b027b03a1e1a02a2c002d2f0182001a2b0197101b7028101e50382801027b014301d18901810450024a014b301d18902d10510),
([w151,w0,w1,w6,w2,w3,w4,w150],0x103e4803a1e1a02a2c02f48018201a3c303e3f7b002a1894b001948072101e503c280281be10196c024801d430184804843045002584d01d79490184d03b7b4d4b3051af10),
([w151,w0,w1,w2,w3,w4,w53,w150],0x1019948303e1b2003a1e1a01a19e02a1b202d2f0018201a2b0197107101b701e503828010199130219901d19e0181045001994b30219901d7f4902d10510),
([w151,w0,w1,w154,w2,w3,w4,w150],0x103f1b4803a3f02a2c03f024801a3830021997b01a1891ae003f1301b701e5038280281be103f024801d4304838304844f0450023b4d01d5c5e02d4d04f597b4d30519d10),
([w151,w0,w1,w2,w8,w3,w4,w150],0x103e4b03a4b02a2c03e4b0002d2f018201a2b01814b0194b074e01d5071be1038280196d027b01d4b04b43018480450024a01d2e4904b302d3b4a052e3d0),
([w151,w0,w1,w2,w3,w4,w12,w150],0x101991e8303e1b2c003a1e2a002a2c02d2f01994830181b2c02b1dd0191e801991301b701e50382801919801997b301992c01892a0181dd045001997b301991b01891e02d3b4a051890),
([w151,w0,w1,w2,w155,w3,w4,w150],0x103f1b303f02c1e4b002c1994b002d2f018202b1e302d1ae03f4b301b701e5051be10382803f024304b1e304b44f018430450027d7e04b1e2e04b4f302d1a97e052e490),
([w151,w0,w1,w2,w3,w156,w4,w150],0x103f0003f1e302a1b4b02a1894b02d480184802d17b01a2b0193f01b7071be101e50382803f0481b304844f01d430184804500481b5804f587b4a301d6e5e02d3b4a051b93d0),
([w0,w327,w1,w2,w3,w4,w150],0x103f2903f2f03d203f29013c012b03f1906a106a106a3d03f1906a106a106a3d004f404f604f1f04f604f404f4),
([w0,w327,w2,w3,w4,w150],0x103f2903f2f02a2c3d303f2901821301a2b1303f1901b73d01e56a103828104f404f604f1f04f604f4),
([w0,w1,w5,w2,w3,w4,w150,w305],0x100681c3039680681c303a6802c1c0681302968021c010681c30296801c1b200068130196801b70510281016a1c0019680261f011f0161f016051),
([w0,w1,w6,w2,w3,w4,w150,w305],0x1006c1c30396c06c1c303a6c02a2c06c130296c0101a1c06c1c302f6c002a1c006c130196c07101e503c28028100196c0261f01d61f0181016051),
([w0,w1,w328,w2,w3,w4,w150],0x103f2903f2f02a2c1c03f290123011a303f290123011a3003f190170170128012804f193f04f604f1f04f604f604f1f),
([w0,w1,w328,w3,w4,w150],0x103f2903f2f02a2c303f2901821301a2b1303f1901b76a101e56a103828104f193f04f604f1f04f604f1f),
([w0,w1,w2,w8,w3,w4,w150,w305],0x1001bd1c30396d01bd1c303a6d02a2c01bd1c30396d0001bd1c302d29018201a2b0181c01bd3d30196d074e01d5076a10382800196d0261f01d61f01bd601861f0561f),
([w0,w1,w2,w3,w4,w12,w150,w305],0x1001985a301985a301985f3039198001985a303a198002a2c01981c302d2905a1c30181b2c02b1c01983d01919805a101b701e503828001919805a6305a605a1e2a01861f0561f),
([w0,w1,w2,w329,w3,w4,w150],0x103f2903f2f02c1c303f2f02c1c583003f2901821c02b11c302b11c303f1901b76a1056a1056a103828104f193f04f604f1f04f1f04f604f1f),
([w0,w1,w2,w329,w4,w150],0x103f2903f2f02a2c303f2901821301a2b1303f1901b76a101e56a103828104f193f04f604f1f04f604f1f),
([w0,w1,w2,w3,w330,w4,w150],0x103f2903f29003f2f02a1c302a1c2e303f2901811c301811c301a2b1c03f19076a1076a101e56a103828104f193f04f604f604f1f04f604f1f),
([w0,w1,w2,w3,w330,w150],0x103f2903f2f02a2c303f2901821301a2b1303f1901b76a101e56a103828104f193f04f604f1f04f604f1f),
([w0,w331,w1,w2,w3,w4,w150],0x103d1b02e1e02e1a0138013c012b0170170170138013f0158000014016011f0118014014),
([w0,w332,w1,w2,w3,w4,w150],0x103d1b03a1c1e1a03d20138013c012b01af101af701af2801af7013f0012e00014016011f011801af28014),
([w0,w333,w1,w2,w3,w4,w150],0x103d1b03a2eb1e1c03d20138013c012b019d1019d7019d28019d700158012e00014016011f0118019d280144f),
([w0,w40,w152,w2,w3,w4,w150],0x103d1b01e1a2e4c1c03d20138013c012b0017017013c013f011b3d011e2e001759014016011f0118015014),
([w0,w40,w1,w5,w2,w3,w4,w150],0x10391b203a1c02c1a2e0291c021c0590291c01c1b2000197101b70510590118f02968101b118f01a2e002e0019460246011f05961016045041),
([w0,w40,w1,w6,w2,w3,w4,w150],0x10391c03a1e1a02a2c0291c05901a1c03e1c002a1c001971071af01e501af0281af0296c1023d01e118f001af001946023d01d41f01859016045041),
([w0,w40,w1,w154,w2,w3,w4,w150],0x10391b203a1e1a02a2c059021c01a1c0021c01a1c0019d101b701e5019d02819d02919d3f01b118f01e118f0019d002f46024601d41f05961014045041),
([w0,w40,w1,w2,w8,w3,w4,w150],0x10391c03a1c02e0391c0002d29018201a2b0181c01973d074e01d5072e02e0296d3d023d01a2e03d18f7f0001946023d01d2e01c1601846045041bd3d),
([w0,w40,w1,w2,w155,w3,w4,w150],0x101c1b2f02e02c1c002c1c002d2f018202b1c02d1c04c1c01b701e5052e02e02f1c01b1c01e2e01c118f0002f46024602e1f4b04914018460450418b1c),
([w0,w40,w1,w2,w3,w156,w4,w150],0x103d0001c1e2902a1c02a1c02d290181c02d1c01a2b01973d01b7071b901e501b90293f3d01b3d03d18f1c01e6e3d000194603d64a04a41f01d41f018460450418d3d),
([w0,w334,w1,w2,w3,w4,w150],0x103d1b02e1e02e1a0138013c012b0170170170138013f0001380014016011f0118014014),
([w0,w335,w1,w2,w3,w4,w150],0x103d1b02e1e02e1d0138013c012b012801280150138001580013c0014016011f01180140146),
([w0,w44,w20,w2,w3,w4,w150],0x103d1b02e1e02e1d0138013c012b0128001501380170170013801758014016011f0118014014),
([w0,w44,w152,w2,w3,w4,w150],0x103d1b02e1e02e1d0138013c012b00128015013c013f012e0013801283f014016011f0118015014),
([w0,w44,w1,w5,w2,w4,w150],0x10395e1b20129301230291db1e1d02a491b20012801280128012e011a012e011a015900140160146016014014),
([w0,w44,w1,w6,w2,w3,w4,w150],0x10395e03a1e1d02a2c0295e010179303e5e002a79001928101af101af03c280281af0196c102c3d003c10179001946023d01d790181016045041),
([w0,w44,w1,w154,w2,w3,w4,w150],0x10391b203a1e1d02a2c01025e015c30025e05c1e0019d101b281019d0382802819d03a3f101b15c00381015c002f46024601d5c01386014045041),
([w0,w44,w1,w2,w3,w156,w4,w150],0x103d0006e1e02a6e02a6e02d290185e02d5e02b5e019283d01b3d01b93d01b9038280193f3d01b3d06e3d00386e3d00194603d64a04a41f01d6e018460450418d3d),
([w0,w336,w1,w2,w3,w4,w150],0x103d1b01e292aa4c7e03d4e0138013c012b01b9101b9701b9101b9700012e0138590014016011f011801b93d0144f),
([w0,w20,w1,w2,w3,w4,w150,w337],0x1001ed0392aa01e4903a2aa02a1b4e038102d2f018101a2b01ed103e2aa01ed01e710381001001e11aa0381004102f2aa01601d41f0181041041),
([w0,w20,w152,w2,w3,w4,w150],0x103d1b01e1a2e4c7e03d4e0138013c012b0017017013c013f0011e2e013801758014016011f01180146014),
([w0,w20,w1,w5,w2,w3,w4,w150],0x10391b4e03a1a4902e1a0292b1fd01493010292aa490491b4e000197102e0170172e012e0396810012e012b5901493001946016011f0146016041041),
([w0,w20,w1,w6,w2,w3,w4,w150],0x10395e03a1e1a02a490295e05801a4903e5e002a4900197101af01e7103c101af70396c1001e179013c5901af0019460586101d41f0181016041041),
([w0,w20,w1,w6,w2,w3,w150],0x103a1e1a794901293011a303e5e1b4e02a794e49001af101af101af701af7012012c01201af0014011f011801601af41014),
([w0,w20,w1,w154,w2,w3,w4,w150],0x10391b4e03a1e1a02a1b4e01015e301a1fd005e1b4e01a2e490019d1019d01e710381019d70393f1001e15c0381011c3002f4601601d41f01386014041041),
([w0,w20,w1,w2,w8,w3,w4,w150],0x10394e4a03a1a490580392aa490002d290184901a2b0184901973d05801d2e072e03872e0396d3d002e1a02e0383d3b00194605864a01d2e04a46018460473d041bd3d),
([w0,w20,w1,w2,w155,w3,w4,w150],0x10491b2f02e02e4e4900491b58002d2f0184902b4902d4904c7e02e01e2e02e14903872e04c7e001e2e049130381c002f4601ad1b602e1f1ad0491401846047490418b1c),
([w0,w20,w1,w2,w3,w156,w4,w150],0x10580001e291a4902a4a02a2e4902d290185e02d5e01a2b01973d01b9071b901e73d03871b90391b93f001b901e6e3d0383d3b00194605864a04a41f01d41f018460473d0418d3d),
([w0,w152,w1,w5,w2,w3,w4,w150],0x103e1b202e4c1cc02c1a2e011cc3022b1e9010194c3f1ae01b23d4b0002e01b12e011a2e012b2e012e004e13b012e012b59014930019460246011f01460160410146),
([w0,w152,w1,w6,w2,w3,w4,w150],0x103e5e01e1a194c02a2c015e30101a1e903e5e002a2e4b001af01af101e1af103c101af10015801d17903c1013b001946023d01d41f01810160410146),
([w0,w152,w1,w154,w2,w3,w4,w150],0x103f1b5e03f1e1cc02a2c03f025e01a1cc0025e01a2e1ae0019d01b19d101e19d10381019d1004e13b01d15c013859019d003f41024601d41f013860140410146),
([w0,w152,w1,w154,w2,w3,w4],0x102a2c1fd0123011a303e25e01a5c4c4d0019d1019d1019d381019d1013901290129019d0016011f01386014019d41012f),
([w0,w152,w1,w2,w8,w3,w4,w150],0x103e4b02e4c4b02e03e3f5e0002d1fd018201a2b01814b02e04e3d01d2e02e3d0382e3d004e3d01d2e03d7f303c3d3b001946023d01d2e04b4601846042e3d03d61bd),
([w0,w152,w1,w2,w155,w3,w4,w150],0x103f1b7e03f02c1e4b002c5e002d1cc018202b1cc02d1ae03f01b7e01e2e02e14b0382e1c004e7e02e1e02e03c1a91c003f44b024602e1f4b0466a5e01846044b04618b49),
([w0,w152,w1,w2,w3,w156,w4,w150],0x103f0003f1e7e02a1b4b02a2e5e02d5e0185e02d5e01a2b01b901b3d01b93d01e1b93d0381b93d003d1b5801b901d6e3d03c3d3b00193f03d6307e1401d41f01846041b93d03d618d),
([w312,w0,w152,w2,w3,w4,w150],0x103d1b01e1a4b194c03d20138013c012b00128015013c0140123d011f011801500123d011a2e0138300),
([w0,w152,w338,w2,w3,w4,w150],0x103e1b23d301e1a4b194c02a2c3d4b0138013c012b017c013011d3013c0017017013c001193016011d301180015),
([w0,w333,w152,w2,w3,w4,w150],0x103d1b01e1a1c194c03d20138013c012b0017017013c00123d011a2e00014016011f01180150143),
([w0,w152,w2,w339,w3,w4,w150],0x103e5e1b201e1a1cc194c02a2c1e9017c013013013013c011a3000128011a30013c014016011f014301460146),
([w0,w335,w152,w2,w3,w4,w150],0x103d1b01e192f84c4b03d20138013c012b0012801d2e013c0012c3d0013c0014016011f01180150146),
([w0,w152,w2,w3,w340,w4,w150],0x103e7e1b202e7c02e4e302e4c302e1a002d11cc301821e902e2b302e1a0074e3d001d2e03c1730194b46023d6302e1f302e1d01814605146),
([w0,w336,w152,w2,w3,w4,w150],0x103d1b01e1a7e194c03d4e0138013c012b003d7017013c00012e3013830014016011f011801460143),
([w0,w152,w2,w3,w4,w341,w150],0x103d7c03d193001e1a1c194c03d1d303d202d11c303d3c303d201a2b1c0003d703d703d280194b4603d303d201d4b41f01814603d7),
([w0,w152,w5,w2,w3,w4,w150],0x103e681b1c01a4c2e1c302c1c1a3019681c3021c2b301a2e0194c681c301b21c3d3000074e11c0511a2e02812b30712ad30196843024613041f12ad304612b304611c305146),
([w0,w152,w2,w3,w50,w4,w150],0x103e29b1b1c013012302e1e02e1a00138013c001a2e00170128017013c0140160143011f0118015),
([w0,w152,w6,w2,w3,w4,w150],0x103e6c1c301e1a1c194c02a2c1c0196c1c3018101a1c3c303e6c1c3002a1c2e30007123d01d51e903c281028118c30196c448023d64801d41f13018146046148305146),
([w0,w152,w2,w3,w4,w53,w150],0x101303d1b001e1a1c194c011a303d2013800181012b001701701701280140146016011f0118015),
([w0,w152,w154,w2,w3,w4,w150],0x103f1b303f1e302a2c1c03f021c38301a1c3830021c3d301a1c2e300074e11c01d51cc028138302817c5e03f4302484601d41f130386143041f148305146),
([w0,w152,w154,w2,w3,w4],0x102a2c302381301a381303e2301a194c300394e1301d3a13029138302817c302461301d41f13038614301941f1302f146),
([w0,w152,w2,w8,w3,w4,w150],0x103e6d1c301a4c2e1c302a2e03e6d1c30002d1c19301821c01a2b1c0181c130074e3d01d52e3d073d4b303c281e90196d44b023d64801d2e1f4b0464b130184846053d64b),
([w0,w152,w2,w3,w4,w12,w150],0x102e303d1b002e1e002a2e02d18c1c302e303d2c02e2b3002e1303d702e1e03d2801919841e802e303d2c02e2a01818c61eb03d7),
([w0,w152,w2,w155,w3,w4,w150],0x103f1b303f02c1c1e3002c1c3d3003f38301821c02b1c1e302d1c130074e7e054b1e3054b7c103c281cc03f430246301e1f2e4b30464b13018463054b46),
([w0,w152,w2,w3,w156,w4,w150],0x103f0003f1e302a1c1b302a1c2e303f3830181c1b302d1c1301a2b1c0073d1b3073d7c1c01d57e03c285e03f1901b63d483041f481301d41f7e30184846053d63),
([w158,w0,w1,w5,w2,w3,w4,w150],0x10391b203a1c02c1c0291c021c01a2b0291c01c1b2000191c01b7051a10282b5d01c75d30191c0261f05b1a1f05b61f011c30561f0291c01c1b200001c2e70),
([w0,w1,w5,w2,w93,w3,w4,w150],0x10391b203a1a302c1a1ff02f6830211ec01590295b022b301012b2e0291db01b25f30000197101b70510510281016a5b019410243015b300143011c3045),
([w0,w331,w1,w5,w2,w3,w4,w150],0x10391b203a1c02c1a2e0291c021c010291c01c1b2000197101b7051028102e02968101b13b0000019460246011f0146016045041),
([w0,w5,w2,w95,w3,w4,w150],0x10391c1b202e2f302e1a02e4c302e702e50291c2b3021c2b302e02e70291c301b21c300001919e46024649302e1f302e280465b2b30465b6a3),
([w0,w1,w173,w5,w2,w3,w4,w150],0x10391c03a1c02c1a3b0291c021c01a2b0291c01c30003e1c00000191c074e05490282b7901c779301c2e7019460246041f1a30462b301c46301c461045),
([w0,w1,w173,w2,w3,w4,w150],0x10391c2303a1c1a302a2c1c0291c3c301823b01a2b1c03e1c3f30000194b73074e4901d57903c28791c077c1791c30194b46023b64801d791f4b0183b6480464b4f30457949),
([w0,w1,w5,w2,w3,w4,w97,w150],0x10291c0391b3b003a1c03b5903b1a1c0291c03b2b2e03b1b303b0291c001c3000191c07118f01b7051a18e0282b1b801c71b830194603b65b03b63041f1a303b6301c465f045),
([w0,w1,w174,w5,w2,w3,w4,w150],0x10391b203a1c02c1c0291c021c01a2b0296801c1b200001c1b300004c1c01b705490282b5c01c75c301c2e702f46024605b41f05b4601c464d01c413045),
([w0,w1,w174,w2,w3,w4,w150],0x1039681b1c03a681e1c02c1c1e1a02d291c021c38301a2b1c001b581c30004c681ae301b74901e55c038281a91c077c15c1c302f6841ae024d4601e1f5c1bb303861a94d3044f4d30455c49),
([w0,w1,w5,w2,w3,w4,w150,w342],0x100681c303e680685907a6802c1c0682e02968021c01a2b00296801c1b200068130196801b7051db0282b1a801c71a830685b301968024601db41f01db4601db46045),
([w0,w1,w5,w6,w2,w3,w4,w150],0x10391c03a1c02c3b0291c05905903e1c003b1a1c00291c03b20003b1c30191c0721051a1028591c028118f01c1af701946023b041f1a30596303b6301c461045),
([w0,w1,w5,w6,w3,w4,w150],0x10391c2303a1c1a302c3b1a1c03e1c2b3002b3b1a1c0291c3c30181c23003c581c2b2e0191e973077949305791a3028792b1c03c7791c3019461c3023b63041f1a7930462b3b3018461c30457949),
([w0,w1,w5,w154,w2,w3,w4,w150],0x10391b203a1c02c1a3b059021c0590021c01a1c00291c01c1b20001c3f301c291301b7051a1028591c028118f01c19d702f46024605b41f05965b05b41f01c461045),
([w0,w1,w5,w154,w3,w4,w150],0x1039681b1c03a681c302c1c1a30021c2b301a2b1c02d291c01b21c38300383f1c2b2e029681cc301b71fd055c1a30285c2b1c03875c1c302f684302465b3041f5b1a3041f5b2b303865b430455b),
([w0,w1,w5,w2,w8,w3,w4,w150],0x10391c03a1c02e0391c000291c021c02e02b1c0291c01c258001c59300191c074e052e072e0282e02e701946024602e1f301c4610462b301c461bd045),
([w0,w1,w5,w2,w4,w12,w150],0x102e303b1b003b29302e1a03b1b2c0291c1e2a003b2c002e19302e1a302e702e702e70191dd4602e303b2c03b6301e61ff42a02e28),
([w0,w1,w5,w2,w155,w3,w4,w150],0x101c1b2f02e02c1c002c1c002f1c021c02e02b1c07a1c01c1b2001c593004c1c01b7052e052e0282e02e702f46024602e1f30494610462b301c4618b045),
([w0,w1,w5,w2,w155,w4,w150],0x101b2f681c3002c1c1a3b02f681c3021c2b301a2b1c07a681e1c01b21c1e301e591c1a3f004c681cc301b749052e1490282e2b1c01e72e1c302f68430246493041a64930462b1a9301e641c30452e49),
([w0,w1,w5,w2,w3,w156,w4,w150],0x1039680001c29301c1b1a01c1a2e0291c01c1b301c2b301a2b0291c01c1b301c3000191c01b707118f051a5e0282b6e01c1b970194601b643041f5b041f1a30462b301c4618d045),
([w0,w1,w5,w2,w3,w4,w150,w308],0x100039680681c303a6802c3b0683b302f68023b03b0681c307a6803b2000681303e68074e051a18e0282b1aa01c1ed7068302f68023b041f1a303b6301c465f045),
([w99,w0,w1,w2,w3,w4,w150],0x10391b23b4a02e1e02e1a059380593c0592b01701701705938011930123011d2e0593c015011930123014f0593c0150),
([w99,w1,w2,w3,w4,w150],0x10391b23b302e1e02e1a059380593c0592b02e19302e702e1e059380194613023b6302e1d0593c02e28),
([w0,w1,w2,w3,w343,w4,w150],0x103b29303b293002e1e02e1a02e1a059380593c0593c0592b02e19302e702e702e1e059380197b4603b203b6302e1d0593c02e28),
([w0,w1,w2,w3,w344,w4,w150],0x101b2f29b1c30023b1c302e1e02e1a02e1e059380593c059380592b02e302e702e2802e1e0593802f29b44b023b64804614b302e1d0593c02e28),
([w0,w1,w2,w3,w50,w156,w4,w150],0x103b0006e1c306e3b306e1c306e1e02a6e02a6e002d290183b02d3b001a2b0191c01b7076e0286e01e5038280194603b64a04a41f06e4a301d6e0183b045),
([w159,w0,w1,w6,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a3c303e3b4d002a3b48001948072101e503c2802813b01948023b01d630183b03b0564902f6c4d001e1a791c0004d71af0),
([w0,w332,w1,w6,w2,w3,w4,w150],0x10391c03a1e1a02a2c0291c0101a1c03e1c002a1c001971071af01e503c2801af03e6c1001e17900001946023d01d41f0181016045041),
([w0,w1,w173,w6,w2,w3,w4,w150],0x10391c03a1c02a2c0291c018201a1c03e1c003b003e1c00000191c074901d503c28028791c01c1af701946023b01d41f0183b03b64801c461045),
([w0,w1,w176,w6,w2,w3,w4,w150],0x10391c03a1e1a02a2c0291c018201a1c03b002a1c00002a1c000191c075e01e503c280283b1c0281af101946023b01d41f0183b03b64d04d41f045),
([w0,w1,w176,w2,w3,w4,w150],0x10396c1b1c03a6c1e1c02a2c1c02d291c01823b01a1c3830002a1c2e300196c5e301b75e01e52da5e038282da1c0282da11c0196c47b023b64a01d4a41f0183b64d041f4a4f30455e2da),
([w0,w1,w6,w154,w2,w3,w4,w150],0x10391c03a1e1a02a2c05905901a1c0023b01a1c002f1c002a1c003b1c301c2913072101e5028591c0281af102819d102f46023b01d41f05964d04d41f03b64d045),
([w0,w1,w6,w154,w3,w4,w150],0x10396c1c303a6c1e1c02a2c1c001821c01a1c3c302d2f1c002a1c383038581c3c3f0296c5e3071fe5e301e51fe5e03c281fe1c038281fe1c02f6c448023b64d01d41f4d30184d41f03863b4d30455e1fe),
([w0,w1,w6,w2,w8,w3,w4,w150],0x10391c03a1c0580391c000291c05801a1c0183b03e1c002a1c03b1c300191c074901d5071af103c280282e3d01946025801d41f01c4610183b03b648045),
([w0,w1,w6,w2,w155,w3,w4,w150],0x101c2f303a6c02c1c002c1c002f1c018201c1e301c3c302f1c001c1e301c3b3004c1c074901e5051af103c280282e1c02f46024601e1f430494610184604618b3045),
([w0,w1,w6,w2,w3,w4,w150,w307],0x1006c1c30396c003a6c02a2c06c1c30296c018201a7906c1c303e6c002a79006c130196c077901d503c280287906c4830196c024601d790184604846045),
([w0,w1,w6,w2,w3,w156,w4,w150],0x10580001c1e2902a1c02a1c0291c0580183b01a1c03e1c003b1c302a1c00191c075e071af101e503c280281b93d01946058648041f4d01d41f0183b03b648045),
([w0,w1,w6,w2,w3,w156,w150],0x1001e296c1c302a2c1c0296c1c301821c01a1c3c303e6c1b1c01b591c23f02a1c1b300196c5e3072ca15e01e52ca5e03c282ca1c01b282ca1c0196c448024841f01d41f1ec30183b64801b63b4830455e2ca),
([w345,w0,w1,w2,w3,w4,w150],0x10581b03a4b1e1a0582059380593c0592b0170581b01705938011930582011d30593c015012930582011a30593c0170),
([w0,w346,w1,w2,w3,w4,w150],0x10581b03a1e1a1b8490582059380593c0592b0170581b01705938013f0581b0118f0593800140582011f0593c014014),
([w0,w1,w2,w347,w3,w4,w150],0x10581b03a1c1a305820291c3f30582005938059180592b0592b0197118f30581b05118f07118f0593801919e460582041f11bb304611c3059180451),
([w0,w1,w2,w155,w3,w4,w53,w150],0x101a91c307d1b003a1ac01a91c307d2001a91c307d1b002d2f0018202b1a902d1a904c1c074901b701e505118f0382802f4601a964b027d01ad1e1f049140181a9045),
([w0,w1,w2,w3,w4,w53,w150,w307],0x1001cb1ac30291ac01ac7f30391ac0003a1ac01a1b802a1b801cb1ac302d290018201a2b01ac10191ac071b801b701d50382801ac5b30191ac01cb64b027f01d1b80181cb045),
([w0,w1,w2,w3,w4,w348,w150],0x100581b0581b01e291ac1c301a1c2e305820593805938059180592b0291ac1307118f0581b01e5118f0593804291ac483041f1483058201d41f13059180451),
([w160,w0,w1,w154,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29024d01a5b0024d01a4d4a0048291301b701e503828028138b02f46024601d5b04d38604d30450024d01a5c1c0004d719d0),
([w0,w1,w154,w2,w349,w3,w4,w150],0x10391b203a1e1a02a2c02f593f0211c015b301024d01a5b01383f0024d01a5a4d0001701b701e5028103828028102f48024d01d1f100138304d3051),
([w0,w333,w1,w154,w2,w3,w4,w150],0x10391b203a1e1a02a2c01021c01a1c0021c01a1c0019d101b701e503828019d00213b01a15c00002f46024601d41f013860140450143),
([w0,w1,w174,w154,w2,w3,w4,w150],0x10391b203a1e1a02c1e1a02d29021c01a1c0021c01a5c0001c1b300004d291c301b701e5038280285c1c01c19d702f46024604d1f1e04d38604d41f01c413045),
([w0,w1,w154,w2,w3,w350,w4,w150],0x10391b203a593f021c03a1c02a2c002d29021c05c3f01a5c0021c001a5c005c1c301b70285c01d5038280285c02f46024605c5b301d5c05b386041f5a4a045),
([w0,w1,w176,w154,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29021c01a1c0023b01a1c00002a1c0005e29301b701e5038280281c38c02819d102f46024601d41f04d38604d41f04d41f045),
([w0,w1,w154,w2,w3,w4,w351,w150],0x1039593f0391c003a1e1a01a1c02a23b03b03b383f023b01a1c00023b01a1c001c2918a30719d1074e01e5038280283d2e802f4603b64d023b01d41f03b64d04d41f045),
([w0,w1,w154,w2,w8,w3,w4,w150],0x10391c03a1c02a2c0391c0002d29021c01a1c01c3830021c01a1c01c3001fd291c3074e01d50719d1038280282e3d02f46024601d41f01c461048386041f1bd4a045),
([w0,w1,w154,w2,w3,w4,w12,w150],0x105c1c30391b2c003a1e2a002a2c03b05c3b303b1b2c05c3b3005c1c303b1b05c1e005c1c305c7301b701e5038280285c02f4605c5b303b2c05c2a03b61ff041f5a4a045),
([w0,w1,w154,w2,w155,w3,w4,w150],0x103f1b1c03f02c1c002c1c003f021c01c1e302d1c0021c01c1e2e01c593003f1cc301b701e50519d1038280282e1c02f3f024601e1f4304615e038643041f18b7e045),
([w0,w1,w154,w2,w3,w156,w4,w150],0x103f0003f1e1c02a1c02a1c03f01c1b302d1c01a1c001c1b5801c59301a1c003f5e301b70719d101e5038280281b93d03f4480481b6041f4d01d41f048386041f18d4a045),
([w352,w0,w1,w2,w3,w4,w150],0x103f2903f2f02a2c3b4b0592d0593c0592b03f190170170592d03f190123011d30593c01503f190123011d30593c0150),
([w352,w1,w2,w3,w4,w150],0x103f2903f2f02a2c3b30592d0593c0592b03f1901b7118f01e5118f0592d03f19023b6301d41f130593c0451),
([w0,w353,w1,w2,w3,w4,w150],0x103f2903f2f03d2059380593c0592b03f190118f0118f0593803f1901580118f05938003f19016011f0593c014014),
([w0,w353,w2,w3,w4,w150],0x103f2903f2f02a2c3d3059380593c0592b03f1901b73d01e5118f0593803f19023d6301d41f130593c0451),
([w0,w1,w2,w8,w3,w4,w150,w306],0x1006d3b303e6d06d1c307a6d03b06d1c303e6d00002d29018201a2b0183b06d3d30196d074e01d507118f03c2806d4b30196d023b01d41f01c160183b045),
([w0,w1,w2,w354,w3,w4,w150],0x103f2903f2f02c3b1c303f2f02c3b1c300592d0593c0592b0592b03f1901b7118f05118f05118f0592d03f19023b63041f14b3041f14b30593c0451),
([w0,w1,w2,w354,w4,w150],0x103f2903f2f02a2c3b30592d0593c0592b03f1901b7118f01e5118f0592d03f19023b6301d41f130593c0451),
([w0,w1,w2,w3,w355,w4,w150],0x103f2903f29003f2f03b1a303b1a30592d0593c0593c0592b03f1903b7103b7101e5118f0592d03f1903b6303b6301d41f130593c0451),
([w0,w1,w2,w3,w355,w150],0x103f2903f2f02a2c3b30592d0593c0592b03f1901b7118f01e5118f0592d03f19023b6301d41f130593c0451),
([w161,w0,w1,w2,w8,w3,w4,w150],0x10391c03a1c02a2c0391c0002d29018201a2b0181c0191c074e01d507781c038280191c0261f01d61f01bd7f301861f0561f0391c0000181c072e3d0),
([w0,w1,w2,w8,w3,w109,w4,w150],0x10394b0194b027f03a4b02a2c01d7f0394b00002d2901820184801a2b01814b0194b074e051bd3d01d5076a10382801941bd027f001d7f01bd7f301848045),
([w0,w334,w1,w2,w8,w3,w4,w150],0x10391c03a1c02e0391c0002d29018201a2b0181c01973d074e01d502e038280396d3d0000383d3b001946023d01d2e01c1601846045041bd3d),
([w0,w1,w173,w2,w8,w3,w4,w150],0x10391c03a1c02a2c0391c000291c018201a2b0183b03e1c00000191c074e01d507791c03c2801c2e701946024601d41f04b460184601c461bd045),
([w0,w1,w2,w8,w3,w356,w4,w150],0x10391c0291c023b03a1c03b01a7f0391c00002d290182001a2b0183b0191c074e072e3d01d507118f0382801946023b03b64b01d7f07f61c0183b045),
([w0,w1,w2,w180,w8,w3,w4,w150],0x10391c03a1c02a2c0396d00000002d29018201a2b0181c02d1c0191c074e01d5076e1c072e3d0382801946024601d41f04b4601c41bd301846045),
([w0,w1,w2,w180,w3,w4,w150],0x10396d1b1c03a6d1e1c02a2c1c00002d291c01821c01a2b1c02d1c5930196d5e301b74901e56e076e11c038286e1c0196d44b027d64a01d6e1f4b044f4b30184d460456e49),
([w0,w1,w2,w8,w3,w4,w150,w357],0x1006d2e0396d06d5803a6d02a2c00396d0006d1c302d7a018201a2b0181c06d3d303e6d074e01d5071aa1c0382806d4b303a6d027f01d7f07f61c01846045),
([w0,w1,w2,w8,w155,w3,w4,w150],0x101c2f302e02e002c1c003a1c0001c58302d2f018202b1c02d1c0181c04c1c074e052e052e072e0382802f46024602e1f4b049461bd01c4618b01846045),
([w0,w1,w2,w8,w155,w4,w150],0x102f6d1c3002a2c1c03a6d1e1c001e581c1a3f02d2f1c01821c02d1a1c0181c1e304c6d4b3074e4901d54901e72e1c038282e1c02f6d44b027d64801d4b4601e64b4301848460452e49),
([w0,w1,w2,w8,w3,w156,w4,w150],0x10580001c29305802a1c0391c001c3f3002d290181c02d1c01a2b0181c0191c074a072e3d01d5071b93d038280194605864a04a41f01d41f01c4618d01846045),
([w0,w1,w2,w8,w3,w156,w150],0x100296d1c302a2c1c0396d1b1c01b3f1c22e002d291c02d21c01a2b1c0181c1b30196d4b3074e4a01d56e01b76e1c038286e1c0196d44b024a41f01d6e1f4b01b64b4301848460454b),
([w111,w0,w1,w2,w3,w4,w150],0x10581b02e1e058202d295b058202e2b302e1930581b02e1e02e70197b3058202e1d0183b5b302e280197b3f3058202e1d0183b5b302e280),
([w111,w1,w2,w3,w4,w150],0x10581b02e1e058202d293b3058202e2b302e1930581b02e1e02e7019463058202e1d0183b6302e28),
([w0,w15,w2,w3,w4,w150],0x10581b02e1e0582c02d29130582c02e2b302e1930581b02e1e02e701946130582c02e1d01814602e28),
([w0,w1,w16,w2,w3,w4,w150],0x10581b02e1e058203b293058202e1a03b293058202e1a002e1930581b02e1e02e702e70194846058202e2a03b6303b6302e28),
([w0,w1,w16,w3,w4,w150],0x10581b02e1e058202d293b3058202e1a02e1930581b02e1e02e7019463058202e2a0183b6302e28),
([w0,w1,w2,w3,w4,w358,w150],0x100581b0581b02e1e02e1e0582c02d3b1c302d3b1c30582c02e2b302e302e30581b02e1e02e70461e830461e84f30582c02e2a0183b6302e28),
([w0,w1,w2,w3,w4,w358],0x10581b02e1e0582c02d293b30582c02e2b302e1930581b02e1e02e70194630582c02e2a0183b6302e28),
([w162,w0,w1,w2,w155,w3,w4,w150],0x10491b2f03a6b02c49002c49002d2f018202b4902d4904c4b01b701e505490382802f41f024904b1e1f018b4930184904500491b30002d1a91c05490),
([w0,w1,w2,w155,w3,w359,w4,w150],0x101b2f24a02f18b2e021ad03a1ab02c1e4b018b3f002c5f4b0002d2f0182018b302b1e302d4d04c4b01b70518b4901e5056a10382802f4b02618b0018b4b3018b493018618b05649),
([w0,w335,w1,w2,w155,w3,w4,w150],0x10491b2f02e02c49002c49002d2f018202b4902d4904c4b01b4901e502e03828002c1c0003c1a91c002f46024602e1f4b04914018460450494618b),
([w0,w1,w174,w2,w155,w3,w4,w150],0x101c1b2f03a6802c1c002c1c002d2f021c02b1c02d1a9001c1b300004c1c01b701e505490382801c2e702f46024601ad1e1f049464d01ad63801c418b3045),
([w0,w1,w2,w155,w3,w360,w4,w150],0x101c1b2f02f1a92e021c03a29b02c1c01a93f002c1c0002d2f0182002b1a902d1a904c1c01b70284901e505118f03c2802f46024601a94b304b1e1f049140181a9045),
([w0,w1,w2,w180,w155,w3,w4,w150],0x101c1b2f03a6d02c1c002c7d0000002d2f018202b1c02d1c02d1c04c1c01b701e50549072e1c0382802f46024604b1e1f04b4601c418b301846045),
([w0,w1,w2,w155,w3,w4,w361,w150],0x107d2e07d1c3003a19807d3f02c7d0002c7d002d2f07d1c30182c7d02b1c02d1c04c1c07d493074901e5051aa3d0382802f4607d1ad307d2c01ad1e1f049465f01846045),
([w0,w1,w2,w155,w3,w156,w4,w150],0x103f0003f01c1b301c1e2e001c1b5801c583002d1c0181c02d1c02b1c02d1c03f7e301b7077e01e5051b93d0382803f4301b64307e41f18b01e1f4304618d5e01846045),
([w0,w1,w2,w155,w3,w156,w4],0x1001b7d1c303a1c1e30391c1b3029581c2f2e00181c1b302d2f1c02b1c1e302d291c01b749074c4a01e56e019549038286e1c01b67d4a302f4a41f01e1f6e4a301946494a018464930456e49),
([w362,w0,w1,w2,w3,w4,w150],0x103f2903f2f02e1a03f2901824802e1a03f1902e702e1d02e703f19024a302e1d0185b302e2803f19024a58302e1d0185b59302e280),
([w362,w1,w2,w3,w4,w150],0x103f2903f2f02e1a03f290182302e1a03f1902e702e1d02e703f190246302e1d01846302e28),
([w0,w363,w2,w3,w4,w150],0x103f2903f3a02e1a03f2901821302e1a03f1902e702e1d02e703f19023d6302e1d01814602e28),
([w0,w1,w364,w2,w3,w4,w150],0x103f2903f2f02e1a03f29021c302e1a03f29021c58302e1a003f1902e702e1d02e702e703f1902484602e1d0465b30465b4f302e28),
([w0,w1,w364,w3,w4,w150],0x103f2903f2f02e1a03f290182302e1a03f1902e702e1d02e703f190246302e1d01846302e28),
([w0,w1,w2,w3,w365,w4,w150],0x103f2903f29003f3a02e1a02e1a03f290181c30181c59302e1a03f1902e702e702e1d02e703f190464a30464a4f302e1d018484602e28),
([w0,w1,w2,w3,w365,w150],0x103f2903f3a02e1a03f290182302e1a03f1902e702e1d02e703f190246302e1d01846302e28),
([w165,w0,w1,w2,w3,w156,w4,w150],0x1039690004a1e2902a4a02a4a02d290184802d4d01a2b0194801b7074a01e5038280194604a1b604a301d4a0184604500004a1e302d3b4a071b93d0),
([w0,w1,w2,w3,w156,w4,w366,w150],0x101918d5803919a018d3f00004a1e2901d4a02a4a02a4a02d2901818d1c0184802d14a01a2b01948018d3d301b7076a101e503828019480018d4a304a301d1f18d01848051f18d),
([w0,w336,w1,w2,w3,w156,w4,w150],0x103d0004a1e2902a4a02a6e5e02d290185e02d5e01a2b01973d01b701b901e73d03871b900003d6e303d3b300194603d64a04a41f01d41f018460473d03d18d3),
([w0,w1,w176,w2,w3,w156,w4,w150],0x10396c0001c1e2902a1c02a1c02d290181c02d3b01a1c00002a1c00191c01b7075e01e5038280281b93d0194604a1b604a41f01d41f0184604a41f045),
([w0,w1,w2,w3,w156,w4,w367,w150],0x1029583f03b03b1b3f00001c1e2901a1c02a1c02a1c02d2900183b02d3b01a2b0191c071b93d01b707118f01e50282d3b0194603b64803b648041f4d01d41f0183b045),
([w0,w1,w2,w180,w3,w156,w4,w150],0x10396d0001c1e2902a1c02a6e000002d290181c02d1c01a2b02d1c0191c01b7075e01e5071b93d038280194604a1b604a41f01d41f01c418d301846045),
([w0,w1,w2,w3,w156,w4,w368,w150],0x106e5803919806e3f00006e1c3002a6e02a6e02d2906e1c30181c02d1c02b1c0191c06e7301b7076e056e038280194606e4a304a1b604a41f06e2a01846045),
([w369,w0,w1,w2,w3,w4,w150],0x1058393f03f2f058203f39058201a2b3b303f190584e01e528c3d0382828c3d03f19058201d4b30183b483053d5f28c03f19058201d4b2e30183b483053d7c5f0),
([w369,w1,w2,w3,w4,w150],0x1058393f03f2f058203f39058201a2b3b303f190584e01e528c3d0382828c3d03f19058201d41f30183b6304528c3d),
([w0,w370,w1,w2,w3,w4,w150],0x10581b03f2f058203f390582012b01ed101ed101ed101ed3d01ed01ed012e0138003f190582011f011801ed3d014),
([w0,w370,w2,w3,w4,w150],0x10581b03f2f058203f39058201a2b1303f190581b01e51303828103f19058201d41f130181460451),
([w0,w1,w371,w2,w3,w4,w150],0x1058293f03f2f058203f29058203b1a303f29058203b1a3003f3e0584e01e529a3d03b73d03b7103f3e058201d41f4d303b6303b630453d29a),
([w0,w1,w371,w3,w4,w150],0x1058293f03f2f058203f29058201a2b3b303f3e0584e01e529a3d0382829a3d03f3e058201d41f30183b6304529a3d),
([w0,w1,w2,w372,w3,w4,w150],0x1058393f03f2f058203f2f0582003f39058202b3b1c302b3b1c303f3e0584e051aa3d28e051aa3d038281aa3d03f3e0582041f4b3041f4b4f30183b630451aa3d),
([w0,w1,w2,w372,w4,w150],0x1058393f03f2f058203f39058201a2b3b303f3e0584e01e528e3d0382828e3d03f3e058201d41f30183b6304528e3d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D7 : List StD := ([
([w17,w159,w1,w2,w3,w4,w150],0x10395e03a1e1a02a2c0295e018201a490192810289101e503c2802f41f001e1a41f0042828901961021ce01e610163b00289),
([w17,w30,w1,w5,w3,w4,w150],0x10391b203a1a4902c1a5d0293c490181b2001928101b28105103c285d02941f024901a2b05d0410196101b63b016016a49005d),
([w17,w30,w1,w154,w3,w4,w150],0x10391b203a1e1a02a2c0018201a3c49029d101b28101e503c2802d29025e01a381f0138038102f6101b63b01e61016a5e0029d),
([w17,w18,w20,w2,w3,w150],0x103a1e1a78490138012b012012c01380391b4e4a1bb01b1a4a1e4e013c019b0160160138012019b),
([w17,w18,w1,w2,w3,w156,w150],0x1001e291a4902a2c02d2902d201a2b019283d03d2801e5038280391b1f01b1f24f01b1a1e1f0185e01b501963d025e01e63d03863b001b658),
([w158,w0,w58,w2,w3,w4,w150],0x10391b203a4802a2c0295b018201a5d0194807101d503c2801948026101d5d01810510294a1fc0481b20000),
([w159,w0,w58,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a3c3019480728901d503c2801948026101d6301810528902f1fc4a00482e1a000),
([w160,w0,w58,w2,w3,w4,w150],0x10391b203a1e1a02a2c029383c018201a4a01948072be01d503c2801946024601d4a0181052be0024a01a4a000),
([w30,w34,w58,w2,w3,w4,w150],0x10391b203a1d1df02a2c0295b0182015d30197307101d503c28019619c01b6229c0018105102914a021301d5d0005d),
([w30,w151,w58,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02f48018201a19e01948072bf01d503c28002629c01d619c0181052bf01941fc024801a44800014),
([w30,w0,w373,w2,w3,w4,w150],0x103e1b201e1a19302a2c01483018201a3c30071b201d503c2801948026101d6301810519c01948024801a1480017480),
([w30,w0,w58,w5,w3,w4,w150],0x10391b203a1a1dc02c1a5d0293c4d0181b200197307105103c7101919e0261015d30186105102914a021301a5d05d00),
([w30,w0,w58,w154,w3,w4,w150],0x10391b203a1e1a02a2c0018201a3c4d029d4830729d01d503c2802f48026101d5b018610529d029381fc024d01a5b013800),
([w30,w0,w58,w2,w155,w3,w4,w150],0x101b2f03a02c002c002f01801dc04d07307050503c02f0201df019c0180502f0201e48014a000),
([w158,w0,w374,w2,w3,w4,w150],0x10391b203a1c02a2c0291c018201a2b0191c074e01d503c280191c0261f01d5d01861f055d0291c01c1b20000),
([w189,w0,w1,w2,w3,w4,w150],0x10391c03a1c02a2c0291c018201a2b0191c074e01d503c280191c0261f01d61f01861f0561f01c293f00001c7c70),
([w191,w0,w1,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29018201a2b0191c01b701e50382801946024601d41f01846045001c1b580001c7c70),
([w158,w151,w1,w2,w3,w4,w150],0x103e1b203a1c02a2c02f1c018201a2b0191c01b701d503c2800261f01d61f01861f0561f01943f01c1b200041c01c3f4),
([w158,w0,w152,w2,w3,w4,w150],0x103e1b201c1a4c02a2c011c3018201a2b0074e01d503c280191c0261f01d61f01810510191c01c1b200011c30),
([w158,w0,w1,w154,w3,w4,w150],0x10391b203a1c02a2c0018201a2b01c291301b701d503c2802f1c0261f01d61f01861f0561f02d2901c1b2001c383f0381c0),
([w158,w0,w1,w2,w155,w4,w150],0x101c1b2f002a2c02f1c018201a2b04c1c01b701d503c2802f1c0261f01d61f01861f0561f01c1e3f01c1b201e3f1a1001e1c0),
([w159,w30,w34,w1,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c019063b0018050290201d007306102f001d5d0075d065d0),
([w159,w30,w0,w1,w5,w3,w4,w150],0x103903a02c0290180019070503c0190201a3018050290201a03c1073002f001a5d03c5d075d00),
([w159,w0,w193,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a3c3019480728901d503c280194802629c01d63018629c0528902f4800482e1a000),
([w159,w0,w1,w2,w3,w375,w4,w150],0x103902f02c03a02c002901804d01e1fb019070501e03c01902063b01e1ef0180502f000480072e0),
([w195,w0,w1,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29018201a4a0194801b701e50382801946024601d4a018460450004a1e2e004a77c0),
([w159,w34,w0,w1,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c0190201d01805019023b001805002f001d5a0076a005a1c),
([w159,w34,w1,w2,w3,w4,w150],0x10392303a1d302a2c0293c3018201d3c301973072101d503c28019649063b21ea001861056102f1f4a001d2e1f1ef0072e1f3062e1f3b),
([w159,w151,w1,w2,w3,w4,w150],0x103e4803a1e1a02a2c02f48018201a3c301948072101e503c2800261ce01d64901861056102f43f001e1a41c00448043f63b),
([w159,w0,w152,w2,w3,w4,w150],0x103e4801e1a194c02a2c01483018201a3c3007101d503c2801948026101d630181051048194c001e1a2e1c0014830),
([w159,w0,w1,w5,w2,w3,w4,w150],0x103903a02c0290201a029023b000190705028072890190201a3063b0610502f001a2e002e1c0718f0),
([w159,w0,w1,w5,w3,w4,w150],0x10392303a1a302c1a3b0293c4d01822990019730721051a103c73019630263b01a6301862cb0564902f2b4a002b1a1fb03c2e2b4d072e2b30),
([w159,w0,w1,w154,w3,w4,w150],0x10394803a1e1a02a2c0018201a3c4d0482913072101e503c2802f480263b01d630184d0565e02d2f001e1a381c04d383f0384d0),
([w159,w0,w1,w2,w155,w3,w4,w150],0x102f303a02c002c002f01801e304d04c0701e0503c02f0201e306490180502f001e1c01c30072e0),
([w159,w0,w1,w2,w3,w156,w150],0x1001e291a302a2c02948018201a3c301948072101e503c2801948024801d6301863b0565e0481b3f01b3f2101b1a1e1c001b480),
([w160,w0,w197,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29018201a4a0194801b701e50382801946024601d4a018460450024a01a4a000),
([w160,w34,w1,w2,w3,w4,w150],0x10391b203a7e02a2c02d29018205b3830197e01b701d5038280194601b6420018460450024a01d1f5a004a72e04a42e),
([w160,w0,w152,w2,w3,w4,w150],0x103e6f06f1e7e02a2c02d1018201a7e0074e01d503c280196f024601d7e01810510024801a2e1c0017c480),
([w160,w0,w1,w5,w3,w4,w150],0x10391b203a7e02c4a02d290181b200197e01b7051a10384a01946024604a43018460450024a01a2b04a2e3804a72e0),
([w158,w0,w1,w2,w3,w4,w150],0x10391b203a1c02a2c0291c018201a2b0197101b701d503c280191c0261f01d5d01810510291c01c1b200015d0),
([w30,w34,w18,w1,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c039001d5d01807019063b001805065d0290201d0077801883061),
([w30,w34,w0,w1,w5,w4,w150],0x10391b20291d4d02a1b20197101b701d5b01919e021301d5b0510191a19c01b1a23b0105100292b4a022b301d2b10172e001a2b),
([w30,w34,w0,w1,w2,w155,w4,w150],0x101b2f002a02f01804d04c01b01d03c02f0201d0180503a01b2018b01801e002f0201d0072e001e1c),
([w30,w161,w34,w1,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c01903001805039000180700290201d00778067801f1),
([w30,w34,w1,w2,w3,w4,w62,w150],0x1019039003a02a02a02901801801d301907101b01d03c01900300180502901f5d01ea01d0071d901f5a),
([w30,w162,w1,w2,w3,w4,w150],0x103e1b203a1e1d02a2c02f5e01820491e30195e01b701e503c2800491b3b0018659056101941f024901d41f00419c049594),
([w30,w34,w152,w2,w3,w4,w150],0x103e1b20194c1d1df02a2c0130182012ad30074e01d503c2801965e01b621ce001810510191f7e021f301d1f100173011f),
([w30,w34,w1,w5,w2,w4,w150],0x10391b20295b02130291d4d02a1b200197101b7028101d5b0191a4901b1a23b01a5b010510295b021f3001d1f10172e01a1f1),
([w30,w34,w1,w5,w3,w4,w150],0x10391b203a5d302c5d30293c1bb0181b200192ad01b7055d03c75d01964901b623b0018659055d0291f4a021f302b5b05d05d705d),
([w30,w34,w1,w5,w4,w150],0x10391b230291db1d302a1b23019715d301b715d01d715d30191a19e2ae301b1a23b30185b1a590515d0295b1f3021f1301d5b1f2e0712e1f301a2b5b),
([w30,w34,w1,w6,w2,w3,w4,w150],0x103903a02a02901801d303e002a00190701d03c028019063b0018063b050290201d001f307790659),
([w30,w34,w1,w154,w3,w4,w150],0x10391b203a1d1df02a2c0018201d3c4d1bb302971301b701d503c2803a65e01b623b00185b056102d290238301d381f0381f3c4f0385b03861f59),
([w30,w34,w1,w2,w8,w3,w4,w150],0x103903a02a0390002901801d30180190701d0703c019063b0064f018050290201d01f10072e05d),
([w30,w34,w1,w2,w155,w3,w4,w150],0x101b2f03a02c002c002f01803c303c1bb04c01b050503c03a01b6006490180502f0201f2e01f10072e05d),
([w30,w34,w1,w2,w155,w4,w150],0x101b2f21ef002a2c02f1df018201d3c4d1ad304c1df01b701d503c2803a1e601b61e201e61d4f0181e601e502f1f7e021f301d4b001df72e01e61f2e),
([w30,w34,w1,w2,w3,w156,w4,w150],0x1039000291ef02a02a02901801801d301901b0701d03c01901b606300180502901b301f4a01d0076e066e),
([w30,w34,w1,w2,w3,w4,w150,w308],0x10003901d303a02a03c302f01801d307103e0701d03c06303a061ce00180501f302f0201d0071aa061aa),
([w159,w0,w1,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a3c30197107101e503c2801948023b01d63018105102f3f4a001e1a5a1c0017c4d0),
([w30,w18,w0,w1,w5,w3,w4,w150],0x103903a02c0290180019070503c0190201a301805039001a5d0180700290201a03c4f0778002b3),
([w30,w68,w2,w3,w4,w150],0x103b1b03a1e1a494803b201293013c011a301601701601280140123b011f0014),
([w30,w1,w5,w3,w4,w38,w150],0x1019630391b2003a1a490149303b20293c49018610181b2001971016301b705103c4902941f0023b01a2b011f041),
([w30,w1,w154,w3,w4,w38,w150],0x1015e30391b2003a1e1a01d5b02a1b2001861018201a3c49017016301b701e503c2802d290023b01a381f01380381),
([w30,w1,w2,w322,w3,w4,w150],0x10391b203a1d4902a2c01964903b200295b01820149301810197101b701d505103c2802941f023b01d41f011f0041),
([w30,w1,w2,w3,w4,w323,w150],0x1003e1b203b1b01e1a194901d64902a1b2015e30181018201a3c30197101701b701e503c2801941f014023b01a41f0041),
([w160,w0,w1,w2,w3,w4,w150],0x10396f03a6f02a2c02d29018201a4a0196f01b701e5038280196f024601d4a01810450024a01a5a1c0017c4a0),
([w30,w151,w152,w2,w3,w4,w150],0x103e6f06f1e28a02a2c06f13018201a3c30074e01d503c2800261ce01d65e01810510196f024801a41c0014306f),
([w30,w151,w1,w5,w3,w4,w150],0x103e1b203a1a1dc02c1a1dd07a3c1ae0181b200197301b7051a103c19e00263b01a619c4930185b056101942b024301a2b043c2b4f0419e042b659),
([w30,w151,w1,w154,w3,w4,w150],0x106f1b4803a6f02a2c0018201a3c1ae06f1301b701e503c2800263b01d65e018659056102d2f024801a381c06f0384806f),
([w30,w151,w1,w2,w155,w3,w4,w150],0x101b2f03a02c002c002f01801dc01ae028a01b01e0503c00201e606490180502f0201e1c04100406f),
([w0,w376,w2,w3,w4,w150],0x103e1fc1b4801e291fc2f302a2c481dd01293013c011a3017c0170128013c01193016011d30118015),
([w30,w0,w152,w5,w3,w4,w150],0x103e1b201a4c191dc02c1a1eb0194c3c1ae0181b200074e05103c1db019630261012ad3018610510192b7e022b301a2b012b01730),
([w30,w0,w152,w154,w3,w4,w150],0x106f1b4806f1e2cc02a2c0018201a3c1ae0074e01d503c2806f13026101d630186105102d1024801a381c06f013830),
([w30,w0,w152,w154,w3,w4],0x102a2c481eb03e24d01a5b194c013901290128016011d3016012f0123011a3013801290),
([w30,w0,w152,w2,w155,w3,w4,w150],0x101b206f02c002c002cc01801dc01ae007050503c028a0201df065e0180504c7e0201e1c011c00730),
([w30,w0,w1,w5,w6,w3,w4,w150],0x103903a02c03e001a5d029018003c5d019070502803c0190201a3061018050290201a01303c107790),
([w30,w0,w1,w5,w2,w155,w4,w150],0x101b2f002c02f0201a07a01b201a9004c01b0502801e02f0201a4901a901e60502f0201a001e1c072e0),
([w30,w1,w5,w93,w3,w4,w150],0x10391b203a1a2dc02c1a1ff02f6302610159029184d0181b2000197101b7051051016a5b02942b022cb01a2b0012b041),
([w30,w0,w5,w95,w3,w4,w150],0x10391b203a1a1dc02c1a5d04c73074e055d0293c4d01b3c24d0001919e0264905d5b3055d05b66a0292b4a022b301a2b05d705d0),
([w30,w0,w1,w173,w5,w3,w4,w150],0x103903a02c029018003e000019070503c075d0190201a3018061050290201a03c7902b107790),
([w30,w0,w1,w5,w3,w4,w97,w150],0x1029039003a01a5d01b1a029001800190701b0504d01906101b601a30180502902b5d029901a0185f071b80),
([w30,w0,w1,w174,w3,w4,w150],0x10391b203a1e1a02c1e1a00184d004c1ae01b701e503c4d02f1ae0264901bb1e30184d0564902d29024d01a2b04d384f0384d0),
([w30,w0,w1,w5,w8,w3,w4,w150],0x103903a02c03900029018001801907050703c0190201a3061018050290201a02b05d072e0),
([w30,w0,w1,w5,w4,w12,w150],0x105d1dc30391b2c00291e3c002a1b2c0191eb05d1a101b701e75d0191dd05d5b303b2c0181ff055d0292b4a01a5d03b2c05d05d70),
([w30,w0,w1,w5,w155,w3,w4,w150],0x101b2f03a02c002c007a018003c4d04c01b050503c02f0206306490180502f0202b02b05d072e0),
([w30,w0,w1,w5,w155,w4,w150],0x101b2f21fb002c1a3b07a1e3c0181b201e3c1a5904c1dc01b7051a101e1dc02f1dc0264901a619c49301862dc0564902f2b7e022b301a2b01e3c2b2e01dc72e0),
([w30,w0,w1,w5,w3,w156,w4,w150],0x1039000291fb01b1a01a5d029018018001901b070503c01901b606101a30180502901b302b4a01a03c18d076e0),
([w30,w0,w1,w5,w3,w4,w150,w308],0x10003901a303a02c03c307a018007103e070503c06302f0201a30180502b302f0201a03c5f071aa0),
([w30,w1,w154,w349,w3,w4,w150],0x10391b203a1e1a02a2c02f6590261015b30018201a184d001701b701e50281028102d29024d01a381f001380381),
([w30,w0,w1,w154,w155,w3,w4,w150],0x101b2f03a02c002c0001801e3c03c4d02cc01b01e0503c02f0201df065e0180502d0201e1c02d06f0380),
([w377,w0,w1,w2,w3,w4,w150],0x10391b203a1e1a02a2c0294d018201a5d0194801b701e503c2801948023b01d5d0183b055d0293f4a03b205d1a005d70),
([w30,w111,w1,w2,w3,w4,w150],0x10391b203a1e1d02a2c0295b018205d3b301919c01b701e503c2801919c03b205d1d0183b055d0294a1bc023b01d5d005d705d),
([w30,w0,w1,w16,w3,w4,w150],0x10391b203a1e1a02a2c0294d0183b05d1a0194801b701e503c2801948023b05d2a0183b055d0294a1c8023b01a5d05d05d70),
([w30,w0,w1,w2,w3,w4,w358,w150],0x1001b2c01b2c01e2a01e2a02a01ff04d01801dc01eb07101b01e03c01dd019c01b601e2a0180501984a014a01b2c01e2a0072e0),
([w30,w0,w1,w2,w3,w4,w358],0x10391b2c03a1e2a02a2c0291ff0183b05d3b30191eb01b701e503c280191dd03b2c05d2a03b055d0294a1c03b2c05d2a005d70),
([w30,w0,w1,w2,w155,w3,w156,w4],0x1001b4803a0390295d001801801fb02901b0701e01903c01b602f01ef0190180501b302f01e1c0290076e0),
([w378,w0,w1,w2,w3,w4,w150],0x10396f03a6f02a2c0296f018201a5d0196f01b701d503c280196f0265b01d5d0186288055d0296f024801a5d005d70),
([w30,w362,w1,w2,w3,w4,w150],0x10396f03a6f02a2c0296f018201a5d0196f01b701d503c280196f0261ce01d5d018659055d0296f024801a5d005d706f),
([w30,w0,w1,w364,w3,w4,w150],0x10396f03a6f02a2c0296f018201a5d0196f01b701d503c280196f0265b01d5d0185b055d0296f024801a5d06f05d70),
([w30,w0,w1,w2,w3,w365,w150],0x10396f03a6f02a2c0296f018201a5d0196f01b701d503c280196f024801d5d01828b055d0296f024801a5d005d70),
([w379,w0,w1,w2,w3,w4,w150],0x10396f03a6f02a2c0296f018201a3c30196f074e01e503c280196f023b01d630183b0561ce02f6f023b01a5a1c004d77c0),
([w30,w369,w1,w2,w3,w4,w150],0x10396f03a6f02a2c02f6f018201a3c30196f074e01e503c2802f6f023b01d630183b05610196f023b01a7f1c004828c706f),
([w30,w0,w1,w371,w3,w4,w150],0x10396f03a6f02a2c02f6f018201a3c303e6f074e01e503c2802f6f023b01d630183b0561ce0296f023b01a7f1c06f04d729a0),
([w30,w0,w1,w2,w372,w3,w4,w150],0x103903a02c03a02c002f01803c303c303e07050503c02f020630630180502f0201aa1c011c00728e0),
([w30,w0,w1,w2,w372,w4,w150],0x10396f03a6f02a2c02f6f018201a3c303e6f074e01e503c2802f6f023b01d6303b0561ce02f6f023b01a7f1c004828e70),
([w18,w152,w2,w31,w3,w4,w150],0x103e5e01e1a194c02a2c015e30218c011e9302d1018201a2b0007101d502810281044c191f001e1a41f00181071),
([w18,w1,w2,w60,w3,w4,w150],0x103922cd03a494802c3b03a64903b2002d29018202b3b02b3b0191e90721056a105610382803941f001bb41f0461f5f0183b047),
([w18,w1,w2,w60,w4,w150],0x103b29303a1e1a494803b203b3803b1803b2b01976a1303b7101e56a103b3803941f5f4d001e1a1bb41f03b180476a1),
([w18,w1,w2,w315,w3,w4,w150],0x103b5e303a1e1a02a2c0023b01e1a64902d2f018201a2b02d3b05e73072101e5028610382802f41f001e1a41f041f65f0183b047),
([w18,w1,w2,w31,w3,w156,w150],0x1001e291a4902a2c018d5e302618d018d2cd302d2902d201a2b00195e072101e502863d038280391b1f018d01b1a1e1f00183b01b7),
([w0,w152,w2,w60,w3,w4,w150],0x103e1b20194c1ba302c18c480194c3f301b23d1c002d1018202b102b10074e051051028101941f021e9011f011f0181051),
([w0,w152,w2,w60,w4,w150],0x103e1ba1b5e01e1a194c1ba302a1b218c4801380118012b001701701280140123011f0118015),
([w0,w152,w2,w314,w3,w4,w150],0x103e1c01e1a194c02a2c03e1c002a1c02d1018201a2b0181007101d507103c28019460218c01d41f0160181051),
([w0,w152,w2,w315,w3,w4,w150],0x1019f1b5e019f1e302a2c0023d1c01e1a2e302d1018201a2b019f0074e01d502810281019f41025e01d41f019f0181051),
([w0,w152,w2,w315,w3,w4],0x102a2c18c4803e25e01e1a194c4830118012b0138017017017012f0123011f0140118012f),
([w0,w152,w2,w31,w155,w3,w4,w150],0x101b2019f02c002c004c30201e306a302d01802b02d00070505028028044c0201e1f046a001805),
([w0,w1,w2,w380,w3,w4,w150],0x10391c03a1c02a2c0391c0002d29018201a2b0183b0191c074e01d5077c10382801946023b01d41f01bd60183b045),
([w0,w1,w2,w381,w3,w4,w150],0x10491b2f03a1e1ba02c4900491b58002d2f018202b1a902d1a904c7301b701e5057c10382802f41f0249018b1f018b40181a9045),
([w0,w1,w2,w60,w8,w4,w150],0x1039480391ba49003a1a4902a25a01bd02d2901820183b01a2b01948074e076a101d50382801941f023b01bd1f01d41f0183b045),
([w0,w1,w2,w60,w155,w4,w150],0x10491b2f002c4903a1e3f01b21e1c018b02d2f018202d1a902b1a904c7301b7056a101e50382802f41f0249018b4018b1f0181a9045),
([w0,w1,w2,w60,w4,w150,w307],0x1001ba4830391ba003a1ba02a5a01cb1ba302d29018201fa01ba10191ba01b701d50382801ba5a30191ba024801fa0181cb045),
([w0,w1,w2,w380,w60,w4,w150],0x10394803a1a4903b0391ba490002d29018201a2b0183b01948074e01d5076a10382801941f023b01d41f01bd1f0183b045),
([w0,w1,w2,w381,w60,w4,w150],0x10491b2f03a1ba0491b200491b3b002d2f018202b1a902d1a904c7301b701e5056a10382802f41f0249018b1f018b40181a9045),
([w0,w1,w2,w60,w4,w150,w382],0x1001ba4830391ba003a1ba02a5a01cb1ba302d29018201a2b01ba10191ba01b701d50382801ba5a30191ba024801d5a0181cb045),
([w0,w1,w2,w60,w156,w4,w150],0x103b0001e291a4902a1b4802a5a4902d290183b02d3b01a2b0195e01b7076a101e50382801941f018d3b3018d401d41f0183b045),
([w0,w1,w2,w383,w3,w4,w150],0x10391b203a1e1a02a2c0002a1c02d29018201a2b02d3b0191c01b701e5077c10382801946023b01d41f018d40183b045),
([w0,w1,w2,w314,w3,w156,w150],0x1001c1e2902a2c0391b3f018d02a1c02d2902d201a2b0183b0191c072101e501b703828019460241f01d41f018d60183b045),
([w0,w1,w2,w381,w315,w3,w4,w150],0x101b2f03a02c002048001b3b0002d01802b02d02d07301b01e0280503802f0201e1f041f044f01804),
([w0,w1,w2,w315,w155,w3,w4,w150],0x101b2f03a02c002c000201e2e018b02d01802b02d02d07301b01e0502803802f0201e1f044f019f01804),
([w0,w1,w2,w315,w3,w156,w4],0x1002a1b4802a3a0391b3b018d01e291a490183b02d2f01a2b02d2901b7072f101e50192803828018d3b302f41f01d41f01941f0183b045),
([w362,w1,w2,w31,w3,w4,w150],0x103919f03a19f02a2c02f19f022881c02885a302d29018201a2b001919f01b701d50281fa0382801919f024801d5a0018288045),
([w0,w1,w364,w31,w3,w4,w150],0x103919f03a19f02a2c02f19f021cb1c01cb5a301cb018201cb001919f01b701d50281fa0382801919f024801d5a00185b045),
([w0,w1,w2,w384,w3,w4,w150],0x103919f03a19f02a2c01cb02581c01cb02d29018201a2b019f01919f01b701d50281fa0382801919f024801d5a019f0181cb045),
([w0,w1,w2,w31,w3,w365,w150],0x103919f03a19f02a2c03a19f0228b1c028b5a302d29018201a2b001919f01b701d50281fa0382801919f024801d5a001828b045),
([w158,w0,w1,w2,w3,w4,w62,w150],0x1019039003a02a02a02901801802b01907101b01d03c01901f5d01ea01d01805029001b4b00071d90),
([w158,w34,w18,w1,w2,w3,w4,w150],0x103903a02a02901802b0190701d03c039001d5d01807019061ea001805065d0290218800077801f1880),
([w34,w0,w1,w2,w385,w3,w4,w150],0x101b2f03a02a00201d1ad02d01802b02d07101b01d02803802f0201d01f4b0180503a01b2006b5a018050),
([w161,w0,w1,w2,w3,w62,w150],0x10194b03a4b02a2c02d29018202b1d30194b04e18801d5038280194b0218801d5a0181f3051f5a0391b2ab000181b4b01b70),
([w161,w34,w0,w1,w5,w2,w4,w150],0x10390290202902a00190702801d0190201f301d050190301a01a1bd050039002b01d10700),
([w205,w0,w1,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29018201a2b0191c01b701e50382801946024601d41f0184604500002d1c077c10),
([w161,w151,w1,w2,w3,w4,w150],0x103e1c03a1c02a2c02d2f018201a2b0191c074e01d50382800261f01d61f02d61f0561f03a43f000181c04701c3f4),
([w161,w0,w152,w2,w3,w4,w150],0x103e1c01c1a4c02a2c02d1c018201a2b0074e01d503c280191c0261f01d61f01861f0561f01c193f000181c074b0),
([w161,w0,w1,w2,w155,w4,w150],0x101c2f3002a2c02d2f018202d1a04c1c074e01d50382802f1c0261f01d61f01861f0561f03a1e3f001c1e3f0181c01e70),
([w161,w0,w1,w2,w3,w156,w150],0x1001c29302a2c02d2902d201a2b0191c074e01d5038280191c0261f01d61f01861f0561f0391b3f01c1b3f00181c01b70),
([w34,w18,w1,w2,w3,w62,w150],0x10192303a1d1ad02a2c02d29018202b1ea01972dd01881301d5038280391b1f005a1d0181ea01b70195a49000181ea055a3d0188),
([w34,w0,w386,w2,w3,w4,w150],0x10391b4e03a1d1ad02a5a02d29018102b10197101b7051038280197b0188130101810510195a4901884e001810510),
([w34,w0,w152,w2,w3,w4,w62,w150],0x101903e00194c02a02a02d01801802b00710701d03c01901f2e02dd01d01805019004b0018050),
([w34,w0,w1,w5,w2,w4,w62,w150],0x1019039002905b029902902a02a001907101b02801d01901f2e01ea01f301d0501900302b01d5a050),
([w34,w0,w1,w6,w2,w3,w62,w150],0x101903a02a029018029903e002a001907101d03c01b0190201d01801ea050190001801b4b050),
([w34,w0,w1,w2,w3,w4,w387,w150],0x1003e01b1880191ad02a02a02d02d01802b01907101b01d03801907b01b301d0180501906b5a01b4b0018050),
([w34,w0,w1,w2,w3,w211,w150],0x103e1b203a4b02a2c02d2f018202b19e0194b01b18801d5038280194b0218801d2af01819e051f2af0192ab490188200183b4b053d2af0),
([w162,w0,w1,w2,w3,w211,w150],0x103e1b203a1e1d02a2c02d2f018202b490195e01b4901e50382801941f024901d41f0184904500002d49052af3d0),
([w162,w18,w1,w2,w3,w4,w150],0x103e5e03a1e1d02a2c02d2f018202b490195e074901e50382802f41f001e1d41f018490470049658002d610561049584),
([w162,w0,w152,w2,w3,w4,w150],0x103e6b06b4c02a2c02d5e018202b5e0074e01d503c280196b025e01d41f0185e055e005e1b3d002d11c057c10),
([w162,w0,w1,w5,w2,w4,w150],0x103e1b202f5e024907a1e1d02a1b200195e01b70282b18901e4901941f0249019c4301d41f04500491b3b01a2b0491e59051a10),
([w34,w0,w388,w2,w3,w4,w150],0x10396b03a6b02a2c02d29018202b10196b01b701d5038280196b024a0101810510196b05a21c001810510),
([w34,w0,w1,w389,w3,w4,w150],0x10396b03a6b02a2c02d29018202b5b0196b01b701d5038280196b024a01d5a0185b051f5a0196b05a21c00185a1c054b0),
([w34,w0,w1,w2,w3,w390,w150],0x10396b03a6b02a2c02d29018202b2ae0196b01b701d5038280196b024a01d5a0182ae051f5a0196b05a21c00185a1c054b0),
([w161,w0,w1,w2,w3,w4,w150],0x10391c03a1c02a2c02d29018201a2b0191c074e01d5038280191c0218801d7801861f05780391c000181c07780),
([w34,w18,w0,w152,w2,w3,w4,w150],0x103e0194c02a02d01802b00701d03c0190201d018050194c001d2e018070019023d001805002e1c),
([w34,w18,w0,w1,w5,w2,w4,w150],0x10390290202902a00190702801d0190202b301d05039002b301d5f07001901a3b01a0105001a2e),
([w159,w34,w18,w1,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c039001d1ef01807019063b001805063b02f001d780077800678),
([w34,w18,w1,w2,w66,w4,w150],0x103924a02f1cd02a2c02d29018205f4d301971cd077801d5038280395f4a000181ef07780191e605f200181e601e5078),
([w34,w165,w1,w2,w3,w4,w150],0x10391b203a7e02a2c02d29018202b5b0197e01b701d5038280004a1d2e02d1f4a071f6a0194601b64200184604504a42e),
([w34,w18,w20,w1,w2,w3,w150],0x103a1d1ad02d2902b10197101d7803810392102c1038200391b4e0781d018101b707801964900181017015a3078),
([w34,w18,w152,w1,w2,w3,w4,w150],0x103e0194c02a02d01802b01902101d038002101d03c00194c001d2e01801f2e04b019063d0018061061078),
([w34,w18,w152,w2,w3,w4,w150],0x103e230194c1d1cd02a2c02d193018202b1d30072101d503c280194c1f7e001d2e1f1cd0181f3074b01965e063d22dd0018610561062e1f3d),
([w34,w18,w1,w5,w2,w3,w4,w150],0x103903a02c0290202b029021880001907050280778039001f2e01f301f1bb07019063b002b064f05078),
([w34,w18,w1,w5,w2,w4,w150],0x1039230292b3022b30291d4d02a21ea00197307210282b7801d730391f5b001f2b301d1f5f5b3071f2e0191a4901a3b21ea01a2b01a4f1d3b051a101a2e1f3b),
([w34,w18,w1,w6,w2,w3,w4,w150],0x103903a02a02901801d303e002a00190701d03c028039001d7901801f30701906580018063b050188),
([w34,w18,w1,w154,w2,w3,w4,w150],0x103903a02a02d02038300201d4d002930701d038028039001d5c038301f4a0703a063b0038604805065c),
([w34,w18,w1,w2,w3,w4,w150,w306],0x1002303e01d307a02a002d01802b0730190701d03c01f302f001d1a801807063019063b001805061a8),
([w34,w18,w1,w2,w155,w4,w150],0x101cd2f3002a2c02d2f018202d4d04c1cd071ad01d50382802f1f7e001ad1d30181f3071f2e03a1e601ad1e601e61d4f0181e601e501e61f2e),
([w34,w18,w1,w2,w3,w156,w150],0x1004a291cd302a2c02d2902d202b1d301973072101d5038280391b1f01b1f24f04a1b1d0181b301b701965e04a63001863b0563d01b61f58),
([w162,w0,w1,w2,w3,w4,w150],0x103e6b03a6b02a2c02d2f018202b490196b01b701e5038280196b024901d1890184904500491b58002d591c051890),
([w34,w151,w152,w2,w3,w4,w150],0x103e6b06b4b302a2c02d193018202b1d28d0074e01d503c280021f7e01d1f2e02d1f7e051f2e0196b01b241c001841c054b06b),
([w34,w151,w1,w5,w2,w4,w150],0x103e1b202f28d022b307a1d1ae02a1b2001928d01b70282b18901d19e0021f5b01f2b7b5b301d5b051f2e01941a01b1a4201a2b041a1d4f045041a1f2e),
([w34,w151,w1,w6,w2,w3,w4,w150],0x103e03a02a02f01801d303e002a00190701d03c02800201d01801f4a050190420018041c04046c),
([w34,w151,w1,w154,w2,w3,w4,w150],0x101b2f03a02a02d02028d00201d1ae007301b01d03802800201d02d01f4a0503a01b200381c0480406b),
([w34,w151,w1,w2,w155,w4,w150],0x106b1b3002a2c02d2f018202d1ae06b4b301b701d5038280021f7e01d1f2e02d1f7e051f2e03a6b01b21e1c06b0181e1c01e506b),
([w34,w151,w1,w2,w3,w156,w4,w150],0x103e00019302a02a02d01802d02b01901b0701d038001b1f01f4a01d02d0501901b1c07b00180406b),
([w0,w1,w391,w2,w3,w4,w150],0x10391b4e03a1e1d02a5a02d29018102b10195e01d90101810197101b701e5038101701941f0149301d5a018101d9045),
([w0,w1,w392,w2,w3,w4,w150],0x10391b203a4b02a2c02d29018201a2b0197c3f04e4a0103c10197101b701d503810170194b0261f01d5a0181011f051),
([w0,w152,w392,w2,w3,w4,w150],0x103e1b204b1a4c02a2c02d1018201a2b0197c3f04e3d2fc0103c10074e01d503c100194b0261f01d61f0181011f051),
([w34,w152,w338,w2,w3,w4,w150],0x103e1b204b194c02a2c02d1018202b10191f2e01301d1f103c10074e01d503c1001965e01b623d001810051),
([w34,w0,w152,w5,w2,w4,w150],0x103e1b2012ce3022b30194c1d1ae02a1b200074e028101d1db0191f28d021f3011f301d1f10510191a5e01b1a218e01a2b010510),
([w34,w0,w152,w6,w2,w3,w4,w150],0x103e0194c02a019301801d303e002a000701d03c0280190201d01801f305019023d0018018c1c050),
([w34,w0,w152,w154,w2,w3,w4,w150],0x101b201d302a02d0202ce00201d1ae000701d02802801f30201d038301f7e0503f5e01b200381c048050),
([w34,w0,w152,w154,w2,w3,w4],0x102a2c02383015b303e20194c1d4d00394e01d3a02910281021f301013830195b02f101b218a1c0014b30195b03a10),
([w34,w0,w152,w2,w155,w4,w150],0x106b1b3002a2c02d4c3018202d1ae0074e01d503c2806b4b3021f1cd01d4b0181f1df054b06b4c01b21e1c06b0181e1c054b0),
([w34,w0,w152,w2,w3,w156,w4,w150],0x103e00019302a02a02d01802d02b0070701d03c01901b301f7e01d0180501901b1c01c30018050),
([w34,w0,w1,w5,w6,w3,w4,w150],0x103903a02c03e002b0290180079019070502803c0190207901f301805019023b002b018050),
([w34,w0,w1,w5,w2,w8,w4,w150],0x103903900290202b02902a01d1880019070702801d0190201f101f301d0501901a3b01a101a01a1bd050),
([w34,w0,w1,w5,w2,w155,w4,w150],0x101b2f002c02f0202b07a01b206b4d004c01b05028072e02f0201f101f301f18b0503a01b20684902b018b1c050),
([w34,w1,w5,w2,w93,w4,w150],0x10391b202f28d021f1ec0295b022b2de011f2e0291d4d01b1d25f000197101b7051028101d5b01941a01b1a42001a2b01045),
([w34,w0,w5,w2,w95,w4,w150],0x10391b204c73074e0295b022b30282e0291d4d01b1d24d0001919e021f3052e05b1f301d5b0191a4901b1a21d8052e01a2b01a6a1d18f0),
([w34,w0,w1,w173,w5,w2,w4,w150],0x10390290202902a003e0000190702801d072e0190201f301d01f10501901a3b01a01a3b01a1050),
([w34,w0,w1,w5,w2,w4,w97,w150],0x1029039002902b2e0299029002a00190701b02804d01905b01ea01f302a5f0501901a18e01b1a01a01a5f050),
([w34,w0,w1,w174,w2,w4,w150],0x10391b202d29024d002a4d004c1ae01b70382801d4d02f1ae024d04d38301d4d051f5c03a1e1a01b1a1e201a2b04d4f1e01e50),
([w34,w0,w1,w5,w6,w2,w4,w150],0x10390290203e0002902a002a0190702802801d0190201f301f301d0501901a3b01a01a3b01050),
([w34,w0,w1,w5,w6,w4,w150],0x10392303e2b4a00291d4d02a229902a2b2e0197307210282b2e01d730191f3021f301f2b301d1f2de051f790191a4901a3b229902b1a3b0181a59051a10),
([w34,w0,w1,w5,w154,w4,w150],0x10391b20022b4a02d2902a1b20381d2b2e02ce29301b70282b2e0385b02f1f28d021f305b1f301d5b051f5c03a1a5e01b1a23b01a2b0381a1d59051a10),
([w34,w0,w1,w5,w2,w156,w4,w150],0x10390002901b302b4a02902a02a001901b0702801d01901b305b01f301d0501901b1a01a301a01a18d050),
([w34,w0,w1,w5,w2,w4,w150,w308],0x10003902b302f0201d307a02a007103e0702801d01f302f0201f301d0501a303a01a18e01a01a5f050),
([w159,w34,w1,w6,w2,w3,w4,w150],0x103903a02a02901801d303e002a00190701d03c028019063b0018063b0502f001d790007790679),
([w34,w0,w1,w6,w154,w3,w4,w150],0x103903a02a001801d4d02d002a03818802930701d03c03802f0201d01803830503a023b00180381c050),
([w34,w0,w1,w6,w2,w155,w4,w150],0x102f2cf002a02f01804d02f002a004c0701d03c02802f0201d01801f30503a01e201e6c01801e1c01e0),
([w34,w0,w1,w6,w2,w3,w156,w150],0x1002cf02a02901801d303e01b6b02a00190701d03c01b0190201d01801b305019023001801b1c050),
([w393,w0,w1,w2,w3,w4,w150],0x10391b203a1c02a2c02d29018201a2b0197101b701d5038280191c0218801d61f01810510291c01882001810710),
([w34,w345,w1,w2,w3,w4,w150],0x10391b203a4b02a2c02d29018202b10197101b701d5038280294b0218801d1f1018107101964901882001810510188),
([w34,w0,w1,w2,w347,w4,w150],0x10391b20291d4d02a1b202d29018202b10197101b7071d0382801919e0218801d1f101810510191a4901882018801a180510),
([w34,w0,w1,w2,w3,w4,w348,w150],0x1003901b20291ad01d4d02a02d02d01802b02910701b01d038019e01f4b0201d018050294905a1c01b20018050),
([w0,w1,w2,w394,w3,w4,w150],0x10391b203a4802a2c03a593f02581c05a1a4f02d29018201a2b05a3f0194801b701d50287c10382801948024801d5a05a1f2e0185b051f5a),
([w34,w0,w1,w154,w2,w155,w4,w150],0x101b2f002a02d0202d00201d4d007301b01d03802802f0201d0381df01f7e0503a01b206b01e1c04801e0),
([w395,w0,w1,w2,w3,w4,w150],0x103e6b03a6b02a2c02d29018202b10196b01b701d503c280196b021f301d1f101810510196b01b2581c001810510),
([w34,w352,w1,w2,w3,w4,w150],0x103e6b03a6b02a2c02d29018202b10196b01b701d503c280196b021f301d1f101810510196b01b23b1c0018105106b),
([w34,w0,w353,w2,w3,w4,w150],0x103e6b07a6b02a2c02d29018202b10196b01b701d503c280196b021f30101810510196b01b23d1c001810510),
([w34,w0,w1,w2,w354,w4,w150],0x103e6b07a6b02a2c02d29018202b10196b01b701d503c280196b021f301d1f101810510196b01b23b1c06b01810510),
([w34,w0,w1,w2,w3,w355,w4,w150],0x103903e007a02a02a02d01801802b019070701d03c01901f301f301d0180501903b1c05a1c0018050),
([w34,w0,w1,w2,w3,w355,w150],0x103e6b07a6b02a2c02d29018202b10196b01b701d503c280196b021f30101810510196b01b23b1c001810510),
([w34,w1,w2,w155,w359,w4,w150],0x101b2f24a02f1f2e021ad002c1d5f002d2f0182018b1df302d4d04c4b01b7051f18b01d50382803a1e601b61e20018b0181e601e5),
([w34,w0,w1,w2,w155,w156,w4,w150],0x106b00002a02a02d01802d02d07301b0701d03801f301b1cd01f7e01d0180501e3f01b1c01e306b01801e0),
([w34,w0,w1,w2,w155,w156,w4],0x100391ad02a2f2e0182cf02d2f02d2901b7074c01950382804a1b302f4a0191f4a0181f1ef051f6e01b1e4b1c303a4a0191e3f0181e1c01e50),
([w0,w1,w2,w3,w4,w396,w150],0x1019583f0391b2ab05a3f03a1d302a5a02a5a02d29018591c0181b302b1d30197305a101b701d5038280197b05a1f2e05a4a301d5a0181f3051f5a),
([w397,w0,w1,w2,w3,w4,w150],0x10396b03a6b02a2c02d2f018202b1d30196b074e01d5038280196b0218801d1f1da0181f3051f1da03a6b018820018591c057c10),
([w34,w369,w1,w2,w3,w4,w150],0x10396b03a6b02a2c02d2f018202b1d30196b074e01d50382802f6b0218801d1f5a0181f3051f6a0196b0188200183b1c0528c3d0188),
([w34,w0,w370,w2,w3,w4,w150],0x10396b03a6b02a2c02d2f018202b103e6b074e01d5038280196b021880101810510196b01882001810510),
([w34,w0,w1,w371,w2,w3,w4,w150],0x103903a02a0290201d302f0201d3003e0701d02802802f0201d01f301f30503a0258003b1c05a1c050),
([w34,w0,w1,w371,w3,w4,w150],0x10396b03a6b02a2c02d2f018202b1d303e6b074e01d50382802f6b0218801d1de0181f3051f1de03a6b0188200183b1c0529a3d0),
([w34,w0,w1,w2,w372,w4,w150],0x10396b03a6b02a2c02d2f018202b1d303e6b074e01d50382802f6b0218801d1f7f0181f3051f1aa03a6b0188201880183b1c0528e3d0),
([w0,w152,w64,w3,w4,w150],0x103e7e1b202e1e02e1a0138013c012b0017017013c014016011d2e0118015),
([w0,w152,w2,w3,w317,w4,w150],0x103e4803e48002e1e02a2c02e1a02d10182018101a2b007107101d503c2801946024601601d2e0181051),
([w0,w152,w2,w3,w318,w4,w150],0x101ab1b7e0024801ab1e2e02c1e1a01ab02d1018202d101a2b0074e02e01d503c2801ab41024601ab01d2e0181051),
([w0,w152,w2,w3,w318,w4],0x103e27e02e1a02e1e013c0138012b01702e017013c016014011d2e0118012f),
([w0,w1,w398,w2,w3,w4,w150],0x10394803a1e1a02a2c0294d018201a7903e3f4a00791a00197107101e503c28017901946024601d790181016045),
([w0,w1,w399,w2,w3,w4,w150],0x10391b203a1e1a02c1e1a02d29024d01a5c002584a01a5c001701b701e503828015c02f46024601d5c01386014045),
([w0,w1,w64,w6,w3,w4,w150],0x10391ec03a1e1a02c1e1a03e4a1bf00791a0294d018201a790790197107101e5028103c101946024601d790160181045),
([w0,w1,w64,w154,w3,w4,w150],0x10391b203a1e1a02c1e1a0025f4a01a5c02d29024d01a5c05c01701b701e50281038102f46024601d5c01401386045),
([w0,w1,w398,w64,w3,w4,w150],0x10391ec03a1e1a02c1e1a0294d0101a7903e1bf4a00791a00197107101e503c1017901946024601d790181016045),
([w0,w1,w399,w64,w3,w4,w150],0x10391b203a1e1a02c1e1a01024d01a5c0025f4a01a5c001701b701e50381015c02f46024601d5c01386014045),
([w0,w1,w64,w3,w156,w4,w150],0x10391bf0006e1e06e1a06e1e02d290181ec02d14a01a2b0197e01b7076e01e503876e01946018d6018d401d6e01846045),
([w0,w1,w64,w3,w4,w150,w308],0x1000391bf01bf1aa303a1bf02c5f01bf4d302d2f018201a2b01bf103e1bf074e01e503871aa01bf5f302f1bf025f01d1aa01846045),
([w0,w1,w6,w2,w3,w318,w4,w150],0x101ec00203a02c01e1a02f01804d01a02f003b4a01e1a0071070501e03c02802f0204601d01804604),
([w0,w1,w2,w3,w400,w4,w150],0x10391b20003a1e1a02a2c06e1e02d29018202d594a01a2b0194801b7076e01e503828019460246018d401d6e01846045),
([w0,w1,w2,w3,w317,w156,w150],0x100391b3f018d06e1e02a2c06e1a02d2902d20184801a2b01948076e01b701e5038280194602418d018d601d6e01846045),
([w0,w1,w2,w3,w318,w156,w4],0x100391b4b018d06e1a03a1e6e06e1e0181ec02d2f02d2901a2b01b7076e019501e503828018d602f418d0194601d6e01846045),
([w369,w1,w2,w3,w35,w4,w150],0x10391ab02f1ab025f03a1ab02c5f002d2f018205f1ec301a2b0191ab074e051da01e50382802f1ab025f001d1da01846045),
([w0,w1,w371,w3,w35,w4,w150],0x10391ab02f1ab025f03a1ab02c5f002d2f018205f4d301a2b03e1ab074e051de01e50382802f1ab025f001d1de01846045),
([w0,w1,w2,w372,w35,w4,w150],0x10391ab02f1ab025f01aa01aa002d2f018205f1ec301a2b03e1ab074e051aa01e50382802f1ab025f001d7f01846045),
([w0,w1,w2,w3,w401,w4,w150],0x10391ab01aa01aa03a1ab02c5f01ab02d2f018205f4d301a2b03e1ab074e051aa01e50382802f1ab025f01ab01d1aa01846045),
([w159,w0,w1,w2,w3,w66,w4,w150],0x103902f02c03a02c002901804d01fb019070501e03c01902063b01ef0180502f0001e480072e0),
([w159,w18,w0,w1,w5,w3,w4,w150],0x103903a02c0290180019070503c0190201a301805039001a1fb01807002f002b03c5f077800),
([w161,w0,w1,w2,w66,w4,w150],0x103924a02f4802a2c02d29018201a5f01948077801d5038280197b025f01d5f01865f05780391e28f000184801e70),
([w18,w0,w152,w2,w3,w66,w4,w150],0x103e019302c01e1902c002d018038302b007050503c01902063d01cd018050194c00048018070),
([w18,w0,w1,w5,w2,w66,w4,w150],0x103902f02c0290201a02901e200019070502801e0190201a3b062b01e6050390002b1fb01e48070),
([w18,w0,w1,w402,w3,w4,w150],0x103924a03a1e1a02c5f02d2901825f02b1e1a01973077801e50387780197b025f05f78301865f05780395f4a005f1a780184d07780),
([w18,w0,w1,w2,w3,w403,w4,w150],0x102f4a002c03a02c01e7802d01802d02b073070501e03802f0207b01cd0180502f00695f01e48018070),
([w18,w0,w1,w2,w222,w4,w150],0x103924a03a1e1a02a2c02d29018201a7801948077801e5038280197b027f01d780184d057803928f4a00781a0184d07780),
([w165,w0,w1,w2,w222,w4,w150],0x10391b203a1e1a02a2c02d29018201a4a0194801b701e50382801946024601d4a0184604500002d4d074a0),
([w165,w0,w152,w2,w3,w4,w150],0x103e690691e7e02a2c02d4d018201a2b0071b201d503c2801969024601d7e018460546000482e1e02d48077c10),
([w18,w0,w404,w2,w3,w4,w150],0x10396903a6902a2c02d2f018201a2b04c6907101e503828019690101d4a018105103969005f1a1c01810710),
([w18,w0,w1,w405,w3,w4,w150],0x10396903a6902a2c02d2f018201a2b04c69074d01e50382802f69025f01d1bb01865f054d03969005f1a1c0184d075f1c0),
([w18,w0,w1,w2,w406,w4,w150],0x10396903a6902a2c02d2f018201a2b04c69071bb01e50382802f69025f01d1bb01865f051bb03969005f1a1c01848075f1c0),
([w165,w0,w1,w2,w3,w4,w150],0x10396903a6902a2c02d29018201a2b0196901b701e503828019690219901d4a018460450004a1e2e02d594a077c10),
([w18,w151,w20,w1,w2,w3,w150],0x103a1e1a02d2f01a2b0197101e71038103e2101e2c03820001d64902d101702102f1b4e01b1a1e4e018101b70424f01b4e658),
([w18,w151,w152,w1,w2,w3,w4,w150],0x103e01e1a02a02d01801a01902101e038002101d03c000201d02d061061043f001e1a0180404b069),
([w18,w151,w152,w2,w3,w4,w150],0x103e690691e28a02a2c02d48018201a2b0072101d503c2800263d01d65e02d61056106919001e1a41c01848074b069),
([w18,w151,w1,w5,w2,w3,w4,w150],0x103e03a02c02f0201a07a02199000190705028072fd00201a49062b0630502f0041a043041c040468),
([w18,w151,w1,w2,w155,w3,w4,w150],0x102f303a02c002c002d01802b02d028a0701e0503800201e6064902d0502f001e1c04301804069),
([w18,w151,w1,w2,w3,w156,w150],0x100691e302a2c02d4802d201a2b01969072101e50382800265801d65e02d63b0563d0691906901b1a1e1c0184801b7069),
([w0,w1,w407,w2,w3,w4,w150],0x10394b03a1e1a02a2c02d2f018201a2b05f7c0101d5a1c03c101971074e01e503810170194b025f01d4b018103d051),
([w18,w0,w152,w1,w2,w3,w156,w150],0x1001e1a02a02d02d01a01902101e038002101d03c00190201d018063d063d01b3f06901b1a01801b04b0),
([w0,w152,w407,w2,w3,w4,w150],0x103e4b01e1a194c02a2c02d1018201a2b0194c7c3f0101d2e1c03c10074e01d503c100194b023d01d4b018103d051),
([w18,w0,w152,w2,w3,w340,w4,w150],0x103e0194c02301a4c02c002d01802b01a007001d03c01902064801d018050194c002e1c01a2e018070),
([w18,w0,w152,w5,w2,w3,w4,w150],0x103e01a4c02c01930201a0194c023d00007050280730190201a3062b061050194c001a2e02b301c1ae070),
([w18,w0,w152,w154,w2,w3,w4],0x102a2c024d01a38303e201a194c0039101d3a029102810101d63013860196102f1001e1a5c1c014d304d194c03910),
([w18,w0,w152,w2,w155,w3,w4,w150],0x10229806902c002c002d01802b02d007050503c028a0201cd065e0180504c7e001e1c01c3018070),
([w18,w0,w152,w2,w3,w156,w150],0x100691e29802a2c02d4802d201a2b0072101d503c2801969024801d6301865e0563d0691906901b1a1e1c01848074b0),
([w0,w1,w2,w408,w3,w4,w150],0x10391b203a1e1a02c5f0294d05f1b205f5902d29018201a2b05f2e0191ae01b701e5077c10382801946025f05f1bb305f4601846045),
([w18,w1,w5,w2,w93,w3,w4,w150],0x103903a02c02f0201a3b0290201a062b029025f000019070505028076a0390041a002cb041c04),
([w18,w0,w5,w2,w95,w3,w4,w150],0x103903a02c04c07050290201a028029024d0000190201a305062b066a039001a2e0702b301c4d0),
([w18,w0,w1,w5,w2,w3,w97,w150],0x102903a02c0290201a029000019070502804d0190201a1ea062b065f05039001b1a029901b1c01b0),
([w18,w0,w1,w5,w6,w3,w4,w150],0x103903a02c03e002b029018003c58019070502803c0190201a3062b01805039001a7902b3018070),
([w18,w0,w1,w5,w154,w3,w4,w150],0x103903a02c00201a02d03820038690293070502803802f0201a3062b038605039001a5c02b4a0381c070),
([w18,w0,w1,w5,w2,w155,w4,w150],0x102f3002c02f0201a07a01e201e69004c070502801e02f0201a49062b01e60502f001a302b301e1c070),
([w18,w0,w1,w5,w2,w3,w156,w150],0x10029302c0290201a029048000190705028072fe0190201a3062b0618d0503901b6801b1a01b301b1c01b0),
([w409,w0,w1,w2,w3,w4,w150],0x103924a03a1e1a02a2c02d29018201a2b0197107101e5038280197b023b01d7801810510393f4a00781a01810710),
([w99,w18,w1,w2,w3,w4,w150],0x103924a03a1e1a02a2c02d29018201a2b0197107101e5038280394a2c800781a01810710197b023b01d780181051078),
([w0,w1,w2,w410,w3,w4,w150],0x10391c03a1e1a02a2c039593f025f01a1c02d29018201a2b05f3f04c1c074e01e5077c10382802f1c025f01d61f05f61f01861f0561f),
([w411,w0,w1,w2,w3,w4,w150],0x10396903a6902a2c02d29018201a2b0196907101e503c2801969023b01d63018105102f69001e1a5a1c01810710),
([w18,w352,w1,w2,w3,w4,w150],0x103e6903a6902a2c02d29018201a2b0196907101e503c2801969023b01d63018105102f69001e1a1c1f90181071069),
([w18,w0,w353,w2,w3,w4,w150],0x103e6907a6902a2c02d29018201a2b0196907101e503c28019690101d63018105102f69001e1a1a81c01810710),
([w18,w0,w1,w2,w354,w3,w4,w150],0x103e03a02c07a02c002d01802b02b01907050503c019020630630180502f001a81c05f1c018070),
([w18,w0,w1,w2,w354,w4,w150],0x103e6907a6902a2c02d29018201a2b0196907101e503c28019690101d63018105102f69001e1a1c5b01810710),
([w18,w0,w1,w2,w3,w355,w150],0x103e6907a6902a2c02d29018201a2b0196907101e503c2801969023b01d6301810510396906901e1a1c1ee01810710),
([w0,w1,w2,w3,w412,w4,w150],0x10392302f3f2e02c5f03a1e28f02c5f05f3f02d2f018205f4d302b1e304c73071bb057c101e50382802f63025f05f65805f1bb301865f05649),
([w18,w0,w1,w2,w155,w3,w156,w150],0x1006902c002c002d02d02b02d02980701e050380630201cd065e0180501b3f06901b1c01b301801b0),
([w18,w0,w1,w2,w155,w3,w156],0x103a4a02c2958002d2f02b1e302d29074c01e501950382802f4a04a1e30196490186490564902f1b3f04a1b30391ad0181b301b70),
([w413,w0,w1,w2,w3,w4,w150],0x10396903a6902a2c02d29018201a2b01969077801d503828019690267f01d780184805780396900781a0184807780),
([w18,w362,w1,w2,w3,w4,w150],0x10396903a6902a2c02d29018201a2b01969077801d503828019690265801d780186105780396900781a018480778069),
([w18,w0,w363,w2,w3,w4,w150],0x10396903a6902a2c02d29018201a2b0196907101d503828019690101d7801810510396900781a01810710),
([w18,w0,w1,w364,w3,w4,w150],0x10396903a6902a2c02d29018201a2b01969077801d50382801969027f01d780184805780396900781a0184807780),
([w18,w0,w1,w2,w3,w365,w150],0x10396903a6902a2c02d29018201a2b01969077801d503828019690267f01d78018480578039690690781a0184807780),
([w18,w1,w2,w3,w156,w366,w150],0x10196580004a1e2901d4a02a25a02d29018618d02d201a2b01948018d3d3072101e5038280391b1f0018d01b1a1e1f0184801b7),
([w0,w414,w2,w3,w4,w150],0x103d1b01e1a194c1ca303d20138013c012b001701701280140123d011f0118015),
([w0,w68,w5,w2,w3,w4,w150],0x10391b203a1a4903b20295b023b010291ca4903b2000197101b70510281016a4901941f023b011f0143011f045),
([w0,w68,w154,w2,w3,w4,w150],0x10391b203a1e1a02a1b201023b01a5b0023b01a5a49001701b701e503828028102f41f023b01d41f01383014045),
([w0,w68,w2,w155,w3,w4,w150],0x107d1b03a1ca07d2007d1b002d2f018202b4902d4904c7301b701e5056a10382802f41f027d018b1f018b401849045),
([w0,w68,w2,w3,w4,w150,w307],0x1001ca7f30391ca003a1ca02a5a01ca5b302d29018201a2b01ca10191ca01d901d50382801ca5a30191ca027f01d5a0184801d9),
([w0,w152,w2,w322,w3,w4,w150],0x103e1b204b194c02a2c0193f5e03d2002d1018202b101810074e01d505103c2801941f023d01d41f011f0181051),
([w0,w152,w2,w155,w3,w4,w38,w150],0x104c301b20019a04b01b2005e01b3d002d01801802b02d007307050503c044c00201e1f046a01805),
([w0,w152,w2,w3,w4,w323,w150],0x1003e19a019a019a1e301d2e5e02a1b202d102d1018201a2b0017074e01d503c2801919a019a023d01d41f0181051),
([w0,w1,w415,w2,w3,w4,w150],0x10391b203a1c02a2c0291c018201a2b0291c03b2000197101b701d503c28017c1c01946023b01d41f0181016045),
([w0,w1,w5,w321,w3,w4,w150],0x10391b203a1c02c3b0291c023b01a2b0291c0181b20012b0197101b7051028103c1c01946023b011f014601846045),
([w0,w1,w5,w2,w322,w4,w150],0x10391b20191a4903b20295b023b01a2b0291d4902a1b20100197101b7051028101d4901941f023b011f014301d41f045),
([w0,w1,w5,w2,w3,w4,w323,w150],0x1003e01b201a4901a4901b1a05b02b1c0201a0194904801b20001907101b05028076a019041f02041f043041f04),
([w0,w1,w416,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29018201a1c0023b01a1c00197101b701e503828028101946023b01d41f0181014045),
([w0,w1,w321,w154,w3,w4,w150],0x10391b203a1e1a02a2c0018201a1c02d29023b01a1c013801701b701e503c280382802f46023b01d41f01841f01386045),
([w0,w1,w154,w2,w3,w4,w323],0x10391b201d3a02a1b202d29023b01a5b0103e201a1949001701b701e5038280192802f41f023b01d41f0138301941f045),
([w0,w1,w2,w417,w3,w4,w150],0x103e1b203a1e1d02a2c007d1b002d2f018202b4902d591c0195e01b701e5057c10382801941f027d01d41f018b401849045),
([w0,w1,w2,w322,w155,w4,w150],0x107d1b002a2c03a1e3f07d2018b02d2f018202d490181e1c04c4b01b701d501e50382802f41f027d01d418b018b1f01849045),
([w0,w1,w2,w155,w3,w4,w323,w150],0x1001b2019a019a01e2e01b20018b01b58002d02d01802b02d07307301b01e05038041f019a0201e1f044f01804),
([w0,w1,w2,w155,w3,w4,w323],0x107d1b03a1e4807d2018b03e1b7d002d2f018202b4902d4904c7301b701e501950382802f41f027d018b1f019418b01849045),
([w362,w1,w2,w3,w4,w38,w150],0x101919a03919a003a19a01d5a02a5a02d290182881c018201a2b01919a05a1d9301b701d50382801919a0027f01d5a0185b045),
([w0,w1,w364,w3,w4,w38,w150],0x101919a03919a003a19a01d5a02a5a02d290185a1c018201a2b01919a05a1d9301b701d50382801919a0027f01d5a0185b045),
([w0,w1,w2,w3,w365,w38,w150],0x101919a03919a003a19a01d5a02a5a02d2901828b1c018201a2b01919a05a1d9301b701d50382801919a0027f01d5a01848045),
([w0,w1,w2,w3,w4,w418,w150],0x101919a03919a019a03a19a01d5a02a5a02d29018591c018201a2b01919a05a101b701d50382801919a019a027f01d5a01848045),
([w0,w414,w2,w3,w4,w323,w150],0x1003e1b203d1b01e1a19301d5e4802a1b202d102d1018201a2b00074e01d5028101941f014023d01d41f0181051),
([w151,w0,w1,w419,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018202b101928101b28101e50382801027b01d4b01810450027b01d492ef02d10510),
([w151,w0,w1,w2,w420,w4,w150],0x103e1b207a1e1a02a1b202d2f018201a2b0197101b701e5028101024801d19e01810450023b4d01d495b02d10510),
([w151,w0,w1,w2,w3,w211,w150],0x103e1b203a1e1d02a2c02d2f018202b19c0194b01b19901e5038280192ab0219901d4b01819c04500219901d2af4902d3b4a052af3d0),
([w151,w0,w1,w421,w3,w4,w150],0x103e1b203a4b02c1a18902d7a018201a2b0194b01b701d503871890191bf027b01d18901819e0450024a01d18902d5b051890),
([w151,w0,w1,w2,w222,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a1890194801b701e50382801928f027b01d189018480450024a01d18902d4d051890),
([w151,w0,w422,w2,w3,w4,w150],0x103e1b203a1e1a02a1b202d2f018201a2b03e71074e01e503828010219901d7b018104500219901d7f4902d10510),
([w0,w1,w423,w2,w3,w4,w150],0x10391b203a1e1a02a1b202d2f018201a2b0102df01e5a4903810197101b701e5038102df101941024a01d4a0181041045),
([w151,w152,w338,w2,w3,w4,w150],0x103e1b204b1e1a02a2c02d1018201a2b01943f01301d41c03c10074e01d503c1000263d01d65e02d10051),
([w151,w0,w152,w5,w2,w3,w4,w150],0x103e01a2b902c0192d80201a0191ae01b2000070502804b01902028d043041c0500201a5e02b7e01c3050),
([w151,w0,w152,w154,w2,w3,w4],0x102a2c024801a2d803e201a191ae0074e01d3a02f10281024801d43013830194102f10218a4d01d5c5e02d1010510),
([w151,w0,w152,w2,w155,w3,w4],0x102c1e4b03e2c0018202b2b902d1ae074e03a4b05191be03c2f02428a04b1e30194b018428a02f4b024c7e04b1e2e01914c2e02d4c7e054c2e0),
([w0,w1,w2,w237,w3,w4,w150],0x103e1b203a1a302c1a1dd07a4f3f024805b1a5902d29018201a2b05b2d2e0197301b701d5057c10282d2ef01942bd024301d5b05b43f0185b045),
([w151,w0,w1,w5,w6,w3,w4,w150],0x103e03a02c03e002b07a018003c199019070502803c019020430430180400201a4902b4a018050),
([w151,w0,w1,w5,w154,w3,w4,w150],0x101b2f03a02c00201a02d01b2006802d801b0502803802f02028d042b0381c0400201a5e02b4a02d050),
([w151,w0,w1,w5,w2,w155,w4,w150],0x101b2f002c02f0201a07a01b2068002b901b0502801e02f02041a041dc01e1c0400201a4902b7e01e3050),
([w424,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b0197101b701e50382801942c8027b01d18901810450024a01d18902d10510),
([w99,w151,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b0197101b701e5038280024a01d18902d105101943f027b01d18901810450189),
([w425,w0,w1,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29018201a2b0197101b701e503828019460219901d4b018104500219901a5a1c02d10710),
([w345,w151,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b0197101b701e50382800219901d64902d105101943f0219901a41c01810470199),
([w151,w0,w1,w2,w3,w4,w348],0x103e1b201a3a02a1b202d2f018201a2b071901b701e503828019410219901d19e01810450199039201d294902d290510),
([w0,w1,w2,w3,w426,w4,w150],0x10394b03e4f3f027f03a4b02a2c01d7f02d2f01820184801a2b0194b074e057c101d50382801942d9027f07f3f01d7f01848045),
([w427,w0,w1,w2,w3,w4,w150],0x103e1b203a1e1d02a2c02d2f018202b19c01919c01b701e50382801941bc0219901d18901819c045001991b01891e02d594a051890),
([w111,w151,w1,w2,w3,w4,w150],0x103e1b203a1e1d02a2c02d2f018202b19c01919c01b701e50382800219901d18902d3b4a0518901943f0199201891d018480450199),
([w151,w0,w15,w2,w3,w4,w150],0x103e1b2c03a1e1d02a2c02d2f018102b10197101b701e5038280101992c01d1890181045001991b01d18902d10510),
([w151,w0,w1,w16,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f0181b202b1e1a0194801b701e5038280191c80219901892a0184804500219901891e02d3b4a051890),
([w151,w0,w1,w2,w3,w4,w358],0x103e1b2c03a1e2a02a2c02d2f0181b2c02b1dd0191e801b701e50382801941c01992c01892a0181dd045019901991b01891e02d3b4a051890),
([w151,w0,w1,w2,w155,w3,w156,w4],0x1001b4b03a03e019199001802d02b02d01b0701e01903801b302f01e30190180401b7d02f18b01e6e01918d02d050),
([w0,w327,w5,w2,w3,w4,w150],0x10396803a6802c1a18e02968021c010296801c1b2000196801b70510281016a1c019680246011f0146016051),
([w0,w327,w6,w2,w3,w4,w150],0x10396c03a6c02a2c0296c0101a1c03e6c002a1c00196c07101e503c2802810196c023d01d41f0181016051),
([w0,w327,w2,w8,w3,w4,w150],0x10396d03a6d03d0396d0002d29018201a2b0181c0196d074e01d5073d038280196d023d01d41f01bd601846053d),
([w0,w1,w428,w2,w3,w4,w150],0x10396803a6802c1c02968021c01a2b0296801c1b2000196801b70510281017c1c019680261f011f0161f016051),
([w0,w1,w5,w328,w3,w4,w150],0x10396803a6802c1c02968021c01a2b0296801c1b200680196801b70510281016a1c019680261f011f0161f016051),
([w0,w1,w5,w2,w329,w4,w150],0x10396803a6802c1a18e02968021c01a2b0296801c1b206800196801b70510281016a1c019680261f011f0161f016051),
([w0,w1,w5,w2,w3,w330,w150],0x10396803a6802c1c02968021c010296801c1b2000196801b70510281016a1c019680261f011f0161f016051),
([w0,w1,w429,w2,w3,w4,w150],0x10396c03a6c02a2c0296c018201a1c02f6c002a1c00196c07101e503c2802810196c0261f01d61f0181016051),
([w0,w1,w6,w328,w3,w4,w150],0x10396c03a6c02a2c0296c018201a1c02f6c002a1c06c0196c07101e503c2802810196c0261f01d61f0181016051),
([w0,w1,w6,w2,w329,w4,w150],0x10396c03a6c02a2c0296c0101a1c02f6c002a1c00196c07101e503c2802810196c0261f01d61f0181016051),
([w0,w1,w6,w2,w3,w330,w150],0x10396c03a6c02a2c0296c018201a1c03e6c06c02a1c00196c07101e503c2802810196c0261f01d61f0181016051),
([w0,w1,w428,w328,w3,w4,w150],0x10396803a6802c1c02968021c010296801c1b2000196801b70510281016a1c019680261f011f0161f016051),
([w0,w1,w429,w328,w3,w4,w150],0x10396c03a6c02a2c0296c0101a1c02f6c002a1c00196c07101e503c2802810196c0261f01d61f0181016051),
([w0,w1,w328,w8,w3,w4,w150],0x10396d03a6d02a2c0396d0002d29018201a2b0181c0196d074e01d5076a1038280196d0261f01d61f01bd601861f0561f),
([w0,w1,w328,w3,w4,w12,w150],0x101985a3039198003a198002a2c02d2905a1c30181b2c02b1c01919805a101b701e50382801919805a6305a605a1e2a01861f0561f),
([w0,w1,w2,w430,w3,w4,w150],0x10396d03a6d02a2c0396d0002d29018201a2b0181c0196d074e01d5077c1038280196d0261f01d61f01bd601861f0561f),
([w0,w1,w2,w8,w329,w4,w150],0x10396d03a6d02a2c0396d001bd02d29018201a2b0181c0196d074e01d5076a1038280196d0261f01d61f01bd601861f0561f),
([w0,w1,w2,w8,w3,w330,w150],0x10396d03a6d02a2c0396d01bd002d29018201a2b0181c0196d074e01d5076a1038280196d0261f01d61f01bd601861f0561f),
([w111,w1,w2,w3,w4,w150,w305],0x1001bc5f30391bc01bc5a303a1bc02a2c01bc1c302d29018202b1c01bc3d0191bc01b701e50382800191bc05a605a1e1d01861f0561f),
([w0,w1,w16,w3,w4,w150,w305],0x1001c85f30391c801c85a303a1c802a2c01c81c302d290181b202b1e1a01c83d0191c801b701e50382800191c8025f05a1e2a01861f0561f),
([w0,w1,w2,w329,w4,w12,w150],0x101985a3039198003a198002a2c02d2905a1c30181b2c02b1c01919805a101b701e50382801919805a6305a605a1e2a01861f0561f),
([w0,w1,w2,w3,w330,w12,w150],0x101985a3039198003a198002a2c02d2905a1c30181b2c02b1c01919805a101b701e50382801919805a6305a605a1e2a01861f0561f),
([w0,w1,w2,w3,w4,w358,w305],0x1001985f3019801985a3019802a2c01981c302d290181b2c02b1c01983d0191c01b701e50382800191c05a605a1e2a01861f0561f),
([w0,w1,w2,w3,w4,w431,w150],0x10198585a039198019803a198019802a2c02d2905a1c30181b2c02b1c01919805a101b701e50382801919805a65805a605a1e2a01861f0561f),
([w0,w1,w428,w2,w329,w4,w150],0x10396803a6802c1c02968021c010296801c1b2000196801b70510281016a1c019680261f011f0161f016051),
([w0,w1,w2,w430,w329,w4,w150],0x10396d03a6d02a2c0396d0002d29018201a2b0181c0196d074e01d5076a1038280196d0261f01d61f01bd601861f0561f),
([w0,w1,w2,w329,w4,w432,w150],0x101985a3039198003a198002a2c02d2905a1c30181b2c02b1c01919805a101b701e50382801919805a6305a605a1e2a01861f0561f),
([w0,w1,w429,w2,w3,w330,w150],0x10396c03a6c02a2c0296c0101a1c02f6c002a1c00196c07101e503c2802810196c0261f01d61f0181016051),
([w0,w1,w2,w430,w3,w330,w150],0x10396d03a6d02a2c0396d0002d29018201a2b0181c0196d074e01d5076a1038280196d0261f01d61f01bd601861f0561f),
([w0,w1,w2,w3,w330,w433,w150],0x101985a3039198003a198002a2c02d2905a1c30181b2c02b1c01919805a101b701e50382801919805a6305a605a1e2a01861f0561f),
([w0,w44,w1,w5,w6,w4,w150],0x10395e03e5e00291e1d02a218e0790192810128028101e28790191a102c18e017903c1a590019460218e01601d46045041),
([w0,w44,w1,w5,w154,w4,w150],0x10391b20025e02d2902a1b205c012801b281028101e285c03a1a101b1a5c01a10381a59002f46024601401d46045041),
([w0,w1,w2,w434,w3,w4,w150],0x10391b4e03a1e1a01b81a0291bb01b801029382b0149301a2b01b80197101b701e1b8011b8038101946016011f01601386041),
([w0,w20,w1,w5,w6,w3,w150],0x103a1a4903e1b4e02b1a790293c4900790197101701b77903c7790392102c107901493001946011f01601846041042),
([w0,w20,w1,w6,w154,w3,w150],0x103a1e1a001a3c4902d2f02a1b4e01b4e3c5801fe101e7103c71fe01b71fe0392101e2c02101fe002f4601d41f01841f016041042),
([w0,w1,w2,w435,w3,w4,w150],0x10391b203a1e1a02a1b20102e801e1c02d29021c01a1c038103e7101b701e72802e870382802f46024601d41f04101386041),
([w0,w1,w2,w3,w436,w4,w150],0x10391b2c01aa01aa03a1e1aa02c4901e1aa02d2f0181b2c0381c02b4903e4b01b701aa584901e503871aa02f4601b642c044f4901aa1f4b01846045),
([w0,w1,w2,w239,w3,w4,w150],0x103e1b207a1a4902c1a1a801a804e49010294b023c2b01a2b01a801911a801b11a801d1a8011a803c101946024601d1a8011f0146041),
([w0,w152,w1,w5,w154,w3,w4],0x102c1a5c03e201a2b01b2384b005c01b15c011a5c01915c03815c0394e03a105c029100246011f01941f01604102f1),
([w0,w152,w1,w6,w154,w3,w4],0x102a2c03e201a194c002a384b018a01fe101e1fe10191fe10381fe1039101d3a01fe02f100218a01d41f01941f01604102f1),
([w0,w1,w2,w3,w437,w4,w150],0x10394b01aa01aa03a1a4902a2c03d02d7a018203c1c01a2b01973d074e01aa3d01d503871aa01946023d07f1f4b01d1aa01846045),
([w0,w152,w419,w3,w4,w150],0x103d1b01e1a4b194c03d20138013c012b00128015013c0140123d011f0118015),
([w0,w152,w438,w2,w3,w4,w150],0x103e1b201c194c02a2c02d1018202b10193f2e02c1c003c10074e01d503c280510191c0261f01d61f0181011f051),
([w0,w152,w439,w2,w3,w4,w150],0x103e3d301e1a194c02a3d4b02d1018101a2b0194c3f7e001e1a2e1c0181007101d503c10710196301601d63018103d051),
([w0,w152,w439,w2,w3,w150],0x101e1a4b194c0138012b01b2194c2bc302c1e1a4b1e8013c0017013c01701193011d30118016015),
([w0,w152,w338,w2,w3,w156,w4,w150],0x103e0001e1a02a02a02d01802d01a01901b301b96a01d03c0070701d03c001901b6066a01d018005),
([w152,w440,w2,w3,w4,w150],0x103d1b01e1a1c194c03d20138013c012b014016011f01180017017013c015),
([w441,w152,w2,w3,w4,w150],0x103e5e1b201e1a1cc194c02a2c1e9013013c011a300128015013c014016011f01460146),
([w0,w2,w339,w3,w340,w4,w150],0x103e1b201a818f04e4907a1a4902c1a1a8001a8071011a830510291db023c10281a801a1a80019460246011f01d1a80510146),
([w0,w152,w5,w339,w3,w4,w150],0x103e1b201cc1a4c02c1a18e012e011c302b10194c3c1ae01b3c23d00004e281011a1a8003c49019460246011f01430160146),
([w0,w152,w154,w339,w3,w4,w150],0x105e1b201cc1e1a02a2c02d1011c3014b30023c3d01a3c1ae0004e28101d281db003c28014024601d41f013830140146),
([w0,w152,w154,w339,w3,w4],0x102a2c1fd01301303e25e01a5b194c0012f012900128016011f01383014012f),
([w0,w152,w2,w442,w3,w4,w150],0x103e1b204b194c02c18e4b0194c3f2e02c1c0014b3023c2b02b1012b004e2810510149303c28019460246011f011f0146051),
([w0,w152,w2,w442,w4,w150],0x103e5e1b201e1a4b194c02a2c18e4b013013c012b00128011a3013c014016011f0146015),
([w0,w152,w2,w443,w3,w4,w150],0x103e1c01e1a194c02a1c03e1c002a1c011c3018101a1c03d007101d728012803c280194601601d41f01601810146),
([w0,w152,w2,w443,w3,w150],0x101e1a1c194c03e1c1b202a2c1c013011a3013c00170128013c014011f01601180146),
([w444,w0,w152,w2,w3,w4,w150],0x103e1b202e4c4b02a2c02d1018201a2b0074e01d503c280194b024801d2e01810510193f5e023d1c0101810510),
([w0,w152,w445,w2,w3,w4,w150],0x103e1b202e4c1c02c1a2e011c3021c01a2b01c194c021c0100074e01d50281011c301946024601d2e0146016051),
([w0,w152,w154,w2,w3,w340,w4],0x104e1fd02c1a5c0021fd015c301a5c03e205c19d01a5c00394e001029105c0246011f01d5c0138601941f03a1),
([w0,w152,w2,w155,w340,w4,w150],0x107e29f02e1e04e7e002c1a3d002d1cc018202b1c02d1a0074e002e03c4904b46024602e1f4b01d46018460546),
([w0,w152,w2,w3,w446,w4,w150],0x103e7e03e3f5e002e4c7e02a2e03d02d1fd0181e90181c01a2b0074e073d01d503c490194603d630466a1c01d2e01846053d),
([w152,w447,w2,w3,w4,w150],0x103d1b01e1a7e194c03d20138013c012b014016011f01180017017013c0146),
([w0,w152,w448,w3,w4,w150],0x103d1b01e1a1c194c03d20138013c012b0017017013c014016011f01180146),
([w0,w152,w2,w449,w4,w150],0x103d1b02e1e02e1a0138013c012b0017017013c014016011f0118015),
([w450,w0,w152,w2,w3,w4,w150],0x103e4b01e1a194c02a2c02d1018201a2b0074e01d503c280194b023d01d4b018105104b194c0101d4b01810510),
([w450,w152,w2,w3,w4,w150],0x103d19301e1a1c194c03d202d11c303d201a2b1c003d703d703d280464b194c03d201d4b41f018164803d7),
([w0,w152,w451,w2,w3,w4,w150],0x103e1c01e1a194c02a2c011c3018201a1c03e1c0101a1c00074e01d503c28028101946023d01d41f0181016051),
([w0,w152,w154,w2,w3,w4,w341],0x1001d1c02a2c0118a30218a01a1c03e19d18a03e201a194c000101d3a02f1018c0118a30218a01d41f0138601941f02f1),
([w0,w152,w2,w452,w3,w4,w150],0x103e1c01c194c02a2c03e3f2e02c3d002d1c018202b1c03c1c0074e01d5053d03c2801946023d01d41f04b41f01846053d),
([w0,w152,w2,w3,w156,w341,w150],0x103e1b3f00029f1c01d1c02a2c02d1c03c1c02d201a2b00074e029f503c280194603d4b30241f01d41f01846053d),
([w0,w152,w2,w239,w3,w4,w150],0x103e1b204b1a4c02c1a18e0194c7c3f04e1e901014b3023c2b01a2b012b004e11c01d11a8003c101946024601d41f011f01460146),
([w0,w5,w2,w239,w3,w4,w150],0x103e1b207a1c02c1c0294c72e074e05490291c021c01a2b028490291c01c1b200001946024601db41f0541f01db4601c461),
([w0,w2,w239,w3,w4,w150],0x103e1c1b207a1c1a302c1c1a30294c4b77c074e4905491a30291c3c3021c3c2b01a2b1c0283c2b11c0194b4602461301d1a81f4b054b41f04613c2b),
([w0,w152,w173,w2,w3,w4,w150],0x103e1c01c1a4c02a2c01c193018201a2b03e1c0000074e01d503c2804b7301946024601d41f0184601c160546),
([w0,w152,w174,w2,w3,w4,w150],0x10681b1c0684c02c1e1a02d1c021c01a2b001c1b3d000074e051e1a0281ae01c7c706841ae024601ae1f1e01ae38601c140546),
([w0,w152,w5,w6,w3,w4,w150],0x103e1c01c1a4c02c1a18e03e1c002b1a18c01c194c0181c003c2e2b3d00721051a10281e903c1c019460246041f1a30462b3018460546),
([w0,w152,w5,w154,w2,w3,w4],0x102c1a18c021c0103e201a194c001c1b20001c194c0394e03a10291028102910246011f014601941f01602f1),
([w0,w152,w5,w154,w3,w4,w150],0x10681b1c0681c302c1c0021c01a2b02d1c01c1b200680074e051a10282b2e01c384b306842d80246041f2ce041f2b7e01c3860546),
([w0,w152,w5,w154,w3,w4],0x102c1c1a303e21c01a2b1c01b21c3830038191c4c3f0394e11c03a11a5c02812e1cc02911db3024613041f15b30195b41f0386411c302f146),
([w0,w152,w5,w2,w4,w12,w150],0x102e1c303e1b2c0018c1c301a2e018e2c01e192a4c002a1b2c0002e10718e02818e018e1c30194602e19c3018e2c018c61eb01e642a0518e),
([w0,w152,w5,w2,w155,w4,w150],0x10681b1c002c1a18e0681c3021c01a2b0684c01c1b206800074e051a10281cc01c1e4b306842b90246041a65e0462b1dc01c1e60546),
([w99,w152,w2,w3,w4,w150],0x103e2c81b1c02e1e02e1a0138013c012b0017017013c014016011f0118015),
([w0,w152,w2,w3,w343,w4,w150],0x103e1c03e1c002e1e02a2c02a2e02d10182018101a2b007107101d503c28019460218c01601d2e0181051),
([w0,w152,w2,w3,w344,w4,w150],0x1029b1b1c0021c029b1e2e02a2c029b02d10182029b01a2b0074e02e01d503c28029b41024601401d2e0181051),
([w0,w152,w2,w3,w344,w4],0x103e21c02e1a02e1e013c0138012b01702e017013c016014011f0118012f),
([w0,w152,w2,w453,w3,w4,w150],0x103e5e01e1a194c02a2c03e7c3f0101d4b015e3018201a1e903d004e3d01d49003c2801946023d01d41f0118c301810146),
([w0,w152,w176,w2,w3,w4,w150],0x103e6c06c1e1c02a2c02d1c018201a1c0002a1c00071b201d503c280287c10196c024601d41f0184604841f0546),
([w0,w152,w6,w154,w2,w3,w4],0x102a2c0101a1c03e201a194c0002a1c003e1c039101d3a0291018c02f10218c01d41f014601941f01602f1),
([w0,w152,w6,w154,w3,w4,w150],0x106c1c306c1e1c02a2c0018201a1c02d1c002a1c06c0072101d503c280285e06c448024601d41f01841f0483860546),
([w0,w152,w6,w154,w3,w4],0x102a2c1c03e21c01a1c194c002a1c38303e1c383f0391218a01d3a11fd03c285e02f118c30218a64d01d41f130194d41f038618c4d302f146),
([w0,w152,w6,w2,w3,w156,w150],0x1006c1e1c02a2c06c1c3018201a1c03e6c06c02a1c00072101d503c280285e0196c0241f01d41f018460481b60546),
([w0,w152,w2,w347,w3,w4,w150],0x103e1b201c1a4c02c3d01c194c03d2002d1018201a2b02b10074e051071028101946023d011f0160181051),
([w0,w152,w2,w3,w4,w348,w150],0x1001ac1b3d01ac01ac1e1c01a1c02a1b202d101ac018201a2b0071074e01d5028101ac41014023d01d41f0181051),
([w0,w152,w2,w3,w4,w348],0x103d1b01a1c194c03d201380118012b017013901290129014016011f0118015),
([w0,w152,w154,w2,w155,w3,w4],0x102c1c02c1c0021c01c1e302d1c021c01c1e2e01c4c10074e03a1cc0519d102f1cc0284c2e024601e1f4304615e038642cc044c1f7e02f46),
([w0,w152,w154,w2,w3,w156,w4],0x1002a1c02a1c01c1b302d1c01a1c03e1c01c19101a1c00391b1c0719d101d50295e028191b90481b6041f4d01d41f04838601941f0546),
([w160,w0,w152,w154,w2,w3,w4],0x102a2c024d01a5b03e201a194d00394e01d3a02910281024601d5b013860102f1024d01a5c1c000119d4d0),
([w0,w152,w154,w2,w454,w3,w4],0x102a2c01b21c01cc1e1a025e01a1cc01025e01a2e1ae0004e28101d285c00281019d024601d41f014013860140146),
([w0,w152,w174,w154,w2,w3,w4],0x102c1e1a021c01a1c021c01a5c001c1b30000394e03a1e1a0294d0281ae01c19d29024604d1f1e04d38604d44c01c1402f46),
([w0,w152,w154,w2,w3,w350,w4],0x1021c02a2c0021c05c3f01a5c03e2001a5c00394e03a15c01d3a0295b05c024605c5b301d5c05b38601941f02f46),
([w0,w152,w176,w154,w2,w3,w4],0x102a2c021c01a1c03e201a1c0002a1c000391b201d3a0295e0285e02819d1024601d41f04d38601941f04d41f02f46),
([w0,w152,w154,w2,w3,w4,w351],0x1001a1c02a218a018a3f0218a01a1c003e201a3e4c003918a0394e01d3a02918a018c018a64d0218a01d41f018c64d044c3e1f02f18a),
([w0,w152,w154,w2,w8,w3,w4],0x102a2c00021c01a1c01c38303e201a194c03e1c00394e01d3a0391e90291fd028192e024601d41f01c1604838601941f02f46),
([w0,w152,w154,w2,w3,w4,w12],0x10002a2c05c18c3018a2c05c18c305c1c303e1b18a05c1e005c103918a03a18a02918a05c05c5b3018a2c05c2a018c61eb01941f02f18a),
([w0,w152,w2,w3,w437,w4,w150],0x103e4b03e7c3f04e3d04b1a4c02a2c03d02d1e9018203c1c01a2b0074e001d503c4901946023d04b41f01d41f01846053d),
([w0,w152,w2,w180,w3,w4,w150],0x103e6d06d4c02a2c00002d1c018201a2b02d1c0074e01d5077c103c280196d024601d41f01c14018460546),
([w0,w152,w2,w8,w155,w4,w150],0x106d1c3002a2c06d4c006d02d1c018202d1a0181c0074e01d5074b03c2806d44b024601d4601c1e6018460546),
([w0,w152,w2,w8,w3,w156,w150],0x1006d1c302a2c03e6d06d002d1c02d201a2b0181c0074e01d5074b03c280196d0241f01d41f01c1b6018460546),
([w111,w0,w152,w2,w3,w4,w150],0x103e1b202e1e02a2c02d5b018202b19c0073d01d503c2801919c023d01d2e01819c053d01919c03d202e1d01848053d0),
([w111,w152,w2,w3,w4,w150],0x103d1b02e1e02e1d02d18c1c303d202e2b3003d702e1e03d280191bc419c03d202e1d01818c619c03d7),
([w0,w455,w2,w3,w4,w150],0x103d1b02e1e02e1d0138013c012b0017017013c014016011f0118015),
([w0,w152,w16,w2,w3,w4,w150],0x103e1b202e1e02a2c018c1c3023d01a2e018c1c303d202e1a00073d053d0283d0283d01946023d02e2a018c648018c648053d),
([w0,w152,w16,w3,w4,w150],0x103d1b02e1e02e1a02d18c1c303d202e1a003d702e1e03d280191c844803d202e2a01818c64803d7),
([w0,w152,w2,w3,w4,w358,w150],0x1001981b3d019801981e2e019802a2c02d1c02d1c0181b2c02b1c002e073d053d03c28019841e804619c03d2c02e2a01846053d),
([w0,w152,w2,w3,w4,w358],0x103d1b02e1e02e2a02d18c1c303d2c02e2b302e03d702e1e03d280191e84603d2c02e2a01818c61eb03d7),
([w0,w152,w2,w155,w3,w156,w4],0x1001c1b301c1e2e03e1c0192e4c3d00181c02d1c02b1c02d1c071b1c074c2e057e05191b903c2801b6429807e4c401e1f4301946018460546),
([w158,w1,w2,w93,w3,w4,w150],0x10391b203a1c02c1c02f1c0261f011f0291c018201a2b016180197101b701d5051028102942bd01c1b2000041c),
([w158,w0,w2,w95,w3,w4,w150],0x10391b203a1c02c1a5d04c1c074e055d0291c023c2b01a2b0285d0191c0261f01d5d055d05d1f2b0291c01c1b20000),
([w0,w1,w173,w2,w93,w3,w4,w150],0x103903a02c02f0201a3b02901801a0187903e00000190701d05028076a0190201d0018041c04),
([w0,w1,w5,w6,w93,w3,w4,w150],0x103903a02c02f0201a5903e002b02b79029018000185a019070505028072ba0190202de002cb01804),
([w0,w1,w5,w2,w456,w3,w4,w150],0x101b2f03a02c00201a4902f0201a05b07a01b2005b007101b0505028076a02f02028d041043041c04),
([w0,w1,w5,w2,w93,w155,w4,w150],0x101b2f002c02f0201a1a902f0201a02b2e07a01b201e10004c01b050502801e02f02041a002dc01c04),
([w0,w173,w2,w95,w3,w4,w150],0x10391c03a1c02c1a7904c1c074e05790291c023c2b01a2b0287903e1c000001946024601d7905790463c2b01c6a6),
([w0,w2,w95,w3,w4,w97,w150],0x10291c0391b1d8003a1e1a01b81a01b81a04c1c071b8071b801d8029382b01b801d81b301a2b0281b80194601d864a01d864d01b81f4d051b801d864d),
([w0,w174,w2,w95,w3,w4,w150],0x10391b203a1e1a02c1e1a04c1c074e055c029382b021c01a2b0285c001c1b300002f46024605c1f4d055c04d38601c6a4),
([w0,w2,w95,w3,w4,w150,w342],0x1001c91c303e1c901c918f07a1c902c1a1a801c91a8301c91a83074e051a801a80293c1c9023c2b01a2b0281a804b4301946024601d1a8051a80463c2b),
([w0,w5,w6,w95,w3,w4,w150],0x10391c03a1c02c1a7904c1c0779057903e1c002b1a79028790291c01c3c3000790194602460791f305790462b30463c2ba),
([w0,w5,w154,w95,w3,w4,w150],0x10391b203a1c02c1a5c05c1c3074e055c0021c01a2b0285c029381c901c1b20005c02f46024605c1f5b055c041f2b4a01c386),
([w0,w5,w2,w457,w3,w4,w150],0x101c1b202e4c1c02c1a2e0074e051cc01c4c3021c02e0281cc01c4c301c1b2001c74b3004619e024602e1f305460462b301c466a),
([w0,w5,w2,w95,w155,w4,w150],0x101c1b2f002c1a1d804c1c074e052e02f1c021c01a2b0282e07a1e1c901c1b201c1e18f0002f4602460491a4052e0462b1dc01c1e6),
([w0,w1,w173,w2,w3,w97,w150],0x10291c03a1c02c3b0291c023b01a2b03e1b2e90000191c074e051a2a028183b01b1c01946023b042a1a1f0183b01c1b6045),
([w0,w173,w2,w458,w3,w4,w150],0x10391c03a1c02a2c0191c074e01d50291c018201a2b03c2803e1c000001946024601d7905790184601c6a6),
([w0,w1,w245,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29018201a2b00000191c01b701e50382801c7c701946024601d41f0184601c4f4045),
([w0,w1,w173,w154,w3,w4,w150],0x10391c03a1c02a2c0018201a2b02d7a0001c383f04b293074e01d503c280381c02f46024601d41f01841f01c386045),
([w0,w1,w173,w2,w155,w4,w150],0x101c2f3002a2c02f1c018201a2b07a1e3f001e3f1a3b004c1c074e01d503c2801e1c02f46024601d460184601c1e6045),
([w0,w1,w173,w2,w3,w156,w150],0x1001c29302a2c0291c018201a2b03e1b3f01c1b3f000191c074e01d503c2801b1c019460241f01d41f0184601c1b6045),
([w0,w1,w5,w6,w3,w97,w150],0x10291c03a1c02c3b03e1b2b002b3b0291c0003b2b0191c0721051a18e01b2801c72a8301946023b029941f03b629901846045),
([w1,w5,w2,w252,w3,w4,w150],0x10391b203a1c02c1c02f460246011f0291c021c0101460291c01c1b2001600197101b70510450281016a1c),
([w0,w1,w5,w2,w3,w254,w150],0x10391b203a1c02c3b0291c023b03b0291c03b20003e1c01b7051a18e0282b2a901c72a9302f46023b05b41f03b65b01c465f045),
([w1,w174,w2,w252,w3,w4,w150],0x10391b203a1e1a02c1e1a02f46024604d1f1e02d29021c01a2b04d386001c1b300004c1c01b701e50450382801c6a7),
([w0,w174,w2,w459,w3,w4,w150],0x10391b203a1e1a02c1e1a04c1c01b701e502d29021c01a2b03828001c1b300002f46024605c1f4d04504d38601c6a4),
([w0,w1,w174,w2,w3,w254,w150],0x10391b203a1e1a02c1e1a02d29021c01a2b000004c1c01b701e50382801c72a9302f46024604d1f1e04d38601c45f3045),
([w0,w1,w174,w6,w3,w4,w150],0x10391c03a1e1a02c1e1a02d2f002b1e1a00181c001c385804c1c074901e50382803c1c02f46024604d1f1e04d3860181c045),
([w460,w1,w5,w2,w3,w4,w150],0x103e6803a6802c1c02968021c01a2b0296801c1b2000196801b7055b0282b1f901c71f9301968024605b41f05b4605b46045),
([w0,w461,w5,w2,w3,w4,w150],0x103e6807a6802c1a18e02968021c010296801c1b2000196801b70510281011c3019680246011f0146016045),
([w0,w1,w5,w2,w3,w462,w150],0x103e6807a6802c1c02968021c01a2b0296801c1b2000196801b7051db0282b1ee01c71ee301968024601db41f01db4601db46045),
([w0,w1,w173,w2,w3,w4,w150],0x10391c03a1c02a2c0291c018201a2b03e1c0000191c074e01d503c28079701946023b01d790183b01c4f6045),
([w159,w0,w1,w5,w6,w3,w4,w150],0x103903a02c03e001a3b029018003c3b019070502803c0190201a303b0180502f001a79003c7907790),
([w0,w1,w5,w176,w3,w4,w150],0x10391b203a1c02c1a3b0002b1c02d290181b2001c382e0191c01b7051a5e0282b18f0381c01946024604a41f04a41f01846045),
([w0,w1,w5,w6,w155,w4,w150],0x101c2f3002c1a18e02f1c002b1a3b07a1e3c0181c01e3c1a5901e3c2b2e04c1c0749051a10282b2e01e1c02f4602460491a40462b301846045),
([w0,w1,w5,w6,w3,w156,w150],0x1001c29302c1c03e1b2b01b2b25902b1a3b0291c0181c001b3c2b580191c0721051a5e01b2803c1c019460241f041f1a301b64301846045),
([w0,w1,w174,w2,w3,w4,w150],0x10396803a6802c1e1a02d29021c01a2b001c1b580004c6801b701e50382805c702f68024605c1f4d01a964d01c4f4045),
([w0,w1,w5,w154,w4,w12,w150],0x105c1c30391b2c0001a5c03b1b02d29002a1b2c05c05c1c305c1a301b70285c01e75c02f4605c5b303b2c041f2b4a01e642a045),
([w0,w1,w5,w154,w155,w4,w150],0x10681b1c002c1a3b0021c01a2b02d7a01c1b20680680681cc301b7051a10282b2e01e1c02f680246041a65e041f2b7e01c1e6045),
([w111,w0,w1,w5,w2,w4,w150],0x10391b20295b023b0291e1d02a1b2001919c01b70282e01e72e01919c023b03b5b301d5b052e01919c03b201a5b05b1e1a052e0),
([w111,w1,w5,w2,w4,w150],0x103b1b03b29303b20291c1e1d03b2002e19302e702e702e701919c41a03b203b1a301e1a5b41d02e28),
([w0,w15,w5,w2,w4,w150],0x103b1b01293012c3b0291c1e1d03b2c0011a017011a012e0140160146016014),
([w0,w1,w5,w2,w4,w358,w150],0x1003b1b03b1b03b1c301a1c03b1b2c01c1e2a01c1e2a02a1b2c002e1c302e11c01b70282e01e72e01c461dd041a619c03b2c03b61dc01e642a045),
([w0,w1,w5,w2,w4,w358],0x103b1b03b29303b1b2c0291c1e2a03b2c002e19302e702e702e70191dd4603b2c03b6301e61ff42a02e28),
([w0,w1,w5,w2,w155,w359,w4,w150],0x101b2f02f02002c002f0202b301a07a01b201e6801e1ab004c01b050502801e02f020049062b01e605),
([w0,w1,w5,w2,w155,w156,w4],0x100391c0292e2f3b01c1b302f1c0292b01c1b307a1c0291e3f001b7074c01950282b6e01e1c01b64302f41f019460462b1fb01c1e6045),
([w0,w1,w2,w3,w4,w258,w150],0x1029583f0391b2e901c1b3f07a1c01a2a595a02a1c02d2901c2d2e0181c01a2b0191c077c101b7051a2a0282d2ff019460465b0481b6042a1a1f01846045),
([w369,w0,w1,w5,w2,w3,w4,w150],0x103903a02c02f0201a07a02580001907050280728c0190201a302b305f1c0502f0201a302b305f1c050),
([w369,w1,w5,w2,w3,w4,w150],0x10396803a6802c3b02f68023b03b07a6803b20001968074e051a18e0282b1da01c28c702f68023b041f1a303b6301c465f045),
([w0,w370,w5,w2,w3,w4,w150],0x10396803a6802c3b02f68023b0107a6803b20003e68074e0510281011c301968023b011f0146016045),
([w0,w1,w463,w2,w3,w4,w150],0x10396803a6802c3b02968023b01a2b07a6803b20003e68074e051a18e0282b1de01c7c702f68023b041f1a303b6301c4f6045),
([w0,w1,w5,w371,w3,w4,w150],0x10396803a6802c3b02f68023b01a2b0296803b2006803e68074e051a18e0282b18f01c29a702f68023b041f1a303b6301c465f045),
([w0,w1,w5,w2,w372,w4,w150],0x10396803a6802c3b02f68023b01a2b07a6803b2068003e68074e051a10282b1aa01c28e702f68023b041f1a303b6301c465f045),
([w409,w99,w1,w2,w3,w4,w150],0x103924a03a1e1a02a2c02d29018201a2b0197107101e5038280197b0101d7801810510392c84a00781a01810710),
([w424,w99,w1,w2,w3,w4,w150],0x103e1b203a1e1a02a2c02d2f018201a2b0197101b701e50382801027b01d18901810450024a01d18902d10510),
([w99,w1,w2,w3,w156,w4,w150],0x103b0006e1e02a6e02a6e02d290183b02d3b01a2b0191c01b7076e01e5038280194603b64a04a41f01d6e0183b045),
([w0,w1,w2,w3,w464,w4,w150],0x10391b20003a1e1a02a2c02a6e02d29018202d3b01a2b0191c01b7076e01e50382801946023b04a41f01d6e0183b045),
([w0,w1,w2,w3,w343,w156,w150],0x100391b3f06e06e1e02a2c02a6e02d2902d20183b01a2b0191c076e01b701e503828019460241f03b64a01d6e0183b045),
([w0,w1,w2,w3,w344,w156,w4],0x100391b3b06e02a6e02a3a06e1e0183b02d2f02d2901a2b01b7076e0192801e50382803b64a02f41f0194601d6e0183b045),
([w0,w1,w176,w2,w3,w4,w150],0x10396c03a6c02a2c02d29018201a1c0002a1c00196c01b701e5038280287c10196c023b01d41f0183b04a41f045),
([w0,w1,w6,w154,w3,w156,w150],0x1006c1e1c02a2c0018201a1c02d296c06c02a1c06c06c5e3072101e503c2801b2806c4480241f01d41f01841f0481b6045),
([w0,w1,w6,w2,w155,w3,w156],0x103a1c02c295800182f01c1e30291c02f1b3f01c1b303e1c0074c01e5019503c2801b2802f41f01e1f42cf019460184601b643045),
([w362,w1,w6,w2,w3,w4,w150],0x10396c03a6c02a2c0296c018201a7903e6c002a7900196c077901d503c28028790196c024601d790184604846045),
([w0,w363,w6,w2,w3,w4,w150],0x10396c03a6c02a2c0296c0101a7903e6c002a7900196c07101d503c2802810196c023d01d790181016045),
([w0,w1,w465,w2,w3,w4,w150],0x10396c03a6c02a2c0296c018201a7903e6c002a7900196c077901d503c28028790196c024601d790184604846045),
([w0,w1,w6,w364,w3,w4,w150],0x10396c03a6c02a2c0296c018201a7903e6c002a7906c0196c077901d503c28028790196c024601d790184604846045),
([w0,w1,w6,w2,w3,w365,w150],0x10396c03a6c02a2c0296c018201a7903e6c06c02a7900196c077901d503c28028790196c024601d790184604846045),
([w0,w1,w2,w466,w3,w4,w150],0x10391b203a1e1a02c7d007d1b002d29018201a2b02d1a904c1c01b701e5077c10382802f46027d04d1f1e01c4f40181a9045),
([w0,w1,w2,w347,w155,w4,w150],0x107d1b002c7d03a1e3f07d201a902d2f018202d1a02b1a904c1c01b7051a101e70382802f46027d0491a401c1e60181a9045),
([w0,w1,w2,w155,w3,w4,w348],0x107d1b03a1c07d201a90391b7d002d2f018202b1a902d29074c01b701e5052910382802f41f027d01ad1e1f0492940181a9045),
([w362,w1,w2,w3,w4,w53,w150],0x10291ac0391ac003a1ac01a1b802a1b802d290018201a2b0191ac071b801b701d5038280191ac028864b027f01d1b8018288045),
([w0,w1,w364,w3,w4,w53,w150],0x10291ac0391ac003a1ac01a1b802a1b801cb0018201cb0191ac071b801b701d5038280191ac01cb64b027f01d1b801846045),
([w0,w1,w2,w3,w365,w53,w150],0x10291ac0391ac003a1ac01a1b802a1b802d290018201a2b0191ac071b801b701d5038280191ac028b64b027f01d1b801828b045),
([w0,w1,w2,w3,w4,w467,w150],0x101cb0391ac01ac03a1ac01cb02a1b802d2901ac018201a2b0191ac071b801b701d5038280191ac07f64b027f01d1b80181cb045),
([w160,w1,w2,w349,w3,w4,w150],0x10391b203a29e02a2c02f460246015b302d29018201a5b013860197101b701e50428038280024d01a1f5a00016a4d),
([w0,w1,w154,w2,w468,w4,w150],0x10391b203a1e1a02a1b201024d01a5b0024d01a5a4d001701b701e503828028102f48024d01d1f101383014d3051),
([w1,w440,w154,w2,w3,w4,w150],0x10391b203a1e1a02a2c01021c01a1c0021c01a1c002f46024601d41f0138601401701b701e5038280281045),
([w1,w154,w2,w252,w3,w4,w150],0x10391b203a1e1a02c1e1a02f460246011f01021c01a1c013860021c01a1c014001701b701e5045038280281),
([w0,w1,w154,w2,w3,w254,w150],0x10391b203a1e1a02c3b03b023b01a1c0023b01a1c001c2918a301b701e5038280282a93d02f46023b01e2a41f03b64d04d41f045),
([w469,w1,w154,w2,w3,w4,w150],0x10391b203a1c02a2c02d29021c01a5c0021c01a5c005c1c301b701d5038280285c03a46024601d5c05b386041f5a4a045),
([w0,w1,w2,w3,w470,w4,w150],0x10391c039593f027f03a1c02a2c01a7f02d29018207f3f01a2b03e1c074e077c101d50382802f46027f07f64b01d7f01846045),
([w111,w1,w154,w2,w3,w4,w150],0x10391b203a1e1d02a2c03b023b05c3b30023b05c1e005c1c301b701e5038280285c02f4603b205c1d03b65b041f5a4a045),
([w0,w15,w154,w2,w3,w4,w150],0x10391b2c03a1e1d02a2c01012c3b015c3003b1b05c1e001701b701e503828028102f4601601d5c01386014045),
([w0,w1,w471,w2,w3,w4,w150],0x10391b203a1e1a02a2c02d29023b01a5c003b1b05c1e005c1c301b701e5038280285c02f46023b05c2a03b64d041f4f4a045),
([w0,w1,w16,w154,w3,w4,w150],0x10391b203a1e1a02a2c0023b01a5c02d2903b1b205c1a05c05c1c301b701e50285c0382802f46023b05c2a041f5a4a03b64d045),
([w0,w1,w154,w2,w3,w4,w358],0x10391b2c03a1e2a02a2c02d2903b1b2c05c3b305c03b1b05c1e005c11c01b701e5038280285c02f4603b2c05c2a03b61ff041f5a4a045),
([w395,w352,w1,w2,w3,w4,w150],0x103e6b03a6b02a2c02d29018202b10196b01b701d503c280196b021f30101810510196b01b23b1c001810510),
([w411,w352,w1,w2,w3,w4,w150],0x103e6903a6902a2c02d29018201a2b0196907101e503c28019690101d63018105102f69001e1a1f91c01810710),
([w352,w1,w2,w8,w3,w4,w150],0x103e6d03a6d03b03e6d0002d29018201a2b0183b0196d074e01d507118f03c280196d023b01d41f01c160183b045),
([w0,w353,w2,w8,w3,w4,w150],0x103e6d07a6d03d03e6d0002d29018201a2b0183b0196d074e01d5073d03c280196d023d01d41f01c160183b045),
([w0,w1,w2,w472,w3,w4,w150],0x10396d03a6d02a2c03e6d0002d29018201a2b0183b0196d074e01d5077c103c280196d023b01d41f01c4f60183b045),
([w0,w1,w2,w8,w354,w4,w150],0x103e6d07a6d02a2c03e6d006d02d29018201a2b0183b0196d074e01d507118f03c280196d023b01d41f01c160183b045),
([w0,w1,w2,w8,w3,w355,w150],0x103e6d07a6d02a2c0396d06d002d29018201a2b0183b0196d074e01d507118f03c280196d023b01d41f01c160183b045),
([w395,w0,w1,w2,w354,w4,w150],0x103e6b07a6b02a2c02d29018202b10196b01b701d503c280196b021f30101810510196b01b23b1c001810510),
([w0,w1,w2,w472,w354,w4,w150],0x103e6d07a6d03b03e6d0002d29018201a2b0183b0196d074e01d507118f03c280196d023b01d41f01c160183b045),
([w411,w0,w1,w2,w3,w355,w150],0x103e6907a6902a2c02d29018201a2b0196907101e503c28019690101d63018105102f69001e1a1ee1c01810710),
([w0,w1,w2,w472,w3,w355,w150],0x103e6d07a6d03b03e6d0002d29018201a2b0183b0196d074e01d507118f03c280196d023b01d41f01c160183b045),
([w161,w1,w2,w3,w109,w4,w150],0x10391c0191c027f03a1c02a2c01d7f02d29018201861f01a2b0191c074e0561f01d50382803942d90000181c047),
([w1,w2,w8,w3,w275,w4,w150],0x10391c01946024603a1c02a2c01d41f0391c001bd6002d2901820184601a2b0181c0191c074e04501d5076a103828),
([w1,w2,w180,w3,w275,w4,w150],0x10391b201946024603a1e1a02a2c01d41f000002d2901820184601a2b02d1c0191c01b704501e5076a103828),
([w473,w1,w2,w8,w3,w4,w150],0x10396d03a6d02a2c0396d0002d2f018201a2b0181c0196d074e01d5071da1c0382803a6d027f01d7f07f61c01846045),
([w0,w474,w2,w8,w3,w4,w150],0x10396d03a6d03d0396d0002d7a018201a2b0181c03e6d074e01d5073d038280196d023d01d7f07f61c01846045),
([w0,w1,w475,w8,w3,w4,w150],0x10396d03a6d02a2c0396d0002d7a018201a2b0181c03e6d074e01d5071de1c0382802f6d027f01d7f07f61c01846045),
([w0,w1,w2,w180,w3,w4,w150],0x10396d03a6d02a2c00002d29018201a2b02d1c0196d01b701e5076e038280196d027d01d6e01c4f401846045),
([w0,w1,w2,w8,w155,w3,w156],0x103a1c06e006e00391b3f02d2f02b1c02d290181c074c056e019501b70382802f41f06e1f4b0194601c1b601846045),
([w0,w1,w2,w8,w155,w156,w4],0x100391c07d003a1e3f07d0181c02d2f02d290181c0749074c019501e70382807d64a02f41f0194601c1e601846045),
([w0,w1,w2,w8,w155,w156,w150],0x10002a2c029f1c06d06d02d1c02d202d1a0181c06d4b3074e01d501b70382806d44b0241f01d4601c1b601846045),
([w0,w1,w2,w8,w155,w156],0x102a2c1c03a1c1b3f0391c1b3f02d2f1c02d291c0181c1b3074c4a01954901b76e1c038286e1c02f4a41f0194b4601b64b4301848460456e49),
([w377,w111,w1,w2,w3,w4,w150],0x10391b203a1e1d02a2c0295b018205d3b301919c01b701e503c2801919c03b205d1d03b055d0291bc4a03b205d1d005d70),
([w427,w111,w1,w2,w3,w4,w150],0x103e1b203a1e1d02a2c02d2f018202b19c01919c01b701e5038280191bc0199201891d01819c045001991b01891e02d3b4a051890),
([w111,w1,w2,w3,w4,w150,w476],0x1001bc5f30391bc01bc5a303a1bc02a2c01bc1c302d29018202b1c01bc3d0191bc01b701e50382800191bc05a605a1e1d01861f0561f),
([w377,w0,w1,w16,w3,w4,w150],0x10391b203a1e1a02a2c0294d0183b05d1a0194801b701e503c2801948023b05d2a03b055d0291c84a03b205d1a005d70),
([w0,w1,w471,w16,w3,w4,w150],0x10391b203a1e1a02a2c03b03b1b205c1a003b1b05c1e005c1c301b701e5038280285c02f46023b05c2a03b64d041f5a4a045),
([w0,w455,w2,w3,w4,w358,w150],0x1003d1b03d1b02e1e02e1e02a2c02d1c02d1c0181b2c02b1c00073d053d03c2801e84601e84603d2c02e2a01846053d),
([w427,w0,w1,w2,w3,w4,w358],0x103e1b2c03a1e2a02a2c02d2f0181b2c02b1dd0191e801b701e5038280191c01992c01892a0181dd045001991b01891e02d3b4a051890),
([w0,w1,w2,w3,w4,w358,w477],0x1005a5f30391b2c05a1e303a1e2a02a2c05a1c302d290181b2c02b1c05a3d0191c01b701e50382800191c05a605a1e2a01861f0561f),
([w0,w455,w2,w3,w4,w358],0x103d1b02e1e02e2a02d18c1c303d2c02e2b3003d702e1e03d280191e84603d2c02e2a01818c61eb03d7),
([w0,w1,w471,w2,w3,w4,w358],0x10391b2c03a1e2a02a2c03b03b1b2c05c3b3003b1b05c1e005c1c301b701e5038280285c02f4603b2c05c2a03b61ff041f5a4a045),
([w0,w1,w2,w155,w3,w211,w150],0x107d1b03a2ab02c7d002c7d002d2f018202b4902d4904c4b01b7d01e5052af3d0382802f41f027d04b1e1f04945f301849045),
([w162,w1,w2,w3,w359,w4,w150],0x101b2f19202f41f024903a1e1d02c1e1d018b1f02d2f0182018b49302b490194b01b704501e50382800491b30002d610561),
([w0,w1,w478,w2,w155,w3,w4,w150],0x101b2f03a02c002c002f0201e304d02f0201e1c01a91004c01b01e05028072e02f0201df06490618b0618b05),
([w0,w1,w478,w155,w3,w4,w150],0x101b2f24a03a1bf02c1e4b002c5f4b002d2f018202b1e302d4d04c4b01b701e5056a10381e802f4b02618b018b4b3018b493018618b05649),
([w1,w2,w252,w155,w3,w4,w150],0x101c1b2f03a2bd02c1c002c1c002f460246018b1f018b402d2f018202b1c02d1c018b604c1c01b701e5056a104503828),
([w0,w1,w2,w155,w3,w254,w150],0x107d1b03a2e902c7d002c7d002d2f027d02b1c02d1c04c1c01b701e5052a93d0382802f46027d01ad1e1f049465f01846045),
([w479,w1,w2,w155,w3,w4,w150],0x101c1b2f03a2c802c1c002c1c002d2f018202b1a902d1a904c1c01b701e505118f03c2802f46024604b1e1f049140181a9045),
([w1,w2,w155,w3,w275,w4,w150],0x101c1b2f02f46024603a2d902c1c018b1f002c1c018b4002d2f01820184602b1c02d1c04c1c01b704501e5056a103828),
([w480,w1,w2,w155,w3,w4,w150],0x107d1c303a1bc02c7d002c7d002d2f018202b1c02d1c04c1c074901e5051da3d0382802f4607d201ad1e1f049465f01846045),
([w0,w481,w2,w155,w3,w4,w150],0x107d1b03a38802c7d002c7d002d2f0181b2c02b1c02d1c04c72e071b2c01e505490382802f4607d2c04b1e1f0491401846045),
([w0,w1,w482,w155,w3,w4,w150],0x107d1c303a1c802c7d002c7d002d2f01827d02b1c02d1c04c1c074901e5051de3d0382802f46027d01ad1e1f049465f01846045),
([w0,w1,w2,w155,w3,w156,w361],0x1007d3f03a1c007d007d1c302d2f02b1c02d393e01b7d074c01e503e50382807d4a302f41f01ad1e1f043963e01846045),
([w0,w1,w2,w155,w156,w4,w368],0x106e3f0000391c06e06e1c30181c02d7a02d2901e6e01b7076e01950382806e4a304a1b6029e3a0194601846045),
([w378,w362,w1,w2,w3,w4,w150],0x10396f03a6f02a2c0296f018201a5d0196f01b701d503c280196f0265b01d5d018288055d0296f024801a5d005d70),
([w362,w1,w2,w483,w3,w4,w150],0x103919f03a19f02a2c02f19f022881c02885a302d29018201a2b001919f01b701d50281fa0382801919f024801d5a0018288045),
([w413,w362,w1,w2,w3,w4,w150],0x10396903a6902a2c02d29018201a2b01969077801d50382801969027f01d780184805780396900781a0184807780),
([w362,w1,w2,w3,w4,w484,w150],0x101919a03919a003a19a01d5a02a5a02d290182881c018201a2b01919a05a1d9301b701d50382801919a0027f01d5a0185b045),
([w378,w0,w1,w364,w3,w4,w150],0x10396f03a6f02a2c0296f018201a5d0196f01b701d503c280196f0265b01d5d0185b055d0296f024801a5d005d70),
([w0,w1,w364,w485,w3,w4,w150],0x103919f03a19f02a2c02f19f025a1c05a1a302d29018201a2b001919f01b701d50281fa0382801919f024801d5a00185b045),
([w0,w1,w465,w364,w3,w4,w150],0x10396c03a6c02a2c0296c018201a7903e6c002a7900196c077901d503c28028790196c024601d790184604846045),
([w0,w1,w364,w3,w4,w486,w150],0x10291ac0391ac003a1ac01a1b802a1b802d290018201a2b0191ac071b801b701d5038280191ac07f64b027f01d1b801846045),
([w413,w0,w1,w2,w3,w365,w150],0x10396903a6902a2c02d29018201a2b01969077801d50382801969027f01d780184805780396900781a0184807780),
([w0,w1,w2,w3,w365,w487,w150],0x101919a03919a003a19a01d5a02a5a02d2901828b1c018201a2b01919a05a1d9301b701d50382801919a0027f01d5a01848045),
([w0,w1,w465,w2,w3,w365,w150],0x10396c03a6c02a2c0296c018201a7903e6c002a7900196c077901d503c28028790196c024601d790184604846045),
([w0,w1,w2,w3,w365,w488,w150],0x10291ac0391ac003a1ac01a1b802a1b802d290018201a2b0191ac071b801b701d5038280191ac028b64b027f01d1b801828b045),
([w0,w1,w2,w222,w156,w4,w150],0x103928f0006e1e02a6e02a6e02d290184802d4d01a6e0194801b7076e01e5038280194604a1b604a4301d6e01846045),
([w165,w1,w2,w3,w4,w366,w150],0x1019460391b2018d6029e3a01d4a02a1b202d2901846018201a2b019480418d01b701e50382800004a1e302d1f4a071f6a),
([w0,w489,w2,w3,w156,w4,w150],0x103d0004a1e2902a4a02a5a5e02d290185e02d5e01a2b01973d01b7073d01e50382801941f018d3d3018d401d41f0185e053d),
([w1,w447,w2,w3,w156,w4,w150],0x103d0004a1e2902a4a02a5a5e02d290185e02d5e01a2b01946018d602ea01d41f0184601973d01b7072ea01e503872ea0418d),
([w0,w1,w448,w3,w156,w4,w150],0x103d0001c1e2902a1c02a1c02d290183b02d3b01a2b01973d01b7073d01e7280383b0194603d64a04a41f01d41f0183b04728),
([w0,w1,w2,w449,w156,w4,w150],0x103d0006e1e02a6e02a6e02d290185e02d5e01a2b01973d01b7076e01e6e03876e0194603d64a04a41f01d6e01846045),
([w1,w2,w3,w275,w156,w4,w150],0x10392d90001946018d6018d401c1e2902a1c02a1c01d41f02d290181c02d1c0184601a2b0191c01b7076a104501e503828),
([w490,w1,w2,w3,w156,w4,w150],0x10391bc0006e1c302a6e02a6e02d290181c02d1c02b1c0191c01b7076e01d5038280194604a1b604a41f06e1d01846045),
([w0,w491,w2,w3,w156,w4,w150],0x103d0006e1e02a6e02a6e02d290181c02d1c02b1c01973d01b7076e056e038280194603d64a04a41f01d6e01846045),
([w0,w1,w492,w3,w156,w4,w150],0x10391c80006e1c302a6e02a6e02d290181c02d1c02b1a2a0191c01b7076e056e038280194604a1b604a41f06e2a01846045),
([w379,w369,w1,w2,w3,w4,w150],0x10396f03a6f02a2c02f6f018201a3c30196f074e01e503c2802f6f023b01d6303b0561ce02f6f023b01a1da1c004828c70),
([w397,w369,w1,w2,w3,w4,w150],0x10396b03a6b02a2c02d2f018202b1d30196b074e01d50382802f6b0218801d1da0181f3051f1da03a6b0188200183b1c0528c3d0),
([w369,w1,w2,w3,w493,w4,w150],0x10391ab02f1ab025f03a1ab02c5f002d2f018205f1ec301a2b0191ab074e051da01e50382802f1ab025f001d1da01846045),
([w0,w370,w2,w3,w494,w4,w150],0x10391b204c1ed3f04e3d03a1e1a02c3d002d2f018202b101a2b01aa01aa001038101946023d011f01d1aa0181045),
([w379,w0,w1,w371,w3,w4,w150],0x10396f03a6f02a2c02f6f018201a3c303e6f074e01e503c2802f6f023b01d6303b0561ce02f6f023b01a1de1c004d729a0),
([w0,w1,w463,w371,w3,w4,w150],0x10396803a6802c3b02f68023b03b07a6803b20003e68074e051a18e0282b1de01c29a702f68023b041f1a303b6301c465f045),
([w397,w0,w1,w2,w372,w4,w150],0x10396b03a6b02a2c02d2f018202b1d303e6b074e01d50382802f6b0218801d7f0181f3051f2ee03a6b0188200183b1c0528e3d0),
([w0,w1,w2,w372,w495,w4,w150],0x10391ab02f1ab025f03a1ab02c5f002d2f018205f1ec301a2b03e1ab074e0528e3d01e50382802f1ab025f001d7f01846045),
([w0,w1,w463,w2,w372,w4,w150],0x10396803a6802c3b02f68023b03b07a6803b20003e68074e051a18e0282b3b01c28e702f68023b041f1a303b6301c465f045)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D6 : List StD := ([
([w159,w34,w58,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c0190629c00180502f001d2e00062e),
([w159,w0,w58,w5,w3,w4,w150],0x103903a02c0290180019070503c0190201a30180502f001a2e03c2e00),
([w30,w34,w373,w2,w3,w4,w150],0x103e0191df02a05b01801d300701d03c01901b60018050190201d007105d),
([w30,w34,w58,w5,w4,w150],0x10391b20291d4d02a1b20197307101d710191a19c01b1a229c0105102914a021305d005d),
([w30,w0,w373,w5,w3,w4,w150],0x103e01a1dc02c0194d01800070503c0190201a3018050190201a05d0710),
([w30,w0,w373,w154,w3,w4],0x102a2c03e201a194d0391b201d3a029d026101d5b0196102f19c024d01a5b0193810293810),
([w30,w0,w373,w2,w155,w3,w4],0x102c03e001801dc04d0703a0503c0201df01901802f0201e48019002f0),
([w0,w496,w2,w3,w4,w150],0x103e1b201c294c02a2c0291c018201a2b01977c074e0103c280191c0261f01d61f01810561f),
([w158,w0,w152,w154,w3,w4],0x102a2c03e201a2b0394e01d3a03c280261f01d61f01961f02f101c1b20019383f02910),
([w159,w30,w34,w1,w5,w4,w150],0x103902902a0190701d01901a3b018050290201d07301a02f001d5d075d01a5d0),
([w159,w34,w193,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c0190629c00180502f001d2e00062e),
([w159,w0,w193,w5,w3,w4,w150],0x103903a02c0290180019070503c0190201a30180502f001a2e03c2e00),
([w159,w34,w0,w1,w5,w4,w150],0x103902902a0190701d0190201d0501901a3b01805002f001d5a072e002b),
([w159,w34,w152,w2,w3,w4,w150],0x103e0194c02a0192b801801d300701d03c019061ce0018050194c001d2e0073062e),
([w159,w34,w1,w5,w2,w4,w150],0x10390290202902a00190702801d01901a3b01a010502f0001d2e072e01a2e),
([w159,w34,w1,w5,w3,w4,w150],0x103903a02c0290180019070503c019063b00180502f002b03c5a072e02b),
([w159,w34,w1,w5,w4,w150],0x1039230291d4d02a21ea01973072101d730191a4901a3b21ea0181a3b051a102f1f4a001d2e1f4d072e1f302b1a3b),
([w159,w34,w1,w154,w3,w4,w150],0x103903a02a001801d4d02b80701d03c03a063b00180502d00381d0381f0380386),
([w159,w34,w1,w2,w155,w4,w150],0x102f1ef002a02f01804d04c0701d03c03a01e601e601801e02f001d2ed0072e01e6),
([w159,w34,w1,w2,w3,w156,w150],0x100291ef02a02901801d30190701d03c01906300180501b1f01b1f01b1d001b01b6),
([w159,w151,w1,w5,w3,w4,w150],0x103e03a02c07a0180019070503c00201a490180502f002b043c04042b),
([w0,w497,w2,w3,w4,w150],0x103e4801e1a192f02a2c02f48018201a3c307192f7c0101d503c2801948026101d630181051dd),
([w159,w0,w152,w5,w3,w4,w150],0x103e01a4c02c0194c01800070503c0190201a3018050194c002b03c2e0730),
([w159,w0,w152,w154,w3,w4],0x102a2c03e201a194c039101d3a03c28026101d62b80196102f1001e1a381c0384c193f02f10),
([w159,w0,w5,w95,w3,w4,w150],0x103903a02c04c070502903c4d000190201a305062ba02f002b0718f03c2e0),
([w159,w0,w1,w5,w155,w4,w150],0x102f1fb002c07a01801e3c04c070501e02f0201a490180502f002b01e3c072e0),
([w159,w0,w1,w5,w3,w156,w150],0x100291fb02c0290180019070503c0190201a30180501b2b01b2b02b01b3c01b0),
([w0,w1,w2,w3,w498,w4,w150],0x1029802f02c03a02c01e3f02d01802d5f02b04c070501e03c02f02063b02ed01805),
([w159,w0,w1,w2,w155,w3,w156],0x103a02c001801fb0290701e01903c02f01ef0190180502f01b1c0298001b0),
([w160,w34,w1,w5,w4,w150],0x10391b202d2902a1b20197e01b70384a01941a01b1a4201841a0450024a01d1f2e04a72e01a2b),
([w159,w34,w1,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c019061ce00180502f001d5a0076a065a),
([w30,w34,w18,w1,w5,w4,w150],0x103902902a0190701d03900180701901a3b0180501a5d0290201d077802b301a),
([w30,w161,w1,w2,w3,w62,w150],0x101903a02a02901801d301904e01d03c0390001801b0290201d0072db01b1f),
([w30,w161,w34,w1,w5,w4,w150],0x103902902a0190701d019030180503900180700290201d077801a02b),
([w30,w34,w1,w5,w4,w62,w150],0x1019039002902a02a01907101b01d0190030180502901f5d01ea01d071d902b),
([w30,w162,w1,w5,w4,w150],0x103e1b207a1e1d02a1b20195e01b701e4900491b3b0181a59051a101941f024901d41f0419c01a2b),
([w34,w376,w2,w3,w4,w150],0x103e1b20292f1d1df02a2c0295b0182015b301972e07101d503c2801965e01b621ce00181051),
([w30,w34,w152,w5,w4,w150],0x103e1b20194c1d1ae02a1b20074e01d1db0191a5e01b1a218c010510191f7e021f301d1f1017301a2b),
([w30,w34,w152,w154,w3,w4,w150],0x101b201d1df02a001801d1ae00701d03c065e01b600180502d0201d0381f05b0386),
([w30,w34,w152,w154,w3,w4],0x102a2c03e20194c1d4d0394e01d3a03c2801b6218c00195b03a1022b801d381f019381f0291011f),
([w30,w34,w1,w5,w6,w4,w150],0x103903e002902a02a0190702801d01901a3b01a3b018050290201f301d077901a),
([w30,w34,w1,w5,w8,w4,w150],0x1039039002902a018019070701d01901a3b01a1018050290202b01d072e01a),
([w30,w34,w1,w5,w155,w4,w150],0x101b2f002c07a01803c4d04c01b0503c03a01b606490180502f0202b05d072e02b),
([w30,w34,w5,w95,w4,w150],0x10391b204c73074e0291d4d01b1d24d00191a4901b1a21d8055d05d6a18f0291f4a021f305d705d05d),
([w30,w34,w1,w173,w5,w4,w150],0x103902902a03e000190701d075d01901a3b01801a1050290201d01f1077901a),
([w30,w34,w1,w5,w4,w97,w150],0x10290390029002a0190701b04d01901a3b01b1a0180502901f5d01ea02a5f071b801a),
([w30,w34,w1,w174,w4,w150],0x10391b2002a4d04c1ae01b701d4d03a1e1a01b1a1e20184d01e502d29024d01d4d0384d01a2b),
([w30,w34,w1,w5,w156,w4,w150],0x10390002902a02a01901b0701d01901b1a01a30180502901b301f4a01d076e01a),
([w30,w34,w1,w5,w4,w150,w308],0x10003901d307a02a07103e0701d01a303a01a3b0180501f302f0201d071aa01a),
([w30,w1,w2,w3,w4,w396,w150],0x101903901b603a02a02a02901801801d301906101b01d03c029061f01b301d0072ec),
([w379,w34,w1,w2,w3,w4,w150],0x103903a02a02901801d30190701d03c019061ce00180502f0201d0076a065a),
([w30,w397,w1,w2,w3,w4,w150],0x103903a02a02f01801d30190701d03c03a061ce0018050190201d0071da0659),
([w30,w34,w1,w371,w3,w4,w150],0x103903a02a02f01801d303e0701d03c03a061ce0018050290201d03c1f071de061de),
([w30,w34,w1,w2,w372,w4,w150],0x103903a02a02f01801d303e0701d03c03a061ce061d0180502f0201d0071aa061aa),
([w159,w0,w1,w5,w3,w4,w150],0x103903a02c0290180019070503c0190201a30180502f002b03c5a0718f0),
([w30,w68,w5,w3,w4,w150],0x10391b203a1a4903b20293c490181b200196101b7051016a4902941f023b01a2b011f041),
([w30,w68,w154,w3,w4,w150],0x10391b203a1e1a02a1b20018201a3c4901601b701e5028102d29023b01a381f01380381),
([w30,w1,w5,w322,w4,w150],0x10391b20191a4903b20291d4902a1b2010197101b705101d4902941f023b01a2b01d41f041),
([w30,w1,w5,w3,w4,w323,w150],0x1003e01b201a4901a4901b1a01949018018001906101b0503c019041f0201a043c04),
([w30,w1,w154,w3,w4,w323],0x10391b201d3a02a1b20103e201a194901701b701e50192802d29023b01a381f019381f0381),
([w151,w376,w2,w3,w4,w150],0x103e1fc01fc2f02a2c02f1fc018201a19e0191fc07101d503c2800261ce01d65e0181051),
([w30,w151,w152,w5,w3,w4,w150],0x103e01a1dc02c0191ae01800070503c00201a5e018050190201a043c019e042b),
([w30,w151,w152,w154,w3,w4],0x102a2c03e201a191ae074e01d3a03c2802618c01d65e01051024801a381c06f02f106f),
([w0,w376,w5,w3,w4,w150],0x103e1b20292f1a1dc02c1a1dd0293c4d0181b2001972e07105103c7101919e0261015b301861051),
([w0,w376,w154,w3,w4,w150],0x101fc2901fc2f02a2c0018201a3c4d02d107101d503c2802f1fc026101d5b01861051),
([w0,w376,w2,w155,w3,w4,w150],0x101b2f01fc02c002c002f01801dc04d072e07050503c02f0201df065e01805),
([w30,w1,w5,w456,w3,w4,w150],0x101b2f03a02c00201a4907a0180061807101b0505076a02f0201a042b041804),
([w30,w0,w5,w457,w3,w4,w150],0x101b201a4c02c0070503c4c01b3c0073c019e0201a305066a04c4a0201a07105d0),
([w30,w111,w1,w5,w4,w150],0x10391b20291e1d02a1b201919c01b701e75d01919c03b20185b055d0292b4a023b05d05d705d),
([w30,w0,w1,w5,w4,w358],0x10391b2c0291e3c02a1b2c0191eb01b701e75d0191dd03b2c0181ff055d0292b4a03b2c05d05d70),
([w379,w0,w1,w5,w3,w4,w150],0x103903a02c0290180019070503c0190201a30180502f0201a03c5a0718f0),
([w30,w369,w1,w5,w3,w4,w150],0x103903a02c07a0180019070503c02f0201a3018050190201a03c5f071da03b),
([w30,w0,w1,w463,w3,w4,w150],0x103903a02c07a018003e070503c02f0201a3018050290201a03c4f071de0),
([w30,w0,w1,w5,w372,w4,w150],0x103903a02c07a01803b03e070503c02f0201a30180502f0201a03c5f071aa0),
([w30,w1,w154,w468,w4,w150],0x10391b203a1e1a02a1b20018201a184d01701b701e5028102d29024d01a381f01380381),
([w30,w397,w1,w2,w372,w4,w150],0x103903a02a02f01801d303e0701d03c03a061ce00180502f0201d0072ee063b),
([w30,w0,w1,w463,w372,w4,w150],0x103903a02c07a018003e070503c02f0201a30180502f0201a03c5f072fa0),
([w18,w152,w2,w60,w4,w150],0x103e5e01e1a194c02a218c02d1018201a2b007101d50281044c191f001e1a41f0181071),
([w18,w152,w2,w315,w3,w4],0x102a2c03e201e1a64c018201a2b02d107101d3a018c02f1001e1a41f044c61f0181071),
([w18,w1,w2,w60,w156,w150],0x1001e291a4902a25a02d2902d201a2b0195e072101e5038280391b1f018d01b1a1e1f0183b01b7),
([w18,w1,w2,w315,w3,w156],0x102a3a018d01e291a4902d2f01a2b02d29072f101e50192803828018d01b1a1e1f0391b1f0183b01b7),
([w0,w152,w2,w381,w3,w4,w150],0x101b201e1ba02c001b3d002d01802b02d0070505028044c0201e1f046a01805),
([w0,w152,w2,w60,w155,w4,w150],0x101b2002c01e3f01b201ba02d01802d02b0070505028044c02046a01e1f01805),
([w0,w152,w2,w381,w60,w4,w150],0x101b201ba01b2001b18c002d01802b02d0070505028044c0201e1f046a01805),
([w0,w152,w2,w315,w155,w3,w4],0x102c02c00201e2e04c6a01802b02d02d0703a0502802f0201e1f046a019f01802f),
([w0,w152,w2,w381,w315,w3,w4],0x102c0204801b18c0001802b02d02d0703a0280502f0201e1f044c046a01802f),
([w362,w1,w2,w60,w4,w150],0x10391ba03a1ba02a5a02d29018201fa0191ba01b701d5038280191ba024801fa018288045),
([w0,w1,w364,w60,w4,w150],0x10391ba03a1ba02a5a01cb018201cb0191ba01b701d5038280191ba024801fa0185b045),
([w0,w1,w2,w60,w365,w150],0x10391ba03a1ba02a5a02d29018201fa0191ba01b701d5038280191ba024801fa01828b045),
([w0,w1,w2,w60,w499,w150],0x10391ba03a1ba02a5a02d29018201a2b0191ba01b701d5038280191ba024801d5a01828b045),
([w161,w0,w1,w5,w2,w62,w150],0x101902901a02902a001904e02801d0190201f301d05039002b01b1d01b0),
([w161,w0,w1,w2,w155,w156],0x102a2c02d2f02d29074c01950382802f61f01961f01861f0561f03a1b3f0391b3f0181c01b70),
([w34,w18,w386,w2,w3,w150],0x103a1d1ad02d2902b10197102c103820391b4e05a1d018101b70195a49001810510188),
([w34,w18,w1,w2,w3,w387,w150],0x100191ad02a02d02d02b01907101d03801b1f01b1f01b1d01801b019025a0018050188),
([w159,w34,w18,w1,w5,w4,w150],0x103902902a0190701d03900180701901a3b0180501a3b02f001d5f0778002b),
([w34,w18,w1,w402,w4,w150],0x103924a02d2902a25f0191cd07780387780395f4a00184d07780191e1a05f20181e1a01e5078),
([w18,w1,w391,w2,w3,w150],0x103a1e1d02d2902b10195e0101820197101e503810170391b4e05a1d018102db01b7),
([w34,w18,w152,w5,w2,w4,w150],0x103e0192bb020194c02a000702801d0194c001f301d1ae0701901a18e01a010501a2e),
([w34,w18,w152,w154,w2,w3,w4],0x102a0202bb03e0194c003901d029028001d5c02b80194c0390618a0038601903a065c),
([w34,w18,w152,w2,w3,w156,w150],0x100191cd02a02d02d02b00701d03c01b1f01b1f01b1d0180701906300180501b6),
([w34,w1,w2,w408,w4,w150],0x10391b20294d02a5f02d29018205f2e0191ae01b7071d038280191e1a05f205f1d01a1801e5),
([w34,w18,w5,w2,w95,w4,w150],0x103904c070290202802901d4d0003900701f301d4d01901a1d80501a01a6a078),
([w34,w18,w1,w5,w6,w4,w150],0x103903e002902a02a0190702801d039001f30180701901a18e02b0180501a79),
([w34,w18,w1,w5,w154,w4,w150],0x103900202d02a0381d02bb07028038039001f4a0381d0703a01a3b01a0381a0501a5c),
([w34,w18,w1,w5,w2,w156,w150],0x100290202902a00190702801d03901b1f01b301b1d01b01901a301a01a18d0501b1a),
([w395,w18,w1,w2,w3,w4,w150],0x103e03a02a02d01802b0190701d03c02f001d1f90180701906580018050658),
([w34,w411,w1,w2,w3,w4,w150],0x103903a02a02d01802b0190701d03c02f001d5a01807019063b001805065a),
([w34,w18,w353,w2,w3,w4,w150],0x103e07a02a02d01802b0190701d03c02f001d1a801807019063d001805061a8),
([w34,w18,w1,w2,w354,w4,w150],0x103e07a02a02d01802b0190701d03c02f001d5f01807019063b0101805061a8),
([w34,w18,w1,w2,w3,w355,w150],0x103e07a02a02d01802b0190701d03c0390101d1ee01807019065a001805061ee),
([w34,w1,w2,w412,w4,w150],0x10391cd02f1d2e02a2c02d2f018205f4d304c1cd071bb01d50382803a1e605f205f1d0181e601e5),
([w34,w18,w1,w2,w155,w156],0x102a2c02d2f02d29074c01950382802f1b1f0391ad0181ef01b703a4a0191e60181e601e501b61e1f),
([w18,w1,w2,w3,w396,w150],0x101965803a1d1cd02a2c02d29018202b1d30197305a101d5038280391b1f05a605a1d0181b301b7),
([w34,w151,w152,w154,w2,w3,w4],0x102a02028d03e0191ae00701d02f0280201d02d010501b200381c01903a06b),
([w34,w151,w152,w2,w155,w4],0x103e2c018202d1ae074e01d503c2f024c7e01d4c2e02d4c7e054c2e01b21e1c06b0181e1c03a4b06b),
([w34,w151,w1,w5,w6,w4,w150],0x103e03e007a02a02a0190702801d00201f4a01d05019041a02b01804041a),
([w34,w151,w1,w2,w155,w156,w4],0x1003e02a01802d02d01b0701903801b1f02f1f01d02d0501b1c029e01901801e06b),
([w34,w152,w439,w2,w3,w4,w150],0x103e0194c02a02d01802b0194c001d2e01800701d03c07019063d0018063d05),
([w34,w152,w439,w2,w3,w150],0x104b194c02d102b101b2194c02c1d1e80182001d503c1074e01965e0018101b623d051),
([w34,w0,w152,w5,w6,w4,w150],0x103e03e00194c02a02a00702801d0190201f301d0501901a18e02b018050),
([w34,w0,w152,w5,w154,w4],0x103e202a1b2038191d4c0394e02810291d022bb0195b01d1f102f101b1a218c01a190103a10),
([w34,w0,w152,w6,w154,w3,w4],0x102a03e0194c002a03e03901d03c02f0201d01902b802f0218a00190381c03a0),
([w34,w0,w152,w154,w2,w155,w4],0x102a0202d0201d4c00701d02f0280201d0381df04c7e02f01b206b01e1c04803a0),
([w34,w0,w152,w2,w155,w156,w4],0x1003e02a01802d02d070701d03c01b1cd04c7e0190180501b1c01e3019018050),
([w0,w152,w2,w3,w4,w396,w150],0x101903e02ab019302a02a02d01801802b00710701d03c01901f2e01b301d01805),
([w34,w0,w5,w6,w95,w4,w150],0x103904c0703e002802901d4d0079019020501f301d01901a1d80502b01a2ba0),
([w34,w0,w5,w2,w457,w4,w150],0x101b200705b0202801d4c01b1d071d0019e020501f301d01a4c01b1a0501a01a6a0),
([w159,w34,w1,w5,w6,w4,w150],0x103903e002902a02a0190702801d01901a3b01a3b0180502f0001d79077901a79),
([w34,w0,w1,w5,w6,w156,w150],0x1003e01b2b02902a02a0190701b01d0190201b301d0501901a302b018050),
([w0,w1,w5,w2,w4,w396,w150],0x101903901b1a02901a01b302902a02a001901a101b02801d01901a2e01b301f301d05),
([w397,w0,w1,w5,w2,w4,w150],0x103902f0207a02a00190702801d0190201f301d0503a01a18e01a01a59050),
([w34,w369,w1,w5,w2,w4,w150],0x103902f0207a02a00190702801d02f0201f301d0501901a18e01a01a5f0501a1f),
([w34,w0,w1,w463,w2,w4,w150],0x10390290207a02a003e0702801d02f0201f301d0503a01a18e01a01a4f050),
([w34,w0,w1,w5,w371,w4,w150],0x103902f0202902a01d2b03e0702801d02f0201f301d0503a01a18e01a01a5f050),
([w0,w1,w6,w2,w3,w396,w150],0x101903a02a02901801d303e01b202a001907101d03c01b0190201d01801b305),
([w34,w411,w1,w2,w3,w355,w150],0x103e07a02a02d01802b0190701d03c02f001d1ee01807019063b001805061ee),
([w34,w1,w478,w155,w4,w150],0x101b2f24a002c1d5f02d2f018202d4d04c4b01b701d50381e803a1e601b61e2018b0181e601e5),
([w0,w1,w2,w155,w4,w396,w150],0x101e3a01b3a02ab002a02a02d01801802d07301e01b01d038029e01e2e01b1cd01d01805),
([w379,w34,w1,w371,w3,w4,w150],0x103903a02a02f01801d303e0701d03c03a061ce00180502f0201d0071de061de),
([w34,w0,w1,w463,w371,w4,w150],0x103902f0207a02a003e0702801d02f0201f301d0503a01a18e01a01a5f050),
([w369,w1,w64,w3,w4,w150],0x10391bf03a1bf02c5f02d2f018201a2b0191bf074e01e503871da02f1bf025f01d1da01846045),
([w0,w1,w500,w3,w4,w150],0x10391bf03a1bf02c5f02d2f018201a2b03e1bf074e01e503871de02f1bf025f01d1de01846045),
([w0,w1,w64,w372,w4,w150],0x10391bf01aa01aa02d2f018201a2b03e1bf074e01e503871aa02f1bf025f01d7f01846045),
([w18,w0,w152,w402,w3,w4,w150],0x103e01e1a02c02d01802b0070503c0190201cd018050194c001e1a018070),
([w18,w0,w152,w2,w3,w403,w4],0x103e02c01e1901802d02b070503a03c0201901cd01802f00194c01e48018070),
([w18,w1,w2,w237,w3,w4,w150],0x103e03a02c07a0201a102d01801a02d60190701d0502802f0041a04601804),
([w151,w1,w2,w3,w412,w4,w150],0x102f302f02c03a02c028f02d018038302b028a070401e03800204601e602d05),
([w18,w151,w1,w2,w155,w3,w156],0x103a02c002d02b02d0701e0190380201e6061902d0502f01b1c01b301801b069),
([w18,w0,w152,w2,w3,w446,w150],0x103e01a4c02c02d01801a00701d03c0190201d018050194c07801a2e018070),
([w18,w0,w2,w239,w3,w4,w150],0x103e07a02c0294c07050290201a0280190201d05062b0294c001a1a80703c2b0),
([w18,w0,w152,w5,w154,w3,w4],0x102c03e01a038200381903903a0280290202bb019038602f001a5c0194c0381c0390),
([w0,w152,w2,w3,w412,w4,w150],0x1029804c2e02c01e28f02c028f02d018038302b007050503c028a02063d01cd01805),
([w0,w1,w5,w2,w412,w4,w150],0x103902f02c02f0201a07a01e201e1a004c070502801e02f0201a18e062b01e605),
([w18,w0,w1,w5,w2,w155,w156],0x102c02f02907a02900701902801e02f019062b01e60502f03901b1fb01b1c01b0),
([w395,w18,w1,w2,w354,w4,w150],0x103e07a02a02d01802b0190701d03c02f001d5b01807019063b001805063b),
([w0,w1,w501,w3,w4,w150],0x10392303a1e1a02c5f02d2f01825f02b1e1a04c73074d01e50384d02f63025f05f1bb301865f05649),
([w0,w1,w2,w3,w412,w156,w150],0x1001b3902c01e3902c028f02d02d01b302b02980701b01e03803930201b5801cd01805),
([w18,w489,w2,w3,w156,w150],0x1004a1e2902a25a02d2902d201a2b01963d073d01e5038280391b1f018d01b1a1e1f0185e01b7),
([w0,w414,w2,w155,w3,w4,w150],0x101b201ca01b2001b3d002d01802b02d0070505028044c0201e1f046a01805),
([w362,w68,w2,w3,w4,w150],0x10391ca03a1ca02a5a02d29018201a2b0191ca01d901d5038280191ca027f01d5a0185b01d9),
([w0,w68,w364,w3,w4,w150],0x10391ca03a1ca02a5a02d29018201a2b0191ca01d901d5038280191ca027f01d5a0185b01d9),
([w0,w68,w2,w3,w365,w150],0x10391ca03a1ca02a5a02d29018201a2b0191ca01d901d5038280191ca027f01d5a0184801d9),
([w0,w152,w2,w155,w3,w4,w323],0x1019a01e2e01b20196a03e002d01802b02d074c07050503c019a0201e1f01901805),
([w0,w414,w2,w155,w3,w4,w323],0x101b201e4801b20196a03e002d01802b02d0070505028044c0201e1f01901805),
([w151,w152,w439,w2,w3,w4,w150],0x103e01e1a02a02d01801a043f001e1a01800701d03c070063d01d02d043d05),
([w151,w152,w439,w2,w3,w150],0x102bc1e4b02d101a2b02bc1902c1e1a0182001d503c1074e001d65e02d10263d051),
([w0,w152,w2,w237,w3,w4,w150],0x103e02b902c0196a0201a102d01801a02d2e00701d050280190201d02bd01805),
([w0,w1,w2,w237,w155,w4,w150],0x1029f002c07a0201e1a02d01802d01e2e02b901b01d01e02802f0201d02bd01804),
([w111,w1,w328,w3,w4,w150],0x10391bc03a1bc02a2c02d29018202b1c0191bc01b701e5038280191bc05a605a1e1d01861f0561f),
([w0,w1,w502,w3,w4,w150],0x10391c803a1c802a2c02d290181b202b1e1a0191c801b701e5038280191c8025f05a1e2a01861f0561f),
([w0,w1,w328,w3,w4,w358],0x10198019802a2c02d290181b2c02b1c0191c01b701e5038280191c05a605a1e2a01861f0561f),
([w111,w1,w2,w329,w4,w150],0x10391bc03a1bc02a2c02d29018202b1c0191bc01b701e5038280191bc05a605a1e1d01861f0561f),
([w111,w1,w2,w3,w330,w150],0x10391bc03a1bc02a2c02d29018202b1c0191bc01b701e5038280191bc05a605a1e1d01861f0561f),
([w0,w1,w16,w329,w4,w150],0x10391c803a1c802a2c02d290181b202b1e1a0191c801b701e5038280191c8025f05a1e2a01861f0561f),
([w0,w1,w16,w3,w330,w150],0x10391c803a1c802a2c02d290181b202b1e1a0191c801b701e5038280191c8025f05a1e2a01861f0561f),
([w0,w1,w2,w329,w4,w358],0x10198019802a2c02d290181b2c02b1c0191c01b701e5038280191c05a605a1e2a01861f0561f),
([w0,w1,w2,w3,w330,w358],0x10198019802a2c02d290181b2c02b1c0191c01b701e5038280191c05a605a1e2a01861f0561f),
([w0,w1,w503,w329,w4,w150],0x10391c803a1c802a2c02d290181b202b1e1a0191c801b701e5038280191c8025f05a1e2a01861f0561f),
([w0,w1,w504,w3,w330,w150],0x10391c803a1c802a2c02d290181b202b1e1a0191c801b701e5038280191c8025f05a1e2a01861f0561f),
([w0,w1,w6,w434,w3,w150],0x103a1e1a0291bb0103e1b4e02b1e1a02a80197101e2a803c72a801b72a801946011f01846016041),
([w0,w152,w439,w2,w3,w156,w150],0x1001e1a02a02d02d01a01b3f02bc01b1a01800701d03c07019066a01d01803d05),
([w0,w152,w505,w439,w2,w3,w150],0x101e1a02d01a02bc01b1a018001e802d0001d03c070701901d01801b6066a05),
([w441,w152,w5,w3,w4,w150],0x103e1b201cc1a4c02c1a18c0194c3c1ae0181b20004e28105103c4901946024602b10160146),
([w441,w152,w154,w3,w4,w150],0x105e1b201cc1e1a02a2c0018201a3c1ae004e28101d503c2802d10238601d381f013801386),
([w441,w152,w154,w3,w4],0x102a2c1fd03e25e01a5b194c012f01290128016011f0138012f),
([w0,w2,w239,w3,w4,w150],0x103e1b207a1c02c1a1a801a8074e010291c023c2b01a2b01a801946024601d1a80541f0146),
([w0,w152,w5,w443,w3,w150],0x101c1a4c03e1b202c1a18c01c194c001b3c23d001704e72803c1c01946011f0246018460146),
([w0,w152,w154,w442,w4,w150],0x105e1b202d4b02a2c0023c2b01a3c2b004e28101d4b03c28014024601d41f014051),
([w0,w152,w154,w443,w3,w150],0x101c1e1a02d1c02a2c001a1c023c3d001d72804e72803c2801401d41f024601841f0146),
([w0,w152,w154,w442,w3,w4],0x102c18c4b02c1c003e202b4d4b05b381904e292f03a107a103c280246011f011f01941f02f1),
([w0,w152,w154,w442,w4],0x102a2c18c4b03e25e01a5b194c012f01290128016011f014012f),
([w0,w152,w154,w443,w3,w4],0x102a1c002a1c03e1c01a194c018a039101d7a012f018c01601d41f01601941f02f1),
([w0,w152,w154,w443,w3],0x102a2c1c01a1c194c03e21c0129012f0128011f016014012f),
([w0,w2,w442,w239,w4,w150],0x103e1b20294c2818f04e4907a1a4902c1a18e00294b023c2b0283c2b01a3c2b0194602460541f01d41f0146),
([w0,w152,w445,w154,w3,w4],0x102c1a5c03e201a2b021c0105c0394e01d3a05c0291024601d5c01941f01602f1),
([w450,w152,w154,w2,w3,w4],0x102a2c0218a01a1c03e201a194c00394e01d3a02f1018c0101d41f01648044c191f02f1),
([w450,w152,w2,w3,w156,w150],0x10029f1c02a2c02d1c02d201a2b0074e029f503c2801b6192fb021b1f01d1b1f0181b6053d),
([w0,w152,w451,w154,w3,w4],0x102a2c03e201a194c0101a1c018a0394e01d3a018c02f10218a01d41f01941f01602f1),
([w0,w152,w154,w239,w3,w4],0x102c1a1f804e1fd0103e201a2b01db381904e297a01d7a003c1db024601d41f011f01941f01429),
([w0,w154,w239,w3,w4,w150],0x101c92907a1c902c1c02d4b074e054b0023c2b01a2b0283c2b01c97a024601d41f0541f041f3c2b),
([w0,w2,w239,w4,w12,w150],0x101a81c303e1b2c001a801a8107490291c01a1a8018e2c01a80194601d1a8018e2c0541f0463c2b),
([w0,w2,w239,w155,w4,w150],0x1029f1c002c1a18e01c94c074e054907a1c9023c2b01a2b0283c2b01c97a024601d460541f0463c2b),
([w0,w2,w298,w3,w4,w150],0x103e1c07a1c02a2c03e77c074e01d507a1c018201a2b03c2801946024601d41f0541f01846),
([w0,w152,w173,w154,w3,w4],0x102a2c03e201a2b0003e383f0394e01d3a03c2807a4b024601d41f01941f01c38602f46),
([w0,w152,w5,w154,w155,w4],0x102c1a1f8021c01a2b01c1b2068068074e051a10284c2e07a4b0246041a65e044c1f7e01c1e602f46),
([w0,w152,w5,w154,w4,w12],0x1001a5c03e1b1f8002a1b2c05c05c10391f805c0291f805c5b301f82c01941f01e642a02f1f8),
([w111,w152,w5,w2,w4,w150],0x103e1b2018c1c30218e01e191d4c02a1b2000718e02818e01d1c01941a018e201a19c01e1a41d0518e),
([w0,w152,w5,w2,w4,w358],0x103e1b2c01a1c018e2c01e191a2a02a1b2c002e0718e02818e018e1c301946018e2c018c61eb01e642a0518e),
([w506,w152,w2,w3,w4,w150],0x103e5e01e1a194c02a2c015e3018201a1e9004e1ce01d503c28046194c0101d41f01ce0161dd),
([w0,w152,w154,w453,w3,w4],0x102a2c0101d4b03e201a194c018a04e18a01d7a0018c0218a01d41f0118c301941f02f1),
([w0,w152,w6,w154,w3,w156],0x102a2c018201a1c06c02a1c06c072101d503c280285e0241f01d41f01941f0481b60546),
([w0,w152,w154,w2,w3,w254],0x102c18a0218a01a1c0218a01a3e4c00394e03a18a02918a018c0218a01e2a41f018c64d044c3e1f02f18a),
([w469,w152,w154,w2,w3,w4],0x102a2c021c01a5c03e201a5c00394e01d3a0295b05c024601d5c05b38601941f03a46),
([w111,w152,w154,w2,w3,w4],0x102a2c0218a05c18c303e205c1e003918a01d3a02918a05c018a205c1d018c65b01941f02f18a),
([w0,w152,w471,w2,w3,w4],0x102a2c0218a01a5c03e1b18a05c1e003918a03a18a02918a05c0218a05c2a018c64d01941f02f18a),
([w0,w152,w16,w154,w3,w4],0x102a2c03e201a5c018a205c1a05c03918a03a18a05c02918a0218a05c2a01941f018c64d02f18a),
([w0,w152,w2,w8,w155,w156],0x102a2c06d06d02d202d1a0181c074e01d5029f703c280241f0194601c1b6018460546),
([w0,w152,w471,w16,w3,w4],0x102a2c018a205c1a03e1b18a05c1e003918a03a18a02918a05c0218a05c2a018c64d01941f02f18a),
([w0,w6,w95,w3,w97,w150],0x10291c03a1e1a02c1d804c1c072a801d803e1b2b002b1d80282a801946021d802a81f4d0182a801d864d),
([w0,w2,w95,w3,w254,w150],0x10391b203a1e1a02c1d804c1c074e01d8029382b021d801a2b0282a902f46021d802a91f4d052a901d864d),
([w460,w2,w95,w3,w4,w150],0x103e1c903a1c902c1a1f901c91f93074e051f90291c9023c2b01a2b0281f90191c9024601d1f9051f90463c2b),
([w0,w2,w457,w3,w4,w342],0x101c91c301c94c02c1a1a80074e07a4b01a8022d3c01a2b0292d3c01c94b3024601d1a8019460462d3c),
([w0,w2,w95,w3,w462,w150],0x103e1c907a1c902c1a1ee01c91ee3074e051ee0291c9023c2b01a2b0281ee0191c9024601d1ee051ee0463c2b),
([w0,w5,w154,w457,w3,w4],0x102c1a5c0394e03a1cc021c01a2b05c01c1b20029384b05c024605c1f5b02f46044c1f4a01c386),
([w0,w1,w173,w2,w155,w156],0x102a2c0182f0292b07a1b3f03e1b3f0074c019503c2801b1c02f41f019460184601c1b6045),
([w1,w2,w252,w3,w254,w150],0x10391b203a1e1a02c5f02f46025f05f1f02d29025f01a2b05f604c1c01b701e504503828),
([w0,w2,w459,w3,w254,w150],0x10391b203a1e1a02c1e1a04c1c01b701e502d29021c01a2b0382802f46024602a91f4d04504d386),
([w0,w1,w5,w6,w155,w156],0x102c293b02f1b2b03e2b0187a0291e3c01b3c1e2b074c019501b2801e1c02f41f0194601fb1b601846045),
([w111,w1,w5,w154,w4,w150],0x10391b20023b02d2902a1b205c05c1c301b70285c01e75c02f41a03b201a2b4a01e1a41d045),
([w0,w15,w5,w154,w4,w150],0x10391b2c003b1b02d2902a1b2c05c011a01b701a101e1a5c02f4601601401d46045),
([w0,w1,w5,w154,w4,w358],0x10391b2c05c03b1b02d2902a1b2c05c05c11c01b70285c01e75c02f4603b2c041f2b4a01e642a045),
([w377,w111,w1,w5,w4,w150],0x10391b20291e1d02a1b201919c01b701e75d01919c03b20185b055d0292b4a03b205d05d70),
([w0,w455,w5,w2,w4,w358],0x103e1b2c018c1c3018e2c01e192a4c02a1b2c000718e02818e018e1c301946018e2c018c61eb01e642a0518e),
([w0,w1,w5,w471,w4,w358],0x10391b2c003b1b02d2902a1b2c05c05c1c301b70285c01e75c02f4603b2c041f2b4a01e642a045),
([w0,w1,w5,w478,w155,w4,w150],0x101b2f002c02f0201a07a01b201e1bf01e2b04c01b05072e01e02f0201a49062b01e605),
([w379,w369,w1,w5,w3,w4,w150],0x103903a02c07a0180019070503c02f0201a30180502f0201a03c5f071da0),
([w397,w369,w1,w5,w2,w4,w150],0x103902f0207a02a00190702801d02f0201f301d0503a01a18e01a01a5f050),
([w0,w2,w507,w3,w4,w150],0x10391c903a1c902c1d804c1c9074e010291c9021d801a2b028382b0191c9021d801d41f0541f01386),
([w160,w1,w2,w468,w4,w150],0x10391b2029e3a02a1b202d29018201a5b0197101b701e5038280024d01a1f5a0016a4d),
([w395,w411,w1,w2,w3,w4,w150],0x103e03a02a02d01802b0190701d03c02f001d1f901807019063b001805061f9),
([w111,w1,w508,w3,w4,w150],0x10391bc03a1bc02a2c02d29018202b1c0191bc01b701e5038280191bc05a605a1e1d01861f0561f),
([w0,w1,w509,w3,w4,w358],0x10391b2c03a1e2a02a2c02d290181b2c02b1c0191c01b701e5038280191c05a605a1e2a01861f0561f),
([w0,w455,w471,w2,w3,w4],0x102a2c018a2c05c18c303e1b18a05c1e003918a03a18a02918a05c018a2c05c2a018c61eb01941f02f18a),
([w1,w2,w3,w359,w211,w150],0x105f1b02f41f025f03a1e1d02c5f05f1f02d2f018205f49302b490194b01b5f04501e503828),
([w162,w1,w478,w3,w4,w150],0x101b2f19203a1e1d02c1e1d02d2f018202b19c0194b01b701e50387b00491b3002d610561),
([w0,w1,w428,w478,w155,w4,w150],0x101b2f002c02f0201a01e1bf01b201e1bf004c01b0501e801e02f02019c062b01e605),
([w480,w1,w2,w155,w3,w156],0x103a1c07d002d2f02b1c02d3919074c01e501950382802f1b1f04a1b1f01b396190181b601b5),
([w0,w1,w482,w155,w3,w156],0x103a1c07d002d2f02b1c02d293e074c01e503e501b2802f41f01ad1e1f042963e01846045),
([w490,w1,w2,w155,w156,w4],0x100391c06e0181c02d2f02d2901b7076e01950382804a1b6029e3a0191e60181e601e5),
([w0,w1,w492,w155,w156,w4],0x100391c06e0181c02d7a02d2901b7076e019501e2804a1b6029e2f0194601846045),
([w362,w510,w2,w3,w4,w150],0x10391ca03a1ca02a5a02d29018201a2b0191ca01d901d5038280191ca027f01d5a0185b01d9),
([w0,w511,w2,w3,w365,w150],0x10391ca03a1ca02a5a02d29018201a2b0191ca01d901d5038280191ca027f01d5a0184801d9),
([w1,w2,w222,w4,w366,w150],0x1019460391b205a6029e3a01d5a02a5a02d2901846018201a5a01948045a01b701e503828),
([w379,w397,w1,w2,w3,w4,w150],0x103903a02a02f01801d30190701d03c03a061ce00180502f0201d0071da061da),
([w369,w1,w512,w3,w4,w150],0x10391bf03a1bf02c5f02d2f018201a2b0191bf074e01e503871da02f1bf025f01d1da01846045),
([w379,w0,w1,w463,w3,w4,w150],0x103903a02c07a018003e070503c02f0201a30180502f0201a03c5f071de0),
([w397,w0,w1,w463,w2,w4,w150],0x103902f0207a02a003e0702801d02f0201f301d0503a01a18e01a01a5f050),
([w0,w1,w513,w372,w4,w150],0x10391bf03a1bf02c5f02d2f018201a2b03e1bf074e01e50387e02f1bf025f01d7f01846045)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D5 : List StD := ([
([w159,w34,w58,w5,w4,w150],0x103902902a0190701d01901a29c0180502f001d2e001a2e),
([w30,w34,w373,w5,w4,w150],0x103e0194d02a00701d01901b1a018050190201d07101a),
([w159,w34,w193,w5,w4,w150],0x103902902a0190701d01901a29c0180502f001d2e001a2e),
([w34,w497,w2,w3,w4,w150],0x103e0192f02a02f01801d307190701d03c019061ce001805),
([w159,w34,w152,w5,w4,w150],0x103e0194c02a00701d01901a18c018050194c001d2e07302b),
([w159,w34,w5,w95,w4,w150],0x103904c0702901d4d001901a1d80501a2ba02f0072e01d2e02b),
([w159,w34,w1,w5,w156,w150],0x1002902a0190701d01901a30180501b1f01b1f01b1d01b02b),
([w159,w1,w2,w3,w396,w150],0x101903a02a02901801d301906101d03c01b1f01b601b1d001b),
([w0,w497,w5,w3,w4,w150],0x103e01a2f02c0192f01800719070503c0190201a301805),
([w159,w34,w1,w5,w4,w150],0x103902902a0190701d01901a3b0180502f001d5a072e02b),
([w30,w161,w1,w5,w62,w150],0x101902902a01904e01d039001801b02901a01d072db02b),
([w34,w376,w5,w4,w150],0x103e1b20291d4d02a1b201972e07101d710191a5e01b1a22ac01051),
([w30,w34,w5,w457,w4,w150],0x101b200701d4c01b1d071d01a4c01b1a0501a6a04c4a0207101d01a),
([w30,w1,w5,w4,w396,w150],0x101903901b1a02902a02a01901a101b01d02901a01b301d072ec),
([w379,w34,w1,w5,w4,w150],0x103902902a0190701d01901a2ac0180502f0201d072e01a),
([w30,w397,w1,w5,w4,w150],0x103907a02a0190701d03a01a2ac018050190201d071da01a),
([w30,w34,w1,w463,w4,w150],0x103907a02a03e0701d03a01a2ac018050290201d071de01a),
([w30,w397,w1,w463,w4,w150],0x103907a02a03e0701d03a01a2ac0180502f0201d072f901a),
([w18,w152,w2,w3,w396,w150],0x10190191cd02a02d01802b006101d03c01b1f01b601b1d01807),
([w18,w1,w5,w2,w396,w150],0x101902901a02902a001901a102801d03901b1a01b301b1d01b),
([w34,w1,w501,w4,w150],0x103921ef02d2f02a25f04c1cd074d0384d03a1e1a05f20181e1a01e5),
([w0,w152,w2,w155,w4,w396],0x102ab01903e01801802d01e70701d03c01e2e01b1cd01901803a),
([w0,w1,w5,w6,w396,w150],0x101903e01b1a02902a02a01901a101b01d0190201b301d05),
([w379,w34,w1,w463,w4,w150],0x103907a02a03e0701d03a01a2ac0180502f0201d071de01a),
([w151,w1,w501,w3,w4,w150],0x102f303a02c02d01802b028a0701e03800201e1a02d05),
([w151,w1,w2,w3,w412,w156],0x102f03a028f02d01b302b0701b01e0380201b3901e3902d05),
([w0,w152,w501,w3,w4,w150],0x1029801e1a02c02d01802b0070503c028a0201cd01805),
([w0,w1,w501,w3,w156,w150],0x1001e2902c02d02d02b02980701e01b02930201ef01805),
([w0,w2,w239,w4,w358],0x103e1b2c01a807490291c018e2c01a801946018e2c0541f0463c2b),
([w111,w152,w5,w154,w4],0x103e202a1b205c0391f805c0291d01f8201a1901e1a41d02f1f8),
([w506,w152,w154,w3,w4],0x102a2c03e201a194c04e18c01d3a018c0101d381f0384c191f02f1),
([w460,w2,w457,w3,w4],0x102c1a1f9074e03a4b022d3c01a2b0292d3c024601d1f9019460462d3c),
([w0,w2,w457,w3,w462],0x102c1a1ee074e07a4b022d3c01a2b0292d3c024601d1ee019460462d3c),
([w0,w2,w514,w4,w358],0x103e1b2c01a807490291c018e2c01a801946018e2c0541f0463c2b),
([w0,w455,w5,w471,w4],0x103e1b1f802a1b2c05c0391f805c0291f801f82c01941f01e642a02f1f8),
([w379,w397,w1,w5,w4,w150],0x103907a02a0190701d03a01a3b0180502f0201d071da01a),
([w1,w478,w3,w211,w150],0x105f1b03a1e1d02c5f02d2f018202b19c0194b01b5f01e50384a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D4 : List StD := ([
([w34,w497,w5,w4,w150],0x103e0192f02a07190701d01901a2ac01805),
([w159,w1,w5,w396,w150],0x101902902a01901a101d01b1f01b1a01b1d01b),
([w151,w1,w501,w3,w156],0x103a02d02b0701e01b0201e2902d05)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
def b13_D3 : List StD := []
theorem b13_I3 : LevelN false b13_T 3 b13_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C4x0 : levelOK false b13_T b13_t 3 (b13_D3.map Prod.fst) ((b13_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN false b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 16 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C5x0 : levelOK false b13_T b13_t 4 (b13_D4.map Prod.fst) ((b13_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C5x1 : levelOK false b13_T b13_t 4 (b13_D4.map Prod.fst) ((b13_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C5x2 : levelOK false b13_T b13_t 4 (b13_D4.map Prod.fst) ((b13_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN false b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 16 b13_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  · exact b13_C5x1
  · exact b13_C5x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x0 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x1 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x2 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x3 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x4 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x5 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x6 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x7 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x8 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x9 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x10 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x11 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x12 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x13 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x14 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x15 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x16 : levelOK false b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN false b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 16 b13_D6 17 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  · exact b13_C6x1
  · exact b13_C6x2
  · exact b13_C6x3
  · exact b13_C6x4
  · exact b13_C6x5
  · exact b13_C6x6
  · exact b13_C6x7
  · exact b13_C6x8
  · exact b13_C6x9
  · exact b13_C6x10
  · exact b13_C6x11
  · exact b13_C6x12
  · exact b13_C6x13
  · exact b13_C6x14
  · exact b13_C6x15
  · exact b13_C6x16
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x0 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x1 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x2 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x3 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x4 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x5 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x6 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x7 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x8 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x9 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x10 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x11 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x12 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x13 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x14 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x15 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x16 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x17 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x18 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x19 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (19*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x20 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (20*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x21 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (21*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x22 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (22*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x23 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (23*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x24 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (24*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x25 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (25*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x26 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (26*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x27 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (27*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x28 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (28*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x29 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (29*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x30 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (30*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x31 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (31*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x32 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (32*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x33 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (33*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x34 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (34*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x35 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (35*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x36 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (36*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x37 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (37*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x38 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (38*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C7x39 : levelOK false b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (39*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN false b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 16 b13_D7 40 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C7x0
  · exact b13_C7x1
  · exact b13_C7x2
  · exact b13_C7x3
  · exact b13_C7x4
  · exact b13_C7x5
  · exact b13_C7x6
  · exact b13_C7x7
  · exact b13_C7x8
  · exact b13_C7x9
  · exact b13_C7x10
  · exact b13_C7x11
  · exact b13_C7x12
  · exact b13_C7x13
  · exact b13_C7x14
  · exact b13_C7x15
  · exact b13_C7x16
  · exact b13_C7x17
  · exact b13_C7x18
  · exact b13_C7x19
  · exact b13_C7x20
  · exact b13_C7x21
  · exact b13_C7x22
  · exact b13_C7x23
  · exact b13_C7x24
  · exact b13_C7x25
  · exact b13_C7x26
  · exact b13_C7x27
  · exact b13_C7x28
  · exact b13_C7x29
  · exact b13_C7x30
  · exact b13_C7x31
  · exact b13_C7x32
  · exact b13_C7x33
  · exact b13_C7x34
  · exact b13_C7x35
  · exact b13_C7x36
  · exact b13_C7x37
  · exact b13_C7x38
  · exact b13_C7x39
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x0 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x1 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x2 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x3 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x4 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x5 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x6 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x7 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x8 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x9 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x10 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x11 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x12 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x13 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x14 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x15 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x16 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x17 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x18 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x19 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (19*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C8x20 : levelOK false b13_T b13_t 7 (b13_D7.map Prod.fst) ((b13_D8.drop (20*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I8 : LevelN false b13_T 8 b13_D8 := levelStep b13_B b13_W b13_I7 (chunks 16 b13_D8 21 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C8x0
  · exact b13_C8x1
  · exact b13_C8x2
  · exact b13_C8x3
  · exact b13_C8x4
  · exact b13_C8x5
  · exact b13_C8x6
  · exact b13_C8x7
  · exact b13_C8x8
  · exact b13_C8x9
  · exact b13_C8x10
  · exact b13_C8x11
  · exact b13_C8x12
  · exact b13_C8x13
  · exact b13_C8x14
  · exact b13_C8x15
  · exact b13_C8x16
  · exact b13_C8x17
  · exact b13_C8x18
  · exact b13_C8x19
  · exact b13_C8x20
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C9x0 : levelOK false b13_T b13_t 8 (b13_D8.map Prod.fst) ((b13_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C9x1 : levelOK false b13_T b13_t 8 (b13_D8.map Prod.fst) ((b13_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I9 : LevelN false b13_T 9 b13_D9 := levelStep b13_B b13_W b13_I8 (chunks 16 b13_D9 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C9x0
  · exact b13_C9x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C10x0 : levelOK false b13_T b13_t 9 (b13_D9.map Prod.fst) ((b13_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I10 : LevelN false b13_T 10 b13_D10 := levelStep b13_B b13_W b13_I9 (chunks 16 b13_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C10x0
  ))
theorem b13_L : LowN false b13_R b13_T 11 := lowSearch b13_B b13_I10 (by decide +kernel)
def b14_T : Nat := 0xeae0c8c0a8a08800eaa0c880a8a08800
def b14_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,17,21),(3,3,11),(4,5,21),(5,7,39),(6,38,102)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN false b14_R b14_T (0xffffffffffffffff,11,[5, 4, 1, 3, 2, 0]) := mkSlice (w:=0) b14_B b13_B b13_L (by decide +kernel)
def b14_Z : List SliceD := [(0xffffffffffffffff,11,[5, 4, 1, 3, 2, 0])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN false b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut false b14_Z),[],[],[[]])
theorem b14_W : TabsP false b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_P : List Nat := [0]
noncomputable def b14_D11 : List StD := ([
([w0,w1,w2,w3,w4,w150,w304],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
def b14_D10 : List StD := []
theorem b14_I10 : LevelN false b14_T 10 b14_D10 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C11x0 : levelOK false b14_T b14_t 10 (b14_D10.map Prod.fst) ((b14_D11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I11 : LevelN false b14_T 11 b14_D11 := levelStep b14_B b14_W b14_I10 (chunks 16 b14_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C11x0
  ))
theorem b14_L : LowN false b14_R b14_T 12 := lowSearch b14_B b14_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b14_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b14_T
theorem graph_proper : proper graph := (baseOK_ok b14_B).prop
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
  have b := baseOK_ok b14_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b14_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b14_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (28075869665040862702382600796202039295 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.not, [18]⟩]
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
  exact excludes b14_L k (lt_of_le_of_lt (hk.trans le) small) run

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
    exact excludes b11_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96314__k13

theorem PEqualNP.Outside.V_meta_96314__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28075869665040862702382600796202039295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28075869665040862702382600796202039295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96314__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96314__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96314__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96314__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
