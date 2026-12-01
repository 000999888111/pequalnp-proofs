import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96984__k13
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
  bif Nat.blt i 186 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 225 then (match t.seps[i-186]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 234 then (match t.kws[i-225]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-234]? with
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
      cases h1 : Nat.blt i 186
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 225
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 234
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-234]? with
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
            cases hg : t.kws[i-225]? with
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
          cases hg : t.seps[i-186]? with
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
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w6 : Nat := 0x55005500550055005500550055005500
def w7 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w8 : Nat := 0x55550000555500005555000055550000
def w9 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w10 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w11 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w12 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w13 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w14 : Nat := 0xf000f000f000f000f000f000f000f000
def w15 : Nat := 0xf000f000f000f000f000f000f000f0
def w16 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w17 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w18 : Nat := 0xff000000ff000000ff000000ff000000
def w19 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w20 : Nat := 0xff000000ff000000ff000000ff00
def w21 : Nat := 0xff000000ff000000ff000000ff0000
def w22 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w23 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa
def w24 : Nat := 0xffff5500ffff5500ffff5500ffff5500
def w25 : Nat := 0xaaff0000aaff0000aaff0000aaff0000
def w26 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w27 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa
def w28 : Nat := 0xff55ff00ff55ff00ff55ff00ff55ff00
def w29 : Nat := 0xaa00ff00aa00ff00aa00ff00aa00ff00
def w30 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w31 : Nat := 0xc000c000c000c000c000c000c000c000
def w32 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w33 : Nat := 0xc000c000c000c000c000c000c000c0
def w34 : Nat := 0x3f003f003f003f003f003f003f003f00
def w35 : Nat := 0xc0c00000c0c00000c0c00000c0c00000
def w36 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w37 : Nat := 0xc0c00000c0c00000c0c00000c0c0
def w38 : Nat := 0x3f3f00003f3f00003f3f00003f3f0000
def w39 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w40 : Nat := 0x30f030f030f030f030f030f030f030f0
def w41 : Nat := 0xcc000000cc000000cc000000cc000000
def w42 : Nat := 0xffffcc00ffffcc00ffffcc00ffffcc00
def w43 : Nat := 0xcc000000cc000000cc000000cc00
def w44 : Nat := 0x33ff000033ff000033ff000033ff0000
def w45 : Nat := 0xf030f030f030f030f030f030f030f030
def w46 : Nat := 0xcc000000cc000000cc000000cc0000
def w47 : Nat := 0xffff00ccffff00ccffff00ccffff00cc
def w48 : Nat := 0xcc000000cc000000cc000000cc
def w49 : Nat := 0xff330000ff330000ff330000ff330000
def w50 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w51 : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w52 : Nat := 0x3300ff003300ff003300ff003300ff00
def w53 : Nat := 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w54 : Nat := 0xf0f03030f0f03030f0f03030f0f03030
def w55 : Nat := 0xff00ffccff00ffccff00ffccff00ffcc
def w56 : Nat := 0xff003300ff003300ff003300ff003300
def w57 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w58 : Nat := 0xf0000000f0000000f0000000f0000000
def w59 : Nat := 0xfffff000fffff000fffff000fffff000
def w60 : Nat := 0xf0000000f0000000f0000000f000
def w61 : Nat := 0xfff00000fff00000fff00000fff0000
def w62 : Nat := 0xaafaaafaaafaaafaaafaaafaaafaaafa
def w63 : Nat := 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w64 : Nat := 0xf0000000f0000000f0000000f00000
def w65 : Nat := 0xffff00f0ffff00f0ffff00f0ffff00f0
def w66 : Nat := 0xf0000000f0000000f0000000f0
def w67 : Nat := 0xff0f0000ff0f0000ff0f0000ff0f0000
def w68 : Nat := 0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w69 : Nat := 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w70 : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def w71 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w72 : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w73 : Nat := 0xff00fff0ff00fff0ff00fff0ff00fff0
def w74 : Nat := 0xff000f00ff000f00ff000f00ff000f00
def w75 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w76 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w77 : Nat := 0xffccccccffccccccffccccccffcccccc
def w78 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w79 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w80 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w81 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w82 : Nat := 0x55555500555555005555550055555500
def w83 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w84 : Nat := 0x33333300333333003333330033333300
def w85 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w86 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w87 : Nat := 0xcccc00cccccc00cccccc00cccccc00cc
def w88 : Nat := 0xf0f000f0f0f000f0f0f000f0f0f000f0
def w89 : Nat := 0xcc00cccccc00cccccc00cccccc00cccc
def w90 : Nat := 0xf000f0f0f000f0f0f000f0f0f000f0f0
def w91 : Nat := 0x50f0f00050f0f00050f0f00050f0f0
def w92 : Nat := 0xcccc4400cccc4400cccc4400cccc4400
def w93 : Nat := 0xcc44cc00cc44cc00cc44cc00cc44cc
def w94 : Nat := 0xf050f000f050f000f050f000f050f000
def w95 : Nat := 0xffffc000ffffc000ffffc000ffffc000
def w96 : Nat := 0x3fff00003fff00003fff00003fff0000
def w97 : Nat := 0xffc0ff00ffc0ff00ffc0ff00ffc0ff00
def w98 : Nat := 0x3f00ff003f00ff003f00ff003f00ff00
def w99 : Nat := 0x30f0f0f030f0f0f030f0f0f030f0f0f0
def w100 : Nat := 0xf0f0f030f0f0f030f0f0f030f0f0f030
def w101 : Nat := 0xc0f0f000c0f0f000c0f0f000c0f0f0
def w102 : Nat := 0xf0c0f000f0c0f000f0c0f000f0c0f000
def w103 : Nat := 0xccccccc0ccccccc0ccccccc0ccccccc
def w104 : Nat := 0xccccc000ccccc000ccccc000ccccc000
def w105 : Nat := 0xcccccc0ccccccc0ccccccc0ccccccc0c
def w106 : Nat := 0xccc0cc00ccc0cc00ccc0cc00ccc0cc
def w107 : Nat := 0xffff0000ffff0000ffff0000ffff00
def w108 : Nat := 0xffffffff00000000ffffffff00000000
def w109 : Nat := 0x88888888888888888888888888888888
def w110 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w111 : Nat := 0x22222222222222222222222222222222
def w112 : Nat := 0x44444444444444444444444444444444
def w113 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w114 : Nat := 0xfafafafafafafafafafafafafafafafa
def w115 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w116 : Nat := 0x50505050505050505050505050505050
def w117 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w118 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w119 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w120 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w121 : Nat := 0x30303030303030303030303030303030
def w122 : Nat := 0xffccffccffccffccffccffccffccffcc
def w123 : Nat := 0x33003300330033003300330033003300
def w124 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w125 : Nat := 0xf000f000f000f000f000f000f000f00
def w126 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w127 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w128 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w129 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w130 : Nat := 0xcececececececececececececececece
def w131 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w132 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w133 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w134 : Nat := 0xeecceecceecceecceecceecceecceecc
def w135 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w136 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w137 : Nat := 0x50f050f050f050f050f050f050f050f0
def w138 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w139 : Nat := 0x33223322332233223322332233223322
def w140 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w141 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w142 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w143 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w144 : Nat := 0xbabababababababababababababababa
def w145 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w146 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w147 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w148 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w149 : Nat := 0x55445544554455445544554455445544
def w150 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w151 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w152 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w153 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w154 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w155 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w156 : Nat := 0x55505550555055505550555055505550
def w157 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w158 : Nat := 0x33303330333033303330333033303330
def w159 : Nat := 0x66666666666666666666666666666666
def w160 : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w161 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w162 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w163 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w164 : Nat := 0xaa000000aa000000aa000000aa000000
def w165 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w166 : Nat := 0xaa000000aa000000aa000000aa00
def w167 : Nat := 0x55ff000055ff000055ff000055ff0000
def w168 : Nat := 0xcc44cc44cc44cc44cc44cc44cc44cc44
def w169 : Nat := 0xaa000000aa000000aa000000aa0000
def w170 : Nat := 0xffff00aaffff00aaffff00aaffff00aa
def w171 : Nat := 0xaa000000aa000000aa000000aa
def w172 : Nat := 0xff550000ff550000ff550000ff550000
def w173 : Nat := 0x4444cccc4444cccc4444cccc4444cccc
def w174 : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w175 : Nat := 0x5500ff005500ff005500ff005500ff00
def w176 : Nat := 0xff00ffaaff00ffaaff00ffaaff00ffaa
def w177 : Nat := 0xff005500ff005500ff005500ff005500
def w178 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w179 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w180 : Nat := 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w181 : Nat := 0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w182 : Nat := 0x44cccccc44cccccc44cccccc44cccccc
def w183 : Nat := 0x50f0f0f050f0f0f050f0f0f050f0f0f0
def w184 : Nat := 0xcccc8800cccc8800cccc8800cccc8800
def w185 : Nat := 0xf0f0a000f0f0a000f0f0a000f0f0a000
def w186 : Nat := 0xcc44cccccc44cccccc44cccccc44cccc
def w187 : Nat := 0xcccccc44cccccc44cccccc44cccccc44
def w188 : Nat := 0xf0f0f050f0f0f050f0f0f050f0f0f050
def w189 : Nat := 0xcc88cc00cc88cc00cc88cc00cc88cc
def w190 : Nat := 0xf0a0f000f0a0f000f0a0f000f0a0f0
def w191 : Nat := 0x22aaaaaa22aaaaaa22aaaaaa22aaaaaa
def w192 : Nat := 0xaaaa8800aaaa8800aaaa8800aaaa8800
def w193 : Nat := 0xf0f0c000f0f0c000f0f0c000f0f0c000
def w194 : Nat := 0xaa22aaaaaa22aaaaaa22aaaaaa22aaaa
def w195 : Nat := 0xaaaaaa22aaaaaa22aaaaaa22aaaaaa22
def w196 : Nat := 0xaa88aa00aa88aa00aa88aa00aa88aa
def w197 : Nat := 0xf0c0f000f0c0f000f0c0f000f0c0f0
def w198 : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a0
def w199 : Nat := 0x505050005050500050505000505050
def w200 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c0
def w201 : Nat := 0x303030003030300030303000303030
def w202 : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a000
def w203 : Nat := 0x50505000505050005050500050505000
def w204 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c000
def w205 : Nat := 0x30303000303030003030300030303000
def w206 : Nat := 0x4444cc444444cc444444cc444444cc44
def w207 : Nat := 0x2222aa222222aa222222aa222222aa22
def w208 : Nat := 0xffffccccffffccccffffccccffffcccc
def w209 : Nat := 0x33330000333300003333000033330000
def w210 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w211 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w212 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w213 : Nat := 0x70707070707070707070707070707070
def w214 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w215 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w216 : Nat := 0xecececececececececececececececec
def w217 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w218 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w219 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w220 : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def w221 : Nat := 0x33332222333322223333222233332222
def w222 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w223 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w224 : Nat := 0x54545454545454545454545454545454
def w225 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w226 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w227 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w228 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w229 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w230 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w231 : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w232 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w233 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w234 : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w235 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w236 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w237 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w238 : Nat := 0x55554444555544445555444455554444
def w239 : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w240 : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w241 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w242 : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w243 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w244 : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w245 : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w246 : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w247 : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w248 : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w249 : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w250 : Nat := 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w251 : Nat := 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w252 : Nat := 0xffffffffffffffff0000000000000000
def w253 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w254 : Nat := 0xcccccccc00000000cccccccc00000000
def w255 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w256 : Nat := 0xff00ff0000000000ff00ff0000000000
def w257 : Nat := 0xffff000000000000ffff000000000000
def w258 : Nat := 0xa000a000a000a000a000a000a000a000
def w259 : Nat := 0xa0a00000a0a00000a0a00000a0a00000
def w260 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def w261 : Nat := 0xaa00aa0000000000aa00aa0000000000
def w262 : Nat := 0xaaaa000000000000aaaa000000000000
def w263 : Nat := 0xf000f00000000000f000f00000000000
def w264 : Nat := 0xf0f0000000000000f0f0000000000000
def w265 : Nat := 0xff00000000000000ff00000000000000
def w266 : Nat := 0xfcccfcccf000f000fcccfcccf000f000
def w267 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w268 : Nat := 0xffffffffffffffffaaaaaaaaaaaaaaaa
def w269 : Nat := 0xcccccccccccccccc0000000000000000
def w270 : Nat := 0xff00ff00ff00ff000000000000000000
def w271 : Nat := 0xffffffffffffffffff00ff00ff00ff00
def w272 : Nat := 0xffff0000ffff00000000000000000000
def w273 : Nat := 0xffffffffffffffffffff0000ffff0000
def w274 : Nat := 0x88008800880088008800880088008800
def w275 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def w276 : Nat := 0xffff8888ffff8888ffff8888ffff8888
def w277 : Nat := 0xffffffffffffffff8888888888888888
def w278 : Nat := 0xffffffffffffffffaa00aa00aa00aa00
def w279 : Nat := 0xffaaffaaffaaffaa0000000000000000
def w280 : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w281 : Nat := 0xffffaaaaffffaaaa0000000000000000
def w282 : Nat := 0xcccccccccccccccc8888888888888888
def w283 : Nat := 0xff00ff00ff00ff00aa00aa00aa00aa00
def w284 : Nat := 0xffffffffffffffffcc00cc00cc00cc00
def w285 : Nat := 0xffffffffff00ff00ffffffff00000000
def w286 : Nat := 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00
def w287 : Nat := 0xcccccccccccccccccc00cc00cc00cc00
def w288 : Nat := 0xffffffffffff0000ffffffff00000000
def w289 : Nat := 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000
def w290 : Nat := 0xcccccccccccccccccccc0000cccc0000
def w291 : Nat := 0xff00ff00ff00ff00ff000000ff000000
def w292 : Nat := 0xffff8800ffff8800ffff8800ffff8800
def w293 : Nat := 0xffffffff88008800ffffffff88008800
def w294 : Nat := 0xffffffffffffffff8800880088008800
def w295 : Nat := 0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
def w296 : Nat := 0x88888800888888008888880088888800
def w297 : Nat := 0x88888888888888888800880088008800
def w298 : Nat := 0x88888888888888888888000088880000
def w299 : Nat := 0xaa00aa00aa00aa00aa000000aa000000
def w300 : Nat := 0xcccccccc88880000cccccccc88880000
def w301 : Nat := 0xff00ff00aa000000ff00ff00aa000000
def w302 : Nat := 0xffffffffffaaff00ffffffffffaaff00
def w303 : Nat := 0xffffffffaaaa00000000000000000000
def w304 : Nat := 0xffffffffffffffffffffffffaaaa0000
def w305 : Nat := 0xeeaacc00eeaacc00eeaacc00eeaacc00
def w306 : Nat := 0xffaaff00ffaaff00aaaa0000aaaa0000
def w307 : Nat := 0xcc008800cc008800cc008800cc008800
def w308 : Nat := 0xffccff88ffccff88ffccff88ffccff88
def w309 : Nat := 0xcccc8888cccc88880000000000000000
def w310 : Nat := 0xffffffffffffffffcccc8888cccc8888
def w311 : Nat := 0xff00aa00ff00aa000000000000000000
def w312 : Nat := 0xffffffffffffffffff00aa00ff00aa00
def w313 : Nat := 0xffffaaaaffffaaaaff00aa00ff00aa00
def w314 : Nat := 0xcc00cc00cc00cc008800880088008800
def w315 : Nat := 0xeeaa0000eeaa0000eeaa0000eeaa0000
def w316 : Nat := 0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
def w317 : Nat := 0xcc00cc00cc00cc00cc000000cc000000
def w318 : Nat := 0xaaaaaaaaaa00aa00aaaaaaaa00000000
def w319 : Nat := 0xffffffffffaaffaaffffffffaaaaaaaa
def w320 : Nat := 0xffff0000ff000000ffff000000000000
def w321 : Nat := 0xffffffffffffff00ffffffffffff0000
def w322 : Nat := 0xcccc0000cccc0000cc000000cc000000
def w323 : Nat := 0xffffffff88888800ffffffff88888800
def w324 : Nat := 0xffffffffaa00aa00ffffffffaa000000
def w325 : Nat := 0xffffffffffffffffff00ff00aa000000
def w326 : Nat := 0xcccccccccc88cc00cccccccccc88cc00
def w327 : Nat := 0xffffffffffaaff000000000000000000
def w328 : Nat := 0xffffffffffaaff00ffffffffaaaa0000
def w329 : Nat := 0xffccff88ffccff880000000000000000
def w330 : Nat := 0xff00ff00ff00ff00cc008800cc008800
def w331 : Nat := 0xcccc8888cccc8888cc008800cc008800
def w332 : Nat := 0xffffffffff00aa00ffffffff00000000
def w333 : Nat := 0xcccccccccccccccccc008800cc008800
def w334 : Nat := 0xffffaaaaff00aa00ffffaaaa00000000
def w335 : Nat := 0xffffffffcc00cc00ffffffff88008800
def w336 : Nat := 0xffffaaaaffffaa00ffffaaaaffff0000
def w337 : Nat := 0xcccccccccc88cc88cccccccc88888888
def w338 : Nat := 0xffff0000ffaa0000ffff0000aaaa0000
def w339 : Nat := 0xaaaaaaaaaaaaaa00aaaaaaaaaaaa0000
def b0_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(12,4),(12,8),(11,3)],[],[[]])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b0_D3 : List StD := [
([w0,w1,w2,w3],[[186,187],[188,189],[190,191,192],[186,188,193],[186,191,194],[188,193]])]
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
def b1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b1_R : List Nat := [0, 1, 2]
def b1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[(3,2),(5,4),(3,1),(6,4),(5,1),(6,2)],[],[[]])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b1_D3 : List StD := [
([w0,w1,w2],[[186,187,188,189],[186,187,190,191],[188,189,190,191]])]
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
def b2_T : Nat := 0xffc8e000ffc8e000ffc8e000ffc8e000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[(13,12),(19,18),(14,12),(19,17),(13,9),(13,5),(19,3),(24,8),(22,18),(24,16),(22,20),(25,17),(22,6),(14,10),(25,9),(14,6),(26,10),(26,18),(28,12),(28,20),(13,21),(24,18),(19,11),(24,12),(29,21)],[],[[]])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b2_D7 : List StD := [
([w0,w1,w2,w3,w4],[[186,187,0,188,189],[186,187,0,190,1],[186,187,0,191,234],[186,187,0,192,234],[190,0,188,189,1,234],[191,0,188,189,234],[188,189,0,193,234],[190,1,194,195,234],[190,194,1,192,234],[191,195,192,193,234]])]
noncomputable def b2_D6 : List StD := [
([w0,w1,w2,w3,w5,w4],[[0,186,188,189],[0,186,190,1],[0,191,2],[2,187],[2,0],[0,1,190],[0,191,188,189],[2,0,196],[0,188,189],[1,190,194],[2,1,194],[1,190,194],[0],[191,192,193,197],[2,198,234]]),
([w6,w0,w1,w2,w3,w4],[[2,186],[2,0,188],[2,1,199],[0],[2,193,234],[2,1],[2,0],[0,2],[2,0],[0,1,190],[0,191,188,189],[0,188,189],[1,190,194],[1,190,194],[191,197,192,193]]),
([w0,w1,w2,w3,w4,w7],[[2,1],[2,0],[2,0],[0,2],[2,186],[0,1,190],[0,191,188,189],[0,188,189],[2,0,188],[1,190,194],[1,190,194],[2,1,199],[191,195,192,200],[2,201,234],[0]]),
([w8,w0,w1,w2,w3,w4],[[2,187],[2,0,196],[2,1,194],[2,195,234],[0],[2,1],[2,0],[2,0],[0,2],[0,1,190],[0,191,188,189],[0,188,189],[1,190,194],[1,190,194],[191,195,192,200]]),
([w0,w9,w1,w2,w3,w4],[[0,186,234],[0,186,187],[0,186,187],[0,186,187],[0,186,187],[1],[0],[191,201,234],[192,198,234],[0,1],[0,191,189,234],[0,189,193,234],[1,190,195,234],[1,190,192,234],[191,195,192,193]]),
([w0,w10,w1,w2,w3,w4],[[0,186,234],[0,186,187],[0,186,187],[0,186,187],[0,186,187],[188,0,234],[190,199,1,234],[0],[192,202,234],[0,190,189,196],[0,191,234],[0,189,193,234],[190,194,191,195],[190,194,192,198],[191,195,192,193]]),
([w11,w0,w1,w2,w3,w4],[[0,186,187],[189,0,234],[190,194,1,234],[0],[192,193,234],[0,186,187],[0,186,187],[0,186,187],[0,186,187],[0,190,188,234],[0,191,234],[0,188,193,234],[190,194,191,195],[190,194,192,198],[191,195,192,193]]),
([w0,w12,w1,w2,w3,w4],[[0,186,187],[0,186,187],[0,186,187],[0,186,187],[0,186,187],[189,0,234],[190,194,1,234],[191,203,234],[0],[0,190,188,234],[0,191,188,234],[0,193,234],[190,194,191,195],[190,194,193,204],[191,195,193,234]]),
([w13,w0,w1,w2,w3,w4],[[0,186,234],[188,0,234],[190,199,1,234],[191,201,234],[0],[0,186,187],[0,186,187],[0,186,187],[0,186,187],[0,190,189,196],[0,191,189,234],[0,193,234],[190,194,191,195],[190,194,193,204],[191,195,193,234]]),
([w0,w1,w14,w2,w3,w4],[[1,186,187],[1,186,187],[1,186,187],[1,186,187],[1,186,187],[188,189,0,234],[1,189,194,234],[188,189,195,203],[188,189,192,193],[190,1,234],[1],[192,204,234],[1,195,234],[1,192,194,234],[192,193,195,234]]),
([w15,w0,w1,w2,w3,w4],[[1,186,234],[188,196,0,234],[194,1,234],[1],[192,198,234],[1,186,187],[1,186,187],[1,186,187],[1,186,187],[1,190,199],[188,189,195,203],[188,189,192,193],[1,195,234],[1,190,192,234],[192,193,195,234]]),
([w0,w1,w16,w2,w3,w4],[[1,186,187],[1,186,234],[1,186,187],[1,186,187],[1,186,187],[188,196,0,234],[1,190,199],[191,201,188,189],[188,189,192,193],[194,1,234],[191,205,234],[1],[1,190,195,234],[1,192,234],[191,195,192,193]]),
([w17,w0,w1,w2,w3,w4],[[1,186,187],[188,189,0,234],[190,1,234],[191,195,234],[1],[1,186,187],[1,186,187],[1,186,187],[1,186,187],[1,189,194,234],[191,201,188,189],[188,189,192,193],[1,194,195,234],[1,192,234],[191,195,192,193]]),
([w0,w1,w2,w18,w3,w4],[[186,187,188,189],[186,187,190,199],[186,0,2,234],[186,187,191,201],[186,187,192,198],[190,199,188,189],[188,0,234],[191,201,188,189],[188,189,192,234],[190,1,234],[190,194,191,234],[190,194,192,198],[195,234],[193,234],[191,192,206,234]]),
([w0,w1,w2,w3,w4,w19],[[186,187,188,189],[186,187,190,199],[186,187,195,197],[186,187,193,200],[186,0,2,234],[190,199,188,189],[188,189,195,203],[188,189,193,202],[188,0,234],[190,194,195,205],[190,194,193,204],[190,1,234],[195,193,206,234],[191,234],[192,234]]),
([w20,w0,w1,w2,w3,w4],[[186,187,2,0],[188,189,0,234],[190,194,1,234],[191,234],[193,234],[186,187,188,189],[186,187,190,199],[186,187,195,197],[186,187,192,198],[190,199,188,189],[188,189,195,203],[188,189,192,234],[190,194,195,205],[190,194,192,198],[192,195,234]]),
([w21,w0,w1,w2,w3,w4],[[186,187,2,0],[188,189,0,234],[190,194,1,234],[195,234],[192,234],[186,187,188,189],[186,187,190,199],[186,187,191,201],[186,187,193,200],[190,199,188,189],[191,201,188,189],[188,189,193,202],[190,194,191,234],[190,194,193,204],[191,193,234]])]
noncomputable def b2_D5 : List StD := [
([w0,w1,w2,w3,w22,w4],[[186,188,189],[186,190,199],[186,191,201],[186,187,2],[186,198,2],[190,199],[191,201],[188,189],[188,189],[190,194],[190,1,234],[190,194],[191,197],[191,197],[192]]),
([w23,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191,195],[192],[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w0,w1,w2,w3,w4,w24],[[188,189],[190,199],[191,195],[187,193,2],[186,187,2],[190,199],[191,203],[188,189],[188,0,234],[190,194],[190,194],[190,199],[191,195],[191,195],[192]]),
([w0,w25,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,189],[190,194],[191,197],[192],[190,199],[191,201],[188,189],[190,194],[190,194],[191,197]]),
([w0,w1,w2,w26,w3,w4],[[188,189],[190,199],[186,187,2],[201,2],[187,192,198],[190,199],[188,0,234],[188,189],[188,189],[190,199],[190,194],[190,194],[191],[192,200],[201,192,200]]),
([w27,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191],[192,193],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[201,192,193]]),
([w0,w1,w2,w3,w28,w4],[[186,188,189],[186,190,199],[186,195,2],[186,187,2],[186,192,193],[190,199],[188,189],[188,189],[188,189],[190,194],[190,1,234],[190,194],[191],[192,193],[192,193]]),
([w29,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191],[192,200],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,200]]),
([w9,w1,w30,w2,w3,w4],[[1],[0],[0],[191,201],[192,198],[1],[0,190],[191,201],[189,192,193],[0],[186,187],[186,187],[190,191,195],[190,192,198],[191,195]]),
([w1,w30,w2,w3,w4],[[1],[0,1,190],[0,191,189,234],[0,189,193,234],[0],[2,186,187],[2,186,187],[1,190,195,234],[1,190,192,234],[191,195,192,193]]),
([w0,w31,w1,w2,w3,w4],[[186,2,0],[186,187],[186,187],[186,187],[186,187],[188],[199],[201],[192,234],[190,194],[191,203],[189,192,193],[190,194],[190,194],[191,195]]),
([w0,w1,w2,w3,w32,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[188,189],[190,201,234],[190,194,0],[190,192,198],[191],[201,192,193],[192,198]]),
([w33,w0,w1,w2,w3,w4],[[186,2,0],[196],[194],[201],[192,198],[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,191,195],[190,192,198],[191,195]]),
([w34,w0,w1,w2,w3,w4],[[186,187],[188,189,1],[190,194],[191],[192,193],[186,187],[186,187],[186,187],[186,187],[190,194],[201,189,234],[189,192,193],[190,194],[190,194],[201,192,193]]),
([w0,w35,w1,w2,w3,w4],[[186,2,0],[186,187],[186,187],[186,187],[186,187],[196],[194],[191,234],[198],[190,199],[191,201],[188,189],[190,191,195],[190,192,204],[191,195]]),
([w0,w1,w2,w3,w4,w36],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,194],[191,201],[189,198,234],[188,189,1],[190,194],[190,194],[190,194],[191,195],[191,201],[192]]),
([w37,w0,w1,w2,w3,w4],[[186,2,0],[188],[199],[191,201],[198],[186,187],[186,187],[186,187],[186,187],[190,194],[191,201],[189,192,193],[190,194],[190,194],[191,195]]),
([w38,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194,0],[191,195],[192],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[190,191,195],[190,198,234],[191,195]]),
([w11,w0,w9,w2,w3,w4],[[186,187],[188,189,1],[190,189,1],[201],[189,192,193],[186,188,234],[186,187],[186,187],[186,187],[199],[191,188,234],[188,192,198],[190,191,195],[190,192,198],[191,195]]),
([w0,w9,w12,w2,w3,w4],[[186,188,234],[186,187],[186,187],[186,187],[186,187],[188,189,1],[199],[191,201],[188,193,234],[190,189,1],[191,203],[192],[190,191,195],[190,193,204],[191,195]]),
([w0,w9,w1,w14,w3,w4],[[186,194,234],[186,187],[186,187],[186,187],[186,187],[188],[190,0],[194,195,234],[192,198],[190,0],[189,195,203],[189,192,193],[191],[190,192,204],[192,193]]),
([w17,w0,w9,w1,w3,w4],[[186,187],[190,0],[190,0],[190,191,195],[198],[186,194,234],[186,187],[186,187],[186,187],[188],[191,201],[192,194,234],[191,201],[189,192,193],[191,195]]),
([w10,w1,w39,w2,w3,w4],[[234],[0],[190,199],[0],[192,202],[186,187],[190,199],[0,191],[189,192,193],[186,187],[0],[186,187],[190,194],[190,194],[191,195]]),
([w1,w39,w2,w3,w4],[[2,0,186],[0,190,189,196],[0,191,189,234],[0,189,193,234],[2,186,187],[0],[2,186,187],[190,194,191,195],[190,194,192,198],[191,195,192,193]]),
([w11,w0,w10,w2,w3,w4],[[186,187],[2],[190,194],[0],[189,192,193],[186,188,234],[186,187],[186,187],[186,187],[190,199],[0],[188,192,202],[190,194],[190,194],[191,195]]),
([w40,w0,w1,w2,w3,w4],[[186,187],[188,189,196],[190],[191,195],[192,198],[186,187],[186,187],[186,187],[186,187],[199,189,196],[191,203],[189,192,193],[191,195],[199,192,198],[191,195]]),
([w0,w41,w1,w2,w3,w4],[[186,2,0],[186,187],[186,187],[186,187],[186,187],[234],[190,1,234],[203],[202],[190,199],[191,201],[188,189],[190,194],[190,194],[191,195]]),
([w0,w1,w2,w3,w4,w42],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[189,202,234],[188,189,234],[190,194],[190,194],[190,199],[191,195],[191,195],[192]]),
([w43,w0,w1,w2,w3,w4],[[186,2,0],[188],[190,199],[201],[202],[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[189,192,193],[190,194],[190,194],[191,195]]),
([w44,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191,195],[192],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[190,194],[190,194],[191,195]]),
([w0,w10,w12,w2,w3,w4],[[186,188,234],[186,187],[186,187],[186,187],[186,187],[188,189,234],[190,199],[201],[188,193,234],[190,194],[191,189,207],[192],[190,194],[190,194],[191,195]]),
([w0,w1,w45,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,189],[188,189],[191,203],[188,189],[190],[191,195],[192,204],[191,195],[192,198],[191,195]]),
([w46,w0,w1,w2,w3,w4],[[186,187],[189],[190,194],[203],[192],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,193,202],[190,194],[190,194],[191,195]]),
([w0,w1,w2,w3,w4,w47],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[188,189],[190,194],[190,194],[190,194],[191,195],[191,195],[193]]),
([w48,w0,w1,w2,w3,w4],[[186,2,0],[234],[190,1,234],[201],[192],[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w0,w1,w2,w3,w49,w4],[[186,187],[186,187],[186,187],[186,2,0],[186,187],[190,199],[191,201],[188,189,234],[188,192,234],[190,194],[190,1,234],[190,194],[191,195],[191,195],[193]]),
([w13,w11,w0,w2,w3,w4],[[188,189,234],[186,188,234],[190,199],[191,188,234],[192],[186,187],[190,194],[201],[189,193,234],[186,187],[186,187],[186,187],[190,194],[190,194],[191,195]]),
([w13,w0,w12,w2,w3,w4],[[186,188,234],[2],[190,199],[191,201],[0],[186,187],[186,187],[186,187],[186,187],[190,194],[191,203],[0],[190,194],[190,194],[191,195]]),
([w50,w0,w1,w2,w3,w4],[[186,187],[188,189],[190],[191,195],[192,204],[186,187],[186,187],[186,187],[186,187],[188,189],[191,201],[188,189],[191,195],[192,204],[191,195]]),
([w0,w1,w2,w3,w51,w4],[[186,187],[186,187],[186,187],[186,2,0],[186,187],[190,199],[188,203,207],[188,189,234],[188,193,202],[190,194],[190,1,234],[190,194],[191],[193,203,208],[192,193,0]]),
([w52,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191],[192,193],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,193]]),
([w0,w12,w1,w2,w18,w3],[[186,187],[186,187],[186,187],[186,193,200],[186,187],[189],[190,194],[192,193,0],[191,192,208],[190,199],[188,193,0],[191,201],[190,193,204],[190,194],[195]]),
([w20,w0,w12,w1,w2,w3],[[186,187],[202],[188,193,0],[190,194],[191],[186,187],[186,187],[186,187],[186,187],[189],[190,194],[192,195,203],[190,199],[188,195,203],[190,194]]),
([w13,w53,w1,w2,w3,w4],[[0],[234],[190,199],[191,201],[192],[186,187],[186,187],[186,187],[0],[190,199],[191,201],[0,193],[190,194],[190,194],[191,195]]),
([w53,w1,w2,w3,w4],[[2,0,186],[2,186,187],[2,186,187],[0],[0,190,189,196],[0,191,189,234],[0,189,193,234],[190,194,191,195],[190,194,192,204],[191,195,192,193]]),
([w0,w1,w54,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,189,196],[199,189,196],[191,201],[189,192,193],[190],[191,201],[192,204],[191,195],[199,192,204],[191,195]]),
([w0,w1,w2,w3,w55,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[188,189],[190,194],[190,194],[190,194],[191],[201,193,234],[192,193,0]]),
([w0,w1,w2,w56,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189,234],[201,189,234],[189,192,193],[190,199],[190,194],[190,194],[191],[192,193],[201,192,193]]),
([w13,w0,w1,w2,w18,w3],[[186,192,198],[188],[190,199],[202],[191,201],[186,187],[186,187],[186,193,200],[186,187],[190,199],[189,193,0],[191,201],[190,193,204],[190,194],[195]]),
([w13,w20,w0,w1,w2,w3],[[192,193,0],[186,192,198],[188],[190,199],[192,195,234],[186,187],[189,193,0],[190,194],[191],[186,187],[186,187],[186,187],[190,199],[189,195,203],[190,194]]),
([w57,w0,w1,w2,w3,w4],[[186,187],[189],[190,194],[191,203],[192,193],[186,187],[186,187],[186,187],[186,187],[190,194],[191,203],[188,192,193],[190,194],[190,194],[191,195]]),
([w15,w0,w1,w14,w3,w4],[[186,194,234],[188,196],[2],[1],[192,198],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[1],[190,192,204],[192,193]]),
([w0,w1,w58,w2,w3,w4],[[186,187],[186,2,0],[186,187],[186,187],[186,187],[188,0,234],[190,199],[191,201],[188,189],[234],[205],[204],[190,194],[190,194],[191,195]]),
([w0,w1,w2,w3,w4,w59],[[186,187],[186,187],[186,187],[186,187],[186,2,0],[188,189],[188,189],[188,189],[188,0,234],[194,195,205],[194,204,209],[190,194,234],[195,204,206],[191,195,1],[192]]),
([w60,w0,w1,w2,w3,w4],[[186,187],[188,189],[190],[191],[204],[186,187],[186,187],[186,187],[186,187],[188,189],[188,189],[188,189],[194,195,205],[192,198],[192,193]]),
([w61,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191,195],[192],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[190,194],[190,194],[191,195]]),
([w0,w1,w14,w16,w3,w4],[[186,187],[186,187],[186,194,234],[186,187],[186,187],[190,199],[188,196],[188,189],[188,189],[190,194,234],[191],[190,192,209],[194,195,234],[198],[192,193]]),
([w0,w1,w14,w2,w18,w4],[[186,187],[186,187],[186,187],[186,195,197],[186,187],[191,201],[188,189],[188,195,203],[188,189],[190],[191,195,1],[191,192,206],[194,195,1],[192,198],[193]]),
([w21,w0,w1,w14,w2,w4],[[186,187],[188,189],[205],[194,195,1],[192],[186,187],[186,187],[186,187],[186,187],[191,201],[188,189],[188,189],[190],[191,193,204],[194,193,204]]),
([w15,w62,w1,w2,w3,w4],[[0],[188,196],[234],[191],[192,198],[186,187],[186,187],[1],[186,187],[190,199],[188,189],[188,189],[1,195],[190,192,198],[192,193]]),
([w62,w1,w2,w3,w4],[[2,186,187],[2,1,199],[1],[2,186,187],[1,190,199],[191,203,188,189],[188,189,192,193],[1,190,195,234],[1,190,192,234],[191,195,192,193]]),
([w0,w63,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188],[190,199],[191,203],[192,198],[190,199],[191,203],[192,193],[190,191,195],[190,192,198],[191,195]]),
([w64,w0,w1,w2,w3,w4],[[186,2,0],[188,196],[194],[205],[198],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[190,191,195],[190,192,204],[191,195]]),
([w0,w1,w2,w3,w4,w65],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[188,189],[190,194],[190,194],[190,194],[198,195,234],[191,195,1],[192]]),
([w66,w0,w1,w2,w3,w4],[[186,2,0],[188,0,234],[234],[191],[198],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,193]]),
([w0,w1,w2,w3,w67,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[188,189],[190,191,195],[190,194,234],[190,198,234],[191,195],[191,195],[192]]),
([w17,w15,w0,w1,w3,w4],[[190,194,234],[186,187],[190,199],[190,195,234],[198],[186,194,234],[188,196],[191],[192,194,234],[186,187],[186,187],[186,187],[188,189],[188,189],[192,193]]),
([w15,w0,w1,w2,w18,w4],[[186,191,201],[191,201],[194],[205],[191,192,198],[186,187],[186,187],[186,195,197],[186,187],[190,199],[188,195,203],[188,189],[190,195,1],[190,192,198],[193]]),
([w15,w21,w0,w1,w2,w4],[[191,195,1],[186,191,201],[191,201],[194],[191,193,234],[186,187],[188,189],[190,195,1],[192],[186,187],[186,187],[186,187],[190,199],[188,189],[190,193,204]]),
([w1,w16,w2,w68,w3,w4],[[188,196],[190,199],[186,187],[191,201],[188,189],[234],[0],[191,205],[1],[186,187],[190,191,195],[1,192],[186,187],[1],[191,195]]),
([w1,w2,w68,w3,w4],[[1,190,199],[2,186,187],[191,201,188,189],[188,189,192,193],[2,1,199],[1,190,195,234],[1,190,192,234],[2,186,187],[1],[191,195,192,193]]),
([w69,w0,w1,w2,w3,w4],[[186,187],[188],[190,199],[191,201],[192,193],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[192,193],[190,191,195],[190,192,204],[191,195]]),
([w17,w0,w1,w16,w3,w4],[[186,187],[190,199],[2],[190,191,195],[209],[186,187],[186,194,234],[186,187],[186,187],[188,196],[191,201],[188,189],[191,205],[1],[191,195]]),
([w0,w1,w2,w3,w70,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[188,189],[190,205,234],[190,194,234],[190,192,204],[191],[192,193],[192,193]]),
([w71,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191],[192,193],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,193]]),
([w0,w72,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[189],[190,194],[191,203],[192,193],[190,194],[191,201],[188,192,193],[190,194],[190,194],[191,195]]),
([w0,w1,w2,w3,w73,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[188,189],[190,194],[190,194],[190,194],[195],[191,192,193],[192,193]]),
([w0,w1,w2,w74,w3,w4],[[186,187],[186,187],[186,2,0],[186,187],[186,187],[188,189],[188,0,234],[191,201],[188,189],[190,194,234],[191,194,234],[192,198],[195],[192,193],[191,192,193]]),
([w1,w2,w18,w3,w75,w4],[[190,199],[188,234],[191,201],[186,187],[188,189],[190,234],[190,194],[186,187],[190,194],[197],[0],[200],[186,187],[191,192,206],[186,187]]),
([w1,w2,w3,w75,w4],[[190,199,188,189],[191,201,188,189],[2,186,187],[188,189,192,200],[190,194,191,197],[2,186,187],[190,194,192,198],[2,186,187],[191,197,192,200],[2,186,187]]),
([w76,w1,w2,w18,w3,w4],[[186,187],[186,187],[2],[186,187],[186,187],[190,199],[188,0,234],[191,201],[188,189],[190,1,234],[190,194],[190,194],[195],[193],[191,192,206]]),
([w0,w2,w18,w3,w77,w4],[[186,187],[186,0,234],[186,187],[186,187],[186,187],[190,234],[190,194],[190,199],[190,194],[203],[234],[202],[191,201],[191,192,206],[188,189]]),
([w78,w0,w1,w2,w3,w4],[[186,187],[188],[190,199],[191,201],[192,193],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[192,193],[190,194],[190,194],[191,195]]),
([w78,w0,w2,w18,w3,w4],[[186,187],[190,199],[0],[191,201],[188,189],[186,187],[186,234],[186,187],[186,187],[190,234],[190,194],[190,194],[195],[193],[191,192,206]]),
([w78,w0,w2,w3,w4],[[186,187,188,189],[190,199,188,189],[191,201,188,189],[188,189,192,193],[186,187,190,199],[186,187,191,201],[186,187,192,198],[190,194,191,195],[190,194,192,198],[191,195,192,193]]),
([w0,w1,w18,w3,w79,w4],[[186,187],[186,1,234],[186,187],[186,187],[186,187],[188,234],[191,201],[190,199],[188,189],[205],[234],[204],[190,194],[191,192,206],[190,194]]),
([w80,w0,w1,w2,w3,w4],[[186,187],[188,189],[190],[191,195],[192,198],[186,187],[186,187],[186,187],[186,187],[188,189],[191,201],[188,189],[191,195],[192,198],[191,195]]),
([w80,w0,w1,w18,w3,w4],[[186,187],[190,199],[1],[190,194],[190,194],[186,187],[186,234],[186,187],[186,187],[188,234],[191,201],[188,189],[195],[193],[191,192,206]]),
([w80,w0,w1,w3,w4],[[186,187,190,199],[190,199,188,189],[190,194,191,195],[190,194,192,198],[186,187,188,189],[186,187,191,201],[186,187,192,198],[191,201,188,189],[188,189,192,193],[191,195,192,193]]),
([w20,w0,w1,w2,w18,w4],[[186,187],[191,201],[190,194],[2],[206],[186,187],[186,187],[186,195,197],[186,187],[190,199],[188,195,203],[188,189],[190,195,205],[190,194],[234]]),
([w20,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[191],[193],[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,195,234]]),
([w21,w0,w1,w2,w18,w3],[[186,187],[188,189],[190,194],[2],[206],[186,187],[186,187],[186,193,200],[186,187],[190,199],[188,193,202],[191,201],[190,193,204],[190,194],[234]]),
([w21,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[195],[192],[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[190,194],[190,194],[191,193,234]]),
([w0,w1,w2,w18,w3,w19],[[186,187],[186,187],[186,193,200],[186,187],[186,192,198],[190,199],[188,193,202],[188,189],[188,192,234],[190,193,204],[190,194],[190,192,198],[195],[234],[191]]),
([w0,w1,w2,w18,w4,w19],[[186,187],[186,187],[186,195,197],[186,187],[186,191,201],[190,199],[188,195,203],[188,189],[191,201],[190,195,205],[190,194],[190,191,234],[193],[234],[192]]),
([w81,w1,w2,w3,w4,w19],[[186,187],[186,187],[186,187],[186,187],[2],[190,199],[188,189],[188,189],[188,0,234],[190,194],[190,194],[190,1,234],[195,193,206],[201],[198]]),
([w82,w1,w2,w3,w4,w19],[[186,187],[186,187],[186,187],[186,187],[0],[190,199],[188,189],[188,189],[188,234],[190,194],[190,194],[190,234],[195,193,206],[191],[192]]),
([w82,w1,w2,w3,w4],[[2,186,187],[2,186,187],[2,186,187],[2,186,187],[190,199,188,189],[191,203,188,189],[188,189,192,193],[190,194,191,195],[190,194,192,204],[191,195,192,193]]),
([w0,w83,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188],[190,199],[191,203],[192,193,202],[190,199],[191,203],[193,202],[190,194],[190,194],[191,195]]),
([w0,w83,w2,w3,w4,w19],[[186,187],[186,187],[186,187],[186,187],[186,234],[190,199],[188,189],[188,189],[0],[190,194],[190,194],[190,234],[195,193,206],[191],[234]]),
([w0,w83,w2,w3,w4],[[186,187,188,189],[186,187,190,199],[186,187,191,195],[186,187,193,200],[190,199,188,189],[191,203,188,189],[188,189,193,202],[190,194,191,195],[190,194,193,204],[191,195,193,234]]),
([w84,w0,w2,w3,w4,w19],[[186,187],[190,199],[188,189],[188,189],[234],[186,187],[186,187],[186,187],[186,0,234],[190,194],[190,194],[190,234],[195,193,206],[201],[192]]),
([w0,w1,w85,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,189],[188,189],[188,189],[188,189],[190],[191,195,205],[192,204],[195,205],[192,204],[192,193]]),
([w0,w1,w85,w3,w4,w19],[[186,187],[186,187],[186,187],[186,187],[186,234],[190,199],[188,189],[188,189],[188,234],[190,194],[190,194],[1],[195,193,206],[234],[192]]),
([w0,w1,w85,w3,w4],[[186,187,188,189],[186,187,190,199],[186,187,195,197],[186,187,192,193],[190,199,188,189],[188,189,195,203],[188,189,192,193],[190,194,195,205],[190,194,192,204],[192,193,195,234]]),
([w86,w0,w1,w3,w4,w19],[[186,187],[190,199],[190,194],[190,194],[234],[186,187],[186,187],[186,187],[186,1,234],[188,189],[188,189],[188,234],[195,193,206],[191],[198]]),
([w20,w0,w1,w2,w3,w19],[[186,187],[188,189],[190,194],[206],[2],[186,187],[186,187],[186,187],[186,192,198],[190,199],[188,189],[188,192,234],[190,194],[190,192,198],[234]]),
([w21,w0,w1,w2,w4,w19],[[186,187],[188,189],[190,194],[206],[2],[186,187],[186,187],[186,187],[186,191,201],[190,199],[188,189],[191,201],[190,194],[190,191,234],[234]]),
([w0,w87,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[189],[190,194],[191,203],[192,193],[190,199],[191,203],[188,192,193],[190,194],[190,194],[191,195]]),
([w0,w1,w88,w2,w3,w4],[[186,187],[186,2,0],[186,187],[186,187],[186,187],[188,196],[190,199],[188,189],[188,189],[194],[191,195,205],[192,198],[190,195,205],[190,192,198],[192,193]]),
([w0,w1,w2,w18,w3,w4],[[186,187],[186,187],[186,2,0],[186,187],[186,187],[190,199],[188,0,234],[191,201],[188,189],[190,1,234],[190,194],[190,194],[195],[193],[191,192,206]]),
([w0,w1,w2,w3,w4,w19],[[186,187],[186,187],[186,187],[186,187],[186,2,0],[190,199],[188,189],[188,189],[188,0,234],[190,194],[190,194],[190,1,234],[195,193,206],[191],[192]]),
([w20,w21,w0,w1,w2,w3],[[234],[186,187],[188,189],[190,194],[191],[186,187],[188,189],[190,194],[195],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w20,w21,w0,w1,w2,w4],[[234],[186,187],[191,201],[190,194],[193],[186,187],[188,189],[190,194],[192],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w20,w21,w0,w1,w2],[[206,234],[186,187,191,201],[191,201,188,189],[190,194,191,193],[186,187,192,198],[188,189,192,195],[190,194,192,198],[186,187,188,189],[186,187,190,199],[190,199,188,189]]),
([w0,w89,w1,w2,w3,w4],[[186,2,0],[186,187],[186,187],[186,187],[186,187],[188],[190,199],[191,201],[192,193,202],[190,199],[191,201],[189,193,202],[190,194],[190,194],[191,195]]),
([w0,w1,w90,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,189],[188,189],[191,201],[188,189],[190],[191,195],[192,204],[191,195],[192,204],[191,195]])]
noncomputable def b2_D4 : List StD := [
([w91,w0,w1,w3,w4],[[186,187],[190,199],[190,194],[190,194],[186,187],[186,187],[186,187],[191,201],[188,189],[191,195]]),
([w0,w92,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w93,w0,w2,w3,w4],[[186,187],[190,199],[191,201],[188,189],[186,187],[186,187],[186,187],[190,194],[190,194],[191,195]]),
([w0,w1,w94,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,193]]),
([w11,w30,w2,w3,w4],[[186,187],[190,189,1],[201],[189,192,193],[0],[186,187],[186,187],[190,191,195],[190,192,198],[191,195]]),
([w12,w30,w2,w3,w4],[[186,187],[190,189,1],[191,203],[192],[0],[186,187],[186,187],[190,191,195],[190,193,204],[191,195]]),
([w1,w30,w14,w3,w4],[[1],[190,0],[189,195,203],[189,192,193],[186,187],[186,187],[186,187],[191],[190,192,204],[192,193]]),
([w17,w1,w30,w3,w4],[[190,0],[186,187],[190,191,195],[198],[1],[191,201],[189,192,193],[186,187],[186,187],[191,195]]),
([w0,w1,w2,w3,w95],[[186,187],[186,187],[186,187],[186,187],[190,194],[191,203],[188,189,193],[190,194],[190,194],[191,195]]),
([w96,w0,w1,w2,w3],[[186,187],[188,189],[190,194],[191,195],[186,187],[186,187],[186,187],[190,199],[191,201],[190,194]]),
([w0,w1,w14,w32,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[191],[190,192,204],[192,198]]),
([w11,w34,w0,w2,w4],[[203],[186,187],[190,194],[201,189],[186,187],[190,194],[191,195],[186,187],[186,187],[190,194]]),
([w0,w1,w2,w97,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[190,191,195],[190,192,204],[191,195]]),
([w98,w0,w1,w2,w4],[[186,187],[191,201],[190,194],[191,195],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w0,w12,w2,w3,w36],[[186,187],[186,187],[186,187],[186,187],[190,194],[191,203],[192],[190,194],[190,194],[191,201]]),
([w17,w38,w0,w1,w3],[[204],[186,187],[190,199],[190,198],[186,187],[188,189],[191,195],[186,187],[186,187],[191,201]]),
([w11,w39,w2,w3,w4],[[0],[190,194],[207],[189,192,193],[186,187],[0],[186,187],[190,194],[190,194],[191,195]]),
([w12,w39,w2,w3,w4],[[186,187],[190,194],[191,189,207],[192],[186,187],[0],[186,187],[190,194],[190,194],[191,195]]),
([w78,w0,w2,w3,w4],[[186,187],[190,199],[191,201],[188,189],[186,187],[186,187],[186,187],[190,194],[190,194],[191,195]]),
([w99,w0,w1,w3,w4],[[186,187],[190,199],[190,194],[190,194],[186,187],[186,187],[186,187],[191,201],[188,189],[191,195]]),
([w0,w12,w2,w3,w42],[[186,187],[186,187],[186,187],[186,187],[190,194],[191,203],[192],[190,194],[190,199],[191,195]]),
([w0,w83,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w0,w1,w100,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w13,w0,w2,w3,w49],[[186,188,192],[190,199],[191,201],[202],[186,187],[186,187],[186,189,196],[190,194],[190,189,196],[191,195]]),
([w101,w0,w1,w3,w4],[[186,187],[190,199],[190,194],[190,194],[186,187],[186,187],[186,187],[191,201],[188,189],[191,195]]),
([w11,w53,w2,w3,w4],[[186,187],[190,194],[201],[189,192,193],[186,187],[186,187],[0],[190,194],[190,194],[191,195]]),
([w11,w0,w2,w56,w4],[[186,187],[190,194],[203],[201,189],[186,187],[186,187],[186,187],[190,199],[190,194],[191,195]]),
([w53,w12,w2,w3,w4],[[0],[186,187],[186,187],[0],[190,194],[191,203],[192],[190,194],[190,194],[191,195]]),
([w0,w1,w102,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,193]]),
([w20,w0,w1,w2,w55],[[186,187],[188,189],[190,194],[191],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w62,w1,w14,w3,w4],[[186,187],[1],[1],[186,187],[190,199],[188,189],[188,189],[191],[190,192,204],[192,193]]),
([w103,w0,w2,w3,w4],[[186,187],[190,199],[191,201],[188,189],[186,187],[186,187],[186,187],[190,194],[190,194],[191,195]]),
([w80,w0,w1,w3,w4],[[186,187],[190,199],[190,194],[190,194],[186,187],[186,187],[186,187],[191,201],[188,189],[191,195]]),
([w0,w104,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,194],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w0,w1,w85,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,193]]),
([w1,w14,w68,w3,w4],[[190,199],[186,187],[188,189],[188,189],[186,187],[191],[190,192,209],[186,187],[1],[192,193]]),
([w0,w1,w14,w70,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[191],[190,205],[192,193]]),
([w17,w62,w1,w3,w4],[[186,187],[190,199],[190,191,195],[198],[186,187],[1],[186,187],[191,203],[188,189],[191,195]]),
([w21,w0,w1,w2,w65],[[186,187],[188,189],[190,194],[192],[186,187],[186,187],[186,187],[190,199],[191,201],[190,194]]),
([w0,w105,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w17,w0,w1,w3,w67],[[186,187],[190,199],[190,198],[204],[186,187],[186,187],[186,187],[191,201],[188,189],[191,195]]),
([w15,w0,w1,w74,w4],[[186,191,201],[191,201],[205],[191,194],[186,187],[186,190,199],[186,187],[190,199],[188,189],[190,195]]),
([w17,w1,w68,w3,w4],[[190,199],[1],[190,191,195],[209],[186,187],[191,201],[188,189],[186,187],[1],[191,195]]),
([w106,w0,w2,w3,w4],[[186,187],[190,194],[191,201],[188,189],[186,187],[186,187],[186,187],[190,194],[190,194],[191,195]]),
([w2,w3,w75,w77,w4],[[190,194],[186,187],[190,199],[190,194],[186,187],[191,201],[191,192,206],[186,187],[186,187],[188,189]]),
([w78,w2,w3,w75,w4],[[190,199],[191,201],[186,187],[188,189],[190,194],[186,187],[190,194],[186,187],[191,197],[186,187]]),
([w1,w3,w75,w79,w4],[[191,201],[186,187],[190,199],[188,189],[186,187],[190,194],[191,210],[186,187],[186,187],[190,194]]),
([w80,w1,w3,w75,w4],[[190,199],[190,194],[186,187],[190,194],[191,201],[186,187],[188,189],[186,187],[191,197],[186,187]]),
([w76,w78,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[191,201],[188,189],[190,194],[190,194],[191,195]]),
([w76,w80,w1,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[190,194],[190,194],[191,201],[188,189],[191,195]]),
([w0,w3,w77,w79,w4],[[186,187],[186,187],[186,187],[186,187],[191,201],[190,194],[191,192,206],[190,199],[188,189],[190,194]]),
([w80,w0,w3,w77,w4],[[186,187],[190,194],[190,199],[190,194],[186,187],[186,187],[186,187],[191,201],[191,203],[188,189]]),
([w78,w0,w3,w79,w4],[[186,187],[191,201],[190,199],[188,189],[186,187],[186,187],[186,187],[190,194],[191,205],[190,194]]),
([w78,w80,w0,w3,w4],[[190,199],[186,187],[191,201],[188,189],[186,187],[190,194],[190,194],[186,187],[186,187],[191,195]]),
([w20,w21,w0,w1,w2],[[206],[186,187],[191,201],[190,194],[186,187],[188,189],[190,194],[186,187],[186,187],[190,199]]),
([w0,w83,w2,w18,w3],[[186,187],[186,187],[186,193,200],[186,187],[190,199],[188,193,202],[191,208],[190,193,204],[190,194],[195]]),
([w107,w0,w1,w2,w3],[[186,192,198],[188,192,193],[190,192,198],[191,195],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w0,w1,w85,w18,w4],[[186,187],[186,187],[186,195,197],[186,187],[190,199],[188,195,203],[188,189],[190,195,205],[190,194],[193]]),
([w107,w0,w1,w2,w4],[[186,191,201],[191,201],[190,191,195],[191,195],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w81,w83,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[195,193,206]]),
([w81,w1,w85,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[195,193,206]]),
([w82,w83,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[191,203],[188,189],[190,194],[190,194],[191,195]]),
([w84,w82,w2,w3,w4],[[186,187],[190,199],[191,188,189],[188,189],[186,187],[186,187],[186,187],[190,194],[190,194],[192,193]]),
([w82,w1,w85,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[192,193]]),
([w86,w82,w1,w3,w4],[[186,187],[190,199],[190,194],[190,194],[186,187],[186,187],[186,187],[191,203],[188,189],[191,195]]),
([w0,w83,w85,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,199],[188,189],[188,189],[190,194],[190,194],[195,193,206]]),
([w86,w0,w83,w3,w4],[[186,187],[190,199],[190,194],[190,194],[186,187],[186,187],[186,187],[191,203],[188,189],[191,195]]),
([w20,w0,w83,w2,w3],[[186,187],[188,189],[190,194],[191],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w84,w0,w85,w3,w4],[[186,187],[190,199],[188,189],[188,189],[186,187],[186,187],[186,187],[190,194],[190,194],[192,193]]),
([w86,w84,w0,w3,w4],[[190,199],[186,187],[190,194],[190,194],[186,187],[191,188,201],[188,189],[186,187],[186,187],[201,195]]),
([w21,w0,w1,w85,w4],[[186,187],[188,189],[190,194],[192],[186,187],[186,187],[186,187],[190,199],[188,189],[190,194]]),
([w20,w107,w0,w1,w2],[[191],[186,187],[188,189],[190,194],[186,192,198],[188,192,195],[190,192,198],[186,187],[186,187],[190,199]]),
([w21,w107,w0,w1,w2],[[192],[186,187],[188,189],[190,194],[186,191,201],[191,201],[190,191,193],[186,187],[186,187],[190,199]])]
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C4x0 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C4x1 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C4x2 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C4x3 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C4x4 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 16 b2_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  · exact b2_C4x1
  · exact b2_C4x2
  · exact b2_C4x3
  · exact b2_C4x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x0 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x1 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x2 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x3 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x4 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x5 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x6 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x7 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 16 b2_D5 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  · exact b2_C5x1
  · exact b2_C5x2
  · exact b2_C5x3
  · exact b2_C5x4
  · exact b2_C5x5
  · exact b2_C5x6
  · exact b2_C5x7
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C6x0 : levelOK true b2_T b2_t 5 (b2_D5.map Prod.fst) ((b2_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C6x1 : levelOK true b2_T b2_t 5 (b2_D5.map Prod.fst) ((b2_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 16 b2_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  · exact b2_C6x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C7x0 : levelOK true b2_T b2_t 6 (b2_D6.map Prod.fst) ((b2_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 16 b2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  ))
theorem b2_L : LowN true b2_R b2_T 8 := lowSearch b2_B b2_I7 (by decide +kernel)
def b3_T : Nat := 0xffffeee0fc000000ffffeee0fc000000
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,36,37),(1,24,26),(2,24,28),(3,18,26),(4,10,26),(5,5,37)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x5555555555555555,8,[2, 1, 3, 4, 5]) := mkSlice (w:=0) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0x5555555555555555,8,[2, 1, 3, 4, 5])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b3_D8 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b3_D7 : List StD := []
theorem b3_I7 : LevelN true b3_T 7 b3_D7 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3_C8x0 : levelOK true b3_T b3_t 7 (b3_D7.map Prod.fst) ((b3_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b3_I8 : LevelN true b3_T 8 b3_D8 := levelStep b3_B b3_W b3_I7 (chunks 16 b3_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C8x0
  ))
theorem b3_L : LowN true b3_R b3_T 9 := lowSearch b3_B b3_I8 (by decide +kernel)
def b4_T : Nat := 0xffc8e00000000000ffc8e00000000000
def b4_R : List Nat := [0, 1, 2, 3, 4, 5]
def b4_E : List (Nat × Nat × Nat) := [(0,44,45),(1,44,46),(2,41,45),(3,37,45),(4,35,51),(5,13,45)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b4_B b2_B b2_L (by decide +kernel)
def b4_Z : List SliceD := [(0xffffffff00000000,8,[0, 1, 2, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],[[]])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b4_D8 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b4_D7 : List StD := []
theorem b4_I7 : LevelN true b4_T 7 b4_D7 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C8x0 : levelOK true b4_T b4_t 7 (b4_D7.map Prod.fst) ((b4_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I8 : LevelN true b4_T 8 b4_D8 := levelStep b4_B b4_W b4_I7 (chunks 16 b4_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C8x0
  ))
theorem b4_L : LowN true b4_R b4_T 9 := lowSearch b4_B b4_I8 (by decide +kernel)
def b5_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(7,6),(9,8),(7,5),(10,8),(7,3),(12,8),(9,1),(10,2),(12,4),(11,3),(13,5),(10,3),(14,6),(9,3),(9,5)],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b5_D5 : List StD := [
([w0,w1,w2,w3],[[186,187,188,189,234],[186,187,190,191,234],[186,187,192,193,234],[188,189,190,191,234],[188,189,192,193,234],[190,191,192,194,234]])]
noncomputable def b5_D4 : List StD := [
([w109,w0,w1,w2,w3],[[186],[188],[190,191],[192,195],[187,189,234],[190,191],[187,192,193],[190,191],[192,193],[190,191]]),
([w0,w1,w110,w2,w3],[[186,188,234],[187],[186,190,191],[186,192,193],[189],[188,190,191],[188,192,193],[190,191],[192,194],[190,191]]),
([w111,w0,w1,w2,w3],[[187],[188],[190,234],[192,193],[186,189,234],[186,190,191],[186,192,193],[190,191],[192,193],[190,191]]),
([w112,w0,w1,w2,w3],[[186],[189],[190,234],[192,193],[188,187,234],[190,191],[187,192,193],[188,190,191],[188,192,193],[190,191]]),
([w113,w0,w1,w2,w3],[[186],[188,189],[190],[192,196],[188,189],[187,191,234],[187,192,193],[188,189],[188,189],[192,194]]),
([w0,w1,w2,w114,w3],[[186,188,189],[186,190,234],[187],[186,192,193],[188,189],[188,189],[188,189],[191],[190,192,194],[192,193]]),
([w115,w0,w1,w2,w3],[[187],[188,234],[190],[192,193],[186,188,189],[186,191,234],[186,192,193],[188,189],[188,189],[192,194]]),
([w116,w0,w1,w2,w3],[[186],[188,234],[191],[192,194],[188,189],[190,187,234],[187,192,193],[188,189],[188,189],[190,192,194]]),
([w117,w0,w1,w2,w3],[[187],[188,234],[190,234],[192],[186,188,189],[186,190,191],[186,193,197],[188,189],[188,189],[190,191]]),
([w0,w1,w2,w3,w5],[[188,189],[190,191],[187,192,197],[186],[188,189],[188,189],[188,234],[190,191],[190,234],[193]]),
([w118,w0,w1,w2,w3],[[186],[188,189],[190,191],[192],[188,189],[190,191],[187,193,234],[188,189],[188,189],[190,191]]),
([w6,w0,w1,w2,w3],[[187],[188,189],[190,191],[193],[186,188,189],[186,190,191],[186,192,234],[188,189],[188,189],[190,191]]),
([w0,w9,w1,w2,w3],[[186,187],[186,187],[186,187],[186,187],[188],[190],[192,198],[189,191,234],[192,193],[192,194]]),
([w0,w1,w2,w119,w3],[[186,187],[186,187],[186,187],[186,187],[188,190,234],[189],[188,192,193],[191],[190,192,194],[192,193]]),
([w120,w0,w1,w2,w3],[[186,234],[189],[190],[192,193],[186,187],[186,187],[186,187],[188,191,234],[188,192,193],[192,194]]),
([w121,w0,w1,w2,w3],[[186,234],[188],[191],[192,194],[186,187],[186,187],[186,187],[190,189,234],[192,193],[190,192,194]]),
([w0,w10,w1,w2,w3],[[186,234],[186,187],[186,187],[186,187],[189],[190,234],[193],[188,190,191],[188,192,199],[190,191]]),
([w0,w1,w2,w3,w122],[[186,187],[186,187],[186,187],[186,234],[190,191],[189,193,199],[188],[190,191],[190,234],[192]]),
([w11,w0,w1,w2,w3],[[186,187],[188],[190,191],[193],[186,187],[186,187],[186,187],[190,191],[192,189,234],[190,191]]),
([w123,w0,w1,w2,w3],[[186,187],[189],[190,191],[192],[186,187],[186,187],[186,187],[188,190,191],[188,193,234],[190,191]]),
([w0,w1,w14,w2,w3],[[186,187],[186,234],[186,187],[186,187],[188,234],[188,189],[188,189],[191],[194],[190,192,200]]),
([w0,w1,w2,w3,w124],[[186,187],[186,187],[186,187],[186,234],[188,189],[188,189],[188,234],[191,194,200],[190],[192]]),
([w15,w0,w1,w2,w3],[[186,187],[188,189],[190],[194],[186,187],[186,187],[186,187],[188,189],[188,189],[192,191,234]]),
([w125,w0,w1,w2,w3],[[186,187],[188,189],[191],[192],[186,187],[186,187],[186,187],[188,189],[188,189],[190,194,234]])]
noncomputable def b5_D3 : List StD := [
([w109,w110,w2,w3],[[234],[186,190,191],[186,192,195],[190,191],[187,192,194],[190,191]]),
([w0,w1,w126,w3],[[186,188,189],[186,190,191],[186,192,193],[188,189],[188,189],[190,191]]),
([w0,w1,w127,w3],[[186,187],[186,187],[186,187],[188,190,189],[192,193],[190,191]]),
([w111,w112,w2,w3],[[234],[188,187],[188,187],[186,189],[186,189],[190,191]]),
([w0,w1,w128,w3],[[186,187],[186,187],[186,187],[188,190,191],[188,192,193],[190,191]]),
([w0,w129,w1,w3],[[186,190,187],[188,189],[187,192,193],[188,189],[190,191],[188,189]]),
([w113,w1,w114,w3],[[186,188,189],[234],[186,192,196],[188,189],[188,189],[187,192,193]]),
([w0,w130,w2,w3],[[186,188,189],[186,190,191],[186,192,193],[188,189],[188,189],[190,191]]),
([w0,w131,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[192,194]]),
([w115,w116,w1,w3],[[234],[188,190,187],[190,187],[186,191],[186,191],[188,189]]),
([w0,w132,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[190,192,194]]),
([w133,w0,w2,w3],[[186,188,187],[188,189],[188,189],[190,191],[187,192,193],[190,191]]),
([w0,w134,w2,w3],[[186,188,189],[186,190,191],[186,193,195],[188,189],[188,189],[190,191]]),
([w135,w0,w2,w3],[[186,187],[188,189],[188,189],[186,187],[186,187],[190,191]]),
([w0,w1,w136,w3],[[186,188,189],[186,190,191],[186,193,196],[188,189],[188,189],[190,191]]),
([w137,w0,w1,w3],[[186,187],[188,189],[190,191],[186,187],[186,187],[188,189]]),
([w0,w138,w2,w3],[[186,188,187],[190,191],[187,192,194],[188,189],[188,189],[190,191]]),
([w139,w0,w2,w3],[[186,187],[188,189],[188,189],[186,187],[186,187],[190,191]]),
([w0,w1,w140,w3],[[188,189],[186,190,187],[187,192,193],[188,189],[188,189],[190,191]]),
([w141,w0,w1,w3],[[186,187],[188,189],[190,191],[186,187],[186,187],[188,189]]),
([w118,w6,w1,w2],[[197],[186,192],[186,192],[188,189],[190,191],[188,189]]),
([w0,w9,w119,w3],[[186,187],[186,187],[186,187],[234],[188,192,198],[192,193]]),
([w142,w1,w2,w3],[[186,187],[186,187],[186,187],[188,190,191],[188,192,193],[190,191]]),
([w143,w1,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[192,194]]),
([w120,w121,w0,w3],[[234],[186,190,189],[190,189],[186,188,191],[188,191],[186,187]]),
([w144,w1,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[190,192,194]]),
([w145,w1,w2,w3],[[186,187],[186,187],[186,187],[190,191],[192,193],[190,191]]),
([w1,w39,w2,w3],[[186,187],[188,190,191],[188,192,195],[186,187],[186,187],[190,191]]),
([w146,w1,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[190,191]]),
([w0,w1,w147,w3],[[186,187],[186,187],[186,187],[188,190,191],[188,192,198],[190,191]]),
([w40,w0,w1,w3],[[186,187],[188,189],[190,191],[186,187],[186,187],[188,189]]),
([w148,w1,w2,w3],[[186,187],[186,187],[186,187],[190,191],[189,193,194],[190,191]]),
([w149,w1,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[190,191]]),
([w0,w1,w150,w3],[[186,187],[186,187],[186,187],[188,190,189],[192,193],[190,191]]),
([w151,w0,w1,w3],[[186,187],[188,189],[190,191],[186,187],[186,187],[188,189]]),
([w11,w123,w0,w2],[[199],[186,187],[188,193],[186,187],[190,191],[186,187]]),
([w1,w2,w152,w3],[[188,189],[186,187],[188,189],[186,187],[190,192,196],[186,187]]),
([w153,w1,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[190,191]]),
([w0,w2,w154,w3],[[186,187],[186,187],[186,187],[188,189],[190,192,198],[188,189]]),
([w57,w0,w2,w3],[[186,187],[188,189],[188,189],[186,187],[186,187],[190,191]]),
([w155,w1,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[193,194]]),
([w156,w1,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[190,191]]),
([w0,w157,w2,w3],[[186,187],[186,187],[186,187],[188,189],[188,189],[192,194]]),
([w158,w0,w2,w3],[[186,187],[188,189],[188,189],[186,187],[186,187],[190,191]]),
([w15,w125,w0,w1],[[200],[186,187],[188,189],[186,187],[188,189],[186,187]])]
noncomputable def b5_D2 : List StD := [
([w159,w2,w3],[[186,187],[186,187],[190,191]]),
([w160,w1,w3],[[186,187],[186,187],[188,189]]),
([w161,w0,w3],[[186,188,189],[188,189],[186,187]])]
def b5_D1 : List StD := []
theorem b5_I1 : LevelN true b5_T 1 b5_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C2x0 : levelOK true b5_T b5_t 1 (b5_D1.map Prod.fst) ((b5_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I2 : LevelN true b5_T 2 b5_D2 := levelStep b5_B b5_W b5_I1 (chunks 16 b5_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C3x0 : levelOK true b5_T b5_t 2 (b5_D2.map Prod.fst) ((b5_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C3x1 : levelOK true b5_T b5_t 2 (b5_D2.map Prod.fst) ((b5_D3.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C3x2 : levelOK true b5_T b5_t 2 (b5_D2.map Prod.fst) ((b5_D3.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := levelStep b5_B b5_W b5_I2 (chunks 16 b5_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C3x0
  · exact b5_C3x1
  · exact b5_C3x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C4x0 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C4x1 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 16 b5_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  · exact b5_C4x1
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
theorem b5_L : LowN true b5_R b5_T 6 := lowSearch b5_B b5_I5 (by decide +kernel)
def b6_T : Nat := 0xffe08000ffe08000ffe08000ffe08000
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,5,21)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xf0f0f0f0,6,[0, 1, 3, 4]) := mkSlice (w:=4) b6_B b5_B b5_L (by decide +kernel)
theorem b6_S1 : SliceN true b6_R b6_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b6_B b1_B b1_L (by decide +kernel)
def b6_Z : List SliceD := [(0xf0f0f0f0,6,[0, 1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(2,0,2),(2,1,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(2,2,3),(3,2,3)])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[(15,14),(21,20),(15,13),(22,20),(15,11),(22,18),(24,16),(22,6),(21,17),(21,5),(15,7),(24,8),(25,9),(25,17),(26,10),(26,18),(21,13),(22,14),(28,20),(28,12),(27,11),(24,11),(22,19),(24,19),(21,19)],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b6_D7 : List StD := [
([w0,w1,w2,w3,w4],[[186,187,0,188,189],[1,190,191],[186,187,0,192,234],[186,187,0,193,234],[1,190,194],[188,189,0,192,234],[188,189,0,195,234],[1,190,194],[1,190,194],[195,192,196,197,234]])]
noncomputable def b6_D6 : List StD := [
([w117,w0,w1,w2,w3,w4],[[186,0,234],[0,188,189],[190,194,1,2],[0],[195,198,234],[0,188,189],[2,0,191],[0,192,234],[0,187,193,234],[2,0,194],[0,188,189],[0,188,189],[2,190,194],[2,190,194],[195,197,192,234]]),
([w118,w0,w1,w2,w3,w4],[[187,0,234],[0,188,234],[190,194,1,3],[0],[195,193,234],[0,186,188,189],[3,0,191],[0,192,234],[0,186,193,234],[3,0,194],[0,188,189],[0,188,189],[3,190,194],[3,190,194],[195,197,192,234]]),
([w162,w0,w1,w2,w3,w4],[[187,0,234],[0,188,234],[190,194,1,4],[196,199,234],[0],[0,186,188,189],[4,0,191],[0,186,192,234],[0,193,234],[4,0,194],[0,188,189],[0,188,189],[4,190,194],[4,190,194],[196,192,193,197]]),
([w163,w0,w1,w2,w3,w4],[[186,0,234],[0,188,189],[190,194,1,5],[196,192,234],[0],[0,188,189],[5,0,191],[0,187,192,234],[0,193,234],[5,0,194],[0,188,189],[0,188,189],[5,190,194],[5,190,194],[196,192,193,197]]),
([w0,w10,w1,w2,w3,w4],[[0,186,187],[0,186,187],[0,186,191,6],[0,186,187],[0,186,187],[188,0,234],[6,190,194],[0],[195,200,234],[6,0,194],[0,192,234],[0,195,189,234],[6,190,194],[6,190,194],[195,197,192,234]]),
([w11,w0,w1,w2,w3,w4],[[0,186,234],[189,0,234],[190,191,1,7],[0],[195,193,234],[0,186,187],[7,0,191],[0,186,187],[0,186,187],[7,0,194],[0,192,234],[0,188,195,234],[7,190,194],[7,190,194],[195,197,192,234]]),
([w0,w12,w1,w2,w3,w4],[[0,186,234],[0,186,187],[0,186,191,8],[0,186,187],[0,186,187],[189,0,234],[8,190,191],[196,201,234],[0],[8,0,194],[0,188,192,234],[0,195,234],[8,190,194],[8,190,194],[196,192,195,197]]),
([w13,w0,w1,w2,w3,w4],[[0,186,187],[188,0,234],[190,194,1,9],[196,192,234],[0],[0,186,187],[9,0,191],[0,186,187],[0,186,187],[9,0,194],[0,189,192,234],[0,195,234],[9,190,194],[9,190,194],[196,192,195,197]]),
([w0,w1,w2,w18,w3,w4],[[186,187,188,189],[186,190,191,10],[186,0,234],[186,187,196,234],[186,187,195,193],[10,190,194],[188,0,234],[188,189,196,234],[188,189,195,193],[10,190,234],[10,190,194],[10,190,194],[192,234],[197,234],[196,195,202,234]]),
([w0,w1,w2,w3,w4,w19],[[186,187,188,189],[186,190,191,11],[186,187,192,199],[186,187,197,198],[186,0,234],[11,190,194],[188,189,192,201],[188,189,197,200],[188,0,234],[11,190,194],[11,190,194],[11,190,234],[192,197,202,234],[196,234],[195,234]]),
([w20,w0,w1,w2,w3,w4],[[186,187,0,234],[188,189,0,234],[190,194,1,12],[196,234],[197,234],[186,187,188,189],[12,190,191],[186,187,192,199],[186,187,195,193],[12,190,194],[188,189,192,201],[188,189,195,193],[12,190,194],[12,190,194],[195,192,234]]),
([w21,w0,w1,w2,w3,w4],[[186,187,0,234],[188,189,0,234],[190,194,1,13],[192,234],[195,234],[186,187,188,189],[13,190,191],[186,187,196,234],[186,187,197,198],[13,190,194],[188,189,196,234],[188,189,197,200],[13,190,194],[13,190,194],[196,197,234]])]
noncomputable def b6_D5 : List StD := [
([w118,w117,w1,w2,w3,w4],[[1],[188,187,0],[190,194],[0],[187,195,193],[186,188,189],[186,190,194],[0],[186,195,198],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w164,w0,w1,w2,w3,w4],[[234],[188,0,234],[190,1,234],[199],[198],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w0,w1,w2,w3,w4,w165],[[188,189],[190,191],[187,192,199],[187,198,234],[186,187,234],[188,190,194],[188,189],[188,189],[188,0,234],[190,194],[190,194],[190,1,234],[192,198,202],[196,192,0],[195]]),
([w166,w0,w1,w2,w3,w4],[[186],[188,189],[190,194],[196],[198],[188,189],[190,191],[187,192,199],[187,195,193],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w167,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[196,192],[195],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w117,w162,w1,w2,w3,w4],[[186,187,234],[186,188,189],[186,190,194],[196],[186,193,234],[188,187,0],[190,194],[187,192,234],[195],[188,190,194],[188,189],[188,189],[190,194],[190,194],[193,197]]),
([w117,w0,w1,w2,w18,w4],[[186],[188,189],[190,194],[196,192,0],[196,195,202],[188,189],[190,191],[187,192,0],[187,195,193],[188,190,194],[188,192,201],[188,189],[190,192,2],[190,194],[197]]),
([w21,w117,w0,w1,w2,w4],[[199],[187,192,0],[188,189],[190,194],[195],[186],[188,189],[190,194],[196,197,198],[188,189],[190,191],[187,197,198],[188,190,194],[188,189],[190,194]]),
([w118,w0,w168,w2,w3,w4],[[187],[0],[190,194],[199],[195,193],[186,188,189],[186,190,191],[0,192],[186,195,193],[188,190,194],[0],[188,189],[190,194],[190,194],[195,197]]),
([w0,w168,w2,w3,w4],[[0,186,187],[0,186,191,14],[0,186,187],[0,186,187],[14,190,194],[0],[188,189,195,193],[14,190,194],[14,190,194],[195,197,192,234]]),
([w169,w0,w1,w2,w3,w4],[[187],[188,0,234],[190,194],[199],[195],[186,188,189],[186,190,191],[186,196,192],[186,193,198],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w0,w1,w2,w3,w4,w170],[[186,187],[186,190,191],[186,187],[186,187],[186,187],[188,190,194],[188,189],[188,189],[188,189],[190,194],[190,194],[190,194],[195,192,234],[196,192,0],[193]]),
([w171,w0,w1,w2,w3,w4],[[234],[188,0,234],[190,1,234],[196],[195],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[193,197]]),
([w0,w1,w2,w3,w172,w4],[[186,188,189],[186,190,191],[186,196,192],[186,187,234],[186,195,234],[188,190,194],[188,189],[188,189],[188,189],[190,194],[190,191],[190,194],[196,192],[196,192],[193]]),
([w163,w118,w1,w2,w3,w4],[[186,187,234],[186,188,189],[186,190,194],[186,192,234],[195],[188,187,0],[190,194],[196],[187,193,234],[188,190,194],[188,189],[188,189],[190,194],[190,194],[193,197]]),
([w118,w0,w1,w2,w18,w4],[[187],[188,196,234],[190,194],[199],[196,195,193],[186,188,189],[186,190,191],[186,192,0],[186,195,193],[188,190,194],[188,192,201],[188,189],[190,192,3],[190,194],[197]]),
([w118,w21,w0,w1,w2,w4],[[196,192,0],[187],[188,196,234],[190,194],[196,197,234],[186,192,0],[188,189],[190,194],[195],[186,188,189],[186,190,191],[186,197,198],[188,190,194],[188,189],[190,194]]),
([w163,w162,w1,w2,w3,w4],[[1],[186,188,189],[186,190,194],[186,196,192],[0],[188,187,0],[190,194],[196,199],[0],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w173,w162,w0,w2,w3,w4],[[0],[186,188,189],[188,190,194],[188,189],[0],[187],[190,194],[196,199],[195],[186,190,191],[186,196,192],[0,193],[190,194],[190,194],[196,192]]),
([w173,w0,w2,w3,w4],[[0,186,187],[188,190,194,15],[188,189,196,192],[0],[15,0,191],[0,186,187],[0,186,187],[15,190,194],[15,190,194],[196,192,195,197]]),
([w0,w1,w2,w3,w174,w4],[[186,188,189],[186,190,191],[186,199,234],[186,187,234],[186,193,198],[188,190,194],[188,189],[188,189],[188,189],[190,194],[190,191],[190,194],[196],[193,197],[195,193,197]]),
([w175,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[196],[195,197],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w1,w2,w3,w176,w4],[[186,187],[186,190,191],[186,187],[186,187],[186,187],[188,190,194],[188,189],[188,189],[188,189],[190,194],[190,194],[190,194],[192],[196,193,197],[195,193,197]]),
([w0,w1,w2,w177,w3,w4],[[188,189],[190,191],[186,187,234],[196,187,234],[187,195,193],[188,190,194],[188,0,234],[188,189],[188,189],[190,1,234],[190,194],[190,194],[192],[195,197],[196,195,197]]),
([w11,w0,w10,w2,w3,w4],[[186,189,0],[1],[190,191],[0],[195,193],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[0],[188,195,200],[190,194],[190,194],[195,197]]),
([w0,w41,w1,w2,w3,w4],[[186,0,234],[186,187],[186,190,191],[186,187],[186,187],[234],[190,1,234],[201],[200],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w0,w1,w2,w3,w4,w42],[[186,187],[186,190,191],[186,187],[186,187],[186,0,234],[190,194],[189,192,201],[189,200,234],[188,189,234],[190,194],[190,194],[190,1,234],[192,200,203],[196,192,0],[195]]),
([w43,w0,w1,w2,w3,w4],[[186,187],[188],[190,194],[196],[200],[186,187],[186,190,191],[186,187],[186,187],[190,194],[189,192,201],[195,193],[190,194],[190,194],[195,197]]),
([w44,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[196,192],[195],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w0,w10,w12,w2,w3,w4],[[186,187],[186,189,0],[186,190,191],[186,187],[186,187],[188,189,234],[188,190,194],[196],[188,195,234],[190,191],[189,192,234],[193],[190,194],[190,194],[195,197]]),
([w0,w10,w1,w2,w18,w4],[[186,187],[186,187],[186,190,191],[186,192,199],[186,187],[188],[190,194],[196,192,0],[196,195,203],[190,194],[189,192,0],[195,193],[190,192,6],[190,194],[197]]),
([w21,w0,w10,w1,w2,w4],[[186,187],[201],[189,192,0],[190,194],[195],[186,187],[186,187],[186,190,191],[186,187],[188],[190,194],[196,197,200],[190,194],[189,197,200],[190,194]]),
([w11,w178,w1,w2,w3,w4],[[0],[189],[190,191],[201],[195,193],[186,187],[186,190,191],[0],[186,187],[188,190,194],[0,192],[188,195,193],[190,194],[190,194],[195,197]]),
([w178,w1,w2,w3,w4],[[0,188,189],[186,190,191,16],[0],[186,187,195,193],[16,0,194],[0,188,189],[0,188,189],[16,190,194],[16,190,194],[195,197,192,234]]),
([w46,w0,w1,w2,w3,w4],[[186,0,234],[189],[190,191],[201],[193],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,196,192],[188,195,200],[190,194],[190,194],[196,192]]),
([w0,w1,w2,w3,w4,w47],[[186,187],[186,190,191],[186,187],[186,187],[186,187],[188,190,194],[188,189],[188,189],[188,189],[190,194],[190,194],[190,194],[193,192,234],[196,192,0],[195]]),
([w48,w0,w1,w2,w3,w4],[[186,0,234],[234],[190,1,234],[196],[193],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w1,w2,w3,w49,w4],[[186,187],[186,190,191],[186,187],[186,187],[186,187],[188,190,194],[188,196,192],[188,189,234],[188,193,234],[190,194],[190,194],[190,194],[196,192],[196,192],[195]]),
([w13,w11,w0,w2,w3,w4],[[188,189,234],[186,187],[188,190,194],[188,192,234],[193],[186,189,0],[190,191],[196],[195,189,234],[186,190,191],[186,187],[186,187],[190,194],[190,194],[195,197]]),
([w11,w0,w1,w2,w18,w4],[[186,196,234],[189],[190,191],[201],[196,195,193],[186,187],[186,190,191],[186,192,199],[186,187],[188,190,194],[188,192,0],[188,195,193],[190,192,7],[190,194],[197]]),
([w11,w21,w0,w1,w2,w4],[[196,192,0],[186,196,234],[189],[190,191],[196,197,234],[186,187],[188,192,0],[190,194],[195],[186,187],[186,190,191],[186,187],[188,190,194],[188,197,200],[190,194]]),
([w179,w12,w1,w2,w3,w4],[[0],[186,187],[186,190,191],[186,187],[0],[189],[190,191],[196,201],[193],[188,190,194],[188,196,192],[0,195],[190,194],[190,194],[196,192]]),
([w179,w1,w2,w3,w4],[[0,188,189],[186,190,191,17],[186,187,196,192],[0],[17,0,194],[0,188,189],[0,188,189],[17,190,194],[17,190,194],[196,192,195,197]]),
([w13,w0,w12,w2,w3,w4],[[186,187],[1],[188,190,194],[188,196,192],[0],[186,189,0],[186,190,191],[186,187],[186,187],[190,191],[196,201],[0],[190,194],[190,194],[196,192]]),
([w0,w1,w2,w3,w51,w4],[[186,187],[186,190,191],[186,187],[186,187],[186,187],[188,190,194],[188,201,234],[188,189,234],[188,195,200],[190,194],[190,194],[190,194],[196],[195,197],[195,197]]),
([w52,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[196],[195,197],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w1,w2,w3,w55,w4],[[186,187],[186,190,191],[186,187],[186,187],[186,187],[188,190,194],[188,189],[188,189],[188,189],[190,194],[190,194],[190,194],[192],[196,195,197],[195,197]]),
([w0,w1,w2,w56,w3,w4],[[186,187],[186,190,191],[186,0,234],[186,187],[186,187],[190,194],[188,189,234],[196,189,234],[195,193],[190,1,234],[190,194],[190,194],[192],[195,197],[196,195,197]]),
([w1,w2,w18,w3,w75,w4],[[188,190,194],[188,0,234],[188,189],[186,187],[188,189],[190,18,234],[190,194],[186,190,191],[190,194],[199],[234],[198],[186,187],[196,195,202],[186,187]]),
([w76,w0,w1,w2,w3,w4],[[186],[188,189],[190,191],[196,192],[195,193],[188,189],[190,191],[196,192],[195,193],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w76,w1,w2,w18,w3,w4],[[186,187],[186,190,191],[0],[186,187],[186,187],[188,190,194],[188,234],[188,189],[188,189],[190,19,234],[190,194],[190,194],[192],[197],[196,195,202]]),
([w76,w1,w2,w3,w4],[[186,187,188,189],[19,190,191],[186,187,196,192],[186,187,195,193],[19,190,194],[188,189,196,192],[188,189,195,193],[19,190,194],[19,190,194],[196,192,195,197]]),
([w0,w2,w18,w3,w77,w4],[[186,190,191],[186,0,234],[186,187],[186,187],[186,187],[190,20,234],[190,194],[188,190,194],[190,194],[201],[234],[200],[188,189],[196,195,202],[188,189]]),
([w78,w0,w1,w2,w3,w4],[[186,187],[188],[190,194],[196,192],[195,193],[186,187],[186,190,191],[186,187],[186,187],[190,194],[196,192],[195,193],[190,194],[190,194],[196,192]]),
([w78,w0,w2,w18,w3,w4],[[186,187],[188,190,194],[0],[188,189],[188,189],[186,190,191],[186,234],[186,187],[186,187],[190,21,234],[190,194],[190,194],[192],[197],[196,195,202]]),
([w78,w0,w2,w3,w4],[[186,187,188,189],[21,190,194],[188,189,196,192],[188,189,195,193],[21,190,191],[186,187,196,192],[186,187,195,193],[21,190,194],[21,190,194],[196,192,195,197]]),
([w80,w0,w1,w18,w3,w4],[[186,190,191],[188,190,194],[1],[10,194],[10,190],[186,187],[186,234],[186,187],[186,187],[188,234],[188,189],[188,189],[192],[197],[196,195,202]]),
([w80,w0,w1,w3,w4],[[186,190,191,234],[188,190,194,234],[10,194,192],[10,190,197],[186,187,188,189],[186,187,196,192],[186,187,195,193],[188,189,196,192],[188,189,195,193],[196,192,195,197]]),
([w20,w0,w1,w2,w18,w4],[[186,187],[188,189],[190,194],[1],[202],[186,187],[186,190,191],[186,192,199],[186,187],[188,190,194],[188,192,201],[188,189],[190,192,204],[190,194],[234]]),
([w20,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[196],[197],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,192,234]]),
([w21,w0,w1,w2,w18,w3],[[186,187],[188,189],[190,194],[1],[202],[186,187],[186,190,191],[186,197,198],[186,187],[188,190,194],[188,197,200],[188,189],[190,197,205],[190,194],[234]]),
([w21,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,194],[192],[195],[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,197,234]]),
([w0,w1,w2,w18,w3,w19],[[186,187],[186,190,191],[186,197,198],[186,187],[186,195,193],[188,190,194],[188,197,200],[188,189],[188,195,193],[190,197,205],[190,194],[190,195,234],[192],[234],[196]]),
([w0,w1,w2,w18,w4,w19],[[186,187],[186,190,191],[186,192,199],[186,187],[186,196,234],[188,190,194],[188,192,201],[188,189],[188,196,234],[190,192,204],[190,194],[190,196,234],[197],[234],[195]]),
([w81,w0,w1,w2,w3,w4],[[186],[188,189],[190,191],[196,192,199],[195,193,198],[188,189],[190,191],[192,199],[193,198],[188,190,194],[188,189],[188,189],[190,194],[190,194],[193,197]]),
([w81,w1,w2,w3,w4,w19],[[186,187],[186,190,191],[186,187],[186,187],[0],[188,190,194],[188,189],[188,189],[188,234],[190,194],[190,194],[190,22,234],[192,197,202],[234],[193]]),
([w81,w1,w2,w3,w4],[[186,187,188,189],[22,190,191],[186,187,192,199],[186,187,193,198],[22,190,194],[188,189,192,201],[188,189,193,197],[22,190,194],[22,190,194],[193,197,192,234]]),
([w82,w1,w2,w3,w4,w19],[[186,187],[186,190,191],[186,187],[186,187],[234],[188,190,194],[188,189],[188,189],[188,0,234],[190,194],[190,194],[190,23,234],[192,197,202],[196],[195]]),
([w0,w83,w1,w2,w3,w4],[[186,187],[186,187],[186,190,191],[186,187],[186,187],[188],[190,194],[196,192,201],[195,200],[190,194],[192,201],[195,200],[190,194],[190,194],[195,197]]),
([w0,w83,w2,w3,w4,w19],[[186,187],[186,190,191],[186,187],[186,187],[186,234],[188,190,194],[188,189],[188,189],[0],[190,194],[190,194],[190,24,234],[192,197,202],[234],[195]]),
([w0,w83,w2,w3,w4],[[186,187,188,189],[24,190,191],[186,187,192,199],[186,187,195,197],[24,190,194],[188,189,192,201],[188,189,195,200],[24,190,194],[24,190,194],[195,197,192,234]]),
([w84,w0,w2,w3,w4,w19],[[186,187],[188,190,194],[188,189],[188,189],[234],[186,190,191],[186,187],[186,187],[186,0,234],[190,194],[190,194],[190,25,234],[192,197,202],[196],[193]]),
([w0,w1,w85,w3,w4,w19],[[186,187],[186,190,191],[186,187],[186,187],[186,234],[188,190,194],[188,189],[188,189],[188,234],[11,190],[11,194],[1],[192,197,202],[234],[234]]),
([w0,w1,w85,w3,w4],[[186,187,188,189],[186,190,191,234],[186,187,192,199],[186,187,197,198],[188,190,194,234],[188,189,192,201],[188,189,197,200],[11,190,192],[11,194,197],[192,197,202,234]]),
([w20,w0,w1,w2,w3,w19],[[186,187],[188,189],[190,194],[202],[1],[186,187],[186,190,191],[186,187],[186,195,193],[188,190,194],[188,189],[188,195,193],[190,194],[190,195,234],[234]]),
([w21,w0,w1,w2,w4,w19],[[186,187],[188,189],[190,194],[202],[1],[186,187],[186,190,191],[186,187],[186,196,234],[188,190,194],[188,189],[188,196,234],[190,194],[190,196,234],[234]]),
([w180,w0,w1,w2,w3,w4],[[187],[188,0,234],[190,194],[196,192,199],[195,193],[186,188,189],[186,190,191],[186,192,199],[186,195,193],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w87,w1,w2,w3,w4],[[186,0,234],[186,187],[186,190,191],[186,187],[186,187],[189],[190,191],[196,192,201],[195,193],[188,190,194],[188,192,201],[188,195,193],[190,194],[190,194],[195,197]]),
([w0,w1,w2,w18,w3,w4],[[186,187],[186,190,191],[186,0,234],[186,187],[186,187],[188,190,194],[188,0,234],[188,189],[188,189],[190,1,234],[190,194],[190,194],[192],[197],[196,195,202]]),
([w0,w1,w2,w3,w4,w19],[[186,187],[186,190,191],[186,187],[186,187],[186,0,234],[188,190,194],[188,189],[188,189],[188,0,234],[190,194],[190,194],[190,1,234],[192,197,202],[196],[195]]),
([w20,w21,w0,w1,w2,w3],[[234],[186,187],[188,189],[190,194],[196],[186,187],[188,189],[190,194],[192],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w20,w21,w0,w1,w2,w4],[[234],[186,187],[188,189],[190,194],[197],[186,187],[188,189],[190,194],[195],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w20,w21,w0,w1,w2],[[202,234],[186,187,196,197],[188,189,196,197],[190,194,196,197],[186,187,195,193],[188,189,195,193],[190,194,195,192],[186,187,188,189],[186,190,191,26],[26,190,194]]),
([w181,w0,w1,w2,w3,w4],[[186],[188,189],[190,194],[196,192],[195,193,198],[188,189],[190,191],[196,192],[187,193,198],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w0,w89,w1,w2,w3,w4],[[186,187],[186,187],[186,190,191],[186,187],[186,187],[188],[190,194],[196,192],[195,200],[190,194],[196,192],[195,200],[190,194],[190,194],[196,192]])]
noncomputable def b6_D4 : List StD := [
([w76,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w182,w0,w2,w3,w4],[[186,187],[188,190,194],[188,189],[188,189],[186,190,191],[186,187],[186,187],[190,194],[190,194],[196,192]]),
([w183,w0,w1,w3,w4],[[186,190,191],[188,190,194],[190,194],[190,194],[186,187],[186,187],[186,187],[188,189],[188,189],[196,192]]),
([w162,w1,w2,w3,w165],[[188,187,206],[190,194],[187,198],[195],[188,207],[188,189],[186,197],[190,194],[186,197],[186,193]]),
([w81,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[193,197]]),
([w0,w184,w2,w3,w4],[[186,188,187],[190,191],[187,192,199],[187,195,197],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w1,w185,w3,w4],[[188,189],[186,208],[187,192,199],[187,197,198],[188,190,194],[188,189],[188,189],[190,194],[190,194],[192,197,202]]),
([w117,w1,w2,w174,w4],[[186,199],[186,199],[196],[186,199],[188,209],[188,189],[188,189],[190,191],[190,194],[187,0]]),
([w0,w168,w2,w18,w4],[[186,187],[186,190,191],[186,192,199],[186,187],[188,190,194],[188,192,201],[188,189],[190,192,204],[190,194],[197]]),
([w21,w0,w168,w2,w4],[[186,187],[188,189],[190,194],[195],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w0,w186,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w21,w0,w1,w2,w170],[[186,187],[188,189],[190,194],[193],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w0,w187,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w1,w188,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[193,197]]),
([w163,w1,w2,w3,w172],[[186,195],[186,190,194],[186,195],[198],[188,190,194],[188,189],[188,189],[190,194],[190,191],[196,192]]),
([w118,w1,w2,w177,w4],[[188,196,187],[190,194],[199],[196,187],[188,190,194],[186,192],[188,189],[186,192],[190,194],[186,192]]),
([w189,w0,w2,w3,w4],[[186,188,187],[188,190,194],[188,189],[188,189],[190,191],[196,192],[187,195,193],[190,194],[190,194],[196,192]]),
([w190,w0,w1,w3,w4],[[186,208],[188,190,194],[190,194],[190,194],[188,189],[196,192],[187,195,193],[188,189],[188,189],[196,192]]),
([w191,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w78,w0,w2,w3,w4],[[186,187],[188,190,194],[188,189],[188,189],[186,190,191],[186,187],[186,187],[190,194],[190,194],[196,192]]),
([w99,w0,w1,w3,w4],[[186,190,191],[188,190,194],[190,194],[190,194],[186,187],[186,187],[186,187],[188,189],[188,189],[196,192]]),
([w192,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[190,194],[189,192,201],[189,193,197],[190,194],[190,194],[193,197]]),
([w0,w12,w2,w3,w42],[[186,189,206],[186,207],[186,187],[186,188,197],[190,191],[189,200],[193],[190,194],[188,197],[188,195]]),
([w0,w83,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w1,w193,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,210],[189,192,201],[189,197,200],[190,194],[190,194],[192,197,203]]),
([w0,w10,w2,w51,w4],[[186,187],[186,209],[186,187],[186,187],[188,201],[196],[188,201],[190,194],[190,194],[195,197]]),
([w178,w1,w2,w18,w4],[[186,187],[186,190,191],[186,192,199],[186,187],[188,190,194],[188,192,201],[188,189],[190,192,204],[190,194],[197]]),
([w21,w178,w1,w2,w4],[[186,187],[188,189],[190,194],[195],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w194,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w21,w0,w1,w2,w47],[[186,187],[188,189],[190,194],[195],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w195,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w0,w1,w100,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w13,w0,w2,w3,w49],[[186,187],[188,190,194],[188,193],[200],[186,190,191],[186,187],[186,187],[190,194],[190,194],[196,192]]),
([w11,w0,w2,w56,w4],[[186,196,189],[190,191],[201],[196,189],[186,190,191],[186,188,192],[186,187],[188,192],[190,194],[188,192]]),
([w196,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[190,194],[196,192],[195,193],[190,194],[190,194],[196,192]]),
([w197,w0,w1,w3,w4],[[186,190,191],[188,210],[190,194],[190,194],[186,187],[186,187],[186,187],[196,192],[195,193],[196,192]]),
([w78,w2,w3,w75,w4],[[188,190,194],[188,189],[186,187],[188,189],[190,194],[186,190,191],[190,194],[186,187],[196,199],[186,187]]),
([w80,w1,w3,w75,w4],[[188,190,194],[18,194],[18,191],[18,190],[188,189],[186,187],[188,189],[186,187],[196,199],[186,187]]),
([w76,w2,w3,w77,w4],[[186,190,191],[186,187],[186,187],[186,187],[190,194],[188,190,194],[190,194],[188,189],[196,201],[188,189]]),
([w76,w78,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[196,192]]),
([w76,w80,w1,w3,w4],[[19,190],[186,187],[186,187],[186,187],[188,190,194],[19,194],[19,190],[188,189],[188,189],[196,192]]),
([w80,w0,w3,w77,w4],[[186,190,191],[20,194],[20,194],[20,190],[186,187],[186,187],[186,187],[188,189],[196,201],[188,189]]),
([w78,w80,w0,w3,w4],[[21,190],[186,187],[188,189],[188,189],[186,190,191],[21,194],[21,190],[186,187],[186,187],[196,192]]),
([w198,w80,w1,w3,w4],[[190],[186,187],[186,187],[186,187],[188,191,234],[19,191],[19,197],[188,189],[188,189],[196,192]]),
([w199,w80,w1,w3,w4],[[191],[186,187],[186,187],[186,187],[188,190,194],[18,194],[18,190],[188,189],[188,189],[196,192]]),
([w200,w80,w0,w3,w4],[[190],[186,187],[188,189],[188,189],[186,194,234],[21,194],[21,197],[186,187],[186,187],[196,192]]),
([w201,w80,w0,w3,w4],[[194],[186,187],[188,189],[188,189],[186,190,191],[20,191],[20,190],[186,187],[186,187],[196,192]]),
([w20,w21,w0,w1,w2],[[202],[186,187],[188,189],[190,194],[186,187],[188,189],[190,194],[186,187],[186,190,191],[188,190,194]]),
([w0,w1,w85,w18,w3],[[186,187],[186,190,191],[186,197,198],[186,187],[188,190,194],[188,197,200],[188,189],[190,197,205],[190,194],[192]]),
([w107,w0,w1,w2,w3],[[186,195,193],[188,195,193],[190,195,197],[196,192],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w81,w1,w2,w18,w4],[[186,187],[186,190,191],[186,192,199],[186,187],[188,190,194],[188,192,201],[188,189],[190,192,204],[190,194],[197]]),
([w0,w83,w2,w18,w4],[[186,187],[186,190,191],[186,192,199],[186,187],[188,190,194],[188,192,201],[188,189],[190,192,204],[190,194],[197]]),
([w0,w1,w85,w18,w4],[[186,187],[186,190,191],[186,192,199],[186,187],[188,190,194],[188,192,201],[188,189],[190,192,204],[190,194],[197]]),
([w107,w0,w1,w2,w4],[[186,196,192],[188,196,192],[190,196,192],[196,192],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w81,w83,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[192,197,202]]),
([w84,w81,w2,w3,w4],[[186,187],[188,190,194],[188,189],[188,189],[186,190,191],[186,187],[186,187],[190,194],[190,194],[193,197]]),
([w81,w1,w85,w3,w4],[[186,187],[22,190],[186,187],[186,187],[188,190,194],[188,189],[188,189],[22,190],[22,194],[192,197,202]]),
([w21,w81,w1,w2,w4],[[186,187],[188,189],[190,194],[193],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w82,w83,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w82,w1,w85,w3,w4],[[186,187],[23,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[23,190],[23,194],[192,197,202]]),
([w0,w83,w85,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[24,190],[188,189],[188,189],[24,190],[24,194],[192,197,202]]),
([w21,w0,w83,w2,w4],[[186,187],[188,189],[190,194],[195],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w84,w0,w85,w3,w4],[[186,187],[25,194],[188,189],[188,189],[186,190,191],[186,187],[186,187],[25,190],[25,194],[192,197,202]]),
([w21,w0,w1,w85,w4],[[186,187],[188,189],[11,190],[202],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w20,w0,w1,w85,w3],[[186,187],[188,189],[11,194],[202],[186,187],[186,190,191],[186,187],[188,190,194],[188,189],[190,194]]),
([w202,w1,w85,w3,w4],[[186,187],[190],[186,187],[186,187],[188,191,234],[188,189],[188,189],[22,192],[22,191],[192,197,202]]),
([w203,w1,w85,w3,w4],[[186,187],[191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[23,190],[23,194],[192,197,202]]),
([w0,w204,w85,w3,w4],[[186,187],[186,194,234],[186,187],[186,187],[190],[188,189],[188,189],[24,192],[24,194],[192,197,202]]),
([w205,w0,w85,w3,w4],[[186,187],[194],[188,189],[188,189],[186,190,191],[186,187],[186,187],[25,190],[25,191],[192,197,202]]),
([w206,w0,w2,w3,w4],[[186,187],[188,190,194],[188,189],[188,189],[186,190,191],[186,187],[186,187],[190,194],[190,194],[195,197]]),
([w207,w1,w2,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[195,197]]),
([w80,w0,w1,w3,w4],[[186,190,191],[188,190,194],[190,194],[190,194],[186,187],[186,187],[186,187],[188,189],[188,189],[196,192]]),
([w0,w1,w85,w3,w4],[[186,187],[186,190,191],[186,187],[186,187],[188,190,194],[188,189],[188,189],[190,194],[190,194],[192,197,202]]),
([w20,w107,w0,w1,w2],[[196],[186,187],[188,189],[190,194],[186,195,193],[188,195,193],[190,195,192],[186,187],[186,190,191],[188,190,194]]),
([w21,w107,w0,w1,w2],[[195],[186,187],[188,189],[190,194],[186,196,197],[188,196,197],[190,196,197],[186,187],[186,190,191],[188,190,194]])]
noncomputable def b6_D3 : List StD := [
([w198,w200,w3,w4],[[186,187],[186,187],[186,187],[188,189],[188,189],[196,192]]),
([w202,w204,w3,w4],[[186,187],[186,187],[186,187],[188,189],[188,189],[192,197,202]])]
def b6_D2 : List StD := []
theorem b6_I2 : LevelN true b6_T 2 b6_D2 := by intro s h; cases h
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
set_option maxHeartbeats 0 in
theorem b6_C5x3 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x4 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x5 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 16 b6_D5 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
  · exact b6_C5x1
  · exact b6_C5x2
  · exact b6_C5x3
  · exact b6_C5x4
  · exact b6_C5x5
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C7x0 : levelOK true b6_T b6_t 6 (b6_D6.map Prod.fst) ((b6_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I7 : LevelN true b6_T 7 b6_D7 := levelStep b6_B b6_W b6_I6 (chunks 16 b6_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C7x0
  ))
theorem b6_L : LowN true b6_R b6_T 8 := lowSearch b6_B b6_I7 (by decide +kernel)
def b7_T : Nat := 0xfffffef0c8000000fffffef0c8000000
def b7_R : List Nat := [0, 1, 2, 3, 4, 5]
def b7_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,26,30),(3,19,27),(4,11,27),(5,4,36)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 4, 5]) := mkSlice (w:=0) b7_B b6_B b6_L (by decide +kernel)
def b7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 4, 5])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],[[]])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b7_D8 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b7_D7 : List StD := []
theorem b7_I7 : LevelN true b7_T 7 b7_D7 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C8x0 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I8 : LevelN true b7_T 8 b7_D8 := levelStep b7_B b7_W b7_I7 (chunks 16 b7_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C8x0
  ))
theorem b7_L : LowN true b7_R b7_T 9 := lowSearch b7_B b7_I8 (by decide +kernel)
def b8_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[(11,10),(21,20),(11,9),(18,16),(12,8),(13,9),(11,3),(12,4),(18,2),(19,3),(14,10),(22,20),(21,5),(21,17),(26,10),(28,20),(19,17),(13,5),(14,6),(28,24),(22,6),(26,24),(12,10),(11,25),(11,7),(12,20),(18,25),(12,7),(12,25)],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b8_D6 : List StD := [
([w0,w1,w2,w3,w4],[[186,187,188,189,234],[186,187,190,191,234],[186,187,192,193,234],[186,187,194,195,234],[188,190,196,197,234],[188,189,192,193,234],[188,189,194,198,234],[192,193,190,199,234],[190,199,194,198,234],[192,194,200,201,234]])]
noncomputable def b8_D5 : List StD := [
([w109,w0,w1,w2,w3,w4],[[186],[188],[190,234],[192,193],[194,195],[189,187,234],[190,191],[192,193],[194,195],[190,196],[192,193],[189,194,198],[192,193],[190,199],[192,201]]),
([w0,w1,w110,w2,w3,w4],[[186,188,234],[187],[186,190,191],[186,192,193],[186,194,195],[189],[188,190,196],[188,202],[188,202],[190,191],[192,193],[194,234],[192,193],[190,199],[192,201]]),
([w111,w0,w1,w2,w3,w4],[[187],[188],[190,191],[192,203],[194,198],[186,189,234],[186,190,191],[186,192,193],[186,194,195],[190,196],[192,193],[189,194,198],[192,193],[190,199],[192,201]]),
([w112,w0,w1,w2,w3,w4],[[186],[189],[190,196],[192,204],[194,195],[188,187,234],[190,191],[192,193],[194,195],[188,190,196],[188,202],[188,202],[192,193],[190,199],[192,201]]),
([w113,w0,w1,w2,w3,w4],[[187],[188,234],[191],[192,203],[194,198],[186,188,189],[186,190,234],[186,192,193],[186,194,195],[188,197],[188,189],[188,189],[192,193],[190,205],[192,201]]),
([w0,w1,w2,w114,w3,w4],[[188,189],[191,187,234],[186],[192,193],[194,195],[188,197],[188,189],[188,189],[188,189],[190],[192,193],[191,199],[192,234],[194,195],[192,201]]),
([w115,w0,w1,w2,w3,w4],[[186],[188,189],[191],[192,193],[194,195],[188,189],[190,187,234],[192,193],[194,195],[188,197],[188,189],[188,189],[192,193],[190,205],[192,201]]),
([w116,w0,w1,w2,w3,w4],[[187],[188,197],[190],[192,193],[194,206],[186,188,189],[186,191,234],[186,192,193],[186,194,195],[188,197],[188,189],[188,189],[192,193],[191,199],[192,201]]),
([w117,w0,w1,w2,w3,w4],[[186],[188,189],[190,191],[192],[194,234],[188,189],[190,191],[193,187,234],[194,195],[188,197],[188,189],[188,189],[190,199],[190,199],[193,201]]),
([w0,w1,w2,w3,w5,w4],[[186,188,189],[186,190,191],[186,192,234],[187],[186,194,195],[188,197],[188,189],[188,189],[188,189],[192,203],[190,234],[190,199],[193],[192,194,200],[194,195]]),
([w118,w0,w1,w2,w3,w4],[[187],[188,202],[190,199],[192],[194,195],[186,188,189],[186,190,191],[186,193,234],[186,194,195],[188,197],[188,189],[188,189],[190,199],[190,199],[193,201]]),
([w6,w0,w1,w2,w3,w4],[[186],[188,207],[190,191],[193],[194,200],[188,189],[190,191],[192,187,234],[194,195],[188,197],[188,189],[188,189],[192,203],[190,199],[192,194,200]]),
([w162,w0,w1,w2,w3,w4],[[187],[188,202],[190,199],[192,234],[195],[186,188,189],[186,190,191],[186,192,193],[186,194,234],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w0,w1,w2,w3,w4,w7],[[188,189],[190,191],[192,193],[195,187,234],[186],[188,197],[188,189],[188,189],[188,234],[192,193],[190,199],[190,191],[192,201],[192,193],[194]]),
([w163,w0,w1,w2,w3,w4],[[186],[188,189],[190,191],[192,193],[195],[188,189],[190,191],[192,193],[194,187,234],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w8,w0,w1,w2,w3,w4],[[187],[188,189],[190,205],[192,201],[194],[186,188,189],[186,190,191],[186,192,193],[186,195,234],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w0,w9,w1,w2,w3,w4],[[186,234],[186,187],[186,187],[186,187],[186,187],[197],[196],[192,204],[194,206],[188,190,208],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w0,w1,w2,w119,w3,w4],[[186,187],[186,187],[186,234],[186,187],[186,187],[196,197,208],[188],[192,193],[194,198],[190],[192,193],[196,194,198],[192,234],[194,234],[192,201]]),
([w120,w0,w1,w2,w3,w4],[[186,187],[188],[196],[192,193],[194,198],[186,187],[186,187],[186,187],[186,187],[190,197,234],[192,193],[194,198],[192,193],[190,199],[192,201]]),
([w121,w0,w1,w2,w3,w4],[[186,187],[197],[190],[192,193],[194,198],[186,187],[186,187],[186,187],[186,187],[188,196,234],[188,189],[188,189],[192,193],[196,194,198],[192,201]]),
([w0,w10,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188],[190,196],[192],[194,200],[190,196],[193,189,234],[189,194,198],[190,199],[190,199],[193,201]]),
([w0,w1,w2,w3,w122,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,190,196],[188,192,234],[189],[188,207],[192,204],[190,199],[190,199],[193],[192,194,200],[194,198]]),
([w11,w0,w1,w2,w3,w4],[[186,234],[189],[190,234],[192],[194,198],[186,187],[186,187],[186,187],[186,187],[188,190,196],[188,193,234],[188,207],[190,199],[190,199],[193,201]]),
([w123,w0,w1,w2,w3,w4],[[186,234],[188],[190,196],[193],[194,234],[186,187],[186,187],[186,187],[186,187],[190,196],[192,189,234],[189,194,198],[192,204],[190,199],[192,194,200]]),
([w0,w12,w1,w2,w3,w4],[[186,234],[186,187],[186,187],[186,187],[186,187],[189],[190,234],[192,234],[194],[188,190,196],[188,192,193],[188,198,209],[192,193],[190,199],[192,201]]),
([w0,w1,w2,w3,w4,w208],[[186,187],[186,187],[186,187],[186,187],[186,234],[190,196],[192,193],[189,194,209],[188],[192,193],[190,199],[190,196],[192,201],[192,193],[198]]),
([w13,w0,w1,w2,w3,w4],[[186,187],[188],[190,196],[192,193],[194],[186,187],[186,187],[186,187],[186,187],[190,196],[192,193],[189,198,234],[192,193],[190,199],[192,201]]),
([w209,w0,w1,w2,w3,w4],[[186,187],[189],[190,199],[192,201],[198],[186,187],[186,187],[186,187],[186,187],[188,190,196],[188,192,193],[188,194,234],[192,193],[190,199],[192,201]]),
([w0,w1,w14,w2,w3,w4],[[186,187],[186,234],[186,187],[186,187],[186,187],[188,234],[188,197],[188,189],[188,189],[190],[193],[194,234],[192,199,210],[194,198],[192,194,200]]),
([w0,w1,w2,w3,w124,w4],[[186,187],[186,187],[186,187],[186,234],[186,187],[188,197],[188,189],[188,189],[188,189],[190,193,210],[199],[190,205],[192],[193,201],[194,198]]),
([w15,w0,w1,w2,w3,w4],[[186,187],[188,197],[199],[193],[194,198],[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,190,234],[190,205],[192,194,200]]),
([w125,w0,w1,w2,w3,w4],[[186,187],[188,189],[190],[192],[194,200],[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[193,199,234],[194,198],[193,201]]),
([w0,w1,w16,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,197],[188,197],[188,189],[188,189],[199],[192,201],[198],[192,193],[190,194,234],[192,201]]),
([w0,w1,w2,w3,w4,w210],[[186,187],[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[188,189],[192,193],[199,198,234],[190],[192,201],[192,193],[194]]),
([w17,w0,w1,w2,w3,w4],[[186,234],[188,234],[190],[192,193],[198],[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[194,199,234],[192,201]]),
([w211,w0,w1,w2,w3,w4],[[186,234],[188,189],[199],[192,234],[194],[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,198,234],[192,201]]),
([w0,w1,w2,w18,w3,w4],[[186,187],[186,187],[186,234],[186,187],[186,187],[188,197],[188,207],[188,189],[188,189],[190,205],[192,193],[190,199],[201],[200],[192,194,211]]),
([w0,w1,w2,w3,w4,w19],[[186,187],[186,187],[186,187],[186,187],[186,234],[188,197],[188,189],[188,189],[188,234],[190,199],[190,199],[190,234],[200,201,211],[192],[194]]),
([w20,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,199],[192],[200],[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[190,199],[190,199],[194,201,234]]),
([w21,w0,w1,w2,w3,w4],[[186,187],[188,189],[190,199],[201],[194],[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,200,234]])]
noncomputable def b8_D4 : List StD := [
([w0,w1,w212,w3,w4],[[189,187,234],[186,190,191],[192,193],[194,195],[188,208],[192,193],[189,194,198],[192,190,199],[190,199],[192,201]]),
([w213,w0,w1,w3,w4],[[186,187],[188,197],[192,193],[190,199],[186,187],[186,187],[186,187],[188,189],[188,189],[192,201]]),
([w109,w110,w2,w3,w4],[[234],[186,190,234],[186,202],[186,202],[190,191],[192,193],[189,194,234],[192,193],[190,199],[192,201]]),
([w0,w1,w214,w2,w3],[[186,188,234],[186,194,195],[186,190,191],[186,192,193],[188,202],[188,190,196],[188,202],[190,199],[192,194,200],[192,193]]),
([w215,w0,w1,w2,w3],[[186,187],[188,189],[190,191],[192,193],[186,187],[186,187],[186,187],[188,197],[188,189],[192,193]]),
([w111,w112,w2,w3,w4],[[234],[188,187],[188,202],[188,202],[186,197],[186,189],[186,189],[192,193],[190,199],[192,201]]),
([w0,w216,w2,w3,w4],[[186,188,189],[186,190,234],[186,192,193],[186,194,195],[188,197],[188,189],[188,189],[192,193],[190,205],[192,201]]),
([w217,w0,w2,w3,w4],[[186,187],[188,197],[188,189],[188,189],[186,187],[186,187],[186,187],[192,193],[190,199],[192,201]]),
([w113,w1,w114,w3,w4],[[188,191,234],[234],[192,203],[191,187],[186,190],[188,189],[188,189],[186,192,234],[186,205],[192,201]]),
([w0,w1,w2,w218,w4],[[188,189],[191,187,234],[186,192,193],[194,195],[188,197],[188,189],[188,189],[192,193],[191,199],[192,201]]),
([w219,w0,w1,w2,w4],[[186,187],[188,202],[192,193],[192,201],[186,187],[186,187],[186,187],[188,197],[188,189],[190,199]]),
([w115,w116,w1,w3,w4],[[234],[186,191],[186,199],[186,199],[188,197],[192,193],[190,187],[188,189],[188,189],[192,201]]),
([w0,w1,w2,w3,w165],[[188,189],[190,191],[193,187,234],[186,194,195],[188,197],[188,189],[188,194,198],[190,199],[190,191],[192,211]]),
([w167,w0,w1,w2,w3],[[186,187],[188,189],[190,199],[192,201],[186,187],[186,187],[186,187],[188,197],[188,189],[192,193]]),
([w117,w1,w2,w5,w4],[[186,203],[186,203],[234],[186,194,234],[188,197],[188,189],[188,189],[190,193,234],[190,199],[193,187]]),
([w0,w1,w140,w3,w4],[[186,188,189],[186,190,191],[186,192,234],[186,194,195],[188,190,196],[188,189],[188,189],[192,203],[190,199],[192,194,200]]),
([w141,w0,w1,w3,w4],[[186,187],[188,189],[192,193],[190,199],[186,187],[186,187],[186,187],[188,189],[188,189],[192,201]]),
([w118,w6,w1,w2,w4],[[234],[188,202],[192,203],[192,187],[186,193],[186,193],[186,201],[188,197],[188,189],[190,199]]),
([w0,w1,w2,w174,w4],[[186,188,189],[186,190,191],[186,192,193],[186,194,234],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w175,w0,w1,w2,w4],[[186,187],[188,189],[192,193],[192,201],[186,187],[186,187],[186,187],[188,197],[188,189],[190,199]]),
([w162,w1,w2,w3,w7],[[188,202],[190,199],[192,195,234],[234],[188,197],[188,189],[186,188,234],[192,193],[186,206],[186,194]]),
([w0,w220,w2,w3,w4],[[186,188,189],[190,191],[192,193],[195,187,234],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w221,w0,w2,w3,w4],[[186,187],[188,197],[188,189],[188,189],[186,187],[186,187],[186,187],[192,193],[190,199],[192,201]]),
([w163,w8,w1,w2,w3],[[234],[186,198],[186,198],[186,195],[188,189],[190,205],[192,201],[188,197],[188,189],[192,193]]),
([w1,w30,w2,w3,w4],[[186,187],[188,190,208],[188,189],[188,189],[186,187],[186,187],[186,187],[192,193],[190,199],[192,201]]),
([w222,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w223,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,196],[192,193],[189,194,198],[192,193],[190,205],[192,201]]),
([w224,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,202],[188,202],[192,193],[191,199],[192,201]]),
([w0,w1,w2,w225,w4],[[186,187],[186,187],[186,187],[186,187],[196,199],[188,192,193],[189,194,198],[192,193],[196,199],[192,201]]),
([w226,w0,w1,w2,w4],[[186,187],[188,197],[192,193],[192,201],[186,187],[186,187],[186,187],[188,197],[188,197],[190,205]]),
([w0,w1,w2,w227,w3],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,197],[188,197],[190,194,198],[192,193],[192,201]]),
([w228,w0,w1,w2,w3],[[186,187],[188,189,194],[190,196,194],[192,201],[186,187],[186,187],[186,187],[196,199],[192,193],[192,193]]),
([w120,w121,w0,w3,w4],[[208],[186,187],[188,189],[188,189],[186,187],[192,193],[190,199],[186,187],[186,187],[192,201]]),
([w0,w10,w2,w122,w4],[[186,187],[186,187],[186,187],[186,187],[188,204],[234],[188,207],[190,199],[190,199],[193,189]]),
([w229,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,190,196],[188,202],[188,202],[192,193],[190,199],[192,201]]),
([w178,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[190,199],[190,199],[193,201]]),
([w0,w1,w230,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,197],[188,197],[192,190,193],[190,199],[193,201]]),
([w0,w1,w45,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,190,196],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w11,w123,w0,w2,w4],[[234],[186,192,204],[192,204],[192,189],[186,188,193],[188,193],[188,207],[186,187],[186,187],[190,199]]),
([w231,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,203],[190,199],[192,194,200]]),
([w232,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,196],[192,193],[189,194,198],[192,193],[190,199],[192,201]]),
([w0,w1,w2,w3,w233],[[186,187],[186,187],[186,187],[186,187],[190,196],[192,201],[188,189,194],[192,204],[190,196],[192,201]]),
([w0,w1,w234,w2,w3],[[186,187],[186,187],[186,187],[186,187],[188,189],[188,197],[188,189],[190,199],[192,194,200],[192,193]]),
([w1,w235,w2,w3,w4],[[186,187],[188,190,196],[188,202],[188,202],[186,187],[186,187],[186,187],[192,193],[190,199],[192,201]]),
([w179,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w0,w1,w236,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,197],[188,197],[192,193],[190,199],[192,201]]),
([w50,w0,w1,w3,w4],[[186,187],[188,190,196],[192,193],[190,199],[186,187],[186,187],[186,187],[188,189],[188,189],[192,201]]),
([w0,w1,w2,w51,w4],[[186,187],[186,187],[186,187],[186,187],[188,190,196],[188,192,193],[188,207],[192,193],[190,199],[192,201]]),
([w52,w0,w1,w2,w4],[[186,187],[188,189],[192,193],[192,201],[186,187],[186,187],[186,187],[188,197],[188,189],[190,199]]),
([w237,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[190,196],[192,193],[189,194,209],[192,193],[190,199],[192,201]]),
([w238,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w13,w209,w0,w2,w3],[[209],[186,187],[188,206],[188,194],[186,187],[190,199],[192,201],[186,187],[186,187],[192,193]]),
([w1,w2,w152,w3,w4],[[188,197],[186,187],[188,189],[188,189],[186,187],[192,203],[191,199],[186,187],[186,187],[192,194,200]]),
([w153,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w0,w2,w154,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[192,204],[196,199],[188,189],[188,189],[192,194,200]]),
([w57,w0,w2,w3,w4],[[186,187],[188,197],[188,189],[188,189],[186,187],[186,187],[186,187],[192,193],[190,199],[192,201]]),
([w0,w1,w2,w3,w59],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,201],[190,194,199],[192,201]]),
([w61,w0,w1,w2,w3],[[186,187],[188,189],[190,199],[192,194,200],[186,187],[186,187],[186,187],[188,197],[188,189],[192,193]]),
([w155,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[190,193,210],[190,205],[193,201]]),
([w156,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w15,w125,w0,w1,w4],[[210],[186,187],[188,197],[193,199],[186,187],[188,189],[192,205],[186,187],[186,187],[188,189]]),
([w0,w1,w16,w3,w210],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,201],[234],[192,193]]),
([w239,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[191,199],[192,201]]),
([w240,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w0,w241,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[196,199],[192,201]]),
([w0,w72,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w17,w211,w0,w1,w3],[[234],[186,190,191],[188,190,196],[192,193],[186,194,195],[188,189],[192,194,200],[186,187],[186,187],[188,189]]),
([w242,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w243,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,205],[192,201]]),
([w0,w1,w2,w244,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,197],[188,189],[192,193],[190,205],[192,201]]),
([w0,w1,w245,w2,w4],[[186,187],[186,187],[186,187],[186,187],[188,189],[188,197],[188,189],[192,193],[192,201],[190,199]]),
([w1,w2,w3,w75,w4],[[188,197],[188,189],[186,187],[188,189],[192,193],[186,187],[190,199],[186,187],[192,194,211],[186,187]]),
([w76,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,193],[190,199],[192,201]]),
([w81,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[190,199],[190,199],[193,201]]),
([w82,w1,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,203],[190,199],[192,201]]),
([w0,w83,w2,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[190,199],[190,199],[193,201]]),
([w84,w0,w2,w3,w4],[[186,187],[188,197],[188,189],[188,189],[186,187],[186,187],[186,187],[192,204],[190,199],[192,201]]),
([w0,w1,w85,w3,w4],[[186,187],[186,187],[186,187],[186,187],[188,197],[188,189],[188,189],[192,201],[190,199],[192,201]]),
([w86,w0,w1,w3,w4],[[186,187],[188,197],[192,190,193],[190,199],[186,187],[186,187],[186,187],[188,189],[188,189],[193,201]]),
([w20,w21,w0,w1,w2],[[211],[186,187],[188,189],[192,193],[186,187],[188,189],[190,199],[186,187],[186,187],[188,197]])]
noncomputable def b8_D3 : List StD := [
([w110,w212,w3,w4],[[186,190],[192,193],[189,194,234],[186,202],[186,202],[192,201]]),
([w159,w2,w3,w4],[[186,187],[186,189],[186,189],[192,193],[190,199],[192,201]]),
([w109,w214,w2,w3],[[186,202],[186,190,234],[186,202],[190,199],[192,212],[192,193]]),
([w216,w114,w3,w4],[[186,190],[188,189],[188,189],[186,192,234],[186,205],[192,201]]),
([w160,w1,w3,w4],[[186,190],[186,187],[186,187],[188,189],[188,189],[192,201]]),
([w113,w1,w218,w4],[[188,191,234],[186,203],[191,187],[186,190],[188,189],[186,205]]),
([w1,w2,w5,w165],[[188,197],[188,189],[186,203],[190,193,234],[186,203],[186,194]]),
([w246,w1,w2,w4],[[186,193],[186,193],[186,187],[188,197],[188,189],[190,199]]),
([w117,w1,w140,w4],[[186,203],[186,203],[186,194,234],[188,213],[188,189],[190,187]]),
([w1,w2,w174,w7],[[188,197],[188,189],[186,188,234],[192,193],[186,206],[186,194]]),
([w247,w1,w2,w3],[[186,187],[186,187],[186,194],[188,197],[188,189],[192,193]]),
([w162,w220,w2,w3],[[186,202],[190,199],[192,195,234],[186,197],[186,189],[192,193]]),
([w248,w0,w2,w4],[[186,213],[188,193],[188,189],[186,187],[186,187],[190,199]]),
([w249,w0,w1,w3],[[186,214],[188,189],[192,193],[186,187],[186,187],[188,189]])]
noncomputable def b8_D2 : List StD := [
([w214,w212,w3],[[186,202],[192,212],[186,202]]),
([w216,w218,w4],[[186,190],[188,189],[186,205]]),
([w1,w140,w165],[[188,213],[186,203],[186,203]]),
([w220,w2,w174],[[186,197],[186,189],[192,193]])]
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
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := levelStep b8_B b8_W b8_I2 (chunks 16 b8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x0 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x1 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x2 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x3 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x4 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 16 b8_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  · exact b8_C4x1
  · exact b8_C4x2
  · exact b8_C4x3
  · exact b8_C4x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x0 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x1 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x2 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 16 b8_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  · exact b8_C5x1
  · exact b8_C5x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x0 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 16 b8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  ))
theorem b8_L : LowN true b8_R b8_T 7 := lowSearch b8_B b8_I6 (by decide +kernel)
def b9_T : Nat := 0xfcecf80000000000fcecf80000000000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,42,43),(1,41,43),(2,40,44),(3,35,43),(4,34,50),(5,11,43)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0xffffffff00000000,7,[0, 1, 2, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[[]])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b9_D7 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b9_D6 : List StD := []
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C7x0 : levelOK true b9_T b9_t 6 (b9_D6.map Prod.fst) ((b9_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I7 : LevelN true b9_T 7 b9_D7 := levelStep b9_B b9_W b9_I6 (chunks 16 b9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C7x0
  ))
theorem b9_L : LowN true b9_R b9_T 8 := lowSearch b9_B b9_I7 (by decide +kernel)
def b10_T : Nat := 0xfef08800fef08800fef08800fef08800
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0xcccccccc,4,[0, 2, 4, 3]) := mkSlice (w:=2) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b10_B b1_B b1_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3]),(0xcccccccc,4,[0, 2, 4, 3]),(0xf000f00,4,[0, 1, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[(11,10),(25,24),(26,24),(15,14),(20,16),(11,3),(26,18),(20,4),(22,18),(25,17),(11,9),(15,7),(23,19),(23,7),(25,9),(15,13),(26,10)],[],[[]])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b10_D6 : List StD := [
([w0,w1,w2,w3,w4],[[186,187,0,188,1,234],[2,189,0,190],[2,191,192],[186,187,0,193,234],[2,190,194],[2,191,195],[193,1,188,196,234],[2,191,197],[2,190,193,234],[2,191,195]])]
noncomputable def b10_D5 : List StD := [
([w109,w0,w1,w2,w3,w4],[[186],[196],[190,198],[191,195],[193,199],[0,188],[190,198],[191,192],[193,199],[190,194],[191,195],[193,199],[191,197],[190,193,200],[191,195]]),
([w162,w0,w1,w2,w3,w4],[[187],[196,1,234],[190,198],[191,195],[199],[186,196,188],[186,189],[186,191,192],[0,193],[196,201],[196,191,195],[196,188],[191,197],[190,193,202],[191,195]]),
([w163,w0,w1,w2,w3,w4],[[186],[196,188],[190,2,234],[191,195],[199],[196,188],[190,198],[191,192],[0,193],[196,201],[196,191,195],[196,188],[191,197],[190,193,202],[191,195]]),
([w0,w12,w1,w2,w3,w4],[[186,0,234],[186,187],[186,189],[186,191,192],[186,187],[188],[190,194],[191,192],[199],[196,201],[196,191,195],[1,193],[191,197],[190,193,200],[191,195]]),
([w13,w0,w1,w2,w3,w4],[[186,187],[196],[190,2,234],[191,195],[199],[186,187],[186,189],[186,191,192],[186,187],[190,194],[191,195],[1,193],[191,197],[190,193,200],[191,195]]),
([w211,w0,w1,w3,w4],[[186,187,190,198],[196,188,190,194],[2,191,195],[2],[186,187,196,188],[2,191,192],[186,187,193,199],[2,191,195],[196,188,193,199],[2,191,195]])]
noncomputable def b10_D4 : List StD := [
([w173,w0,w2,w3,w4],[[186,187],[196,201],[196,191,195],[196,188],[186,189],[186,191,192],[186,187],[191,197],[190,193,200],[191,195]]),
([w0,w1,w250,w3,w4],[[196,188],[186,189,190],[191,192],[189,187],[196,188],[196,191,195],[196,188],[191,195],[190,2],[191,195]]),
([w179,w1,w2,w3,w4],[[186,187],[186,189],[186,191,192],[186,187],[196,201],[196,191,195],[196,188],[191,197],[190,193,200],[191,195]]),
([w0,w1,w251,w3,w4],[[186,187],[186,187],[186,191,192],[186,187],[196,201,190],[191,195],[201,188],[191,195],[190,2],[191,195]])]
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
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 16 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x0 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 16 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
theorem b10_L : LowN true b10_R b10_T 7 := lowSearch b10_B b10_I6 (by decide +kernel)
def b11_T : Nat := 0xfffcff00e0e00000fffcff00e0e00000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,17,21),(3,32,40),(4,5,21),(5,8,40)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b11_B b10_B b10_L (by decide +kernel)
def b11_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],[[]])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b11_D7 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b11_D6 : List StD := []
theorem b11_I6 : LevelN true b11_T 6 b11_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C7x0 : levelOK true b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN true b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 16 b11_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  ))
theorem b11_L : LowN true b11_R b11_T 8 := lowSearch b11_B b11_I7 (by decide +kernel)
def b12_T : Nat := 0xfcecf800a0000000fcecf800a0000000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,28,29),(1,41,43),(2,25,29),(3,21,29),(4,13,29),(5,11,43)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b12_B b6_B b6_L (by decide +kernel)
def b12_Z : List SliceD := [(0xcccccccccccccccc,8,[0, 2, 3, 4, 5])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],[[]])
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b12_D8 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b12_D7 : List StD := []
theorem b12_I7 : LevelN true b12_T 7 b12_D7 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C8x0 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN true b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 16 b12_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  ))
theorem b12_L : LowN true b12_R b12_T 9 := lowSearch b12_B b12_I8 (by decide +kernel)
def b13_T : Nat := 0xeee0c000eee0c000eee0c000eee0c000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b13_B b1_B b1_L (by decide +kernel)
theorem b13_S1 : SliceN true b13_R b13_T (0xf0f0f0f0,4,[0, 3, 1, 4]) := mkSlice (w:=4) b13_B b0_B b0_L (by decide +kernel)
theorem b13_S2 : SliceN true b13_R b13_T (0xff00ff00,4,[0, 2, 1, 4]) := mkSlice (w:=8) b13_B b0_B b0_L (by decide +kernel)
theorem b13_S3 : SliceN true b13_R b13_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b13_B b1_B b1_L (by decide +kernel)
def b13_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0xf0f0f0f0,4,[0, 3, 1, 4]),(0xff00ff00,4,[0, 2, 1, 4]),(0x88888888,4,[2, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[(14,12),(15,13),(26,24),(22,20),(14,10),(21,17),(25,17),(25,9),(14,6),(21,5),(22,18),(26,18),(22,6),(29,13),(15,11),(26,10),(15,7)],[],[[]])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b13_D6 : List StD := [
([w0,w1,w2,w3,w4],[[0,186,187],[0,1],[0,1],[0,1],[0,186,188],[0,186,189],[0,186,189],[190,191,2,192,3,234],[190,191,2,193,234],[192,3,194,195,234]])]
noncomputable def b13_D5 : List StD := [
([w0,w1,w14,w2,w3,w4],[[186,187],[0,1],[191,196],[192,197],[195,198],[186,189],[186,188],[186,189],[186,189],[190],[194],[195,199],[2,192],[191,195,193],[195,193]]),
([w0,w1,w16,w2,w3,w4],[[186,187],[0,1],[190,200],[194,192],[193,201],[186,189],[186,188],[186,189],[186,189],[191],[194,3,234],[195],[190,194,192],[2,193],[194,192]]),
([w17,w0,w1,w2,w3,w4],[[0,1],[186,189],[190],[194,192],[195],[186,187],[191,196],[194,192],[193,201],[186,188],[186,189],[186,189],[194,192],[2,193],[194,192]]),
([w0,w1,w2,w18,w3,w4],[[186,187],[190,200],[0,1],[194,202],[195,198],[186,188],[186,188],[186,189],[186,189],[190,2,234],[190,191],[190,191],[192],[193],[3,195]]),
([w20,w0,w1,w2,w3,w4],[[0,1],[186,189],[190,191],[194],[193],[186,187],[190,200],[192,197],[195,198],[186,188],[186,189],[186,189],[190,191],[190,191],[3,195]])]
noncomputable def b13_D4 : List StD := [
([w71,w0,w1,w2,w4],[[194,202],[186,189],[190,191],[194,192],[186,187],[190,200],[195,198],[186,188],[186,189],[190,191]]),
([w80,w0,w1,w3,w4],[[190,200],[186,188],[190,191],[190,191],[186,187],[194,202],[195,198],[186,189],[186,189],[194,192]])]
def b13_D3 : List StD := []
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C4x0 : levelOK true b13_T b13_t 3 (b13_D3.map Prod.fst) ((b13_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 16 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C5x0 : levelOK true b13_T b13_t 4 (b13_D4.map Prod.fst) ((b13_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 16 b13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C6x0 : levelOK true b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN true b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 16 b13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  ))
theorem b13_L : LowN true b13_R b13_T 7 := lowSearch b13_B b13_I6 (by decide +kernel)
def b14_T : Nat := 0xfefefe00c0c00000fefefe00c0c00000
def b14_R : List Nat := [0, 1, 2, 3, 4, 5]
def b14_E : List (Nat × Nat × Nat) := [(0,40,41),(1,20,22),(2,18,22),(3,33,41),(4,6,22),(5,9,41)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x5555555555555555,7,[3, 4, 1, 2, 5]) := mkSlice (w:=0) b14_B b13_B b13_L (by decide +kernel)
def b14_Z : List SliceD := [(0x5555555555555555,7,[3, 4, 1, 2, 5])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],[[]])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b14_D7 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b14_D6 : List StD := []
theorem b14_I6 : LevelN true b14_T 6 b14_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x0 : levelOK true b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN true b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 16 b14_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  ))
theorem b14_L : LowN true b14_R b14_T 8 := lowSearch b14_B b14_I7 (by decide +kernel)
def b15_T : Nat := 0xfffee000fffee000fffee000fffee000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,1,17)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x55555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) b15_B b5_B b5_L (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555,6,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],[[]])
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b15_D6 : List StD := [
([w0,w1,w2,w3,w4],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b15_D5 : List StD := []
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C6x0 : levelOK true b15_T b15_t 5 (b15_D5.map Prod.fst) ((b15_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN true b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 16 b15_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  ))
theorem b15_L : LowN true b15_R b15_T 7 := lowSearch b15_B b15_I6 (by decide +kernel)
def b16_T : Nat := 0xfff88000fff88000fff88000fff88000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,3,19)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b16_B b5_B b5_L (by decide +kernel)
def b16_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],[[]])
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b16_D6 : List StD := [
([w0,w1,w2,w3,w4],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b16_D5 : List StD := []
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C6x0 : levelOK true b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN true b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 16 b16_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  ))
theorem b16_L : LowN true b16_R b16_T 7 := lowSearch b16_B b16_I6 (by decide +kernel)
def b17_T : Nat := 0xeca8a8a8eca8a800eca0a8a0a8a08800
def b17_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,17,21),(3,3,11),(4,5,21),(5,5,37),(6,13,77)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0xcccccccccccccccccccccccccccccccc,9,[2, 6, 5, 4, 3, 0]) := mkSlice (w:=2) b17_B b3_B b3_L (by decide +kernel)
theorem b17_S1 : SliceN true b17_R b17_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[5, 4, 6, 0, 3, 1]) := mkSlice (w:=0) b17_B b4_B b4_L (by decide +kernel)
theorem b17_S2 : SliceN true b17_R b17_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[6, 1, 5, 3, 4, 0]) := mkSlice (w:=4) b17_B b7_B b7_L (by decide +kernel)
theorem b17_S3 : SliceN true b17_R b17_T (0xffff0000ffff0000ffff0000ffff,8,[6, 1, 2, 5, 3, 0]) := mkSlice (w:=0) b17_B b9_B b9_L (by decide +kernel)
theorem b17_S4 : SliceN true b17_R b17_T (0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 3, 2, 1, 0]) := mkSlice (w:=16) b17_B b11_B b11_L (by decide +kernel)
theorem b17_S5 : SliceN true b17_R b17_T (0xffffffff00000000ffffffff,9,[6, 2, 1, 3, 4, 0]) := mkSlice (w:=0) b17_B b12_B b12_L (by decide +kernel)
theorem b17_S6 : SliceN true b17_R b17_T (0xffffffffffffffff0000000000000000,8,[5, 3, 4, 2, 1, 0]) := mkSlice (w:=64) b17_B b14_B b14_L (by decide +kernel)
theorem b17_S7 : SliceN true b17_R b17_T (0xaaaa0000aaaa0000aaaa0000aaaa,7,[6, 1, 2, 5, 3]) := mkSlice (w:=1) b17_B b8_B b8_L (by decide +kernel)
theorem b17_S8 : SliceN true b17_R b17_T (0xf000f000f000f000f000f000f000f000,7,[5, 6, 1, 4, 0]) := mkSlice (w:=12) b17_B b15_B b15_L (by decide +kernel)
theorem b17_S9 : SliceN true b17_R b17_T (0xf0f0f0f0f0f0f0f0,7,[1, 3, 4, 5, 0]) := mkSlice (w:=4) b17_B b16_B b16_L (by decide +kernel)
def b17_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[2, 6, 5, 4, 3, 0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[5, 4, 6, 0, 3, 1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[6, 1, 5, 3, 4, 0]),(0xffff0000ffff0000ffff0000ffff,8,[6, 1, 2, 5, 3, 0]),(0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 3, 2, 1, 0]),(0xffffffff00000000ffffffff,9,[6, 2, 1, 3, 4, 0]),(0xffffffffffffffff0000000000000000,8,[5, 3, 4, 2, 1, 0]),(0xaaaa0000aaaa0000aaaa0000aaaa,7,[6, 1, 2, 5, 3]),(0xf000f000f000f000f000f000f000f000,7,[5, 6, 1, 4, 0]),(0xf0f0f0f0f0f0f0f0,7,[1, 3, 4, 5, 0])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,b17_S3,b17_S4,b17_S5,b17_S6,b17_S7,b17_S8,b17_S9,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(8,[]),(3,[]),(4,[]),(5,[]),(6,[]),(9,[]),(0,[(0,4,5)]),(1,[(0,3,4)]),(3,[(0,4,5)]),(4,[(0,2,5)]),(5,[(0,3,5)]),(6,[(0,1,5)]),(9,[(0,1,4)]),(0,[(2,4,5)]),(1,[(3,3,4)]),(7,[]),(5,[(2,3,5)]),(6,[(2,1,5)]),(9,[(2,1,4)]),(0,[(0,4,5),(2,4,6)])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[(11,9),(58,56),(11,10),(21,20),(11,3),(58,50),(21,5),(58,42),(37,36),(37,5),(58,26),(75,74),(77,13),(90,26),(83,81),(83,19),(83,67),(99,67),(29,13),(45,13),(62,54),(90,82),(15,7),(27,19),(75,67),(21,17),(29,25),(43,35),(83,82),(37,33),(77,73),(99,35)],[],[[]])
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b17_D10 : List StD := [
([w0,w1,w2,w3,w4,w108,w252],[[0,186,187],[1,2],[188,189,190,191,3,234],[188,189,192,193,4,5],[6,194,195,196],[188,197,198,199,7,8],[0,1,2],[0,186,200],[0,186,187],[0,6,195],[0,186,200],[1,2],[1,2],[1,2],[1,2],[190,191,3,192,4,5],[6,195,196],[190,7,198,8,201],[6,195,196],[192,4,5,202],[6,195,203]])]
noncomputable def b17_D9 : List StD := [
([w117,w0,w1,w2,w3,w4,w108,w252],[[3],[9,186,187],[3,1,10],[3,190,234],[192,4,5,204,11,12],[13,195,205],[198,201,7,8,14,15],[9,186,187],[10,3],[3,189,234],[189,194,192,193,11,12],[13,194,195,196],[189,14,198,199,15],[9,10,3],[9,3,200],[9,186,187],[9,13,195],[9,186,200],[10,3,206],[10,3],[10,3],[10,3],[3,192,191,11],[13,3,195],[3,191,207],[13,195,196],[192,202,11,12],[13,195,203]]),
([w6,w0,w1,w2,w3,w4,w108,w252],[[3],[16,186,187],[3,1,17],[3,191,234],[192,193,4,5,18],[19,195,196],[198,199,7,18,8,20,21],[16,186,187],[17,3],[3,189,234],[189,194,18,192,193],[19,194,195,196],[189,20,198,199,21],[16,17,3],[16,3,200],[16,186,187],[16,19,195],[16,186,200],[17,3,208],[17,3],[17,3],[17,3],[3,190,209],[19,3,195],[3,190,210],[19,195,196],[192,202,18,201,20,21],[19,195,203]])]
noncomputable def b17_D8 : List StD := [
([w6,w117,w0,w1,w2,w4,w108,w252],[[3],[3],[18,187,191,22],[18,3,191],[18,192,193],[18,191,207],[18,191,207],[3],[22,186,187],[3,190,211,212],[18,192,204],[190,195,205,213],[190,210,198,201],[22,18,189],[18,3,214],[18,189,194],[18,189,194],[18,189,214],[22,3,186],[22,18,192],[22,186,187],[22,186,200],[18,3,211],[3,211,215],[3,211,216],[18,192,193],[18,192,202],[195,203,198,217]])]
def b17_D7 : List StD := []
theorem b17_I7 : LevelN true b17_T 7 b17_D7 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x0 : levelOK true b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I8 : LevelN true b17_T 8 b17_D8 := levelStep b17_B b17_W b17_I7 (chunks 16 b17_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C8x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x0 : levelOK true b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I9 : LevelN true b17_T 9 b17_D9 := levelStep b17_B b17_W b17_I8 (chunks 16 b17_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C9x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C10x0 : levelOK true b17_T b17_t 9 (b17_D9.map Prod.fst) ((b17_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I10 : LevelN true b17_T 10 b17_D10 := levelStep b17_B b17_W b17_I9 (chunks 16 b17_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C10x0
  ))
theorem b17_L : LowN true b17_R b17_T 11 := lowSearch b17_B b17_I10 (by decide +kernel)
def b18_T : Nat := 0xfcecf800a0000000fcecf800a0000000
def b18_R : List Nat := [0, 1, 2, 3, 4, 5]
def b18_E : List (Nat × Nat × Nat) := [(0,28,29),(1,41,43),(2,25,29),(3,21,29),(4,13,29),(5,11,43)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN false b18_R b18_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b18_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b18_S1 : SliceN false b18_R b18_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b18_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b18_S2 : SliceN false b18_R b18_T (0xffff0000ffff0000,7,[0, 3, 1, 2, 5]) := mkSlice (w:=16) b18_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b18_S3 : SliceN false b18_R b18_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b18_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b18_S4 : SliceN false b18_R b18_T (0x2020202020202020,4,[3, 4, 5]) := mkSlice (w:=5) b18_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b18_S5 : SliceN false b18_R b18_T (0xaa00aa00aa00aa00,4,[1, 4, 2, 5]) := mkSlice (w:=9) b18_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b18_S6 : SliceN false b18_R b18_T (0xaaaa0000aaaa0000,4,[1, 3, 2, 5]) := mkSlice (w:=17) b18_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b18_S7 : SliceN false b18_R b18_T (0xcc00cc00cc00cc00,6,[0, 2, 4, 5]) := mkSlice (w:=10) b18_B b5_B (lower_down b5_L) (by decide +kernel)
def b18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,8,[0, 2, 3, 4, 5]),(0xffff0000ffff0000,7,[0, 3, 1, 2, 5]),(0xffffffff00000000,7,[0, 1, 2, 3, 4]),(0x2020202020202020,4,[3, 4, 5]),(0xaa00aa00aa00aa00,4,[1, 4, 2, 5]),(0xaaaa0000aaaa0000,4,[1, 3, 2, 5]),(0xcc00cc00cc00cc00,6,[0, 2, 4, 5])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN false b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,b18_S3,b18_S4,b18_S5,b18_S6,b18_S7,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(7,[]),(2,[]),(3,[]),(4,[]),(2,[(0,0,3)]),(3,[(0,0,2)]),(5,[]),(2,[(0,0,1)]),(6,[]),(1,[(0,0,3)]),(3,[(0,0,4)]),(1,[(0,0,4)]),(2,[(0,0,4)]),(2,[(0,2,4)]),(3,[(0,2,3)]),(1,[(0,1,3)]),(7,[(0,1,2)]),(1,[(0,1,4)]),(2,[(0,3,4)]),(0,[(0,2,4)]),(2,[(0,1,4)]),(1,[(0,3,4)]),(7,[(0,2,3)]),(7,[(0,0,1)]),(1,[(0,0,1),(0,3,5)]),(1,[(0,0,1),(0,4,5)]),(3,[(0,0,3)]),(2,[(0,1,3)]),(1,[(0,0,3),(0,3,4)]),(0,[(0,3,4)]),(3,[(0,2,4)]),(7,[(0,1,3)]),(3,[(0,3,4)]),(2,[(0,0,3),(0,1,3)]),(3,[(0,2,3),(1,1,5)]),(7,[(1,1,3)])]
def b18_t : Tabs := (b18_C.map (mkCut false b18_Z),[(50,52),(44,57),(29,30),(43,42),(44,39),(53,52),(50,39),(44,15),(43,57),(43,39),(53,57),(29,57),(43,15),(44,52),(50,27),(29,23),(43,27),(29,15),(50,42),(50,57),(44,42),(53,23),(44,30),(53,39),(50,23),(29,27)],[(43,52,57,50,39,44),(53,42,57,44,39,50),(50,15,39,29,23,43),(44,27,42,29,15,43),(53,27,57,29,23,50),(50,15,39,29,23,44),(43,52,42,53,57,50),(29,42,23,43,15,50),(29,42,23,44,15,50)],[[]])
theorem b18_W : TabsP false b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b18_D9 : List StD := [
([w0,w1,w2,w3,w4,w108],[[0,186],[187,188,189,1,234],[190,188,1,191,234],[192,188,189,1,234],[193,188,189,1,234],[0,186],[0,186],[0,194],[0,193,234],[195,196,2,234],[187,192,3,234],[197,198,4,234],[199,2,192,234],[200,4,201,234],[202,4,203,234]])]
noncomputable def b18_D8 : List StD := [
([w113,w0,w1,w2,w3,w4,w108],[[],[5,194,0],[],[5,195,234],[5,192,234],[5,198,234],[1,186,5],[1],[1,190,234],[1,189],[1,193,234],[5,186],[5,194],[5,194],[5,194],[5,195,234],[5,187],[5,198,234],[199,204,6,225],[200,201,195,7,234],[202,7,203,225]]),
([w117,w0,w1,w2,w3,w4,w108],[[],[2,186],[187,5,226,234],[],[203,192,3,226,8,234],[193,226,4,234],[1,191],[1,187,234],[1],[1,192,234],[1,193,234],[2,194],[2,190],[2,194],[2,193,234],[2,196,234],[187,192,5,234],[197,198,5,227],[2,190],[2,200,234],[202,203,192,9,228]]),
([w162,w0,w1,w2,w3,w4,w108],[[],[194,5,0,10],[187,5,225,234],[201,195,10,2,225,234],[],[202,225,4,234],[1,186,11],[1,189],[1,190,234],[1],[1,193,234],[11,194],[11,186],[11,194],[11,193,234],[195,196,5,234],[3,192],[197,198,225],[3,192],[200,201,195,12,229],[3,198,234]]),
([w253,w0,w1,w2,w3,w4,w108],[[],[205,5,0,13],[197,5,225,234],[190,226,2,234],[192,225,3,234],[],[1,188],[1,187,234],[1,190,234],[1,192,234],[1],[13,194],[13,186],[13,194],[13,193,4],[195,196,5,230],[187,192,225],[4,200],[199,204,225,14],[4,200],[4,193]]),
([w0,w254,w2,w3,w4,w108],[[205,5,188,189],[187,5,188,189],[190,2,191,234],[192,188,189,5,234],[4,193],[186,5,206],[190,205,5,2],[194,5,192,15],[],[195,196,5,234],[187,192,15,234],[4,197,234],[199,204,15,234],[4,207],[4,193]]),
([w0,w1,w14,w2,w3,w4,w108],[[2,186],[188,189,5,227,234],[188,189,5,196,234],[2,191,234],[192,188,189,5,234],[193,230,188,189],[2,194],[2,194],[2,205],[2,194],[2,193,234],[],[],[203,192,3,231,234],[198,4,227,16,234],[2],[192,231,196,234],[198,16,227,234],[2,195],[2,200,234],[202,16,203,231]]),
([w0,w1,w16,w2,w3,w4,w108],[[188,205,5],[188,189,5,225,234],[187,5,188,189],[190,188,191,5,234],[3,192],[193,225,188,189],[186,5,0,17],[17,194],[17,186],[17,194],[17,193,234],[],[199,2,225,18,234],[],[208,225,4,234],[195,18,231,234],[3],[198,225,206,234],[3,192],[200,231,201,195],[3,198,234]]),
([w0,w1,w255,w2,w3,w4,w108],[[188,205,5],[188,191,5,225,234],[188,189,5,197,234],[190,227,188,191],[192,225,188,189],[4,200],[186,5,0,19],[19,194],[19,186],[19,194],[19,4,234],[],[195,227,2,234],[192,225,3,234],[],[195,227,197,234],[192,225,197,234],[4],[199,204,225,20],[4,200],[4,198]]),
([w0,w1,w2,w18,w3,w4,w108],[[2,186],[187,225,188,189],[188,189,225,1,234],[2,190],[3,192],[193,225,188,189],[2,194],[2,194],[2,190],[3,209],[2,193,234],[187,225,5,234],[2,195],[3,192],[197,198,225],[],[],[202,225,4,234],[3],[2,200,234],[3,198,234]]),
([w0,w1,w2,w256,w3,w4,w108],[[2,186],[187,188,189,21,234],[188,189,21,226,234],[2,191,234],[192,229,188,189],[4,200],[2,194],[2,186],[2,201],[2,194],[4,207],[197,5,229,226,234],[2,196,234],[187,192,231],[4,200],[],[204,3,226,22,234],[],[2,192,234],[4],[4,203,234]]),
([w0,w1,w2,w3,w257,w4,w108],[[188,205,23],[187,225,188,189],[190,228,188,191],[188,191,225,1,234],[3,189,234],[4,193],[23,194],[23,186],[23,194],[23,194],[23,193,4],[195,196,231],[197,225,5,234],[3,206,234],[4,198],[199,2,225,24,234],[3,195,234],[4,201,234],[],[],[3]])]
noncomputable def b18_D7 : List StD := [
([w258,w0,w1,w2,w3,w4,w108],[[],[5,0,25],[],[],[225,203,192],[198,225],[205,5],[187,5],[190,25],[192,189,191],[193,225],[206,186],[190,205],[203,194],[193,194,5],[195,196],[187,192],[198,225],[199,204],[200,225],[202,203,192]]),
([w259,w0,w1,w2,w3,w4,w108],[[],[5,0,26],[],[225,2,195],[],[225,210],[205,26],[187,5],[190,189,234],[192,6],[193,225],[206,186],[201,205],[194,26],[193,194,5],[195,206,234],[187,192],[198,225],[199,204],[200,201,195],[202,225]]),
([w260,w0,w1,w2,w3,w4,w108],[[],[5,0,27],[],[195,8,225],[192,225],[],[188,205],[187,5],[190,227],[192,188,189],[193,7],[206,186],[201,205],[203,194],[193,7],[195,227],[187,192],[197,198],[199,204],[200,7],[202,7]]),
([w113,w117,w1,w2,w3,w4,w108],[[25],[5,194,2],[],[190,25],[192,191,234],[198,227],[205,5],[187,5],[],[203,189,192,6],[193,189,230],[206,186],[190,205],[203,194],[193,194,5],[5,25,234],[187,192],[198,227],[199,204],[200,190,232],[202,203,192]]),
([w113,w253,w1,w2,w3,w4,w108],[[7],[188,5],[],[195,188,225],[192,225],[193,7],[205,5],[187,5],[190,230],[192,189,6],[],[206,186],[201,205],[203,194],[193,7],[195,230],[187,192],[210,7],[199,204],[200,7],[208,7]]),
([w113,w0,w1,w14,w3,w4,w108],[[],[5,194,2],[25],[195,196],[192,196,234],[198,227],[205,5],[187,189,5],[5,25,234],[192,189,5],[193,230],[206,194,25],[205,5],[203,194],[193,194,5],[],[187,203,192],[198,206,227],[204,195,25],[200,195,233],[202,203,192]]),
([w113,w0,w1,w255,w3,w4,w108],[[],[5,211],[7],[195,211,225],[192,225],[197,198],[205,5],[187,189,5],[190,227],[192,189,5],[210,7],[206,186],[201,205],[203,194],[7,5],[195,227],[187,192],[],[199,204],[200,7],[202,7]]),
([w113,w0,w1,w2,w256,w3,w4,w108],[[],[194,2],[],[5,225],[201,225],[192],[210],[205],[187],[230],[232],[192],[210],[206],[205],[201],[203],[207],[227],[233],[187],[210],[],[204],[],[204],[200],[203,210]]),
([w164,w0,w1,w2,w3,w4,w108],[[],[194,0,5],[187,225],[],[],[202,225],[205,189,191],[187,189,191],[190,189,191],[192,9],[193,225],[211,186],[190,205],[194,209],[193,225],[195,196],[187,192],[197,198],[199,204],[200,225],[202,225]]),
([w261,w0,w1,w2,w3,w4,w108],[[],[205,0,5],[197,225],[],[226,3,203],[],[188,205],[187,230],[190,188,191],[192,229],[193,188,191],[211,186],[201,205],[203,194],[193,194,28],[196,230],[187,192],[197,210],[199,204],[200,28],[208,28]]),
([w117,w162,w1,w2,w3,w4,w108],[[9],[205,189,5],[187,189,5],[],[9,192],[193,189,229],[194,191,2],[187,191,234],[9,2,10],[],[202,191,227],[211,186],[190,205],[194,192,5],[193,194,234],[196,190,234],[187,192],[197,198],[199,204],[200,190,229],[202,192,228]]),
([w117,w253,w1,w2,w3,w4,w108],[[28],[188,205],[187,225],[],[203,192,188,225],[193,28],[205,191,2],[197,227],[190,191,8],[192,191,227],[],[211,186],[190,205],[203,194],[193,28],[196,230],[187,192],[197,210],[199,204],[200,28],[208,28]]),
([w117,w0,w254,w2,w3,w4,w108],[[],[205,5],[187,5],[],[203,192,15,225],[193,28],[205,5],[187,5],[5],[192,191,234],[193,28],[206,186],[190,205],[194,209],[],[196,5],[187,192],[197,5],[199,204],[28,207],[208,28]]),
([w117,w0,w1,w14,w2,w4,w108],[[],[205,5],[5],[195,196],[203,195,192,29],[193,195,230],[205,5],[190,191,5],[5,191,234],[192,191,234],[193,230],[190,194,2],[186,5],[203,194],[193,194,5],[],[199,203,192],[198,190,227],[192,196,234],[198,227],[202,203,192]]),
([w117,w0,w1,w16,w2,w3,w4,w108],[[],[205],[8,225],[187],[],[192,3],[193],[205],[191,234],[187],[190],[192],[193],[186],[206],[190],[194],[193],[],[199],[],[208],[190,234],[187],[198],[199],[200],[202]]),
([w117,w0,w1,w2,w256,w4,w108],[[],[201,205],[187,225],[21],[203,192,201,225],[200,28],[205,2],[187,191,232],[190,191,21],[192,229],[210,28],[211,186],[190,205],[203,194],[207,28],[197,227],[187,192],[197,210],[199,204],[],[28,203,228]]),
([w262,w0,w1,w2,w3,w4,w108],[[],[194,0,5],[197,225],[225,2,201],[],[],[188,205],[187,188,189],[190,227],[192,14],[193,12],[211,186],[201,205],[203,194],[193,12],[195,196],[187,192],[197,198],[199,204],[200,12],[202,12]]),
([w162,w253,w1,w2,w3,w4,w108],[[14],[188,194],[187,225],[225,188,195],[],[210,12],[205,189,5],[197,189,5],[190,189,229],[192,14],[],[211,186],[201,205],[194,192,5],[193,12],[195,196],[187,192],[197,210],[199,204],[200,12],[208,12]]),
([w162,w0,w254,w2,w3,w4,w108],[[],[194,5],[187,5],[225,2,195],[],[12,193],[205,5],[187,5],[190,189,234],[15],[193,12],[206,186],[190,205],[194,5],[],[195,196],[187,192],[197,5],[199,204],[12,207],[208,12]]),
([w162,w0,w1,w14,w2,w3,w4,w108],[[],[194],[10,225],[196,234],[195,2],[],[202],[205],[189,1],[189,196],[195,234],[192],[193],[194,11],[186],[205],[194],[193],[],[],[192,3],[198],[195],[192],[198],[204],[200],[202]]),
([w162,w0,w1,w2,w3,w257,w108],[[],[203,194],[187,225],[225,203,195],[12],[202,12],[205,189,30],[187,189,31],[190,228],[192,189,31],[193,12],[211,186],[201,205],[194,30],[193,12],[195,196],[197,192],[197,198],[199,204],[12,201,228],[]]),
([w0,w254,w14,w2,w3,w4,w108],[[205,5],[5,189],[5,188,189],[5,191],[192,188,189],[193,16],[5,231,234],[186,5],[205,5],[194,209],[],[],[],[203,192,225],[16,207],[5],[192,231],[16,5,234],[204,195,2],[16,207],[208,16]]),
([w0,w254,w16,w2,w3,w4,w108],[[205,5],[5,189],[187,5],[190,188,191],[192,15],[193,188,189],[186,5],[206,186],[190,205],[194,5],[],[],[199,2,225],[],[208,4,32],[195,231],[15],[32,5,234],[199,204],[32,207],[208,32]]),
([w0,w254,w255,w2,w3,w4],[[5,210],[5,188],[5,211,189],[5,191],[5,189],[19],[5,198],[5,198],[5,202],[],[195,227,193,207],[208,192,225],[5,195,234],[5,192,234],[199,204,225,33]]),
([w0,w254,w2,w18,w3,w4,w108],[[205,188,189],[187,188,189],[225,188,189],[190,2],[192,15],[193,188,189],[206,186],[194,226],[190,205],[194,209],[],[187,225],[195,196],[187,192],[197,225],[],[],[208,4,34],[15],[34,207],[208,34]]),
([w0,w1,w58,w2,w3,w4,w108],[[188,205],[225,188,189],[187,188,189],[190,18],[192,29],[193,188,189],[18,194],[206,186],[190,205],[194,209],[193,225],[],[],[],[208,225],[195,196],[187,192],[198,225],[199,204],[200,225],[202,225]]),
([w0,w1,w263,w2,w3,w4,w108],[[188,205],[227,188,1],[227,211,189],[33,191,227],[192,188,189],[210,16],[33,194],[211,186],[201,205],[203,194],[207,16],[],[],[227,3,203],[],[195,196],[192,229],[197,198],[204,201,195],[200,16],[202,16]]),
([w0,w1,w14,w16,w3,w4,w108],[[188,205],[187,188,189],[188,189,196,234],[18,191,234],[192,29],[193,188,189],[206,194,18],[186,18],[205,18],[194,18],[193,231],[29],[],[187,192,29],[198,206,229],[196,195,18],[],[208,196,227],[204,29],[200,231],[202,231]]),
([w0,w1,w14,w255,w3,w4,w108],[[188,205],[211,189,188,225],[227,188,191],[33,191,227],[192,188,189],[210,16],[211,194,33],[186,33],[205,33],[203,194],[16,5,234],[16],[],[203,192,225],[197,198],[195,196],[192,196,227],[],[204,195,33],[200,16],[202,16]]),
([w0,w1,w14,w2,w256,w4,w108],[[188,205],[201,189,188,225],[188,189,196,233],[188,195,189,230],[192,188,189],[210,16],[201,194,2],[186,2],[205,2],[203,194],[207,16],[],[16],[203,192,225],[16,210],[195,196],[192,231],[210,16],[204,195,29],[],[16,203,231]]),
([w0,w1,w264,w2,w3,w4,w108],[[188,205],[225,188,191],[187,188,189],[190,188,191],[192,20],[193,32],[186,0,5],[211,186],[201,205],[203,194],[193,32],[],[199,8,225],[],[],[195,227],[187,192],[197,198],[199,204],[200,32],[202,32]]),
([w0,w1,w16,w255,w3,w4,w108],[[188,205],[225,211,189],[187,188,191],[190,188,191],[192,20],[210,32],[211,186],[206,186],[201,205],[194,192,5],[32,5,234],[20],[199,211,225],[],[197,210],[195,206,229],[187,192],[],[199,204],[200,32],[202,32]]),
([w0,w1,w16,w2,w3,w257,w108],[[188,205],[225,203,189],[187,188,189],[190,188,191],[192,188,191],[193,32],[203,186],[206,186],[201,205],[194,192,5],[193,32],[],[199,203,225],[32],[208,32],[195,231],[187,192],[198,32],[199,204],[32,201,231],[]]),
([w0,w1,w2,w265,w3,w4,w108],[[188,205],[187,188,189],[225,188,1],[190,24],[192,22],[193,34],[211,186],[194,24],[201,205],[203,194],[193,34],[197,225],[195,196],[187,192],[197,198],[],[],[],[199,204],[200,34],[202,34]]),
([w0,w1,w2,w18,w256,w4,w108],[[188,205],[187,188,189],[225,201,189],[190,188,189],[192,22],[210,34],[211,186],[201,194],[190,205],[194,209],[207,34],[187,225],[197,195],[187,192],[197,210],[22],[],[200,34],[199,204],[],[22,34,234]]),
([w0,w1,w2,w18,w3,w257,w108],[[188,205],[187,188,189],[225,203,189],[190,24],[192,188,191],[193,34],[211,186],[203,194],[190,205],[194,209],[193,34],[187,225],[195,196],[197,192],[197,198],[],[34],[202,34],[199,204],[34,24,234],[]]),
([w0,w1,w2,w256,w3,w257,w4],[[188,205],[187,188,189],[193,188,189],[24,191,228],[210,188,191],[22,189,228],[211,186],[193,205],[201,205],[194,207],[203,194],[197,198],[196,231],[197,210],[187,231],[],[22],[202,203,22],[200,201,24],[22,24,234],[]])]
noncomputable def b18_D6 : List StD := [
([w259,w117,w1,w2,w3,w4,w108],[[189,8],[194,2],[],[190,8],[],[210],[205],[187],[],[189,6],[193],[206],[190],[194],[193],[190,234],[187],[198],[199],[200],[202]]),
([w259,w0,w1,w14,w3,w4,w108],[[],[194,2],[206,8],[196],[],[210],[205],[187],[195,234],[192],[193],[206],[205],[194],[193],[],[187],[198],[204],[200],[202]]),
([w113,w117,w1,w14,w4,w108],[[25],[5,194,2],[25],[192,191,234],[198,227],[205,5],[5],[203,195,192,35],[193,195,230],[190,194,25],[203,194],[193,194,5],[199,203,192],[198,190,227],[202,203,192]]),
([w117,w162,w254,w2,w3,w4,w108],[[189,15],[205],[187],[],[189,15],[193],[194],[187],[190,2],[],[193,207],[206],[190],[194],[],[196],[187],[197],[199],[193,207],[208]]),
([w117,w162,w1,w14,w2,w4,w108],[[195,29],[205],[5],[195],[195,29],[193],[194],[190,10],[191,234],[],[202],[190],[186],[194],[193],[],[199],[198],[192],[198],[202]]),
([w117,w0,w1,w14,w16,w4,w108],[[],[205],[187],[196],[195,29],[193],[205],[190],[191,234],[192],[193],[190],[186],[194],[193],[199],[199],[198],[],[208],[202]]),
([w0,w2,w266,w3,w4,w108],[[5,188,189],[205,188,191],[190,188,191],[192,188,189],[193,188,189],[186,206,196],[195,196],[192,206,196],[198,206,36],[5],[194,209],[36,207],[204,195,37],[36,207],[208,36]]),
([w0,w254,w14,w255,w3,w4],[[210,5],[5,189],[193,188,191],[5,191],[192,188,189],[198,5],[33],[200,5],[202,209],[16],[],[203,192,225],[195,196],[208,192],[204,195,33]]),
([w0,w254,w16,w255,w3,w4],[[210,5],[5,189],[193,188,191],[190,188,191],[192,188,189],[210,5],[206,186],[190,200],[202,5],[32],[199,211,225],[],[195,193,207],[208,192],[199,204]]),
([w0,w1,w2,w18,w256,w257],[[188,205],[187,188,189],[225,203,189],[193,188,189],[210,188,191],[211,186],[203,194],[193,205],[194,207],[187,225],[197,198],[197,210],[22],[34],[22]])]
noncomputable def b18_D5 : List StD := [
([w259,w117,w1,w14,w4,w108],[[196],[194,2],[190,8],[],[210],[205],[187],[195,35],[193],[190],[194],[193],[199],[198],[202]])]
def b18_D4 : List StD := []
theorem b18_I4 : LevelN false b18_T 4 b18_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C5x0 : levelOK false b18_T b18_t 4 (b18_D4.map Prod.fst) ((b18_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I5 : LevelN false b18_T 5 b18_D5 := levelStep b18_B b18_W b18_I4 (chunks 16 b18_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C6x0 : levelOK false b18_T b18_t 5 (b18_D5.map Prod.fst) ((b18_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN false b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 16 b18_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C7x0 : levelOK false b18_T b18_t 6 (b18_D6.map Prod.fst) ((b18_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C7x1 : levelOK false b18_T b18_t 6 (b18_D6.map Prod.fst) ((b18_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C7x2 : levelOK false b18_T b18_t 6 (b18_D6.map Prod.fst) ((b18_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I7 : LevelN false b18_T 7 b18_D7 := levelStep b18_B b18_W b18_I6 (chunks 16 b18_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C7x0
  · exact b18_C7x1
  · exact b18_C7x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C8x0 : levelOK false b18_T b18_t 7 (b18_D7.map Prod.fst) ((b18_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I8 : LevelN false b18_T 8 b18_D8 := levelStep b18_B b18_W b18_I7 (chunks 16 b18_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C8x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C9x0 : levelOK false b18_T b18_t 8 (b18_D8.map Prod.fst) ((b18_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I9 : LevelN false b18_T 9 b18_D9 := levelStep b18_B b18_W b18_I8 (chunks 16 b18_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C9x0
  ))
theorem b18_L : LowN false b18_R b18_T 10 := lowSearch b18_B b18_I9 (by decide +kernel)
def b19_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b19_R : List Nat := [0, 1, 2, 3, 4]
def b19_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b19_B b5_B b5_L (by decide +kernel)
def b19_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],[[]])
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b19_D6 : List StD := [
([w0,w1,w2,w3,w4],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b19_D5 : List StD := []
theorem b19_I5 : LevelN true b19_T 5 b19_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C6x0 : levelOK true b19_T b19_t 5 (b19_D5.map Prod.fst) ((b19_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN true b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 16 b19_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  ))
theorem b19_L : LowN true b19_R b19_T 7 := lowSearch b19_B b19_I6 (by decide +kernel)
def b20_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b20_R : List Nat := [0, 1, 2, 3]
def b20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN true b20_R b20_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b20_B b1_B b1_L (by decide +kernel)
def b20_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN true b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b20_t : Tabs := (b20_C.map (mkCut true b20_Z),[],[],[[]])
theorem b20_W : TabsP true b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b20_D4 : List StD := [
([w0,w1,w2,w3],[[0],[0],[0],[0],[0],[0]])]
def b20_D3 : List StD := []
theorem b20_I3 : LevelN true b20_T 3 b20_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C4x0 : levelOK true b20_T b20_t 3 (b20_D3.map Prod.fst) ((b20_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I4 : LevelN true b20_T 4 b20_D4 := levelStep b20_B b20_W b20_I3 (chunks 16 b20_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C4x0
  ))
theorem b20_L : LowN true b20_R b20_T 5 := lowSearch b20_B b20_I4 (by decide +kernel)
def b21_T : Nat := 0xeca8a8a8eca8a800eca0a8a0a8a08800
def b21_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,17,21),(3,3,11),(4,5,21),(5,5,37),(6,13,77)]
theorem b21_B : baseOK b21_T b21_R b21_E = true := by decide +kernel
theorem b21_S0 : SliceN false b21_R b21_T (0xcccccccccccccccccccccccccccccccc,9,[2, 6, 5, 4, 3, 0]) := mkSlice (w:=2) b21_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b21_S1 : SliceN false b21_R b21_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[5, 4, 6, 0, 3, 1]) := mkSlice (w:=0) b21_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b21_S2 : SliceN false b21_R b21_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[6, 1, 5, 3, 4, 0]) := mkSlice (w:=4) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S3 : SliceN false b21_R b21_T (0xffff0000ffff0000ffff0000ffff,8,[6, 1, 2, 5, 3, 0]) := mkSlice (w:=0) b21_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b21_S4 : SliceN false b21_R b21_T (0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 3, 2, 1, 0]) := mkSlice (w:=16) b21_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b21_S5 : SliceN false b21_R b21_T (0xffffffff00000000ffffffff,10,[6, 2, 1, 3, 4, 0]) := mkSlice (w:=0) b21_B b18_B b18_L (by decide +kernel)
theorem b21_S6 : SliceN false b21_R b21_T (0xffffffffffffffff0000000000000000,8,[5, 3, 4, 2, 1, 0]) := mkSlice (w:=64) b21_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b21_S7 : SliceN false b21_R b21_T (0xaaaa0000aaaa0000aaaa0000aaaa,7,[6, 1, 2, 5, 3]) := mkSlice (w:=1) b21_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b21_S8 : SliceN false b21_R b21_T (0xaaaaaaaa00000000aaaaaaaa,7,[6, 1, 2, 4, 3]) := mkSlice (w:=1) b21_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b21_S9 : SliceN false b21_R b21_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,8,[5, 4, 6, 0, 3]) := mkSlice (w:=2) b21_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b21_S10 : SliceN false b21_R b21_T (0xcccccccccccccccc,7,[2, 4, 5, 3, 0]) := mkSlice (w:=2) b21_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b21_S11 : SliceN false b21_R b21_T (0xc0c0c0c0c0c0c0c0000000000000000,5,[5, 3, 4, 0]) := mkSlice (w:=66) b21_B b20_B (lower_down b20_L) (by decide +kernel)
theorem b21_S12 : SliceN false b21_R b21_T (0xf000f000f000f000f000f000f000f000,7,[5, 6, 1, 4, 0]) := mkSlice (w:=12) b21_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b21_S13 : SliceN false b21_R b21_T (0xf0f0f0f000000000f0f0f0f0,8,[1, 6, 3, 4, 0]) := mkSlice (w:=4) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S14 : SliceN false b21_R b21_T (0xf0f0f0f0f0f0f0f0,7,[1, 3, 4, 5, 0]) := mkSlice (w:=4) b21_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b21_S15 : SliceN false b21_R b21_T (0xff00ff0000000000ff00ff00,7,[2, 4, 6, 1, 0]) := mkSlice (w:=8) b21_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b21_S16 : SliceN false b21_R b21_T (0xff00ff0000000000,4,[2, 4, 1, 0]) := mkSlice (w:=40) b21_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b21_S17 : SliceN false b21_R b21_T (0xff00ff00ff00ff00,7,[2, 4, 5, 1, 0]) := mkSlice (w:=8) b21_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b21_S18 : SliceN false b21_R b21_T (0xff00ff000000000000000000,4,[2, 4, 1, 0]) := mkSlice (w:=72) b21_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b21_S19 : SliceN false b21_R b21_T (0xffff000000000000ffff0000,7,[3, 6, 2, 1, 0]) := mkSlice (w:=16) b21_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b21_S20 : SliceN false b21_R b21_T (0xffff00000000000000000000,4,[2, 3, 1, 0]) := mkSlice (w:=80) b21_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b21_S21 : SliceN false b21_R b21_T (0xffffffff0000000000000000,7,[2, 1, 3, 4, 0]) := mkSlice (w:=64) b21_B b13_B (lower_down b13_L) (by decide +kernel)
def b21_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[2, 6, 5, 4, 3, 0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[5, 4, 6, 0, 3, 1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[6, 1, 5, 3, 4, 0]),(0xffff0000ffff0000ffff0000ffff,8,[6, 1, 2, 5, 3, 0]),(0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 3, 2, 1, 0]),(0xffffffff00000000ffffffff,10,[6, 2, 1, 3, 4, 0]),(0xffffffffffffffff0000000000000000,8,[5, 3, 4, 2, 1, 0]),(0xaaaa0000aaaa0000aaaa0000aaaa,7,[6, 1, 2, 5, 3]),(0xaaaaaaaa00000000aaaaaaaa,7,[6, 1, 2, 4, 3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,8,[5, 4, 6, 0, 3]),(0xcccccccccccccccc,7,[2, 4, 5, 3, 0]),(0xc0c0c0c0c0c0c0c0000000000000000,5,[5, 3, 4, 0]),(0xf000f000f000f000f000f000f000f000,7,[5, 6, 1, 4, 0]),(0xf0f0f0f000000000f0f0f0f0,8,[1, 6, 3, 4, 0]),(0xf0f0f0f0f0f0f0f0,7,[1, 3, 4, 5, 0]),(0xff00ff0000000000ff00ff00,7,[2, 4, 6, 1, 0]),(0xff00ff0000000000,4,[2, 4, 1, 0]),(0xff00ff00ff00ff00,7,[2, 4, 5, 1, 0]),(0xff00ff000000000000000000,4,[2, 4, 1, 0]),(0xffff000000000000ffff0000,7,[3, 6, 2, 1, 0]),(0xffff00000000000000000000,4,[2, 3, 1, 0]),(0xffffffff0000000000000000,7,[2, 1, 3, 4, 0])]
theorem b21_Y : ∀ s ∈ b21_Z, SliceN false b21_R b21_T s := by
  unfold b21_Z
  simp only [List.forall_mem_cons]
  exact ⟨b21_S0,b21_S1,b21_S2,b21_S3,b21_S4,b21_S5,b21_S6,b21_S7,b21_S8,b21_S9,b21_S10,b21_S11,b21_S12,b21_S13,b21_S14,b21_S15,b21_S16,b21_S17,b21_S18,b21_S19,b21_S20,b21_S21,by simp⟩
def b21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(5,[]),(9,[]),(12,[]),(7,[]),(4,[]),(5,[(0,2,5)]),(10,[]),(6,[]),(8,[]),(5,[(0,1,5)]),(0,[(0,4,5)]),(1,[(0,3,4)]),(5,[(0,3,5)]),(17,[]),(5,[(0,4,5)]),(9,[(0,1,3)]),(2,[(0,4,5)]),(9,[(1,1,3)]),(2,[(1,4,5)]),(5,[(0,0,5)]),(14,[]),(11,[]),(5,[(0,2,3)]),(5,[(0,2,4)]),(5,[(0,0,2)]),(1,[(0,1,4)]),(5,[(0,3,4)]),(0,[(0,3,4)]),(15,[]),(5,[(0,0,3)]),(5,[(0,0,4)]),(19,[]),(2,[(0,1,5)]),(9,[(0,3,4)]),(12,[(0,2,4)]),(5,[(0,2,5),(0,3,6)]),(7,[(0,1,4)]),(10,[(0,3,4)]),(16,[]),(18,[]),(9,[(1,3,4)]),(7,[(1,1,4)]),(19,[(0,3,4)]),(20,[]),(10,[(1,1,4)]),(7,[(1,0,1)]),(21,[(0,1,4)]),(6,[(0,1,5)]),(5,[(0,2,5),(0,2,3)]),(9,[(1,1,4)]),(3,[(1,0,4)]),(7,[(1,0,4)]),(17,[(0,0,4)]),(1,[(0,2,3)]),(9,[(0,2,3)]),(1,[(0,2,4)]),(9,[(0,2,4)]),(7,[(0,0,4)]),(8,[(0,0,4)]),(4,[(0,3,5)]),(5,[(0,1,5),(0,0,3)]),(8,[(1,0,4)]),(15,[(0,0,4)]),(8,[(1,0,3)]),(4,[(0,2,5)]),(5,[(0,3,5),(0,2,6)]),(12,[(1,3,4)]),(1,[(0,3,4),(1,1,6)]),(19,[(0,0,4)]),(17,[(1,1,4)]),(12,[(1,1,4)]),(21,[(0,2,4)]),(4,[(0,2,4)]),(5,[(0,3,5),(0,2,3)]),(9,[(0,1,3),(1,0,5)]),(13,[(0,3,4)]),(5,[(0,4,5),(0,2,3)]),(6,[(0,2,5)]),(10,[(0,1,4)]),(17,[(0,1,4)]),(3,[(0,0,1)]),(7,[(0,0,1)]),(5,[(0,4,5),(0,0,2)]),(12,[(0,3,4)]),(5,[(0,4,5),(0,0,3)]),(8,[(0,1,4)]),(2,[(1,4,5),(0,1,6)]),(8,[(0,0,1)]),(1,[(1,1,3),(0,4,6)]),(0,[(1,3,5),(0,4,6)]),(2,[(1,4,5),(0,3,6)]),(5,[(0,2,3),(0,5,6)]),(17,[(0,3,4)]),(17,[(1,3,4)]),(10,[(1,3,4)]),(13,[(0,0,2)]),(10,[(1,0,3)]),(14,[(0,0,1)]),(5,[(0,2,3),(0,4,6)]),(17,[(0,1,3)]),(9,[(0,1,4)]),(10,[(0,1,3)]),(19,[(0,0,3)]),(10,[(1,1,3)]),(17,[(1,1,3)]),(21,[(0,1,2)]),(15,[(0,1,3)]),(21,[]),(14,[(0,2,4)]),(9,[(0,3,4),(1,1,5)]),(12,[(0,2,4),(1,3,5)]),(10,[(0,3,4),(1,1,5)]),(9,[(0,3,4),(1,0,5)]),(7,[(0,1,4),(1,3,5)]),(0,[(0,4,5),(1,1,6)]),(7,[(0,1,4),(1,0,5)]),(9,[(0,3,4),(1,2,5)]),(7,[(0,1,4),(1,2,5)]),(4,[(0,4,5),(0,2,4)]),(7,[(1,0,4),(0,1,5)]),(10,[(0,0,4)]),(1,[(0,2,4),(1,0,6)]),(7,[(0,0,4),(1,3,5)]),(19,[(0,2,4)]),(4,[(0,2,4),(1,3,6)]),(13,[(0,2,4),(0,0,2)]),(17,[(1,0,3)]),(21,[(0,3,4)]),(10,[(0,1,4),(1,2,5)]),(7,[(0,1,3)]),(7,[(0,3,4)]),(7,[(1,3,4)]),(12,[(0,3,4),(1,0,5)]),(7,[(0,0,3)]),(7,[(1,0,3)]),(0,[(0,3,5),(1,4,6)]),(17,[(1,1,4),(0,3,5)]),(9,[(1,1,3),(0,4,5)]),(10,[(1,1,4),(0,3,5)]),(12,[(1,3,4),(0,2,5)]),(4,[(1,2,4)]),(14,[(1,2,4),(0,1,5)]),(14,[(1,2,4)]),(19,[(0,0,1)]),(17,[(0,3,4),(1,1,5)]),(10,[(0,3,4),(1,2,5)]),(13,[]),(12,[(1,2,4)]),(0,[(1,4,5),(0,3,6)]),(17,[(1,3,4),(0,1,5)]),(9,[(1,3,4),(0,1,5)]),(10,[(1,3,4),(0,1,5)]),(13,[(0,0,2),(0,3,5)]),(12,[(1,2,3)]),(0,[(0,3,4),(1,3,4)]),(10,[(0,2,4)]),(17,[(0,2,4)]),(14,[(0,3,4)]),(10,[(1,2,4)]),(10,[(0,1,2)]),(14,[(0,2,3)]),(15,[(0,1,2)]),(10,[(1,1,2)]),(9,[(0,3,4),(1,1,5),(1,0,5)]),(9,[(0,3,4),(1,1,5),(1,2,5)]),(9,[(0,3,4),(1,0,5),(1,2,5)]),(10,[(1,0,3),(0,4,5)]),(7,[(0,3,4),(1,0,5)]),(7,[(1,3,4),(0,1,5)]),(7,[(1,3,4),(0,0,5)]),(7,[(1,1,4),(0,0,5)]),(4,[(1,2,4),(0,1,6)]),(7,[(1,0,1),(0,4,5)]),(14,[(1,2,4),(0,0,5)]),(10,[(1,1,4),(0,2,5)]),(14,[(1,2,4),(0,3,5)]),(15,[(1,1,4),(0,2,5)]),(8,[(0,1,4),(1,2,5)]),(10,[(0,2,4),(1,1,5)]),(14,[(0,3,4),(1,2,5)]),(15,[(0,2,4),(1,1,5)]),(10,[(1,2,4),(0,1,5)]),(10,[(0,1,2),(1,1,2)])]
def b21_t : Tabs := (b21_C.map (mkCut false b21_Z),[(21,30),(58,121),(11,30),(21,51),(58,51),(21,13),(58,110),(37,13),(11,110),(77,13),(90,30),(77,71),(83,121),(11,121),(37,71),(11,71),(21,121),(37,51),(11,51),(83,51),(58,30),(99,51),(21,71),(37,118),(99,110),(58,118),(11,13),(99,121),(21,118),(90,121),(90,110),(99,118),(83,118),(77,121),(90,118),(83,71),(58,124),(90,124),(99,71)],[(77,118,110,21,71,58),(21,110,30,37,13,58),(11,124,30,21,121,58),(37,30,110,21,13,58),(83,110,118,99,71,58),(37,30,110,11,13,58),(37,30,118,11,13,58),(77,51,121,21,13,83),(11,118,30,83,51,58)],[[]])
theorem b21_W : TabsP false b21_R b21_T b21_t := ⟨cutsGood b21_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b21_D11 : List StD := [
([w0,w1,w2,w3,w4,w108,w252],[[186,187,0,234],[188,189,1,2,234],[186,190,234],[188,191,192,234],[3,193],[194,195,196,234],[189,1,2],[197,198,0,234],[199,0,191,234],[3,200],[199,0,195,234],[201,202,1,2],[192,203,1,2],[3,193],[202,196,1,2],[191,204,234],[3,193],[201,195,205,234],[3,206],[192,207,234],[3,200]])]
noncomputable def b21_D10 : List StD := [
([w109,w0,w1,w2,w3,w4,w108,w252],[[],[],[189,4],[190,5,234],[208,6,7,234],[200,8],[195,205,9,10,234],[0],[4,189],[186,190,6,234],[209,6,191,192],[8,193],[209,6,196,9],[0,187],[0,197,234],[0,191,6],[0,8],[0,187],[4,202],[4,189],[8,193],[4,202],[204,191,6,234],[8,193],[201,195,205,9,234],[8,206],[208,207,6,234],[8,200]]),
([w113,w0,w1,w3,w4,w108,w252],[[],[1,189],[1,202],[1,189],[1,189],[1,202],[4,187],[190,210,6,234],[188,6,191,192],[194,6,206,11],[194,6,196,234],[4,198],[4,199],[4,199],[4,199],[204,191,6,234],[204,193,11,12],[201,195,205,234],[12,206],[208,207,6,234],[12,200]]),
([w117,w0,w1,w2,w3,w4,w108,w252],[[],[187,0,13,234],[202,5,1,14],[],[191,6,7,234],[193,11,15],[195,205,10,9,16,234],[186,187,13,234],[210,6,14,234],[186,6],[209,6,191,192],[15,193],[209,6,196,16],[189,14,5],[198,13,234],[199,208,13,6],[15,200],[199,13,195,16],[202,14,5,211],[203,192,14,5],[15,193],[202,196,14,5],[191,6,190,5],[15,193],[211,5,205,16],[15,206],[208,207,6,234],[15,200]]),
([w0,w1,w2,w3,w5,w4,w108,w252],[[6,186],[6,188],[186,6],[],[6,188],[6,188],[6,188],[5,189],[5,197],[6,234],[6,208],[11,200],[16,205],[5,201],[6,1],[6,191],[11,193],[5,189],[],[6,191],[11,193],[5,204],[6,191,234],[6,3],[6,9,234],[6,192],[6,208],[11,200]]),
([w162,w0,w1,w2,w3,w4,w108,w252],[[],[6,0],[6,2],[6,204,5],[],[6,17,234],[6,205,10],[6,209],[6,188],[6,209],[6,188],[17,193],[6,188],[189,212,18],[197,198,18,234],[6,192],[17,200],[199,18,195,234],[201,202,18,19],[6,192],[17,193],[202,196,19,18],[6,192],[17,193],[201,195,205,234],[17,206],[6,192],[17,200]]),
([w0,w1,w2,w3,w4,w7,w108,w252],[[6,186],[6,188],[6,186],[6,188],[],[6,188],[6,188],[212,189,20],[197,198,20,234],[7,191],[7,234],[11,200],[199,20,195,234],[201,202,20,21],[7,6],[7,1],[11,193],[202,196,21,20],[7,191],[7,234],[11,193],[201,195,205,234],[],[7,191],[7,191],[7,3],[7,9,234],[11,200]]),
([w267,w0,w1,w2,w3,w4,w108,w252],[[],[9,199],[9,2],[9,201,5],[9,208,7],[9,200,22],[],[9,187],[188,6,23,234],[16,190],[188,6,191,192],[22,193],[194,6],[9,212],[9,198],[9,212],[22,200],[9,199],[23,189],[23,203],[22,193],[9,196],[16,204],[22,193],[9,196],[22,206],[9,196],[22,200]]),
([w0,w1,w2,w3,w4,w108,w252,w268],[[6,209],[6,194],[6,209],[6,209],[6,194],[194,6],[],[212,189,9,24],[197,198,9,234],[6,208],[11,200],[10,195],[10,187,234],[201,202,24,23],[6,191],[11,193],[10,205],[10,1],[6,191],[11,193],[10,205],[10,190,234],[6,192],[10,195],[10,192,6],[10,195],[10,3],[]]),
([w0,w10,w1,w2,w3,w4,w108,w252],[[186,6,234],[0,186,234],[4,189],[186,197,5,234],[188,191,192,234],[194,25,193],[194,195,196,9,234],[],[4,2,234],[],[191,192,7,6,234],[25,206],[195,196,9,10,234],[0,198],[0],[0,213],[0,198],[0,195,16],[4,202],[4,189],[25,193],[4,202],[191,197,5,234],[25,193],[195,205,9,197,5],[25,206],[208,207,9,234],[25,200]]),
([w0,w12,w1,w2,w3,w4,w108,w252],[[6,188],[0,186,6],[6,188],[6,186],[6,188],[6,188],[6,188],[],[6,2],[6,204,5],[],[6,206,26],[6,205,10],[0,212],[0,213],[0],[0,212],[0,212],[4,202],[6,191],[26,193],[4,202],[6,191],[26,193],[201,195,205,9,234],[26,206],[6,208],[26,200]]),
([w0,w269,w1,w2,w3,w4,w108,w252],[[9,194,6],[0,187],[4,189],[16,190],[188,191,192,234],[194,27,193],[9,195],[],[4,2,9],[9,201,5],[9,208,7],[27,200],[],[0,212],[0,197,16],[0,212],[0,212],[0],[4,202],[4,189],[27,193],[4,202],[16,204],[27,193],[9,195],[27,206],[9,208,234],[27,200]]),
([w0,w1,w2,w18,w3,w4,w108,w252],[[6,186],[6,188],[6,188],[6,186],[6,188],[6,188],[6,188],[212,189,5,28],[6,0],[197,198,5,234],[6,208],[199,200,29],[199,195,205,16,30],[6,2],[201,202,5],[6,191],[29,193],[202,196,28,5],[],[],[29,206],[6,196,10],[204,5],[29,193],[201,5,205,16],[29,206],[6,208],[29,200]]),
([w0,w1,w2,w3,w4,w19,w108,w252],[[186,187,6,234],[5,188,234],[5,190],[7,192],[7,209,234],[194,6,206,31],[16,195],[5,189],[5,198,234],[7,191],[7,213,234],[31,200],[16,205],[5,202],[7,192],[7,1],[5,189],[5,189],[204,5],[],[5,204],[5,204],[],[7,191],[7,191],[7,3],[7,207,9],[31,200]]),
([w0,w1,w2,w270,w3,w4,w108,w252],[[9,187],[23,188,234],[9,194,6],[16,190],[188,191,192,234],[194,32,193],[9,205],[9,212],[9,199],[9,198],[9,212],[32,200],[9,199],[9,2],[23,189],[23,203],[32,193],[9,202,5],[],[9,192,7],[32,9,234],[],[16,204],[32,193],[16,201],[32,206],[9,205],[32,200]]),
([w0,w1,w2,w3,w4,w108,w252,w271],[[186,187,9,234],[5,188,234],[5,211],[188,191,192,234],[31,193],[10,196],[10,186,234],[5,189],[5,197],[199,208,9,234],[31,200],[10,195],[10,234],[5,201],[5,203],[5,189],[10,196],[10,1],[5,201],[5,201],[16,201],[],[31,206],[10,195],[10,191,6],[10,195],[10,3],[]]),
([w0,w1,w2,w3,w272,w4,w108,w252],[[6,186],[6,188],[6,186],[6,209],[6,188],[6,188],[6,188],[9,212],[9,198],[6,0],[6,208],[9,212],[9,199],[23,189],[6,2],[6,191],[23,189],[9,195],[6,211,5],[6,191],[16,204],[9,195],[],[6,33,234],[],[33,206],[208,7],[33,200]]),
([w0,w1,w2,w3,w4,w108,w252,w273],[[186,187,6,234],[188,6,24,234],[186,190,6,234],[7,192],[194,6,206,34],[10,196],[7,188,234],[212,189,24],[197,198,9,234],[7,208],[34,200],[10,212,234],[7,212,234],[201,202,24,23],[7,192],[34,193],[10,205],[7,1],[7,208],[34,193],[10,205],[7,204,234],[7,208],[208,7],[],[10,205],[7,3],[]])]
noncomputable def b21_D9 : List StD := [
([w274,w109,w0,w1,w2,w3,w4,w108,w252],[[],[],[],[189,4,35,225],[],[225,191,234],[225,193,234],[225,195,234],[],[],[189,36],[190,37],[208,225],[200,38],[225,195,205],[13],[36,189],[186,190],[209,191,192],[38,193],[209,195,196],[189,36],[197,187,226],[208,187,39],[200,38],[187,13],[202,211],[203,192],[189,206],[202,196],[191,190,197],[193,38],[211,195,205],[38,206],[208,207],[200,205]]),
([w274,w0,w1,w2,w3,w4,w108,w252],[[],[],[36,2,234],[],[191,7,39,225,234],[38,234],[195,10,225,9,234],[13,187],[36,189],[186,190,13,39],[209,39,191,192],[38,193],[209,39,196,40],[13,187],[13,198],[13,213],[13,198],[13,187],[36,202],[36,189],[38,193],[36,202],[191,39,190,37],[38,193],[211,37,205,40],[38,206],[208,207,225],[38,200]]),
([w109,w0,w1,w2,w3,w275,w4,w108,w252],[[],[],[189,37],[190,37],[],[208,227],[200,31,41],[195,205,41,42],[186,187],[37,43],[186,190],[43],[209,191,192],[214,193,206],[214,195,196],[189,43],[197,37],[43,6,37],[208,187,44],[200,215],[187,43],[201,202],[189,43],[203,192],[189,206],[202,196],[],[204,191],[204,193],[201,37],[191,6,37],[193,8,37],[37,9],[216,193,206],[208,207],[200,205]]),
([w109,w0,w1,w2,w3,w4,w276,w108,w252],[[],[],[189,20],[190,225,227],[6],[],[200,34,45],[195,205,46,47],[6],[6,20],[186,190],[209,6],[20],[214,6],[214,6],[189,20],[197,187,228],[208,6],[6],[200,215],[187,20],[201,202],[203,20],[203,20],[189,206],[202,196],[204,208,45],[197,228],[204,193],[201,195,205],[],[6,206,45],[208,207],[200,45],[45,9],[200,205]]),
([w109,w0,w1,w2,w3,w4,w108,w252,w277],[[],[],[189,24],[190,42,225],[208,46,48],[200,42,49],[9],[],[9],[24,189],[186,190],[209,191,192],[214,193,206],[214,205,9],[9],[189,24],[197,226],[208,187,48],[200,215],[187,9],[187,9],[201,202],[203,192],[189,206],[202,24],[189,24],[204,191],[204,193],[201,205,24],[190,226],[216,193,206],[208,207],[208,6,24],[200,205],[200,49],[]]),
([w109,w117,w0,w1,w2,w3,w4,w108,w252],[[13],[],[],[189,36],[190,13,5],[208,6],[200,11],[195,205,40,50],[],[187,13],[202,36],[],[191,6],[193,11],[195,205,9,24],[13],[6,36],[6],[209,6],[214,6],[214,6],[189,36],[13,226,234],[208,6],[200,215],[187,13],[202,211],[203,192],[189,206],[202,196],[191,6],[193,11],[211,195,205],[216,6],[208,207],[200,205]]),
([w109,w0,w10,w2,w3,w4,w108,w252],[[],[187,6,226,198,5],[4,189],[197,198,226],[208,213,228],[200,198,51],[195,205,9,198,226],[186,187,226],[4,189],[186,39,226,234],[209,39,191,192],[51,193],[214,39,196,9],[4,35,234],[],[191,192,39,187,228],[51,206],[187,226,195,196],[4,202],[4,189],[51,193],[4,202],[191,39,37,234],[51,193],[195,205,9,197,37],[51,206],[208,207,228],[51,200]]),
([w109,w0,w1,w2,w3,w4,w19,w108,w252],[[],[],[189,37],[190,37],[6,45],[37,225,234],[200,45],[195,205,41,42],[6],[6,37,52],[186,190],[209,6],[209,6],[214,6],[214,6],[189,52],[52,37,234],[6,192],[52,37,234],[200,215],[187,52],[202,211],[203,192],[203,52],[189,206],[202,196],[6],[],[204,193],[211,37],[],[216,6],[192,207],[193,45],[207,9,24],[200,205]]),
([w109,w0,w1,w2,w3,w4,w108,w252,w271],[[],[],[189,24],[197,37],[208,46,53],[200,49],[9,24],[24,225,234],[9],[24,189],[186,201,211],[209,191,192],[214,193,206],[214,195,196],[186,226],[189,24],[197,37],[208,187,54],[200,215],[187,9],[9,24,234],[201,202],[203,192],[189,206],[202,196],[202,24],[191,201,211],[193,49],[9],[],[216,193,206],[208,195,196],[191,6,24],[200,49],[193,49],[]]),
([w109,w0,w1,w2,w3,w4,w108,w252,w273],[[],[],[189,24],[190,16,225],[208,6],[200,45],[9,205],[24,225,234],[6],[6,24],[186,190],[209,6],[214,6],[214,6],[209,6],[189,24],[197,228],[208,6],[200,215],[187,9],[9,24,234],[201,202],[203,192],[189,206],[202,196],[203,24],[204,208,192],[204,193],[201,205,196],[204,226],[216,6],[6],[],[200,205],[200,45],[]]),
([w113,w117,w0,w1,w3,w4,w108,w252],[[14,202],[],[14,189],[14,202],[14,189],[14,189],[14,202],[],[36,187],[],[6,191],[11,193],[195,205,24,23,229],[6,187,36],[6],[6,217],[6,218],[6,196,55],[36,198],[6,208],[11,200],[36,212],[6,191],[11,193],[211,5,205,55],[6,192],[6,208],[11,200]]),
([w113,w267,w0,w1,w3,w4,w108,w252],[[23,2],[],[212,189,24],[55,204],[6,191],[11,193],[23,202,56],[],[23,4],[23,201,5],[6,208],[11,200],[],[6,187,57],[6,190,55],[6,188],[6,188],[6],[57,198],[6,208],[11,200],[57,212],[6,191],[11,193],[23,196],[6,192],[6,208],[11,200]]),
([w113,w0,w1,w3,w4,w19,w108,w252],[[],[52,212],[52,202],[6,191],[52,189],[52,189],[52,202],[6,187,52],[6,218],[6,188],[6,210],[6,188],[6,188],[52,198],[6,192],[52,213],[52,212],[52,212],[6],[],[5,204],[5,204],[],[6,192],[6,192],[5,12],[5,207,23],[55,205]]),
([w113,w0,w1,w270,w3,w4,w108,w252],[[],[212,189,24],[23,202,58],[58,202],[58,189],[58,189],[58,202],[187,24,59],[23,6],[55,190],[188,191,192,60],[194,60,206,61],[23,205],[59,212],[59,198],[59,212],[59,212],[59,212],[],[23,192,62],[23,63,234],[],[55,204],[63,193],[55,201],[63,206],[23,205],[63,200]]),
([w113,w0,w1,w3,w4,w108,w252,w271],[[],[24,212],[24,202],[24,189],[24,189],[24,202],[24,202],[24,187],[5,211],[188,54,191,192],[194,54,206,64],[24,196],[24,234],[24,198],[24,212],[24,212],[24,199],[24,212,234],[5,201],[5,201],[55,201],[],[216,54,206,65],[24,195],[24,6],[24,195],[24,12],[]]),
([w113,w0,w1,w3,w4,w108,w252,w273],[[],[24,212],[24,202],[62,192],[24,189],[24,202],[62,1],[6,187,24],[6,218],[62,192],[6,188],[6,188],[62,188,6],[24,198],[62,208],[24,212],[24,199],[62,212,24],[62,208],[204,193,55,66],[24,205],[62,204,234],[62,208],[6],[],[24,205],[62,12],[]]),
([w274,w117,w0,w1,w2,w3,w4,w108,w252],[[],[],[],[36,5,226],[],[226,191,67,234],[226,193,234],[226,195,234],[],[13],[202,36],[],[191,228],[193,68],[195,205,40,225],[186,187],[218,189,36],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,36],[198,13],[208,213],[200,198],[187,13],[202,211],[203,192],[189,206],[202,196],[191,190,39],[193,68],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w117,w0,w1,w2,w3,w4,w165,w108,w252],[[],[187,228],[202,69,70],[],[6],[],[193,34,71],[195,205,46,72],[186,187],[218,6],[6],[209,6],[209,6],[214,6],[214,6],[212,189],[198,228],[199,191,67],[213,228],[199,200],[199,195,205],[202,211],[203,191,70],[203,14,67],[189,206],[202,196],[191,67],[6],[193,71],[211,195,205],[],[67,191],[207,191,67],[193,71],[207,67,40],[200,205]]),
([w117,w0,w1,w2,w3,w4,w108,w252,w278],[[],[187,225],[202,24,73],[],[191,54,46],[193,64,74],[16],[],[186,187],[218,229],[16],[209,191,192],[214,193,206],[214,195,16],[16],[212,189],[198,226],[199,208],[199,200],[199,195,50],[187,226],[202,211],[203,192],[189,206],[202,195,16],[202,14,50],[191,190,54],[193,74],[211,16],[211,16],[216,193,206],[208,195,50],[191,67,6],[200,74],[193,74],[]]),
([w117,w0,w10,w1,w2,w3,w4,w108,w252],[[],[13],[198,13],[202,36],[],[191,39,75],[193,31],[16,195],[186,13,6],[186,226],[218,189,36],[5],[209,191,192],[214,193,206],[214,195,196],[],[36,5],[],[191,192,67,6],[31,206],[16,196],[189,36],[13],[208,213],[200,198],[13,16],[202,36],[203,192],[189,206],[202,196],[191,39,5],[193,31],[5,205,40],[216,193,206],[208,207],[200,205]]),
([w117,w0,w10,w1,w2,w4,w108,w252],[[],[13],[13,198],[36,202],[191,39,75,228],[193,31,76],[195,205,40,197,226],[186,190,13,39],[13,186,234],[36,189],[209,39,191,192],[76,193],[214,39,196,40],[],[36,211,234],[191,190,39,192,228],[76,206],[211,226,195,196],[13,198],[13,213],[13,198],[13,195,16],[36,189],[76,193],[36,202],[76,206],[208,207,228],[76,200]]),
([w117,w0,w1,w2,w3,w4,w108,w252,w273],[[],[187,225],[202,24,23],[],[67,208],[193,71],[50,205],[67,226,234],[186,187],[218,6],[6],[209,6],[214,6],[214,6],[209,6],[212,189],[198,228],[199,208],[199,200],[199,205,16],[199,13,226],[202,211],[203,192],[189,206],[202,196],[203,14,67],[67,208],[193,71],[211,16],[67,16,234],[216,67],[6],[],[200,205],[200,71],[]]),
([w0,w138,w1,w2,w3,w4,w108,w252],[[43],[6,186],[6,188],[6,186],[6,188],[6,188],[6,188],[],[43,189],[43],[6,208],[11,200],[16,205],[43,189],[43,197,5],[6,208],[11,200],[43,16],[43,202],[6,191],[11,193],[43,202],[6,191],[11,193],[5,204],[6,192],[6,208],[11,200]]),
([w0,w138,w2,w3,w4,w108,w252],[[6,186],[6,188],[6,186],[6,188],[6,188],[6,188],[5,189],[5,197],[6,208],[11,200],[16,205],[5,201],[6,191],[11,193],[5,189],[6,191],[11,193],[5,204],[6,192],[6,208],[11,200]]),
([w0,w1,w2,w3,w22,w108,w252],[[6,186],[6,188],[6,186],[6,188],[6,188],[6,188],[5,189],[5,197],[6,208],[11,200],[16,205],[5,201],[6,191],[11,193],[5,189],[6,191],[11,193],[5,204],[6,192],[6,208],[11,200]]),
([w0,w1,w2,w3,w279,w4,w108],[[6,186],[6,188],[6,186],[6,188],[6,188],[6,188],[9,212],[9,198],[9,199],[6,208],[11,200],[5,201],[9,195],[6,191],[11,193],[9,195],[6,191],[11,193],[6,208],[11,200],[6,192]]),
([w0,w1,w2,w3,w4,w280,w252],[[6,214],[6,188],[6,214],[6,188],[17],[6,188],[212,189,77],[197,198,77,234],[6,192],[199,200,77,234],[199,77,195,234],[201,202,77,78],[6,192],[206,219,77,78],[202,196,77,78],[6,192],[204,193,234],[201,195,205,234],[17],[6,192],[200,195,205,234]]),
([w162,w0,w10,w1,w2,w3,w4,w108,w252],[[],[39,228,234],[213,18],[203,18],[39,5],[],[39,79,234],[207,39,24],[210,39],[209,39],[188,39],[210,39],[188,39],[194,39],[194,39],[],[18,19,230],[],[39,192],[79,206],[195,196,80,81],[189,18],[18],[213,18],[200,198],[18,195,82],[202,18],[203,192],[189,206],[202,196],[39,192],[193,79],[195,205,197,81],[216,39],[192,207],[200,205]]),
([w162,w0,w269,w1,w2,w3,w4,w108,w252],[[],[81,24,83],[199,18],[203,18],[204,82],[],[83,41,234],[83,10],[194,6,81],[209,187],[188,189,18],[190,210],[188,84],[194,84],[194,84],[],[18,19,81],[201,82],[192,83],[200,17,85],[],[212,189],[197,82],[199,18],[199,200],[18],[201,202],[203,192],[189,206],[202,18],[204,82],[204,193],[201,82],[216,83],[192,83],[200,85]]),
([w162,w0,w1,w2,w270,w3,w4,w108,w252],[[],[199,81],[203,58,5],[60,81,234],[204,82],[],[60,41,234],[207,81],[209,187],[188,60],[194,60],[190,210],[188,60],[194,60],[194,60],[212,189],[199,81],[198,81],[199,81],[199,200],[199,81],[202,19,18],[201,202],[203,192],[189,206],[202,205,86],[],[192,60],[81,87,234],[],[204,82],[204,193],[201,86],[216,60],[192,207],[200,205]]),
([w162,w0,w1,w2,w3,w4,w108,w252,w271],[[],[199,53,9],[203,86],[53,5],[],[53,41,234],[53,10],[53,10],[209,187],[188,54],[210,54],[188,54],[194,54],[194,54],[209,54],[212,189],[197,198],[199,192,53],[199,200],[199,195,196],[80,230,234],[201,202],[203,192],[189,206],[202,196],[202,86],[53,192],[193,220],[201,86],[],[216,53],[192,53],[53,192],[200,195,80],[193,17,80],[]]),
([w0,w10,w1,w2,w3,w4,w7,w108,w252],[[186,39],[186,39],[188,39],[186,39],[188,39],[],[214,39],[214,39],[],[20,21,231],[],[75,191],[75,228,234],[193,206,11,88],[195,196,47,46],[189,20],[20],[208,213],[75,20,234],[200,198],[20,195,72],[202,20],[203,20],[75,4],[189,206],[202,196],[191,75],[75,228,234],[193,88],[195,205,197,47],[],[75,191],[208,207],[75,25],[75,9],[200,205]]),
([w0,w220,w1,w2,w3,w4,w108,w252],[[20],[6,186],[6,188],[6,186],[7,188,6],[6,188],[6,188],[],[20,189],[197,228,5,234],[20],[11,200],[195,205,47,10,225],[20,189],[20,197,234],[7,191],[11,200],[20,195,234],[20,202],[7,6],[11,193],[20,202],[7,191],[11,193],[201,195,205,47,225],[7,191],[7,191],[11,200]]),
([w0,w220,w2,w3,w4,w108,w252],[[6,186],[6,188],[6,186],[7,188,6],[6,188],[6,188],[212,189,20,89],[197,198,234],[7,191],[11,200],[199,195,205,234],[201,202,89,20],[7,6],[11,193],[202,196,89,20],[7,191],[11,193],[201,195,205,234],[7,191],[7,191],[11,200]]),
([w0,w269,w1,w2,w3,w4,w7,w108,w252],[[214,84],[186,187],[188,84],[186,190],[188,84],[],[214,84],[214,84],[],[20,21,47],[201,72],[208,84],[84,9],[200,11,90],[],[212,189],[197,72],[199,208],[84,20,234],[199,200],[20],[201,202],[203,20],[84,4],[189,206],[202,20],[204,191],[84,72,234],[204,193],[201,72],[],[84,206,90],[208,84],[84,27],[84,9],[200,90]]),
([w0,w1,w2,w26,w3,w4,w108,w252],[[6,186],[6,188],[6,186],[6,186],[7,188,6],[6,188],[6,188],[212,189,69,91],[198,228,0,234],[198,228,92,234],[7,191],[11,200],[199,92,195,72],[202,91,69],[202,91,69,93],[7,6],[11,193],[202,196,91,93],[],[7,191],[11,193],[195,205,72,10,227],[7,191],[11,193],[195,205,72,234],[7,191],[7,191],[11,200]]),
([w0,w1,w2,w26,w4,w108,w252],[[6,186],[6,188],[6,186],[7,188,6],[6,188],[6,188],[212,189,92,91],[197,198,92,234],[7,191],[11,200],[199,92,195,234],[201,202,91,93],[7,6],[11,193],[202,196,91,93],[7,191],[11,193],[201,195,205,234],[7,191],[7,191],[11,200]]),
([w0,w1,w2,w270,w3,w4,w7,w108,w252],[[186,187],[188,60],[60,188],[186,190],[188,60],[],[214,60],[214,60],[212,189],[199,47],[198,47],[199,208],[60,47,234],[199,200],[199,47],[202,21,20],[201,202],[203,221],[60,58],[189,206],[202,205,69],[],[60,7,47],[60,9],[61,47,234],[],[204,191],[60,72,234],[204,193],[201,69],[],[60,206,61],[208,207],[60,32],[60,9],[200,205]]),
([w0,w1,w2,w3,w4,w7,w108,w252,w271],[[186,187],[188,54],[186,54],[188,54],[],[214,54],[214,54],[186,54],[212,189],[197,198],[199,208],[54,225,234],[199,200],[199,195,196],[69,231,234],[201,202],[203,221],[54,24],[189,206],[202,196],[202,69],[191,54],[54,69,234],[193,220],[201,69],[],[],[54,206,64],[208,54],[191,54],[54,31],[54,9],[54,69,234],[200,64],[193,64],[]]),
([w0,w1,w2,w3,w4,w281,w108],[[6,186],[6,188],[6,186],[7,192],[6,188],[6,188],[9,212],[9,198],[7,191],[9,199],[11,200],[23,189],[7,192],[9,195],[11,193],[7,191],[9,195],[11,193],[7,191],[7,191],[11,200]]),
([w0,w10,w1,w2,w3,w4,w108,w252,w268],[[210,39],[214,39],[194,39],[210,39],[209,39],[194,39],[9],[],[],[24,23,229],[],[39,192],[88,206],[9,24],[39,226,234],[189,24],[9],[208,213],[200,198],[9,195,205],[39,9,234],[202,24],[203,192],[189,206],[202,24],[39,4],[191,39],[193,88],[9,195],[39,16,234],[216,39],[208,207],[192,39],[200,205],[39,25],[]]),
([w0,w282,w1,w2,w3,w4,w108,w252],[[9],[6,186],[6,194],[6,186],[6,209],[6,194],[10,9],[],[24,189],[24,190,234],[6,208],[11,200],[10,195],[9,187],[9,197,234],[6,208],[11,200],[10,195],[24,202],[6,191],[11,193],[10,205],[6,191],[11,193],[10,205],[6,192],[10,195],[10,195]]),
([w0,w1,w2,w283,w3,w4,w108,w252],[[6,186],[6,194],[16],[6,186],[6,209],[6,194],[10,16],[212,189,24],[187,40,226,234],[16,198,234],[6,208],[11,200],[10,195],[202,24,73],[16,190],[6,191],[11,193],[10,205],[],[6,191],[11,193],[10,205],[6,191],[11,193],[10,205],[6,192],[10,195],[10,195]]),
([w274,w0,w10,w1,w2,w3,w4,w108,w252],[[],[],[],[36,5,226],[],[226,191,75,234],[226,193,234],[226,195,234],[186,39],[186,226],[218,189,36],[186,197,13],[209,191,192],[214,193,206],[214,195,196],[],[36,226,234],[],[191,192,39,225],[193,206,88,94],[195,196,225],[189,36],[13],[208,213],[200,198],[13,195,95],[202,36],[203,192],[189,206],[202,196],[191,197,226],[193,94],[195,205,197,40],[216,193,206],[208,207],[200,205]]),
([w0,w10,w1,w39,w2,w3,w4,w108,w252],[[186,39],[186,39],[],[188,39],[186,39],[188,39],[194,39],[194,39],[],[],[43,226,234],[],[39,192],[88,206],[226,195,196],[39,5],[189,43],[43],[208,213],[200,198],[43,195,96],[39,4],[43],[39,191,234],[39,25],[39,9],[202,43],[203,192],[189,206],[202,196],[191,39],[193,88],[195,205,197,97],[216,39],[208,207],[200,205]]),
([w0,w10,w1,w147,w3,w4,w108,w252],[[186,226,234],[4,186,234],[5,218,234],[5,186,234],[188,231,191,192],[194,98,193],[194,195,196,229,99],[],[],[],[191,192,228,234],[98,206],[195,196,99,226,234],[4,198],[4],[4,213],[4,198],[4,195,100],[4],[5,203],[5,189],[5,189],[5,197],[5,197],[5,205,99],[98,206],[208,207,228],[98,200]]),
([w0,w41,w10,w1,w2,w3,w4,w108,w252],[[188,39],[186,39],[186,39],[188,39],[186,39],[188,39],[194,39],[194,39],[],[],[39,5],[],[],[39,206,101],[39,196,24],[],[228,189,234],[],[228,234],[101,206],[228,195,196],[189,198,30],[30],[208,213],[200,198],[30,195,102],[202,197,103],[203,221],[189,206],[202,196],[191,39],[193,101],[195,205,197,104],[101,206],[208,207],[200,205]]),
([w0,w10,w1,w2,w3,w4,w42,w108,w252],[[186,39,225],[186,228],[188,189,52],[186,228],[188,192,75],[209,75,232],[194,193,206],[194,195,196],[],[52,228,234],[],[228,234],[],[193,206,34,105],[195,196,46,106],[189,52],[52],[213,52],[213,52],[200,198],[52,195,107],[202,52],[203,192],[203,52],[189,206],[202,196],[75,197,228],[52],[193,105],[195,205,197,106],[],[216,75],[192,207],[75,25],[207,75,9],[200,205]]),
([w0,w10,w1,w2,w3,w4,w108,w252,w284],[[186,226],[186,226],[188,189,24],[186,226],[188,191,192],[194,193,206],[194,196,24],[186,226],[],[24,226,234],[],[228,191,192],[193,206,42,108],[9],[],[189,24],[9],[208,213],[200,198],[9,198,16],[16],[202,24],[203,192],[189,206],[202,196],[202,24],[191,197,16],[193,108],[9,196],[9],[216,193,206],[208,196,9],[208,75,39],[200,108],[200,108],[]]),
([w0,w10,w1,w2,w18,w3,w4,w108,w252],[[186,39],[186,39],[188,39],[188,39],[186,39],[188,39],[194,39],[194,39],[],[103,5],[30],[],[39,7,228],[31,206],[16,196],[189,103],[198,30],[30],[208,213],[200,198],[30,16],[202,103],[202,103],[203,221],[189,206],[202,196],[],[],[39,206,31],[39,196,24],[5],[193,31],[5,205,104],[39,206,31],[208,207],[200,205]]),
([w0,w10,w1,w2,w4,w19,w108,w252],[[186,190,226],[52,186,234],[52,189],[75,192],[75,209,234],[31,193],[16,195],[],[52,5],[75,191],[],[31,206],[16,196],[52,189],[75,191],[75,197],[52,198],[52,16],[75,192],[75,4],[52,189],[52,202],[],[75,191],[75,191],[75,197],[75,9],[31,200]]),
([w0,w10,w1,w2,w3,w4,w108,w252,w273],[[186,6,225],[186,228],[188,189,24],[186,228],[188,208,192],[194,193,206],[194,205,196],[188,230],[],[24,23,228],[],[75,208],[105,206],[9,196],[75,226,234],[189,24],[9],[208,213],[200,198],[9,205,16],[75,9,234],[202,24],[203,192],[189,206],[202,196],[203,24],[75,208],[193,105],[9,196],[75,16,234],[216,75],[9],[],[200,205],[200,105],[]]),
([w0,w12,w1,w2,w3,w4,w108,w252,w271],[[188,54],[186,54],[188,54],[186,54],[188,54],[194,54],[194,54],[186,54],[],[189,24],[53,5],[],[53,206,41],[53,10],[53,10],[212,189],[197,213],[9],[199,200],[199,9],[9,24,234],[201,202],[203,24],[189,206],[202,196],[202,24],[191,53],[193,220],[9],[],[53,206,109],[208,53],[191,53],[200,109],[193,109],[]]),
([w0,w269,w1,w2,w3,w4,w108,w273],[[9,205],[9,187],[24,189],[16,190],[188,84,208,192],[194,84,206,110],[10,188,234],[],[9,196],[9,196],[9,205],[9,205],[],[9,212],[9,197,16],[9,212],[9,212],[10,195],[24,202],[24,189],[24,189],[10,4],[16,204],[16,204],[10,204,16],[110,206],[],[10,195]]),
([w81,w0,w1,w2,w3,w4,w108,w252],[[],[187,232,0,234],[5,203],[6],[7,192],[31,193],[16,195],[6,209],[6,210],[6,209],[7,192],[6,31],[6,209],[5,189],[5,198,234],[7,191],[31,200],[16,205],[5,202],[7,192],[5,189],[5,189],[7,191],[5,204],[5,204],[7,191],[7,191],[31,200]]),
([w0,w83,w1,w2,w3,w4,w108,w252],[[186,39,225,234],[52,186,234],[52,189],[5,190],[7,192],[31,193],[16,195],[],[52,189],[52],[52],[31,206],[16,205],[52,189],[52,213],[7,191],[52,31],[52,16],[52,202],[7,192],[52,189],[52,202],[7,191],[5,204],[5,204],[7,191],[7,191],[31,200]]),
([w0,w1,w2,w3,w4,w285,w252],[[9,187],[23,188,234],[16,190],[188,191,192,234],[194,193,206,234],[9,205],[9,212],[9,198],[9,212],[9,212],[9,199],[23,189],[23,203],[23,189],[9,202,23],[16,204],[32],[9,201,31],[191,206,193,192,234],[9,205],[32]]),
([w286,w0,w1,w2,w3,w4,w108,w252],[[],[187,40,226,234],[5,189],[5,190],[191,54,7,228],[31,193],[10,196],[186,187,226],[5,234],[5,190],[209,54,191,192],[31,193],[10,196],[5,189],[5,197],[199,208,54,40],[31,200],[10,195],[5,201],[5,203],[5,189],[10,196],[5,201],[5,201],[10,201,5],[31,206],[10,195],[10,195]]),
([w0,w287,w1,w2,w3,w4,w108,w252],[[24,186,234],[9,186,234],[24,189],[5,211],[188,231,191,192],[31,193],[10,196],[],[24,189,2],[9],[24,6],[24,3],[10,195],[9,189,24],[9,197,5],[9,191,234],[9,31],[10,195],[24,202],[24,189],[24,189],[10,196],[5,201],[5,201],[10,9],[31,206],[10,195],[10,195]]),
([w0,w287,w2,w3,w4,w108,w252],[[186,187,24,234],[5,188,234],[5,211],[188,191,192,234],[31,193],[10,196],[5,189],[5,197],[199,208,24,234],[31,200],[10,195],[5,201],[5,203],[5,189],[10,196],[5,201],[5,201],[10,201,5],[31,206],[10,195],[10,195]]),
([w0,w1,w2,w3,w4,w288,w252],[[6,186],[6,188],[6,186],[6,188],[6,188],[6,188],[9,212],[9,198],[6,208],[9,212],[9,199],[23,189],[6,191],[23,189],[9,195],[6,191],[16,204],[9,195],[33],[6,208],[33]]),
([w289,w0,w1,w2,w3,w4,w108,w252],[[],[199,81,230,234],[203,24,2,111],[204,82,230,234],[7,192],[34,200],[6],[6,209],[6,188],[6,209],[7,192],[6,188],[10,196],[212,189,24],[197,198,230],[7,208],[34,200],[10,212,234],[201,202,24,111],[7,192],[34,193],[10,205],[7,208],[34,193],[10,205],[7,208],[7,208],[10,205]]),
([w0,w290,w1,w2,w3,w4,w108,w252],[[24,188,234],[9,186,234],[24,189],[186,190,226],[7,192],[34,193],[10,196],[],[24,189],[24,204,234],[9],[24,3],[10,195],[9,212],[9,197,234],[7,191],[9,212],[10,195],[24,202],[7,192],[24,189],[10,205],[7,191],[34,193],[10,205],[7,191],[7,191],[10,195]]),
([w0,w1,w2,w291,w3,w4,w108,w252],[[186,187,226],[188,60,24,234],[188,60,226,234],[16,186,234],[7,192],[34,193],[10,196],[212,189,24],[199,104,226,234],[16,198,234],[7,191],[34,200],[10,16],[202,24,2,42],[16,204],[7,192],[34,193],[10,205],[],[16],[34,206],[10,205],[7,191],[16,204],[10,205],[7,191],[7,191],[10,205]])]
noncomputable def b21_D8 : List StD := [
([w109,w0,w1,w2,w3,w292,w108,w252],[[],[],[189,112],[190,112,113],[208,45],[200,45],[195,205,46,114],[112],[112,189],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,112],[197,226],[208,45],[200,215],[187,112],[202,211],[203,192],[189,206],[202,196],[191,45],[204,193],[211,195,205],[216,45],[208,207],[200,205]]),
([w109,w0,w1,w2,w3,w4,w293,w252],[[],[],[189,115],[190,38,41],[208,225],[38],[225,195,205],[115],[115,189],[186,190],[209,191,192],[38],[214,195,196],[189,115],[197,226],[208,187,116],[38],[187,115],[202,211],[203,192],[189,206],[202,196],[204,191],[38],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w109,w0,w1,w2,w3,w4,w108,w294],[[],[],[189,24],[190,95,117],[208,46,118],[200,49],[24,195],[117],[24,189],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,24],[197,226],[208,187,118],[200,215],[187,117],[201,202],[203,192],[189,206],[202,196],[191,201,190],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w274,w0,w1,w295,w3,w4,w108,w252],[[],[],[],[],[225,191,234],[225,193,234],[225,195,234],[186,187],[36],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,37],[197,198],[208,213],[200,198],[187,36],[36],[203,192],[189,206],[202,196],[191,190,197],[193,220],[211,37],[216,193,206],[208,207],[200,205]]),
([w274,w0,w1,w2,w3,w292,w108,w252],[[],[],[112,225,234],[],[],[225,193,234],[225,195,234],[186,187],[218,189,112],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,112],[197,198],[208,213],[200,198],[187,112],[202,211],[203,192],[189,206],[202,196],[191,190,197],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w274,w0,w1,w2,w3,w4,w293,w252],[[],[],[115,225,234],[],[225,191,234],[],[225,195,234],[186,187],[218,189,115],[186,190],[209,191,192],[38],[214,195,196],[189,115],[197,198],[208,213],[38],[187,115],[202,211],[203,192],[189,206],[202,196],[191,190,197],[38],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w0,w1,w2,w3,w4,w293,w252],[[115,187],[115,189],[186,190,116,115],[209,116,191,192],[38],[194,116,196,41],[115,189],[115,198],[115,199],[38],[115,199],[115,202],[115,189],[115,189],[115,202],[204,191,116,41],[38],[211,41,195,205],[216,116,206,41],[208,207,225],[200,205,41]]),
([w274,w0,w1,w2,w3,w4,w108,w294],[[],[],[225,189,234],[],[225,191,234],[225,193,234],[],[186,187],[218,189,119],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,119],[197,198],[208,213],[200,198],[187,117],[202,211],[203,192],[189,206],[202,196],[191,190,197],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w109,w117,w0,w10,w2,w4,w108,w252],[[13],[],[39],[189,36],[208,213],[200,198],[195,205,198,40],[],[13],[202,36],[191,39],[193,88],[195,205,197,9],[186,190],[39,36],[209,39],[214,39],[214,39],[211,226],[39,192],[220,193,206],[211,195,196],[203,192],[189,206],[202,196],[216,39],[208,207],[200,205]]),
([w109,w0,w10,w147,w3,w4,w108,w252],[[],[37],[189,37],[197,198],[208,213],[200,198],[195,205,198,99],[186,37,120],[37,232,234],[186,226],[209,191,192],[214,193,206],[214,195,196],[],[],[191,192,120,222],[223,193,206],[222,195,196],[4],[203,221],[189,37],[202,37],[191,197,37],[193,197,37],[37,205,99],[216,193,206],[208,207],[200,205]]),
([w109,w0,w10,w2,w4,w19,w108,w252],[[],[39],[189,52],[213,191,121],[197,213],[200,198],[95,205],[186,190],[39,52],[209,39],[209,39],[214,39],[214,39],[211,189,37],[204,191,192],[],[204,193,206],[211,195,196],[203,192],[203,52],[189,206],[202,196],[],[216,121],[192,207],[193,197,121],[207,95],[200,205]]),
([w296,w0,w1,w2,w3,w4,w108,w252],[[],[],[189,37],[39],[39,45],[45,225,234],[207,95],[186,187],[210,39],[186,190],[209,39],[214,39],[214,39],[189,222],[197,213],[208,213],[200,215],[187,195,205],[202,211],[203,192],[189,206],[202,196],[204,191],[204,193],[211,37],[216,39],[208,207],[200,205]]),
([w109,w0,w83,w2,w3,w4,w108,w252],[[],[39],[189,52],[190,213],[208,213],[200,45],[95,205],[186,187],[39,52],[186,190],[209,39],[214,39],[214,39],[189,222],[39],[52],[215,193,206],[187,207],[202,211],[203,192],[189,206],[202,196],[204,191],[204,193],[211,37],[216,39],[208,207],[200,205]]),
([w297,w0,w1,w2,w3,w4,w108,w252],[[],[],[24,37],[40],[208,7,6],[200,49],[40,24],[186,187],[24,189],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,222],[197,37],[208,187,122],[200,215],[187,40],[201,202],[203,192],[189,206],[202,196],[191,201,190],[193,220],[201,37],[216,193,206],[208,195,196],[200,49]]),
([w109,w0,w287,w2,w3,w4,w108,w252],[[],[37],[189,24],[197,37],[208,122,46],[200,49],[9,24],[186,187],[24,189],[186,201,211],[209,191,192],[214,193,206],[214,195,196],[222,24],[9],[208,187,6],[200,215],[187,24],[201,202],[203,192],[189,206],[202,196],[191,201,211],[193,220],[201,37],[216,193,206],[208,195,196],[200,49]]),
([w298,w0,w1,w2,w3,w4,w108,w252],[[],[],[189,24],[204,5,225],[81],[200,45],[84],[186,187],[188,84],[186,190],[188,84],[194,84],[194,84],[212,189],[197,226],[199,208],[199,200],[199,81],[201,202],[203,192],[189,206],[202,196],[204,191],[204,193],[201,195,205],[216,84],[208,207],[200,205]]),
([w109,w0,w290,w2,w3,w4,w108,w252],[[],[84],[212,189],[190,212,225],[199,208],[199,200],[199,195,205],[186,187],[84,24],[186,190],[209,84],[214,84],[214,84],[189,222],[204,226],[9],[200,215],[84],[201,202],[203,192],[189,206],[202,196],[204,191],[204,193],[201,195,205],[216,84],[208,207],[200,205]]),
([w113,w0,w1,w3,w4,w285,w252],[[],[212,189,123],[55,204],[203,221,124],[124,189],[124,202],[123,187],[55,190],[188,61,192,125],[194,125,206,233],[123,205],[123,198],[123,212],[123,212],[123,199],[55,204],[63],[123,201,65],[191,206,125,192,233],[123,205],[63]]),
([w113,w286,w0,w1,w3,w4,w108,w252],[[5],[],[212,189],[201,202],[203,221],[189,24],[202,24],[],[187,24],[54],[191,54],[193,64],[54],[187,24],[190,5],[54,191,192],[54,65],[54,55],[197,198],[199,208],[199,200],[199,24],[191,54],[193,220],[201,5],[216,54],[208,54],[200,64]]),
([w113,w286,w1,w3,w4,w108,w252],[[5],[24,212],[24,186],[24,186],[24,189],[24,214],[24,187],[5,190],[188,191,228],[65,193],[24,196],[24,198],[24,212],[24,212],[24,199],[5,201],[5,201],[24,201,5],[65,206],[24,195],[24,195]]),
([w113,w0,w287,w3,w4,w108,w252],[[],[24,212],[24,202],[24,189],[24,189],[24,202],[24,187],[5,211],[188,122,191,192],[65,193],[24,196],[24,198],[24,212],[24,212],[24,199],[5,201],[5,201],[24,201,5],[65,206],[24,195],[24,195]]),
([w113,w0,w1,w291,w3,w4,w108,w252],[[],[212,189],[202,24],[201,202],[203,221],[189,24],[202,24],[187,24],[188,60],[210,60],[188,60],[194,60],[194,60],[199,24],[198,24],[199,208],[199,200],[199,24],[],[55],[193,206,12,126],[60],[204,191],[204,193],[201,55],[216,62],[208,207],[200,205]]),
([w117,w0,w1,w2,w3,w292,w108,w252],[[],[187,112],[202,112],[],[112],[193,71],[195,205,114,46],[186,187],[218,189,112],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,222],[198,112],[208,213],[199,200],[199,112],[202,211],[203,192],[189,206],[202,196],[191,67],[193,220],[211,195,205],[216,67],[208,207],[200,205]]),
([w117,w0,w1,w2,w3,w4,w293,w252],[[],[187,115],[202,115],[],[191,228],[68],[195,205,41,225],[186,187],[218,189,115],[186,190],[209,191,192],[68],[214,195,196],[189,222],[198,115],[199,208],[68],[199,115],[202,211],[203,192],[189,206],[202,196],[191,190,116],[68],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w117,w0,w1,w2,w3,w4,w108,w294],[[],[187,117],[202,119],[],[191,118,46],[193,74],[117],[186,187],[218,189,119],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,222],[198,117],[199,208],[199,200],[187,117],[202,211],[203,192],[189,206],[202,196],[191,190,118],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w117,w0,w10,w1,w147,w4,w108,w252],[[],[36],[197,198],[36],[191,197,127],[193,197,128],[195,205,197,99],[186,211,120],[186,226],[218,189,36],[209,191,192],[214,193,206],[214,195,196],[],[],[191,192,211,120],[220,193,206],[211,195,196],[189,5],[208,213],[200,198],[36,195,129],[203,221],[189,5],[202,5],[216,193,206],[208,207],[200,205]]),
([w299,w0,w1,w2,w3,w4,w108,w252],[[],[199,225],[202,1,2],[],[82],[71,226,234],[60],[186,187],[188,60],[186,190],[188,60],[194,60],[194,60],[212,189],[198,226],[199,208],[199,200],[199,205,82],[201,202],[203,192],[189,206],[202,196],[204,191],[204,193],[201,82],[216,67],[208,207],[200,205]]),
([w117,w0,w1,w2,w291,w4,w108,w252],[[],[187,225],[201,202],[67],[204,191],[204,193],[201,205,50],[186,187],[218,60],[186,190],[209,60],[214,60],[214,60],[212,189],[199,226],[199,208],[199,200],[199,205,16],[202,211],[203,192],[189,206],[202,196],[16],[220,193,206],[60],[216,67],[208,207],[200,205]]),
([w0,w10,w1,w2,w3,w4,w280,w252],[[210,39],[214,39],[188,39],[210,39],[188,39],[79],[194,39],[],[77,78,230],[],[39,192],[232,193,206],[195,196,41,130],[189,77],[77],[213,77],[200,232],[77,195,41],[202,77],[203,192],[206,219],[202,196],[39,192],[193,197,230],[195,205,197,131],[79],[192,207],[200,195,205]]),
([w0,w300,w1,w2,w3,w4,w280,w252],[[194,17,132],[214,215],[188,132],[190,210],[188,132],[194,132],[194,132],[],[189,77],[204,232],[216,132],[],[195,205,131,130],[212,189],[197,232],[199,77],[77],[199,77],[201,202],[203,192],[219,77],[202,196],[204,192,132],[204,193],[201,195,205],[216,132],[192,207],[200,195,205]]),
([w0,w269,w1,w2,w3,w4,w280,w252],[[194,84],[214,187],[188,84],[190,210],[188,84],[85],[194,84],[],[77,131,78],[201,41],[192,83],[200,41],[],[212,189],[197,41],[199,77],[199,200],[77],[201,202],[203,192],[206,219],[202,77],[204,41],[204,193],[201,41],[85],[192,83],[200,41]]),
([w0,w1,w2,w301,w3,w4,w280,w252],[[214,187],[188,189,133],[194,133],[210,133],[188,133],[194,133],[194,133],[212,189],[199,232],[197,198],[199,192,133],[199,200],[199,195,205],[202,77,78],[201,202],[203,192],[219,224],[202,196],[],[216,133],[],[41,195,234],[204,41],[204,193],[201,41],[216,133],[192,207],[200,41]]),
([w0,w1,w2,w3,w4,w280,w302,w252],[[214,187],[188,189,134],[190,210],[188,134],[194,134],[134,41,34],[194,134],[212,189],[198,230],[199,192,134],[199,193,206],[41,225,234],[199,195,205],[202,211],[203,192],[206,219],[41,77],[202,196],[204,41],[204,193],[],[211,41],[216,134],[134,192],[192,207],[],[41,193,205],[41,195,234]]),
([w0,w1,w2,w270,w3,w4,w280,w252],[[214,187],[188,60],[194,60],[190,210],[188,60],[87],[194,60],[212,189],[199,131],[198,131],[199,131],[199,200],[199,131],[202,77,78],[201,202],[203,192],[206,219],[202,205,135],[],[192,60],[131,41,234],[],[204,41],[204,193],[201,135],[87],[192,207],[200,41]]),
([w0,w1,w2,w3,w4,w280,w252,w271],[[214,187],[188,54],[210,54],[188,54],[130],[194,54],[214,54],[212,189],[197,198],[199,192,53],[199,200],[199,195,196],[135,225,234],[201,202],[203,192],[206,219],[202,196],[202,135],[53,192],[193,220],[201,135],[],[130],[192,53],[53,192],[200,41],[193,41],[]]),
([w0,w1,w2,w3,w4,w303,w280,w252],[[214,187],[188,189,136],[190,210],[188,136],[194,136],[194,136],[194,136],[212,189],[197,198],[199,131],[199,131],[199,200],[199,131],[201,202],[203,192],[202,77,135],[206,219],[202,196],[204,41],[211,41],[204,193],[201,41],[192,136],[216,136],[192,136],[],[],[200,41]]),
([w0,w1,w2,w3,w4,w280,w252,w304],[[214,187],[188,189,137],[190,210],[188,137],[130],[194,137],[194,137],[212,189],[197,198],[199,192,137],[199,200],[199,205,41],[199,225],[201,202],[203,192],[219,224],[202,205,130],[41,77],[204,41],[204,41],[201,41],[204,41],[130],[192,207],[137,192],[200,41],[],[]]),
([w0,w1,w305,w2,w3,w4,w108,w252],[[186,187],[210,39],[188,39],[186,190],[188,39],[194,39],[194,39],[39],[189,199,138],[197,198],[199,138],[199,200],[199,138],[203,1,2],[138],[39,192],[193,206,3,41],[207,10,9],[202,204,197],[203,192],[189,206],[202,196],[204,192,39],[204,193],[204,195,197,205],[216,39],[192,207],[200,205]]),
([w0,w1,w2,w3,w306,w4,w108,w252],[[209,187],[188,60],[190,210],[81],[188,60],[194,60],[194,60],[212,189],[198,81],[199,81],[199,81],[199,200],[199,81],[201,202],[203,111],[203,192],[189,206],[202,111],[60],[204,82],[204,193],[201,82],[81],[42,193,234],[60],[216,60],[192,207],[200,205]]),
([w162,w0,w1,w2,w3,w4,w285,w252],[[],[199,81],[203,111],[204,82],[],[125,41,234],[207,81],[209,187],[188,125],[190,210],[188,125],[194,125],[194,125],[212,189],[198,81],[199,81],[199,200],[199,81],[201,202],[203,192],[189,206],[202,111],[204,82],[87],[201,82],[125,192],[192,207],[87]]),
([w162,w0,w287,w2,w3,w4,w108,w252],[[],[199,122,24],[203,86],[122,5],[],[122,41,234],[80,195],[209,187],[188,122],[210,122],[188,122],[194,122],[194,122],[212,189,86],[197,198],[199,192,122],[199,200],[199,195,196],[201,202],[203,192],[189,206],[202,196],[122,192],[193,220],[201,86],[216,122],[192,122],[200,130]]),
([w0,w307,w1,w2,w3,w4,w108,w252],[[186,39],[186,39],[188,39],[186,39],[188,39],[214,39],[214,39],[],[228,189,2],[],[75,191],[88,206],[195,196,10,9],[189,198,92],[197,198],[208,213],[200,198],[92,195,139],[202,197,140],[203,221],[189,206],[202,196],[191,75],[193,88],[195,205,197,141],[75,191],[208,207],[200,205]]),
([w0,w10,w220,w2,w3,w4,w108,w252],[[186,39],[20],[188,39],[186,39],[188,39],[214,39],[214,39],[75],[20,89,228],[],[75,191],[88,206],[195,196,47,46],[189,20],[197,198],[20],[200,198],[195,205,198,9],[202,20],[203,221],[189,206],[202,196],[191,75],[193,88],[195,205,197,47],[75,191],[208,207],[200,205]]),
([w0,w10,w1,w2,w26,w4,w108,w252],[[186,39],[186,39],[188,39],[186,39],[188,39],[214,39],[214,39],[],[140,93,228],[92],[75,191],[88,206],[195,196,141,46],[189,140],[197,198],[208,213],[200,198],[92,195,72],[202,140],[203,221],[189,206],[202,196],[191,75],[193,88],[195,205,197,9],[75,191],[208,207],[200,205]]),
([w0,w220,w269,w2,w3,w4,w108,w252],[[20],[214,84],[188,84],[186,190],[188,84],[214,84],[214,84],[84],[212,189],[197,139],[20],[199,200],[199,225],[20,89,47],[201,139],[208,84],[200,90],[],[201,202],[203,221],[189,206],[202,20],[204,191],[204,193],[201,139],[84,206,90],[208,84],[200,90]]),
([w0,w307,w220,w2,w3,w4,w108,w252],[[186,39],[186,39],[188,39],[186,39],[188,39],[214,39],[214,39],[],[228,189,89],[],[75,191],[88,206],[195,196,47,46],[189,198,142],[197,198],[208,213],[200,198],[195,205,198,139],[202,197,140],[203,221],[189,206],[202,196],[191,75],[193,88],[228,195,205],[75,191],[208,207],[200,205]]),
([w0,w220,w2,w3,w308,w4,w108,w252],[[186,187],[188,44],[186,190],[186,44],[188,44],[214,44],[214,44],[212,189],[197,198],[],[199,208],[199,200],[199,195,205],[201,202],[189,142],[203,221],[189,206],[202,196],[],[204,191],[204,193],[201,142],[191,44],[193,11,142],[142,47,234],[44,206,143],[208,207],[200,205]]),
([w0,w309,w220,w2,w3,w4,w108,w252],[[214,84],[47],[188,84],[186,190],[188,84],[214,84],[214,84],[],[47,89],[201,139],[208,84],[200,90],[],[212,189],[197,139],[47],[199,200],[199,225],[201,202],[203,221],[189,206],[202,195,47],[204,191],[204,193],[201,139],[84,206,90],[208,84],[200,90]]),
([w0,w220,w2,w3,w4,w108,w252,w310],[[186,187],[188,48],[186,190],[188,48],[214,48],[214,48],[186,48],[189,222],[197,198],[199,208],[199,200],[199,225],[],[201,202],[203,221],[189,206],[202,196],[189,89,20],[204,191],[204,193],[201,205,196],[46,227,234],[48,206,46],[208,207],[208,48],[200,205],[200,46],[]]),
([w0,w220,w2,w270,w3,w4,w108,w252],[[47],[188,60],[60,188],[186,190],[188,60],[214,60],[214,60],[212,189],[199,225],[198,228],[47],[199,200],[199,205,47],[202,89,20],[201,202],[203,221],[189,206],[202,205,142],[],[60,7,47],[61,47,234],[],[204,191],[204,193],[201,142],[60,206,61],[208,207],[200,205]]),
([w0,w220,w2,w3,w4,w108,w252,w271],[[186,187],[188,54],[186,54],[188,54],[214,54],[214,54],[186,54],[212,189],[197,198],[199,208],[199,200],[199,195,196],[142,225,234],[201,202],[203,221],[189,206],[202,196],[202,142],[191,54],[193,220],[201,142],[],[54,206,64],[208,54],[191,54],[200,64],[193,64],[]]),
([w0,w269,w1,w2,w26,w4,w108,w252],[[214,84],[186,187],[188,84],[72],[188,84],[214,84],[214,84],[],[140,93,141],[201,227],[208,84],[200,90],[],[212,189],[197,227],[199,208],[199,200],[92],[201,202],[203,221],[189,206],[202,140],[72],[204,193],[201,195,141],[84,206,90],[208,84],[200,90]]),
([w0,w1,w2,w26,w270,w4,w108,w252],[[186,187],[188,60],[72],[210,60],[188,60],[214,60],[214,60],[212,189],[198,141],[199,141],[199,208],[199,200],[199,141],[201,202],[202,91,93],[203,221],[189,206],[202,205,69],[60],[72],[204,193],[201,227],[60,7,141],[61,141,234],[],[60,206,61],[208,207],[200,205]]),
([w0,w1,w2,w26,w4,w108,w252,w271],[[186,187],[188,54],[69],[188,54],[214,54],[214,54],[186,54],[212,189],[197,198],[199,208],[199,200],[199,195,196],[69,228,234],[201,202],[203,221],[189,206],[202,196],[202,69],[69],[193,220],[201,195,72],[],[54,206,64],[208,54],[191,54],[200,64],[193,64],[]]),
([w0,w307,w1,w2,w26,w4,w108,w252],[[186,39],[186,39],[188,39],[186,39],[188,39],[214,39],[214,39],[],[140,93,228],[],[75,191],[88,206],[195,196,141,46],[189,140],[92],[208,213],[200,198],[92,195,227],[202,140],[203,221],[189,206],[202,196],[191,75],[193,88],[195,205,197,141],[75,191],[208,207],[200,205]]),
([w0,w1,w2,w311,w26,w4,w108,w252],[[186,187],[188,60],[60,188],[72],[188,60],[214,60],[214,60],[212,189],[199,141],[198,141],[199,208],[199,200],[199,141],[202,91,93],[201,202],[203,221],[189,206],[202,205,144],[],[60,7,141],[61,141,234],[],[72],[204,193],[201,227],[60,206,61],[208,207],[200,205]]),
([w0,w1,w2,w26,w4,w108,w252,w312],[[186,187],[188,54],[186,54],[188,54],[214,54],[214,54],[186,54],[212,189],[197,198],[199,208],[199,200],[199,195,196],[46,228,234],[201,202],[203,221],[189,206],[202,196],[202,91,93],[191,54],[193,220],[201,227],[],[54,206,64],[208,54],[191,54],[200,64],[193,64],[]]),
([w0,w1,w2,w3,w4,w7,w285,w252],[[186,187],[188,125],[186,190],[188,125],[],[214,125],[214,125],[212,189],[198,47],[199,208],[125,47,234],[199,200],[199,47],[201,202],[203,221],[125,124],[189,206],[202,205,145],[204,191],[125,72,234],[61],[201,72],[],[125,206,146],[208,207],[125,227,234],[125,9],[61]]),
([w0,w287,w2,w3,w4,w7,w108,w252],[[186,187],[188,122],[186,122],[188,122],[],[214,122],[214,122],[212,189,69],[197,198],[199,208],[122,225,234],[199,200],[199,195,196],[201,202],[203,221],[122,24],[189,206],[202,196],[191,122],[122,69,234],[193,220],[201,69],[],[122,206,46],[208,122],[122,31],[122,9],[200,46]]),
([w0,w1,w2,w3,w4,w313,w108,w252],[[186,187],[188,54],[186,54],[188,54],[69],[214,54],[214,54],[212,189],[197,198],[199,208],[46,225,234],[199,200],[199,195,196],[201,202],[203,221],[202,69],[189,206],[202,196],[191,54],[54],[193,220],[201,69],[69],[54,206,64],[208,54],[193,64],[54],[200,64]]),
([w0,w314,w1,w2,w3,w4,w108,w252],[[40],[186,187],[194,39],[186,190],[209,39],[194,39],[194,39],[],[24,2,225],[],[192,39],[88,225,234],[40,24],[189,222],[197,198],[208,213],[200,198],[187,40],[202,211],[203,192],[189,206],[202,24],[191,39],[193,88],[211,95],[216,39],[208,207],[200,205]]),
([w0,w10,w282,w2,w3,w4,w108,w252],[[186,187],[9],[194,39],[186,39],[209,39],[194,39],[194,39],[39],[222,226],[],[39,192],[88,206],[187,195,24],[189,24],[197,198],[208,213],[200,198],[9,205],[202,24],[203,192],[189,206],[202,24],[191,39],[193,88],[9,195],[216,39],[208,207],[200,205]]),
([w0,w10,w1,w2,w283,w4,w108,w252],[[186,190],[186,39],[194,39],[40],[209,39],[194,39],[194,39],[],[211,226],[39],[39,192],[88,206],[211,195,24],[189,24],[197,198],[208,213],[200,198],[40,195,205],[202,24],[203,192],[189,206],[202,24],[191,39],[193,88],[40,195],[216,39],[208,207],[200,205]]),
([w0,w10,w1,w2,w3,w292,w108,w252],[[186,39,112],[186,226],[188,189,112],[186,197,112],[209,191,192],[214,193,206],[214,195,196],[],[112,226,234],[],[75,191],[105,206],[195,196,114,46],[189,112],[112],[208,213],[200,198],[112,195,147],[202,112],[203,192],[189,206],[202,196],[191,75],[193,105],[195,205,197,114],[216,75],[208,207],[200,205]]),
([w0,w10,w1,w2,w3,w4,w293,w252],[[186,94,116],[186,226],[194,189,115],[186,197,115],[209,191,192],[94],[194,195,196],[],[115,226,234],[],[191,192,116,225],[94],[195,196,225],[189,115],[115],[208,213],[94],[115,195,41],[202,115],[203,192],[189,206],[202,196],[191,197,226],[94],[195,205,197,148],[216,193,206],[208,207],[200,205]]),
([w0,w10,w1,w2,w3,w4,w108,w294],[[186,117,118],[186,226],[194,189,119],[186,197,117],[209,191,192],[194,193,206],[214,195,196],[],[119,226,234],[],[191,192,118,46],[108,206],[24,195],[189,119],[117],[208,213],[200,198],[117,195,24],[202,119],[203,192],[189,206],[202,196],[191,197,226],[193,108],[24,205],[216,193,206],[208,207],[200,205]]),
([w274,w0,w1,w147,w3,w4,w108,w252],[[],[],[],[],[225,191,234],[225,193,234],[225,195,234],[186,222,198],[218,189,36],[186,211,197],[209,191,192],[214,193,206],[214,195,196],[189,37],[197,198],[208,213],[200,198],[222,36],[36],[203,221],[189,224],[202,37],[191,211,197],[193,220],[211,37],[216,193,206],[208,207],[200,205]]),
([w0,w1,w39,w147,w3,w4,w108,w252],[[186,120],[],[210,120],[186,120],[188,120],[194,120],[194,120],[120,5],[189,212,198],[197,198],[208,213],[200,198],[43,212],[43],[43],[120,191,234],[120,149],[120,99],[43],[203,221],[189,224],[202,195,205],[191,120],[193,201,150],[201,150],[216,120],[208,207],[200,205]]),
([w0,w10,w1,w315,w2,w3,w108,w252],[[186,39],[186,39],[188,39],[188,39],[186,39],[194,39],[194,39],[],[39,192],[226,189,234],[],[88,206],[226,195,196],[208,213],[189,198,151],[151],[200,198],[151,195,152],[203,192],[191,39],[216,39],[208,207],[202,197,153],[189,206],[202,196],[193,88],[195,205,197,154],[200,205]]),
([w316,w0,w10,w1,w3,w4,w108,w252],[[],[36],[189,198,36],[36],[203,221],[189,224],[202,195,205],[210,120,36],[36,232,234],[210,197,36],[217,191,192],[218,193,206],[195,196,218,100],[],[],[232,191,192],[98,206],[229,195,196],[36],[208,213],[200,198],[36,195,100],[191,197,5],[193,98],[5,205,100],[216,193,206],[208,207],[200,205]]),
([w0,w41,w1,w147,w3,w4,w108,w252],[[188,120],[186,120],[218,120],[186,120],[188,120],[194,120],[194,120],[],[],[],[],[120,206,155],[120,196,24],[189,155],[197,198],[208,213],[200,198],[103,212],[103],[203,221],[189,224],[202,155],[191,120],[193,155],[201,195,205],[120,206,155],[208,207],[200,205]]),
([w0,w1,w147,w3,w4,w42,w108,w252],[[186,222,198],[218,232],[186,211,197],[188,192,127],[209,232],[194,193,206],[194,195,196],[189,222,198],[197,198],[213,52],[213,52],[200,198],[222,52],[52],[203,192,156],[52],[189,224],[202,156],[127,197,156],[52],[193,220],[211,156],[],[216,127],[192,207],[127,149],[207,127,99],[200,205]]),
([w0,w1,w147,w3,w4,w108,w252,w284],[[186,222,198],[218,229],[186,201,211],[188,191,192],[194,193,206],[194,196,24],[186,226],[129],[197,198],[208,213],[200,198],[222,99],[100],[99],[203,221],[189,224],[202,100],[99],[191,201,211],[193,220],[201,129],[99],[216,193,206],[208,196,99],[208,127,120],[200,196,24],[200,24,149],[]]),
([w0,w41,w1,w2,w3,w42,w108,w252],[[188,39],[186,39],[188,39],[186,39],[209,39],[194,39],[194,39],[],[192,39],[],[],[216,39],[192,39],[189,199,157],[197,198],[39],[199,200],[199,157],[202,204,197],[203,221],[189,206],[202,196],[157],[204,193],[204,195,197,205],[75,191],[208,207],[200,205]]),
([w81,w0,w10,w1,w2,w4,w108,w252],[[],[39],[197,213],[203,5],[75,192],[193,31],[207,16],[190,210],[209,39],[210,39],[209,39],[39,31],[209,39],[],[211,189,5],[204,191,192],[204,193,206],[211,195,196],[189,5],[213,191,192],[200,198],[16,205],[203,192],[189,206],[202,196],[216,75],[192,207],[200,205]]),
([w0,w317,w1,w2,w3,w4,w108,w252],[[188,6,225],[186,226],[188,189,24],[186,226],[188,191,192],[194,193,206],[194,195,196],[],[24,2,226],[],[104],[105,206],[104,196],[212,189],[197,198],[199,208],[199,200],[199,104],[201,202],[203,192],[189,206],[202,196],[204,191],[204,193],[201,102],[216,75],[208,207],[200,205]]),
([w0,w10,w290,w2,w3,w4,w108,w252],[[186,212,225],[188,226],[188,189,24],[186,226],[188,191,192],[194,193,206],[194,195,196],[75],[212,226],[],[199,191,192],[199,193,206],[199,195,196],[189,24],[197,198],[9],[200,198],[9,205],[202,24],[203,192],[189,206],[202,196],[191,75],[193,105],[9,195],[216,75],[208,207],[200,205]]),
([w0,w10,w1,w2,w291,w4,w108,w252],[[186,204,225],[186,226],[188,189,24],[188,226],[188,191,192],[194,193,206],[194,205,196],[],[201,226],[75],[204,191,192],[204,193,206],[201,205,196],[189,24],[197,198],[208,213],[200,198],[104,205,16],[202,24],[203,192],[189,206],[202,196],[104],[105,206],[104,196],[216,75],[208,207],[200,205]]),
([w0,w12,w287,w2,w3,w4,w108,w252],[[188,122],[186,122],[188,122],[186,122],[188,122],[194,122],[194,122],[109],[189,24],[122,5],[],[122,206,109],[122,10],[212,24],[9],[199,208],[199,200],[199,24],[201,202],[203,24],[189,206],[202,196],[191,122],[193,220],[201,109],[122,206,109],[208,122],[200,109]]),
([w289,w0,w269,w1,w2,w3,w4,w108],[[],[84],[199,81],[203,24],[204,82],[81],[200,110],[194,84],[209,187],[188,84],[190,82],[188,84],[194,84],[],[196,81],[201,82],[208,207],[200,205],[212,189],[197,82],[199,208],[199,200],[201,202],[203,192],[189,206],[204,82],[204,193],[216,84]]),
([w318,w0,w1,w2,w3,w4,w285,w252],[[],[199,9,158],[189,124,23],[204,32,159],[227,191,234],[],[205,158],[186,187],[188,233],[186,190],[188,191,192],[194,125],[194,205,158],[212,189],[198,158],[199,208],[199,158],[199,158],[201,202],[203,192],[189,206],[202,205,160],[204,191],[204,159],[201,159],[191,206,192,125],[208,207],[205,158]]),
([w0,w1,w2,w3,w4,w285,w319,w252],[[214,187],[194,125],[190,210],[209,125],[194,125],[],[194,125],[212,189],[198,204,161],[199,208],[199,200],[125,161,234],[199,161],[201,202],[203,192],[189,224],[125,124],[202,205,42],[204,191],[61],[125,110],[201,41],[125,192],[125,191,234],[208,207],[],[61],[125,9]]),
([w0,w1,w2,w3,w320,w4,w285,w252],[[186,187],[188,125],[186,190],[214,125],[188,125],[194,125],[194,125],[212,189],[198,204,162],[199,162],[199,208],[199,200],[199,162],[201,202],[189,124,23],[203,221],[189,224],[202,205,163],[204,32,125],[204,191],[204,193],[201,205,164],[],[],[205,162],[125,41,234],[208,207],[200,205]]),
([w0,w1,w2,w3,w4,w285,w321,w252],[[186,187],[188,233],[186,190],[188,192,146],[194,206,125],[188,125,234],[194,205,41],[212,189],[198,204,165],[199,165],[199,165],[199,165],[199,165],[201,202],[203,192],[189,206],[41,124],[202,205,42],[204,41],[146],[204,41],[201,41],[125,41,234],[],[192,207],[],[146],[165,205]]),
([w297,w0,w287,w2,w3,w4,w108,w252],[[],[],[24,37],[197,37],[208,122,46],[200,49],[24,195],[24],[24,189],[186,201,211],[209,191,192],[214,193,206],[214,195,196],[222,24],[197,37],[208,187,122],[200,215],[187,24],[201,202],[203,192],[189,206],[202,196],[191,201,211],[193,220],[201,37],[216,193,206],[208,195,196],[200,49]]),
([w0,w322,w287,w2,w3,w4,w108,w252],[[188,122],[186,122],[188,122],[186,122],[188,122],[194,122],[194,122],[],[122,5],[122,9],[],[122,206,109],[122,10],[212,24],[197,213],[24],[199,200],[199,24],[201,202],[203,24],[189,206],[202,196],[191,122],[193,220],[201,109],[122,206,109],[208,122],[200,109]])]
noncomputable def b21_D7 : List StD := [
([w0,w1,w295,w3,w292,w108,w252],[[186,187],[112],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,222],[197,198],[208,213],[200,198],[187,112],[112],[112],[189,206],[202,196],[191,190,197],[193,220],[211,113],[216,193,206],[208,207],[200,205]]),
([w0,w1,w295,w3,w4,w293,w252],[[186,187],[115],[186,190],[209,191,192],[214,193,206],[194,195,196],[189,222],[197,198],[208,213],[200,198],[187,115],[115],[203,192],[115],[202,196],[191,190,197],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w0,w1,w295,w3,w4,w108,w294],[[186,187],[119],[186,190],[209,191,192],[194,193,206],[214,195,196],[189,222],[197,198],[208,213],[200,198],[187,119],[119],[203,192],[189,206],[119],[191,201,190],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w0,w1,w2,w3,w292,w293,w252],[[186,187],[218,189,166],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,222],[197,198],[208,213],[200,198],[199,166],[202,211],[203,192],[189,206],[202,196],[191,204,197],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w0,w1,w2,w3,w292,w108,w294],[[186,187],[218,189,167],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,222],[197,198],[208,213],[199,200],[187,167],[202,211],[203,192],[189,206],[202,196],[191,46],[193,220],[211,195,205],[216,46],[208,207],[200,205]]),
([w0,w1,w2,w3,w4,w293,w294],[[186,187],[194,189,168],[186,190],[209,191,192],[214,193,206],[214,195,196],[189,222],[197,198],[199,208],[200,198],[187,168],[202,211],[203,192],[189,206],[202,196],[191,190,197],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w109,w316,w10,w3,w4,w108,w252],[[36],[37],[197,198],[208,217],[200,218],[195,205,218,100],[36],[36],[203,221],[189,224],[214,195,205],[],[191,192,187,120],[215,193,206],[187,195,196],[191,197,37],[193,197,37],[37,205,169],[216,193,206],[208,207],[200,205]]),
([w0,w1,w2,w3,w4,w323,w252],[[186,187],[194,116],[186,190],[209,116],[45],[194,116],[189,222],[197,198],[199,208],[45],[199,195,205],[202,211],[203,192],[189,206],[202,196],[204,191],[193,220],[211,41],[216,116],[208,207],[200,41]]),
([w0,w1,w2,w3,w4,w324,w252],[[186,187],[188,125],[186,190],[188,125],[71],[194,125],[212,189],[198,226],[199,208],[199,200],[199,205,41],[201,202],[203,192],[189,206],[202,196],[204,191],[71],[201,41],[216,125],[208,207],[200,205]]),
([w0,w1,w2,w3,w4,w280,w325],[[214,187],[188,189,170],[210,170],[188,170],[130],[194,170],[212,189],[197,198],[199,192,170],[199,200],[199,195,205],[201,202],[203,192],[219,224],[202,196],[204,41],[204,193],[201,41],[130],[207,41],[200,41]]),
([w0,w326,w2,w3,w4,w280,w252],[[214,187],[188,189,171],[190,210],[188,171],[194,171],[194,171],[212,189],[198,204,197],[199,192,171],[199,193,206],[199,195,205],[202,211],[203,192],[206,219],[202,196],[204,135],[204,193],[211,135],[216,171],[192,207],[200,41]]),
([w0,w1,w2,w3,w4,w280,w327],[[214,187],[188,189,172],[190,210],[188,172],[194,172],[194,172],[212,189],[198,131],[199,131],[199,200],[199,131],[201,202],[203,192],[206,219],[202,196],[204,135],[204,193],[211,135],[216,172],[192,207],[131,205]]),
([w0,w1,w2,w3,w4,w328,w252],[[214,187],[188,125],[190,210],[188,125],[194,125],[194,125],[212,189],[198,131],[199,131],[199,200],[199,131],[201,202],[203,192],[206,41],[202,205,42],[204,41],[204,193],[201,41],[125,192],[192,207],[200,41]]),
([w0,w287,w2,w3,w4,w280,w252],[[214,187],[188,122],[210,122],[188,122],[130],[194,122],[212,189,135],[197,198],[199,192,122],[199,200],[199,195,196],[201,202],[203,192],[206,219],[202,196],[122,192],[193,220],[201,135],[130],[192,122],[200,41]]),
([w0,w220,w2,w3,w329,w4,w108],[[47],[188,189,173],[186,190],[214,173],[188,173],[214,173],[212,189],[197,198],[199,195,205],[47],[199,200],[201,202],[202,196],[203,221],[189,206],[201,142],[204,191],[204,193],[208,207],[200,205],[173,206,174]]),
([w0,w220,w2,w330,w4,w108,w252],[[186,187],[188,189,175],[186,190],[188,175],[214,175],[214,175],[189,222],[197,198],[199,208],[199,200],[199,225],[201,202],[203,221],[189,206],[202,196],[204,191,46],[204,193,206],[201,205,196],[175,206,46],[208,207],[200,205]]),
([w0,w220,w2,w3,w4,w285,w252],[[47],[188,125],[186,190],[188,125],[214,125],[214,125],[212,189],[198,228],[47],[199,200],[199,205,47],[201,202],[203,221],[189,206],[202,205,176],[204,191],[61],[201,139],[125,146],[208,207],[61]]),
([w0,w331,w2,w3,w4,w108,w252],[[186,187],[188,122],[186,122],[188,122],[214,122],[214,122],[212,189,142],[197,198],[199,208],[199,200],[199,195,196],[201,202],[203,221],[189,206],[202,196],[191,122],[193,220],[201,142],[122,206,46],[208,122],[200,46]]),
([w0,w1,w2,w26,w4,w285,w252],[[186,187],[188,125],[72],[188,125],[214,125],[214,125],[212,189],[198,141],[199,208],[199,200],[199,141],[201,202],[203,221],[189,206],[202,144],[72],[61],[201,227],[125,146],[208,207],[61]]),
([w0,w287,w2,w26,w4,w108,w252],[[186,187],[188,122],[69],[188,122],[214,122],[214,122],[212,189,69],[197,198],[199,208],[199,200],[199,195,196],[201,202],[203,221],[189,206],[202,196],[69],[193,220],[201,195,72],[122,206,46],[208,122],[200,46]]),
([w0,w1,w2,w26,w4,w332,w252],[[186,187],[188,125],[72],[188,125],[214,125],[214,125],[212,189],[198,141],[199,208],[199,200],[199,141],[201,202],[203,221],[189,206],[202,144],[72],[61],[201,227],[125,146],[208,207],[61]]),
([w0,w333,w2,w26,w4,w108,w252],[[186,187],[188,122],[186,122],[188,122],[214,122],[214,122],[212,228],[197,198],[199,208],[199,200],[199,195,196],[201,202],[203,221],[189,206],[202,196],[191,122],[193,220],[201,227],[122,206,46],[208,122],[200,46]]),
([w0,w1,w2,w3,w4,w334,w252],[[186,187],[188,125],[186,190],[188,125],[214,125],[194,125],[212,189],[198,204,177],[199,208],[199,200],[199,177],[201,202],[203,221],[189,206],[202,205,178],[204,191],[61],[201,205,179],[125,146],[208,207],[61]]),
([w0,w1,w2,w3,w4,w335,w252],[[186,187],[194,116],[186,190],[209,116],[214,116],[194,116],[189,222],[197,198],[199,208],[88],[199,148],[202,211],[203,192],[189,206],[202,195,205],[204,191],[88],[211,41],[116,192],[208,207],[200,205]]),
([w0,w1,w147,w3,w292,w108,w252],[[186,222,198],[218,189,112],[186,211,197],[209,191,192],[214,193,206],[214,195,196],[189,113],[197,198],[208,213],[200,198],[222,112],[112],[203,221],[189,224],[202,113],[191,127],[193,220],[211,113],[216,127],[208,207],[200,205]]),
([w0,w1,w147,w3,w4,w293,w252],[[186,222,198],[218,189,115],[186,211,197],[209,191,192],[214,193,206],[194,195,196],[189,222,198],[197,198],[208,213],[200,198],[222,115],[115],[203,221],[189,224],[202,195,205],[191,211,197],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w0,w1,w147,w3,w4,w108,w294],[[186,222,198],[218,189,119],[186,201,211],[209,191,192],[194,193,206],[214,195,196],[189,222,198],[197,198],[208,213],[200,198],[222,119],[119],[203,221],[189,224],[202,195,205],[191,201,211],[193,220],[211,195,205],[216,193,206],[208,207],[200,205]]),
([w0,w1,w315,w147,w3,w108,w252],[[186,120],[188,120],[210,120],[186,120],[194,120],[194,120],[208,213],[189,212,198],[197,198],[200,198],[153,212],[203,221],[191,120],[216,120],[208,207],[153],[189,224],[202,195,205],[193,201,180],[201,195,205],[200,205]]),
([w0,w1,w2,w3,w336,w285,w252],[[186,187],[188,233],[186,190],[188,191,192],[194,206,125],[194,205,181],[212,189],[198,181],[199,208],[199,181],[199,181],[201,202],[192,146],[189,206],[202,205,182],[204,191],[146],[201,205,183],[146,191],[208,146],[146]]),
([w0,w337,w2,w3,w4,w285,w252],[[161],[194,125],[186,190],[209,125],[194,125],[194,125],[212,189],[198,226],[199,208],[161],[199,205,161],[201,202],[203,192],[189,224],[202,205,42],[204,191],[61],[201,41],[125,192],[208,207],[61]]),
([w0,w1,w2,w3,w338,w285,w252],[[214,187],[188,125],[190,210],[209,125],[194,125],[194,125],[212,189],[198,204,184],[199,208],[199,200],[199,184],[201,202],[203,192],[189,224],[202,205,42],[204,191],[61],[201,41],[125,192],[208,207],[61]]),
([w0,w1,w2,w3,w320,w321,w252],[[186,187],[188,125],[186,190],[214,125],[188,125],[194,125],[212,189],[198,204,185],[199,185],[199,208],[199,185],[201,202],[189,206],[221,41],[202,205,42],[146],[204,191],[201,41],[],[146],[208,41]]),
([w339,w0,w1,w2,w3,w4,w285,w252],[[],[199],[189,124],[204],[192,146],[125],[205,9],[187],[188],[190],[188],[194],[194],[212],[198],[199],[199],[199],[201],[203],[189],[202],[204],[204],[201],[206,125],[192],[205]])]
def b21_D6 : List StD := []
theorem b21_I6 : LevelN false b21_T 6 b21_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C7x0 : levelOK false b21_T b21_t 6 (b21_D6.map Prod.fst) ((b21_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C7x1 : levelOK false b21_T b21_t 6 (b21_D6.map Prod.fst) ((b21_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C7x2 : levelOK false b21_T b21_t 6 (b21_D6.map Prod.fst) ((b21_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I7 : LevelN false b21_T 7 b21_D7 := levelStep b21_B b21_W b21_I6 (chunks 16 b21_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C7x0
  · exact b21_C7x1
  · exact b21_C7x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C8x0 : levelOK false b21_T b21_t 7 (b21_D7.map Prod.fst) ((b21_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C8x1 : levelOK false b21_T b21_t 7 (b21_D7.map Prod.fst) ((b21_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C8x2 : levelOK false b21_T b21_t 7 (b21_D7.map Prod.fst) ((b21_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C8x3 : levelOK false b21_T b21_t 7 (b21_D7.map Prod.fst) ((b21_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C8x4 : levelOK false b21_T b21_t 7 (b21_D7.map Prod.fst) ((b21_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C8x5 : levelOK false b21_T b21_t 7 (b21_D7.map Prod.fst) ((b21_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I8 : LevelN false b21_T 8 b21_D8 := levelStep b21_B b21_W b21_I7 (chunks 16 b21_D8 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C8x0
  · exact b21_C8x1
  · exact b21_C8x2
  · exact b21_C8x3
  · exact b21_C8x4
  · exact b21_C8x5
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C9x0 : levelOK false b21_T b21_t 8 (b21_D8.map Prod.fst) ((b21_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C9x1 : levelOK false b21_T b21_t 8 (b21_D8.map Prod.fst) ((b21_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C9x2 : levelOK false b21_T b21_t 8 (b21_D8.map Prod.fst) ((b21_D9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C9x3 : levelOK false b21_T b21_t 8 (b21_D8.map Prod.fst) ((b21_D9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I9 : LevelN false b21_T 9 b21_D9 := levelStep b21_B b21_W b21_I8 (chunks 16 b21_D9 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C9x0
  · exact b21_C9x1
  · exact b21_C9x2
  · exact b21_C9x3
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C10x0 : levelOK false b21_T b21_t 9 (b21_D9.map Prod.fst) ((b21_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C10x1 : levelOK false b21_T b21_t 9 (b21_D9.map Prod.fst) ((b21_D10.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I10 : LevelN false b21_T 10 b21_D10 := levelStep b21_B b21_W b21_I9 (chunks 16 b21_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C10x0
  · exact b21_C10x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C11x0 : levelOK false b21_T b21_t 10 (b21_D10.map Prod.fst) ((b21_D11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I11 : LevelN false b21_T 11 b21_D11 := levelStep b21_B b21_W b21_I10 (chunks 16 b21_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C11x0
  ))
theorem b21_L : LowN false b21_R b21_T 12 := lowSearch b21_B b21_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b21_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b21_T
theorem graph_proper : proper graph := (baseOK_ok b21_B).prop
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
  have b := baseOK_ok b21_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b21_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b21_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (25708833215077395309290449350701316095 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.not, [18]⟩]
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
  exact excludes b21_L k (lt_of_le_of_lt (hk.trans le) small) run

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
    exact excludes b17_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96984__k13

theorem PEqualNP.Outside.V_meta_96984__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25708833215077395309290449350701316095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25708833215077395309290449350701316095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96984__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96984__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96984__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96984__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
