import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96349__k13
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
  bif Nat.blt i 253 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 314 then (match t.seps[i-253]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 336 then (match t.kws[i-314]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-336]? with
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
      cases h1 : Nat.blt i 253
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 314
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 336
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-336]? with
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
            cases hg : t.kws[i-314]? with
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
          cases hg : t.seps[i-253]? with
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
def w5 : Nat := 0x88888888888888888888888888888888
def w6 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w7 : Nat := 0x22222222222222222222222222222222
def w8 : Nat := 0x44444444444444444444444444444444
def w9 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w10 : Nat := 0xfafafafafafafafafafafafafafafafa
def w11 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w12 : Nat := 0x50505050505050505050505050505050
def w13 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w14 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w15 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w16 : Nat := 0x55005500550055005500550055005500
def w17 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w18 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w19 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w20 : Nat := 0x55550000555500005555000055550000
def w21 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w22 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w23 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w24 : Nat := 0x30303030303030303030303030303030
def w25 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w26 : Nat := 0xffccffccffccffccffccffccffccffcc
def w27 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w28 : Nat := 0x33003300330033003300330033003300
def w29 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w30 : Nat := 0xffffccccffffccccffffccccffffcccc
def w31 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w32 : Nat := 0x33330000333300003333000033330000
def w33 : Nat := 0xf000f000f000f000f000f000f000f000
def w34 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w35 : Nat := 0xf000f000f000f000f000f000f000f0
def w36 : Nat := 0xf000f000f000f000f000f000f000f00
def w37 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w38 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w39 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w40 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w41 : Nat := 0xff000000ff000000ff000000ff000000
def w42 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w43 : Nat := 0xff000000ff000000ff000000ff00
def w44 : Nat := 0xff000000ff000000ff000000ff0000
def w45 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w46 : Nat := 0x70707070707070707070707070707070
def w47 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w48 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w49 : Nat := 0xecececececececececececececececec
def w50 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w51 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w52 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w53 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w54 : Nat := 0x55ff000055ff000055ff000055ff0000
def w55 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w56 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w57 : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w58 : Nat := 0x5500ff005500ff005500ff005500ff00
def w59 : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def w60 : Nat := 0x33332222333322223333222233332222
def w61 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w62 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w63 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w64 : Nat := 0x54545454545454545454545454545454
def w65 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w66 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w67 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w68 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w69 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w70 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w71 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w72 : Nat := 0xf030f030f030f030f030f030f030f030
def w73 : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w74 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w75 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w76 : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w77 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w78 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w79 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w80 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w81 : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w82 : Nat := 0x3300ff003300ff003300ff003300ff00
def w83 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w84 : Nat := 0x55554444555544445555444455554444
def w85 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w86 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w87 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w88 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w89 : Nat := 0xfffff000fffff000fffff000fffff000
def w90 : Nat := 0xfff00000fff00000fff00000fff0000
def w91 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w92 : Nat := 0x55505550555055505550555055505550
def w93 : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w94 : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w95 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w96 : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w97 : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w98 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w99 : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w100 : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w101 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w102 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w103 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w104 : Nat := 0x55555500555555005555550055555500
def w105 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w106 : Nat := 0x33333300333333003333330033333300
def w107 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w108 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w109 : Nat := 0x66666666666666666666666666666666
def w110 : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w111 : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w112 : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w113 : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w114 : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w115 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w116 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w117 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w118 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w119 : Nat := 0xcececececececececececececececece
def w120 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w121 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w122 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w123 : Nat := 0xeecceecceecceecceecceecceecceecc
def w124 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w125 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w126 : Nat := 0x50f050f050f050f050f050f050f050f0
def w127 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w128 : Nat := 0x33223322332233223322332233223322
def w129 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w130 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w131 : Nat := 0xbabababababababababababababababa
def w132 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w133 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w134 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w135 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w136 : Nat := 0x30f030f030f030f030f030f030f030f0
def w137 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w138 : Nat := 0x55445544554455445544554455445544
def w139 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w140 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w141 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w142 : Nat := 0x33303330333033303330333033303330
def w143 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w144 : Nat := 0xffffffff00000000ffffffff00000000
def w145 : Nat := 0xffffffffffffffff0000000000000000
def w146 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w147 : Nat := 0xffffffffccccccccffffffffcccccccc
def w148 : Nat := 0x33333333333333330000000000000000
def w149 : Nat := 0xff00ff0000000000ff00ff00
def w150 : Nat := 0xff00ff00ff00ff000000000000000000
def w151 : Nat := 0xffff0000ffff00000000000000000000
def w152 : Nat := 0xffffffffeeeeeeeeffffffffeeeeeeee
def w153 : Nat := 0xeeeeeeee00000000eeeeeeee
def w154 : Nat := 0x33333333222222223333333322222222
def w155 : Nat := 0xffffffff33003300ffffffff33003300
def w156 : Nat := 0x330033000000000033003300
def w157 : Nat := 0x33003300330033000000000000000000
def w158 : Nat := 0xccffccffccffccff0000000000000000
def w159 : Nat := 0x55555555444444445555555544444444
def w160 : Nat := 0xff00ff00cc00cc00ff00ff00cc00cc00
def w161 : Nat := 0xcc00cc00cc00cc00ff00ff00ff00ff00
def w162 : Nat := 0xff000000ff0000000000000000000000
def w163 : Nat := 0xffffff00ffffff0000000000000000
def w164 : Nat := 0xccccccccffccffccccccccccffccffcc
def w165 : Nat := 0xffccffccffccffcccccccccccccccccc
def w166 : Nat := 0xff000000ff0000ffff0000ffff0000
def w167 : Nat := 0xff000000ff00ff00ff00ff00ff00
def w168 : Nat := 0xff00ff00ee00ee00ff00ff00ee00ee00
def w169 : Nat := 0xffff0000eeee0000ffff0000eeee0000
def w170 : Nat := 0xffffffffeeeeeeee0000000000000000
def w171 : Nat := 0xffff0000ccff0000ffff0000ccff0000
def w172 : Nat := 0xffffffffccffccff0000000000000000
def w173 : Nat := 0xccff0000ccff0000ffff0000ffff0000
def w174 : Nat := 0xcccccccc00000000cccccccc00000000
def w175 : Nat := 0xff00ff0000000000ff00ff0000000000
def w176 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w177 : Nat := 0xffff000000000000ffff000000000000
def w178 : Nat := 0xffffffffffff0000ffffffffffff0000
def w179 : Nat := 0xffffffffcc00cc00ffffffffcc00cc00
def w180 : Nat := 0xffffcccc00000000ffffcccc00000000
def w181 : Nat := 0xffccffccff00ff00ffccffccff00ff00
def w182 : Nat := 0xffff0000cccc0000ffff0000cccc0000
def w183 : Nat := 0xffccffccccccccccffccffcccccccccc
def w184 : Nat := 0xcccccccccc00cc00cccccccccc00cc00
def w185 : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def w186 : Nat := 0xffff0000ff000000ffff0000ff000000
def w187 : Nat := 0xffffccccccccccccffffcccccccccccc
def w188 : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w189 : Nat := 0xcccccccccccc0000cccccccccccc0000
def w190 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w191 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w192 : Nat := 0xaa000000aa000000aa000000aa000000
def w193 : Nat := 0xaa00aa0000000000aa00aa0000000000
def w194 : Nat := 0xffffffffaa00aa00ffffffffaa00aa00
def w195 : Nat := 0xaaaa000000000000aaaa000000000000
def w196 : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w197 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w198 : Nat := 0xfffffcfcfffffcfcfffffcfcfffffcfc
def w199 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w200 : Nat := 0xfffffffffcfcfcfcfffffffffcfcfcfc
def w201 : Nat := 0xffffffffffffccccffffffffffffcccc
def w202 : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w203 : Nat := 0xfffff0f000000000fffff0f000000000
def w204 : Nat := 0xfffffffffffff0f0fffffffffffff0f0
def w205 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w206 : Nat := 0xff00ff00f000f000ff00ff00f000f000
def w207 : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w208 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w209 : Nat := 0xff00000000000000ff00000000000000
def w210 : Nat := 0xffffffffff000000ffffffffff000000
def w211 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w212 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w213 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w214 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w215 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w216 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w217 : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w218 : Nat := 0xeecceecccccccccceecceecccccccccc
def w219 : Nat := 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f0
def w220 : Nat := 0xffffaa00ffff0000ffffaa00ffff0000
def w221 : Nat := 0xeeeecccccccccccceeeecccccccccccc
def w222 : Nat := 0xfafaf0f0f0f0f0f0fafaf0f0f0f0f0f0
def w223 : Nat := 0xff00aa00ff000000ff00aa00ff000000
def w224 : Nat := 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
def w225 : Nat := 0xff00ff00fc00fc00ff00ff00fc00fc00
def w226 : Nat := 0xffff0000fcfc0000ffff0000fcfc0000
def w227 : Nat := 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888
def w228 : Nat := 0xff00ff00ff00cc00ff00ff00ff00cc00
def w229 : Nat := 0xfffff0f0fcfcf0f0fffff0f0fcfcf0f0
def w230 : Nat := 0xfffffcfcccccccccfffffcfccccccccc
def w231 : Nat := 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
def w232 : Nat := 0xff00ff00ff00f000ff00ff00ff00f000
def w233 : Nat := 0xffccccccccccccccffcccccccccccccc
def w234 : Nat := 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
def w235 : Nat := 0xaaaaaaaaaa000000aaaaaaaaaa000000
def w236 : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w237 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w238 : Nat := 0xffffffff000000000000000000000000
def w239 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w240 : Nat := 0xeeeeeeee00000000eeeeeeee00000000
def w241 : Nat := 0xeeeeeeeeeeeeeeee0000000000000000
def w242 : Nat := 0xfafa0000fafa0000fafa0000fafa0000
def w243 : Nat := 0xfafafafa00000000fafafafa00000000
def w244 : Nat := 0xfafafafafafafafa0000000000000000
def w245 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w246 : Nat := 0xffaaffaaffaaffaa0000000000000000
def w247 : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def w248 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w249 : Nat := 0xffffaaaaffffaaaa0000000000000000
def w250 : Nat := 0xeeeeeeeecccccccceeeeeeeecccccccc
def w251 : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w252 : Nat := 0xff00ff00aa00aa00ff00ff00aa00aa00
def w253 : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w254 : Nat := 0xffffffffaaaaaaaa0000000000000000
def w255 : Nat := 0xeeeeeeeeeeeeeeeecccccccccccccccc
def w256 : Nat := 0xfafafafafafafafaf0f0f0f0f0f0f0f0
def w257 : Nat := 0xffffffffaaaaaaaaffffffff00000000
def w258 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc0000
def w259 : Nat := 0xffccffccffccffcc0000000000000000
def w260 : Nat := 0xff00cc00ff00cc00ff00cc00ff00cc00
def w261 : Nat := 0xffffccccffffcccc0000000000000000
def w262 : Nat := 0xaaaaaaaa88888888aaaaaaaa88888888
def w263 : Nat := 0xffffffffffccffccffffffffffccffcc
def w264 : Nat := 0xffffffffcccccccc0000000000000000
def w265 : Nat := 0xffccccccffccccccffccccccffcccccc
def w266 : Nat := 0xffffff0000000000ffffff0000000000
def w267 : Nat := 0xffffff00ffffff000000000000000000
def w268 : Nat := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w269 : Nat := 0xffffffffff00ff000000000000000000
def w270 : Nat := 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa
def w271 : Nat := 0xffffff00ffffff00ffff0000ffff0000
def w272 : Nat := 0xffffffffff00ff00ffffffff00000000
def w273 : Nat := 0xffffffffffff00000000000000000000
def w274 : Nat := 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
def w275 : Nat := 0xffffccccffffcccccccccccccccccccc
def w276 : Nat := 0xffffff00ffffff00ff00ff00ff00ff00
def w277 : Nat := 0xffffffffffff0000ffffffff00000000
def w278 : Nat := 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa
def w279 : Nat := 0xffffffffcccccccccccccccccccccccc
def w280 : Nat := 0xee000000ee000000ee000000ee000000
def w281 : Nat := 0xffffffffee00ee00ffffffffee00ee00
def w282 : Nat := 0xee00ee00ee00ee000000000000000000
def w283 : Nat := 0xffffffffeeee0000ffffffffeeee0000
def w284 : Nat := 0xeeee0000eeee00000000000000000000
def w285 : Nat := 0xffffffffeeeeeeeeffffffff00000000
def w286 : Nat := 0xffeeeeeeffeeeeeeffeeeeeeffeeeeee
def w287 : Nat := 0xffeeffeeeeeeeeeeffeeffeeeeeeeeee
def w288 : Nat := 0xffeeffeeffeeffeeeeeeeeeeeeeeeeee
def w289 : Nat := 0xffffeeeeeeeeeeeeffffeeeeeeeeeeee
def w290 : Nat := 0xffffeeeeffffeeeeeeeeeeeeeeeeeeee
def w291 : Nat := 0xffffffffeeeeeeeeeeeeeeeeeeeeeeee
def w292 : Nat := 0xfafac8c8fafac8c8fafac8c8fafac8c8
def w293 : Nat := 0xfafafafac8c8c8c8fafafafac8c8c8c8
def w294 : Nat := 0xfa000000fa000000fa000000fa000000
def w295 : Nat := 0xfffffffffa00fa00fffffffffa00fa00
def w296 : Nat := 0xfa00fa00fa00fa000000000000000000
def w297 : Nat := 0xfffffffffafa0000fffffffffafa0000
def w298 : Nat := 0xfafa0000fafa00000000000000000000
def w299 : Nat := 0xfffffffffafafafaffffffff00000000
def w300 : Nat := 0xfafafafafafa0000fafafafafafa0000
def w301 : Nat := 0xeecc0000eecc0000eecc0000eecc0000
def w302 : Nat := 0xffffffffeecceeccffffffffeecceecc
def w303 : Nat := 0xffffeeccffffeeccffffeeccffffeecc
def w304 : Nat := 0xeecceecc00000000eecceecc00000000
def w305 : Nat := 0xffff0000aa000000ffff0000aa000000
def w306 : Nat := 0xffffffffffffaa00ffffffffffffaa00
def w307 : Nat := 0xffffaa00aa00aa00ffffaa00aa00aa00
def w308 : Nat := 0xffaacc88ffaacc88ffaacc88ffaacc88
def w309 : Nat := 0xffaaffaacc88cc88ffaaffaacc88cc88
def w310 : Nat := 0xffeeccccffeeccccffeeccccffeecccc
def w311 : Nat := 0xffffffffffaa0000ffffffffffaa0000
def w312 : Nat := 0xffaa0000ffaa00000000000000000000
def w313 : Nat := 0xffeeffeeffeeffeecccccccccccccccc
def w314 : Nat := 0xffffffffffaaffaaffffffff00000000
def w315 : Nat := 0xffffffaaffffffaaffff0000ffff0000
def w316 : Nat := 0xffaaffaa000000000000000000000000
def w317 : Nat := 0xffaaffaaffaa0000ffaaffaaffaa0000
def w318 : Nat := 0xffffffffeeeeccccffffffffeeeecccc
def w319 : Nat := 0xff00aa00ff00aa000000000000000000
def w320 : Nat := 0xff000000aa000000ff000000aa000000
def w321 : Nat := 0xffffffffffaaaaaaffffffffffaaaaaa
def w322 : Nat := 0xffccffcceecceeccffccffcceecceecc
def w323 : Nat := 0xff00ff00aa00aa000000000000000000
def w324 : Nat := 0xffffffffffaaffaaffffffffaaaaaaaa
def w325 : Nat := 0xffffcccceeeeccccffffcccceeeecccc
def w326 : Nat := 0xffff0000aaaa00000000000000000000
def w327 : Nat := 0xffffffffffffaaaaffffffffaaaaaaaa
def w328 : Nat := 0xffffffffeeeeeeeecccccccccccccccc
def w329 : Nat := 0xeeee0000eeee0000cccc0000cccc0000
def w330 : Nat := 0xffffffffeeeeeeeeffffffffcccccccc
def w331 : Nat := 0xffff0000aaaa0000ffff000000000000
def w332 : Nat := 0xffffffffffffaaaaffffffffffff0000
def w333 : Nat := 0xffffffffffcc0000ffffffffffcc0000
def w334 : Nat := 0xffcc0000ffcc00000000000000000000
def w335 : Nat := 0xffffffffffccffccffffffff00000000
def w336 : Nat := 0xffaaeeaaffaaeeaaffaaeeaaffaaeeaa
def w337 : Nat := 0xff00cc00ff00cc000000000000000000
def w338 : Nat := 0xffffeeeeffffeeeeaaaaaaaaaaaaaaaa
def w339 : Nat := 0xff000000cc000000ff000000cc000000
def w340 : Nat := 0xffffffffffccccccffffffffffcccccc
def w341 : Nat := 0xffaaffaaeeaaeeaaffaaffaaeeaaeeaa
def w342 : Nat := 0xff00ff00cc00cc000000000000000000
def w343 : Nat := 0xffffffffffccffccffffffffcccccccc
def w344 : Nat := 0xffffaaaaeeeeaaaaffffaaaaeeeeaaaa
def w345 : Nat := 0xffff0000cccc00000000000000000000
def w346 : Nat := 0xffffffffffffccccffffffffcccccccc
def w347 : Nat := 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaa
def w348 : Nat := 0xffaaaaaaffaaaaaa0000000000000000
def w349 : Nat := 0xffccccccffcccccc0000000000000000
def w350 : Nat := 0xffffffffff0000000000000000000000
def w351 : Nat := 0xfff0f0f0fff0f0f0f0f0f0f0f0f0f0f0
def w352 : Nat := 0xffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
def w353 : Nat := 0xffccccccffcccccccccccccccccccccc
def w354 : Nat := 0xffffffffff000000ffffffff00000000
def w355 : Nat := 0xffffccccffccccccffffccccffcccccc
def w356 : Nat := 0xffff0000ff0000000000000000000000
def w357 : Nat := 0xffffffffffccffcccccccccccccccccc
def w358 : Nat := 0xffaa0000ffaa0000aaaa0000aaaa0000
def w359 : Nat := 0xffcc0000ffcc0000cccc0000cccc0000
def w360 : Nat := 0xffff0000ff000000ffff000000000000
def w361 : Nat := 0xff00ff00ff0000000000000000000000
def w362 : Nat := 0xff00aa00aa00aa00ff00aa00aa00aa00
def w363 : Nat := 0xff00cc00cc00cc00ff00cc00cc00cc00
def w364 : Nat := 0xaaaa888888888888aaaa888888888888
def w365 : Nat := 0xffffffccffccffccffffffccffccffcc
def w366 : Nat := 0xffaaffaaffaaaaaaffaaffaaffaaaaaa
def w367 : Nat := 0xffffffffffffaaaaaaaaaaaaaaaaaaaa
def w368 : Nat := 0xaaaaaaaaaaaa00000000000000000000
def w369 : Nat := 0xffffffffffffff00ff00ff00ff00ff00
def w370 : Nat := 0xff00aa00ff00aa00aa00aa00aa00aa00
def w371 : Nat := 0xff00cc00ff00cc00cc00cc00cc00cc00
def w372 : Nat := 0xff00ff00ff000000ff00ff0000000000
def w373 : Nat := 0xff00ff00aa00aa00aa00aa00aa00aa00
def w374 : Nat := 0xff00ff00cc00cc00cc00cc00cc00cc00
def w375 : Nat := 0xffffffffee000000ffffffffee000000
def w376 : Nat := 0xffffffffeeee00000000000000000000
def w377 : Nat := 0xffffffffeeee0000ffffffff00000000
def w378 : Nat := 0xffff0000eeee0000ffff000000000000
def w379 : Nat := 0xffeeffeeeeeeeeee0000000000000000
def w380 : Nat := 0xff00ff00ee00ee00ee00ee00ee00ee00
def w381 : Nat := 0xfffaff00fffaff00fafa0000fafa0000
def w382 : Nat := 0xfafac8c8c8c8c8c8fafac8c8c8c8c8c8
def w383 : Nat := 0xffffffffeecc0000ffffffffeecc0000
def w384 : Nat := 0xffffeeccffff0000ffffeeccffff0000
def w385 : Nat := 0xffffeecceecceeccffffeecceecceecc
def w386 : Nat := 0xffffcccceeccccccffffcccceecccccc
def w387 : Nat := 0xff00ff00ff00aa00ff00ff00ff00aa00
def w388 : Nat := 0xffffffffffffaa000000000000000000
def w389 : Nat := 0xffffffffffffaa00aa00aa00aa00aa00
def w390 : Nat := 0xffffffffffaa00000000000000000000
def w391 : Nat := 0xffff0000ffaa0000ffff000000000000
def w392 : Nat := 0xfffaf0f0fffaf0f0f0f0f0f0f0f0f0f0
def w393 : Nat := 0xffffffaa00000000ffff000000000000
def w394 : Nat := 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa
def w395 : Nat := 0xfffafffaf0f0f0f0f0f0f0f0f0f0f0f0
def w396 : Nat := 0xffaaffaaffaa00000000000000000000
def w397 : Nat := 0xffffffffeeeecccc0000000000000000
def w398 : Nat := 0xffcccccceeccccccffcccccceecccccc
def w399 : Nat := 0xffffffffffaaaaaa0000000000000000
def w400 : Nat := 0xffccffcceecceecccccccccccccccccc
def w401 : Nat := 0xffff0000ffaa0000ffff0000aaaa0000
def w402 : Nat := 0xffffcccceeeecccccccccccccccccccc
def w403 : Nat := 0xff00ff00ff00aa00ff00ff00aa00aa00
def w404 : Nat := 0xffffffffeeee0000ffffffffcccc0000
def w405 : Nat := 0xffff0000eeee0000ffff0000cccc0000
def w406 : Nat := 0xffffcccceeeeccccffffcccccccccccc
def w407 : Nat := 0xffffffffffffaaaa0000000000000000
def w408 : Nat := 0xffaaffaaeeaaeeaa0000000000000000
def w409 : Nat := 0xff00ff00ee00ee00aa00aa00aa00aa00
def w410 : Nat := 0xffcceecceecceeccffcceecceecceecc
def w411 : Nat := 0xfafaf8f8f8f8f8f8fafaf8f8f8f8f8f8
def w412 : Nat := 0xffaaff88ff88ff88ffaaff88ff88ff88
def w413 : Nat := 0xffaaffaaffaaaaaa0000000000000000
def w414 : Nat := 0xff00ff00ff00aa00aa00aa00aa00aa00
def w415 : Nat := 0xfafafafafafaf0f0f0f0f0f0f0f0f0f0
def w416 : Nat := 0xffffffffaaaa0000ffffffff00000000
def w417 : Nat := 0xfff0fff0fff0f0f0f0f0f0f0f0f0f0f0
def w418 : Nat := 0xffccffcceecceecceecceecceecceecc
def b0_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(11,10),(21,20),(11,9),(18,16),(12,8),(13,9),(11,3),(12,4),(18,2),(19,3),(14,10),(22,20),(21,5),(21,17),(26,10),(28,20),(19,17),(13,5),(14,6),(28,24),(22,6),(26,24),(12,10),(11,25),(11,7),(12,20),(18,25),(12,7),(12,25)],[],[[]])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_P : List Nat := [253,254,255,259,256,257,260,266,336,261,268,264,258,263,265,262,269,267,270,272,271,274,273,275,278,276,277,280,279,281]
noncomputable def b0_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x1041a2a1b1906181a1f19047618190351a1f1903547190361e1c190121a2819012471901261d190123519)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D5 : List StD := ([
([w5,w0,w1,w2,w3,w4],0x1041b0618047051a1f047061e01a28047061d0521901a2804706190301),
([w0,w1,w6,w2,w3,w4],0x1041b061804701a19047061d032903290361e05011a2801470161d0201319),
([w7,w0,w1,w2,w3,w4],0x1041b0618047051a1f047061e011a2801470161d0151901a1f042b061d0302),
([w8,w0,w1,w2,w3,w4],0x1041b0618047032903290361e01a28047061d0321901a28042d061e0501),
([w9,w0,w1,w2,w3,w4],0x1041b062c047035035031c011a28014701619013501a1f042b01d031902),
([w0,w1,w2,w10,w3,w4],0x1041b01a28041901d1804706035035035031c01a280470101d219035),
([w11,w0,w1,w2,w3,w4],0x1041b062c047035035031c01a280470621903501a2804701d03501),
([w12,w0,w1,w2,w3,w4],0x1041b01d18047035035031c011a280147011d19013501a2f04706031c02),
([w13,w0,w1,w2,w3,w4],0x1071b06180618035035031c01a2807219061d03501a1904061d03501),
([w0,w1,w2,w3,w14,w4],0x101a28041a2a0706180619042b035035035031c011a2802014190161d0135),
([w15,w0,w1,w2,w3,w4],0x1071b06180618035035031c011a28017190161d013501a28040618032902),
([w16,w0,w1,w2,w3,w4],0x1041a2a0618042b035035031c01a2804219061d03501a2a07061d032e01),
([w17,w0,w1,w2,w3,w4],0x1041b0618047035035031c011a1901470161d013502804190618032902),
([w0,w1,w2,w3,w4,w18],0x101a047041b061d06180470319035035031c01028219047061d035),
([w19,w0,w1,w2,w3,w4],0x1041b0618047035035031c01a219047061d035028047061d03501),
([w20,w0,w1,w2,w3,w4],0x1041b0618047035035031c01281901470161d013501a041b062c03502),
([w0,w21,w1,w2,w3,w4],0x1041b06180470350350363801a2f042d01e01c0120120120120119),
([w0,w1,w2,w22,w3,w4],0x1041b01a19041901e1a1f0470601a1f0470301e1c380120120119012012),
([w23,w0,w1,w2,w3,w4],0x1041b061804701a1f047061c1901201201201201a1f04701e03012),
([w24,w0,w1,w2,w3,w4],0x1041b01e1a1f047035035031e1901201201201201a1f0470601c012),
([w0,w25,w1,w2,w3,w4],0x1071b06180618051a1f07519061e01a2a04061e03012012012012012),
([w0,w1,w2,w3,w26,w4],0x101a1f041a2a0706180618042d032e05034190361e012012012012012),
([w27,w0,w1,w2,w3,w4],0x1071b06180618032e037190361e01201201201201a1f040619050119),
([w28,w0,w1,w2,w3,w4],0x1041a2a0618042d051a1f04519061e01201201201201a1907061e030119),
([w0,w29,w1,w2,w3,w4],0x1041b0618047031f3a03470361e01a04190619050120120120120119),
([w0,w1,w2,w3,w4,w30],0x101f047041b061e061804703051a3a047061e0119012012012012),
([w31,w0,w1,w2,w3,w4],0x1041b0618047051f19047061e01201201201201a047061e03012),
([w32,w0,w1,w2,w3,w4],0x1041b0618047031a1903470361e01201201201201f041b061805012),
([w0,w1,w33,w2,w3,w4],0x1041a2a01a1f04183b01a190706035035031c03190120120120119012),
([w0,w1,w2,w3,w34,w4],0x101a1f071b04062c0180673b035035035031c0120119012012012),
([w35,w0,w1,w2,w3,w4],0x1041a2a062c04619035035031c01201201201201a1f07018031c012),
([w36,w0,w1,w2,w3,w4],0x1071b01a1f071819035035031c01201201201201a2a0406035012),
([w0,w1,w37,w2,w3,w4],0x1041b061a1904701f041b018035035031c031c012012012012012),
([w0,w1,w2,w3,w4,w38],0x101a047041b060181f19047035035035031c012012012012012),
([w39,w0,w1,w2,w3,w4],0x1041b01a1819047035035031c01201201201201f0470603190119),
([w40,w0,w1,w2,w3,w4],0x1041b061f19047035035031c01201201201201a04190180350119),
([w0,w1,w2,w41,w3,w4],0x1041a3902a01b0618047062c035035032e031c0120120119012012),
([w0,w1,w2,w3,w4,w42],0x101a0402a1b390619061806180319035035031c0119012012012012),
([w43,w0,w1,w2,w3,w4],0x101a1b1906180618035035031c01201201201202a040618035012),
([w44,w0,w1,w2,w3,w4],0x1042a190618047035035031c01201201201201a01b0618035012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D4 : List StD := ([
([w0,w1,w45,w3,w4],0x1041b061804618051a1f047033801a280470161d05219),
([w46,w0,w1,w3,w4],0x1041b0350350120120120618047031c012),
([w5,w6,w2,w3,w4],0x1041b0618047051a19047061d0129012901619019),
([w0,w1,w47,w2,w3],0x1047041a2a061803290361e032901470161d011a2801319),
([w48,w0,w1,w2,w3],0x1047035031c012012012047061d035012),
([w7,w8,w2,w3,w4],0x1041b0618047015015011c03290329032019),
([w0,w49,w2,w3,w4],0x1041b062c047035035031c011a280147016190135),
([w50,w0,w2,w3,w4],0x1041b0618047012012012035035031c012),
([w9,w1,w10,w3,w4],0x1041b012c0141903503501601d2042b019031d19),
([w0,w1,w2,w51,w4],0x1041b01d18047035035031c01a28014701d219035),
([w52,w0,w1,w2,w4],0x10618035031c012012012041b0470329012),
([w11,w12,w1,w3,w4],0x1041b035035062047031c01180118011d019),
([w0,w1,w2,w3,w53],0x10439061d0618031a1f035031c011a2807219061d035),
([w54,w0,w1,w2,w3],0x1047035031c012012012041b0618035012),
([w13,w1,w2,w14,w4],0x1072061806719035035031c011a19019012b012b),
([w0,w1,w55,w3,w4],0x1041a2a0618042b0350350361e011a28014190161d0135),
([w56,w0,w1,w3,w4],0x1041b0350350120120120618047035012),
([w15,w16,w1,w2,w4],0x10618035031c011b017017042042b0329019),
([w0,w1,w2,w57,w4],0x1041b0618047035035031c011a1901470161d0135),
([w58,w0,w1,w2,w4],0x10618035031c012012012041b047035012),
([w17,w1,w2,w3,w18],0x1011a012f04701319035031c01904281906180329),
([w0,w59,w2,w3,w4],0x1041b0618047035035031c028219047061d0135),
([w60,w0,w2,w3,w4],0x1041b0618047012012012035035031c012),
([w19,w20,w1,w2,w3],0x1047035031c041b062c0350128011f011f019),
([w1,w61,w2,w3,w4],0x1041b061804701201201203503503638012),
([w62,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w63,w1,w2,w3,w4],0x1041b062c047051a1f047061e012012012012),
([w64,w1,w2,w3,w4],0x1041b01d1804703290329031c012012012012),
([w0,w1,w2,w65,w4],0x1041b01e18047051a1f034701e18012012012012),
([w66,w0,w1,w2,w4],0x1062c031c031c012012012041b047031c012),
([w0,w1,w2,w67,w3],0x1041b047061a1f031c031c031c012012012012),
([w68,w0,w1,w2,w3],0x104704701e18012012012041b061e1a0351a012),
([w23,w24,w0,w3,w4],0x1041b0120120618047012035035012038),
([w0,w25,w2,w26,w4],0x107506180618032e019032d012012012012),
([w69,w1,w2,w3,w4],0x1041b0618047032903290361e012012012012),
([w70,w1,w2,w3,w4],0x1071b06180618035035031c012012012012),
([w0,w1,w71,w3,w4],0x1071b06180467031c031c031c012012012012),
([w0,w1,w72,w3,w4],0x1041b06180470350350361e012012012012),
([w27,w28,w0,w2,w4],0x10618012012032e0370137045042d0142d019),
([w73,w1,w2,w3,w4],0x1041a2a0618042b035035031c012012012012),
([w74,w1,w2,w3,w4],0x1041b0618047051a1f047061e012012012012),
([w0,w1,w2,w3,w75],0x1041b061e042d0351a041b061e012012012012),
([w0,w1,w76,w2,w3],0x1047041a2a0618035031c035012012012012),
([w1,w77,w2,w3,w4],0x1041b0618047012012012032903290361e012),
([w78,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w0,w1,w79,w3,w4],0x1041b0618047031c031c031c012012012012),
([w80,w0,w1,w3,w4],0x1041b03503501201201206180470361e012),
([w0,w1,w2,w81,w4],0x1041b0618047032e03470361e012012012012),
([w82,w0,w1,w2,w4],0x10618035031c012012012041b047035012),
([w83,w1,w2,w3,w4],0x1041b0618047051a3a047061e012012012012),
([w84,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w31,w32,w0,w2,w3],0x1047012012041b0618012031a032f01203a),
([w1,w2,w85,w3,w4],0x1041a2a01201201d18042b012035035012031c),
([w86,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w0,w2,w87,w3,w4],0x1041a2a03503501e18042d031c012012012012),
([w88,w0,w2,w3,w4],0x1041b0618047012012012035035031c012),
([w0,w1,w2,w3,w89],0x1041b061a18041b035035031c012012012012),
([w90,w0,w1,w2,w3],0x1047035031c012012012041a2a0618035012),
([w91,w1,w2,w3,w4],0x1071b062c0673b035035031c012012012012),
([w92,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w35,w36,w0,w1,w4],0x1035012012042c0350120718031c01203b),
([w0,w1,w37,w3,w38],0x1047019041b035035031c012012012012),
([w93,w1,w2,w3,w4],0x1041b01d18047035035031c012012012012),
([w94,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w0,w95,w2,w3,w4],0x1041b01e18047035035031c012012012012),
([w0,w96,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w39,w40,w0,w1,w3],0x1035012012041a2a035011a280470361e0161d019),
([w97,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w98,w1,w2,w3,w4],0x1041b062c047035035031c012012012012),
([w0,w1,w2,w99,w4],0x1041b062c047035031c031c012012012012),
([w0,w1,w100,w2,w4],0x10618041b047035031c035012012012012),
([w1,w2,w3,w101,w4],0x1012041a390120618012047035012035031c),
([w102,w1,w2,w3,w4],0x1041b0618047035035031c012012012012),
([w103,w1,w2,w3,w4],0x1071b06180618035035031c012012012012),
([w104,w1,w2,w3,w4],0x1041b0618042b035035031c012012012012),
([w0,w105,w2,w3,w4],0x1071b06180618035035031c012012012012),
([w106,w0,w2,w3,w4],0x1041b0618042d012012012035035031c012),
([w0,w1,w107,w3,w4],0x1041b0618041b035035031c012012012012),
([w108,w0,w1,w3,w4],0x1071b03503501201201206180467031c012),
([w43,w44,w0,w1,w2],0x1031c0120120618035012047035012039)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D3 : List StD := ([
([w6,w45,w3,w4],0x1041b01290129051a19047016),
([w109,w2,w3,w4],0x1041b0618047015015012),
([w5,w47,w2,w3],0x1047043d06180129016190129),
([w49,w10,w3,w4],0x1041b012c01419035035016),
([w110,w1,w3,w4],0x1041b035035012012016),
([w9,w1,w51,w4],0x1012c03501601d2012b031d19),
([w1,w2,w14,w53],0x1011a012b06719012b035031c),
([w111,w1,w2,w4],0x10618035031c012017017),
([w13,w1,w55,w4],0x1062035033c011a19012b012b),
([w1,w2,w57,w18],0x1011a012f04701319035031c),
([w112,w1,w2,w3],0x1047035031c011a012012),
([w17,w59,w2,w3],0x1047015011c04281906180129),
([w113,w0,w2,w4],0x10618012012035037013c),
([w114,w0,w1,w3],0x1035012012047035013e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D2 : List StD := ([
([w47,w45,w3],0x10129043d0129),
([w49,w51,w4],0x1012c035016),
([w1,w55,w53],0x1012b012b033c),
([w59,w2,w57],0x1047015011c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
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
set_option maxHeartbeats 0 in
theorem b0_C4x1 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x2 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x3 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x4 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 16 b0_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  · exact b0_C4x2
  · exact b0_C4x3
  · exact b0_C4x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C5x0 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C5x1 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C5x2 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 16 b0_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  · exact b0_C5x1
  · exact b0_C5x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C6x0 : levelOK true b0_T b0_t 5 (b0_D5.map Prod.fst) ((b0_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I6 : LevelN true b0_T 6 b0_D6 := levelStep b0_B b0_W b0_I5 (chunks 16 b0_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C6x0
  ))
theorem b0_L : LowN true b0_R b0_T 7 := lowSearch b0_B b0_I6 (by decide +kernel)
def b1_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[(7,6),(9,8),(7,5),(10,8),(7,3),(12,8),(9,1),(10,2),(12,4),(11,3),(13,5),(10,3),(14,6),(9,3),(9,5)],[],[[]])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_P : List Nat := [253,254,255,256,257,258,259,260,336,261,262,263,265,264,266,267]
noncomputable def b1_D5 : List StD := ([
([w0,w1,w2,w3],0x105671a190347181903456190127181901256190123419)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
noncomputable def b1_D4 : List StD := ([
([w5,w0,w1,w2,w3],0x105607180560271805602419071b0560301),
([w0,w1,w6,w2,w3],0x1056071a056037180356040171801560201319),
([w7,w0,w1,w2,w3],0x1056071805601718015601419071805190302),
([w8,w0,w1,w2,w3],0x10560371803560271805603219071805190401),
([w9,w0,w1,w2,w3],0x1071a0340340271802619034071c0503401),
([w0,w1,w2,w10,w3],0x107180571a060340340340171802015190134),
([w11,w0,w1,w2,w3],0x1071a03403401718016190134071805031902),
([w12,w0,w1,w2,w3],0x10571a0340340271805219034071a06031901),
([w13,w0,w1,w2,w3],0x105603403401181e01560134070519031902),
([w0,w1,w2,w3,w14],0x101805190560319034034010271e056034),
([w15,w0,w1,w2,w3],0x10560340340218190560340705603401),
([w16,w0,w1,w2,w3],0x1056034034017190156013401805603402),
([w0,w21,w1,w2,w3],0x1071a071804619071d0503012012012012),
([w0,w1,w2,w22,w3],0x107180571a06037180403519012012012012),
([w23,w0,w1,w2,w3],0x1071a0371803619012012012071805040119),
([w24,w0,w1,w2,w3],0x10571a071805419012012012071a06030119),
([w0,w25,w1,w2,w3],0x10560371f03560180519040120120120119),
([w0,w1,w2,w3,w26],0x10705190560304181f0560119012012012),
([w27,w0,w1,w2,w3],0x10560741905601201201201805603012),
([w28,w0,w1,w2,w3],0x105603181903560120120120705604012),
([w0,w1,w33,w2,w3],0x10572801a0603403403190120120119012),
([w0,w1,w2,w3,w34],0x10705061a2803190340340119012012012),
([w35,w0,w1,w2,w3],0x10761903403401201201201a05034012),
([w36,w0,w1,w2,w3],0x1051a190340340120120120706034012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
noncomputable def b1_D3 : List StD := ([
([w5,w6,w2,w3],0x10560271a0560171b0156019),
([w0,w1,w115,w3],0x10560340340171801560134),
([w0,w1,w116,w3],0x105607180354012012012),
([w7,w8,w2,w3],0x1056014014032032019),
([w0,w1,w117,w3],0x1056037180356012012012),
([w0,w118,w1,w3],0x1034056034027180340152),
([w9,w1,w10,w3],0x1027180340340171c0190134),
([w0,w119,w2,w3],0x10560340340171801560134),
([w0,w120,w2,w3],0x1071a034034012012012),
([w11,w12,w1,w3],0x10340160160520352019),
([w0,w121,w2,w3],0x10571a034034012012012),
([w122,w0,w2,w3],0x1056027180560340340132),
([w0,w123,w2,w3],0x105603403401181b01560134),
([w124,w0,w2,w3],0x1056012012034034012),
([w0,w1,w125,w3],0x105603403401181c01560134),
([w126,w0,w1,w3],0x1034012012056034012),
([w0,w127,w2,w3],0x10560340340271a0560132),
([w128,w0,w2,w3],0x1056012012034034012),
([w0,w1,w55,w3],0x1056034034027180152034),
([w56,w0,w1,w3],0x1034012012056034012),
([w15,w16,w1,w2],0x103405603401701701e),
([w0,w21,w22,w3],0x107180371d019012012012),
([w129,w1,w2,w3],0x1056037180356012012012),
([w130,w1,w2,w3],0x1071a034034012012012),
([w23,w24,w0,w3],0x101203601360540154019),
([w131,w1,w2,w3],0x10571a034034012012012),
([w132,w1,w2,w3],0x10560718056012012012),
([w1,w133,w2,w3],0x10560120120371b0356012),
([w134,w1,w2,w3],0x1056034034012012012),
([w0,w1,w135,w3],0x10560371d0356012012012),
([w136,w0,w1,w3],0x1034012012056034012),
([w137,w1,w2,w3],0x105604181a056012012012),
([w138,w1,w2,w3],0x1056034034012012012),
([w0,w1,w139,w3],0x105607180354012012012),
([w140,w0,w1,w3],0x1034012012056034012),
([w27,w28,w0,w2],0x1012056012031801201f),
([w1,w2,w85,w3],0x10120571c012034012034),
([w86,w1,w2,w3],0x1056034034012012012),
([w0,w2,w87,w3],0x10340571d034012012012),
([w88,w0,w2,w3],0x1056012012034034012),
([w91,w1,w2,w3],0x10181a034034012012012),
([w92,w1,w2,w3],0x1056034034012012012),
([w0,w141,w2,w3],0x1071a034034012012012),
([w142,w0,w2,w3],0x1056012012034034012),
([w35,w36,w0,w1],0x1012034012034012028)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
noncomputable def b1_D2 : List StD := ([
([w109,w2,w3],0x1056012012),
([w110,w1,w3],0x1034012012),
([w143,w0,w3],0x10120340134)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
def b1_D1 : List StD := []
theorem b1_I1 : LevelN true b1_T 1 b1_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C2x0 : levelOK true b1_T b1_t 1 (b1_D1.map Prod.fst) ((b1_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := levelStep b1_B b1_W b1_I1 (chunks 16 b1_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C3x0 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C3x1 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C3x2 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 16 b1_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  · exact b1_C3x1
  · exact b1_C3x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C4x0 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C4x1 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 16 b1_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  · exact b1_C4x1
  ))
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
def b2_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xf0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xf0f0f0f,6,[0, 1, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],[[]])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_P : List Nat := [0]
noncomputable def b2_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
def b2_D5 : List StD := []
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := by intro s h; cases h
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
def b3_T : Nat := 0xfefafc00fefafc00fefafc00fefafc00
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[(10,8),(11,9),(12,8),(13,9),(10,2),(11,3),(17,16),(17,1),(20,4),(22,18),(12,4),(26,24),(26,18)],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_P : List Nat := [253,257,255,262,263,254,256,258,259,260,261,264,265]
noncomputable def b3_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x1021d034025011c012501340191a1b0218037016)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P 900 p.2 [])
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
def b4_T : Nat := 0xffc08080ffc08080ffc08080ffc08080
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,6,22)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[(7,6),(7,5),(22,20),(7,3),(22,18),(15,14),(22,6),(25,9),(15,13),(15,11)],[],[[]])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_P : List Nat := [253,254,255,259,260,256,258,261,257,336,262]
noncomputable def b4_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10450619061b02302180261a0145017016190123)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D3 : List StD := ([
([w0,w21,w3,w4],0x1045023021801450170123)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
def b4_D2 : List StD := []
theorem b4_I2 : LevelN true b4_T 2 b4_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C3x0 : levelOK true b4_T b4_t 2 (b4_D2.map Prod.fst) ((b4_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := levelStep b4_B b4_W b4_I2 (chunks 16 b4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C4x0 : levelOK true b4_T b4_t 3 (b4_D3.map Prod.fst) ((b4_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 16 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
theorem b4_L : LowN true b4_R b4_T 5 := lowSearch b4_B b4_I4 (by decide +kernel)
def b5_T : Nat := 0xffccf080ffccf080ffccf080ffccf080
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(7,6),(7,5),(18,16),(7,3),(12,8),(12,4),(13,5),(18,2),(19,3),(14,6),(22,6),(24,16)],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_P : List Nat := [253,254,255,256,258,257,260,259,261,262,263,264]
noncomputable def b5_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x1051c0471b0460230251a023017190151801460123)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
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
theorem b5_L : LowN true b5_R b5_T 5 := lowSearch b5_B b5_I4 (by decide +kernel)
def b6_T : Nat := 0xfff08800fff08800fff08800fff08800
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[(11,10),(11,9),(15,14),(11,3),(24,16),(20,4),(21,5),(15,13),(22,6),(15,7),(24,8),(23,7)],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_P : List Nat := [253,256,257,258,254,255,262,263,264,336,259,260,261]
noncomputable def b6_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x102304180270541d0523051c0141b01230160151a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D3 : List StD := ([
([w5,w2,w3,w4],0x10230418027014190123016)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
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
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xfff88000fff88000fff88000fff88000
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,3,19)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b7_B b1_B b1_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],[[]])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_P : List Nat := [0]
noncomputable def b7_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
def b7_D5 : List StD := []
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := by intro s h; cases h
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
def b8_T : Nat := 0xfffaffc8eeeaeac8fafaeac8eac8eac8
def b8_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,17,81)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0x55005500550055005500550055005500,7,[4, 1, 5, 6, 2]) := mkSlice (w:=8) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S1 : SliceN true b8_R b8_T (0x55555555555555550000000000000000,7,[4, 1, 5, 3, 2]) := mkSlice (w:=64) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S2 : SliceN true b8_R b8_T (0x30303030303030303030303030303030,7,[6, 0, 5, 4, 3]) := mkSlice (w:=4) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S3 : SliceN true b8_R b8_T (0x33330000333300003333000033330000,7,[3, 6, 2, 5, 0]) := mkSlice (w:=16) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S4 : SliceN true b8_R b8_T (0x33333333000000003333333300000000,5,[2, 6, 0, 3, 4]) := mkSlice (w:=32) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S5 : SliceN true b8_R b8_T (0x3333333333333333,5,[2, 4, 5, 3, 0]) := mkSlice (w:=0) b8_B b4_B b4_L (by decide +kernel)
theorem b8_S6 : SliceN true b8_R b8_T (0x33333333333333330000000000000000,5,[2, 4, 5, 3, 0]) := mkSlice (w:=64) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S7 : SliceN true b8_R b8_T (0xf0f00000f0f00000f0f00000f0f,5,[5, 6, 1, 3, 0]) := mkSlice (w:=0) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S8 : SliceN true b8_R b8_T (0xf0f0f0f000000000f0f0f0f,7,[4, 6, 1, 3, 0]) := mkSlice (w:=0) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S9 : SliceN true b8_R b8_T (0xf0f0f0f0f0f0f0f0000000000000000,7,[1, 4, 5, 3, 0]) := mkSlice (w:=64) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S10 : SliceN true b8_R b8_T (0xff00ff0000000000ff00ff,5,[4, 6, 2, 0, 1]) := mkSlice (w:=0) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S11 : SliceN true b8_R b8_T (0xff00ff00ff00ff0000000000000000,5,[5, 2, 4, 0, 1]) := mkSlice (w:=64) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S12 : SliceN true b8_R b8_T (0xffff000000000000ffff0000,7,[3, 6, 2, 1, 0]) := mkSlice (w:=16) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S13 : SliceN true b8_R b8_T (0xffff0000ffff0000000000000000,5,[2, 5, 0, 3, 1]) := mkSlice (w:=64) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S14 : SliceN true b8_R b8_T (0xffffffff0000000000000000,7,[3, 4, 2, 1, 0]) := mkSlice (w:=64) b8_B b2_B b2_L (by decide +kernel)
def b8_Z : List SliceD := [(0x55005500550055005500550055005500,7,[4, 1, 5, 6, 2]),(0x55555555555555550000000000000000,7,[4, 1, 5, 3, 2]),(0x30303030303030303030303030303030,7,[6, 0, 5, 4, 3]),(0x33330000333300003333000033330000,7,[3, 6, 2, 5, 0]),(0x33333333000000003333333300000000,5,[2, 6, 0, 3, 4]),(0x3333333333333333,5,[2, 4, 5, 3, 0]),(0x33333333333333330000000000000000,5,[2, 4, 5, 3, 0]),(0xf0f00000f0f00000f0f00000f0f,5,[5, 6, 1, 3, 0]),(0xf0f0f0f000000000f0f0f0f,7,[4, 6, 1, 3, 0]),(0xf0f0f0f0f0f0f0f0000000000000000,7,[1, 4, 5, 3, 0]),(0xff00ff0000000000ff00ff,5,[4, 6, 2, 0, 1]),(0xff00ff00ff00ff0000000000000000,5,[5, 2, 4, 0, 1]),(0xffff000000000000ffff0000,7,[3, 6, 2, 1, 0]),(0xffff0000ffff0000000000000000,5,[2, 5, 0, 3, 1]),(0xffffffff0000000000000000,7,[3, 4, 2, 1, 0])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,b8_S3,b8_S4,b8_S5,b8_S6,b8_S7,b8_S8,b8_S9,b8_S10,b8_S11,b8_S12,b8_S13,b8_S14,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(8,[]),(3,[]),(1,[]),(12,[]),(14,[]),(8,[(1,2,4)]),(12,[(1,2,4)]),(3,[(2,2,4)]),(7,[]),(4,[]),(10,[]),(11,[]),(14,[(2,0,3)]),(0,[(1,1,2)]),(5,[]),(6,[]),(2,[(0,3,4)]),(9,[]),(3,[(0,0,1)]),(0,[(0,0,3)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(3,1,3)]),(0,[(0,1,3)]),(2,[(3,1,2)]),(8,[(2,2,4)]),(2,[(0,2,4)]),(8,[(0,2,3)]),(0,[(3,0,3)]),(0,[(1,1,3)]),(14,[(1,0,3)]),(13,[]),(0,[(2,0,3)]),(3,[(2,0,1)]),(2,[(1,1,2),(0,4,5)]),(2,[(1,1,2),(0,3,5)]),(2,[(1,1,2),(0,0,5)]),(1,[(1,1,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(0,3,5)]),(0,[(3,1,3),(2,0,5)])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[(3,2),(9,8),(3,1),(13,12),(9,1),(90,82),(19,18),(49,33),(35,34),(49,17),(67,66),(81,17),(6,4),(6,2),(19,17),(90,74),(35,33),(106,74),(90,26),(13,5),(22,18),(38,34),(70,66),(41,33),(104,40),(11,10),(7,5),(52,48),(104,96),(52,36),(52,20),(29,28),(45,44),(77,76),(90,88),(53,37),(85,21),(81,65),(60,56),(60,44),(60,28),(67,65),(106,98),(38,36),(46,44),(116,112),(104,72),(14,10),(116,84),(78,74),(25,17),(81,80),(104,74),(99,97),(73,65),(106,42),(89,88),(120,88),(14,12),(45,37),(78,76)],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_P : List Nat := [253,255,266,11,0,260,257,12,16,15,20,1,262,2,3,4,13,254,264,269,10,6,265,5,290,22,258,336,267,21,261,274,26,276,277,271,259,263,273,256,270,19,24,282,299,7,268,287,300,294,303,283,275,14,17,280,23,28,278,33,36,286,39,35,25,30,279,307,311,38,40,292,27,37,293,42,29,32,43,289,31,44,285,281,41,34,296,304,284,313,297,272,302,301,298,291,305,306,308,295,309,310,312,8,9,288,18]
noncomputable def b8_D10 : List StD := ([
([w0,w1,w2,w3,w4,w144,w145],0x101d591e4b282e065f1f4b283c065f1f591e38073b52b283c0751d4a1e3c073b561f3c03282b1c1e6d031c1d1e48031c1e4f03571c1e1bc02282b4c1c3c021c2c591e3c021c3d1f5f02573b1c3c021c2f1f30154e2b280153f1d1e3c0154d61f3c012a573b0151c581e3c012a521c3c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D9 : List StD := ([
([w0,w1,w6,w2,w3,w4,w144,w145],0x10281d2b4b0281f601f65f052870574a051f70281c301c34801c1f3051c30282b4b01d1e6c5e3c01f65c0571ac01c3780281c201c22c01c23d051c201c218b050514e0513f051f10517b051c101c051c),
([w0,w1,w10,w3,w4,w144,w145],0x10281d2b4b02862b4b065f1d591e1d8052870574a0573b0281c301c34801c34f051c30281c201c22c01c23d051c201c26805587e05581ab05581b90573b01e051c2),
([w12,w0,w1,w3,w4,w144,w145],0x10281e1d02862b4b01e61d5905287051e4a0573b02822b4c01e2c1d59023d1c5f1d905273b0514e051e3f0514d0512a0512a0281e301e34801e34f051e301e2f37801c),
([w20,w0,w1,w2,w3,w4,w144,w145],0x1028381d0281f601f6390528705384a051f702832b1a8038481d6c01f361da05371bc0281f201f382c01f23d051f201f22f0514e05383f051f0512a05158051f10282b4c0381d6c050573b034f1c2d1e01f26801f),
([w0,w1,w2,w3,w4,w144,w146,w145],0x10282b4c0281e1d0502838603865f01e638052870573b051e4a053870281e301e34801e34801e383051e302822b4c022f1c43c01e2c1d3c038265f05273b01e2f378052e3f01e051e05383f0573b051e1ab0523f1ab),
([w28,w0,w1,w2,w3,w4,w144,w145],0x101d59184b296e01f63901f639052b3b3c051d3b1cc051f601c36d01c34801c1f3051c301c26a01c22c01c23d051c01c22f0514e0513f051f10512a051c1051c102b4b2818293c01d1e1819b3c01f619801c01c31c8050512a),
([w0,w1,w2,w3,w4,w144,w147,w145],0x102e2b4c01e4b2e01c01f2e601f63901f1e602e72b4c074a1a43c01e4a593c01f7619801c1e01c1e01c384801c1e01c1e01c2e2c01e01c1e01c382c01c2c1bb01c37802e12b4c012a1a43c01e3f593c01f165c012a73b1a01c1e01c12c1af),
([w148,w0,w1,w2,w3,w4,w144,w145],0x10281d2e0281f601f2e602874c3c02e4a1d19b01f761980281c301c2e4801c1f301c31c80281c01c2e2c01c23d01c21bb01c22f02814e0282e3f0281f102812a0281c10281c101c02e1d5d01f639071ac5196f3c01c31bf02802817e),
([w0,w1,w2,w41,w3,w4,w144,w145],0x10381d5d01f63901f6390571ac05384a051f02b4c29283c0381d19b0501f036d2d1a8291db038481d6c01f365c05371bc031c82d1c1e01f26a01f382c01f23d051f201f26801f22f0514e05383f051f10512a0511b905158051f1),
([w149,w0,w1,w2,w3,w4,w144,w145],0x101e1d1be0382e601e638052e4a051e05384a01e2e301e34801e383051e302e22b4c01e2c1d3c038265f0524a1cc01e2f378052e1051e3f053810512a051e580512a02e2b4c0503865f01e01e369026841c3c0512a),
([w0,w1,w2,w150,w3,w4,w144,w145],0x10281d2e02862b3c02e61d5d0528052e4a0576b0502e1d5d065f1b193c02802835a05a2e4805a34f055a305a31bd02822b3c02e2c1d59023d195f1b05273c0268191c3c05a2f378052e1052e3f0514d0512a0517e051580512a),
([w0,w1,w2,w3,w151,w4,w144,w145],0x1028381d0281f01f2e601f0381d1be02802874b3c0384a1d19b01f76198073b5193e3c02835a05a384801f5a305a31bf05a3690281f201f382c01f23d01f26801f21bb01f5a2f02814e028383f0281f102811b802812a0285a580281f1)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D8 : List StD := ([
([w0,w1,w6,w2,w3,w4,w144,w152,w145],0x102b283c01d5906c0639061f3c0639073b0753c074a076b036d031c5e0348034f036902b4b01e05e4065c071ac0378026a03c022c023d021a0218b01af014e03c013f014d017b0133a01ab01a2),
([w0,w1,w2,w3,w4,w144,w152,w145],0x10428193c045e046c06392b4b041f2d3c045e01a73b01a43c01a4701a76b03a5e03a5e03a4303a5e01a3a303a26a042f03a5e2c03a23d01a3a203a218b01a14e02a1a401a4101a14d01a17b01a3a101a3a1),
([w153,w0,w1,w6,w2,w3,w4,w144,w145],0x106c5d06390639073b074a076b036d0348034f036902b4b05e4065c071ac0378026a022c023d0273b0218b01af014e013f014d017b0137901ab04102b4b01d0639074a034801e05e2c05e3f),
([w153,w0,w1,w2,w3,w4,w144,w145],0x1045e06392b4b045e073b2b4c045e076b61980795e079430795e0795e07926a0795e2c07923d07921bb079218b014e2b4c045e014d65c017b73b0795e079121af042b2819041d04391f2d0475180795e05e2c50795e),
([w0,w1,w2,w3,w4,w146,w147,w145],0x1042e1d042e4c01a3a0382e604383904385f01a2e701a4701a43b01a38703a1e03a1e03a1e03a1e01a3a303a2e2c01e03a2c59403a382c01a3a2c03a37801a2e3f01a41d01e01a383f01a73b01a3a3f01a3a3f),
([w154,w0,w1,w2,w3,w4,w144,w145],0x1041d5906392b4b041d5905b73b05b4705b76b03a36d03a4303a34f05b3a303a2f6803a2f59403a2f6805b3a2f03a2f6805b14e05b4105b14d05b17b05b3a103a12f5b044c281903a595045f1f2d043b51803a4304203a11e),
([w0,w1,w2,w3,w4,w144,w155,w145],0x10418041802906e62b4b0418041801891806e4018943b01891806e32b1a804180418034f65c018918046e20189180422c0423d0189180422f01896e1018941018941018914d018912a0158318904122f),
([w156,w0,w1,w2,w3,w4,w144,w145],0x1041802962b4b041801a1801a2901a1802932b1a80418034f65c01a18042920422c0423d01a180422f01a29101a4101a14d01a12a01a15801a41046e3c0419b041f2d3c0187041c1e046801a42a),
([w157,w0,w1,w2,w3,w4,w144,w145],0x10192901b193901b18604918049290491801929018481d6c01b365c0491801b29201b182c01b23d0491801b22f049194e049183f0491b104912a0491580491b10194b0196e5d01b193c06f0191c1e019680197e549),
([w0,w1,w158,w2,w3,w4,w144,w145],0x1019290192906e61d5d0199193b0199290199290192906e481d6c034f65c019929018019290192906e190192901926a0196e2c01923d01992901922f0199290199194e01996e3f019914d019912a0158319901929019122f),
([w28,w0,w1,w2,w150,w4,w144,w145],0x10192901b193901b186050196e5d01b195f01929018481d6c01b365c0191bd3b1c01b29201b182c01b23d01b183b01b22f05194e05183f051b105197e05158051b10196e01874a01b18701b6f01871bc0505182a),
([w159,w0,w1,w2,w3,w4,w144,w147,w145],0x102b4c02b4b01d063906390639073b074a074a076b036d037a19d0348034f036902c1ca0202c591c902c65f073b037802a7e01a402a402a1b902a1b8032a5802a2c1af02b4c0501a1c065c073b031c1e01a2c01),
([w159,w0,w1,w2,w3,w4,w144,w145],0x1019d1d5906392b4b019d61d5901a73b01a19d4a01a76b07a19d07a34807a19d01a7a307a26a07a19d2c07a23d01a7a207a218b01a2a7e01a19d1d01a2a1b901a2a1b801a7a2a01a7a202b4c281901a7a065c1f2d01a73b07a19d01a19d04),
([w149,w0,w1,w2,w3,w4,w147,w145],0x1042e1d0382e604383901a2e4a01a41d01a384a01e2e3041e6c01e38301a1e3042e2c01e04382c01a42c041e301a2e101a42a01a38101a12a01a1e5801a41042e4c01a1d1c04385f01e041e69042c591c901a42a),
([w0,w1,w2,w160,w3,w4,w144,w147,w145],0x102b4c02b4b01d0639063906390718c01a4074076b02b4c0501a1c0619804a036d0318a1a90348034f0369036902c1ca020182c02c65f072c1bb01a2c0378014e012a013f014d012a017b0158012a),
([w0,w1,w2,w160,w3,w4,w144,w145],0x101a9291d02962b4b01a961d5901a1801a2901a180184c2901a18a0181981f2d04018a1a9018a1848018a1a901a18018a1a9018a292018a1a92c018a23d01a1801a1a9018a22f01a29101a1a93f01a14d01a12a01a187b01a18a101a18a1),
([w0,w161,w1,w2,w3,w4,w144,w145],0x106f181d06f62b1cb01861d5d04918049290491806f32b1a8018481d6c034f65c0491806f26a06f182c06f23d0491806f22f0491806f19b1806f1981f2d01906f691c2d049180496f1049183f04914d04912a0491580496f10496f2a),
([w148,w0,w1,w2,w150,w3,w4,w144],0x101b2e60492e4a0491b70192e5d01b195f02805a2e4801b5a30495a30195a1bd01b2e2c01b23d0491b201b24c1901b5a2f0492e3f0491b104912a049197e0495a580491b10192e5d01b1939049192b0491b0195a1a8028049197e),
([w0,w1,w2,w162,w3,w4,w144,w145],0x10192901b2d01b2d03e1803e2903e180194c0191e41ce02d5f0183b0192902d184801b32d03e180191c1e01b29201b182c01b23d03e1801b2d6801b2d2f03e194e03e183f03e1b103e12a03e191cd03e2d5803e1b1),
([w163,w0,w1,w2,w3,w4,w144,w145],0x1019290192906391d5d019e1918c019e29019e290192903481d6c034f65c019e2901926a01922c01923d019e2901922f019e194e019e13f019e14d019e12a0158319e019122f02d019290192901918c290192901926a01929),
([w0,w1,w164,w2,w3,w4,w144,w145],0x1041d5906392b4b041d5905b4a3b05b41d05b4a3b036d2b1a80431d6c034f65c05b34a1cf044c281905b1d1c045f1f2d05b470431c2d0418d680418d1d590418d6805b43b0436818d01805b14e05b4105b14d05b12a05b15805b4105b41),
([w0,w1,w2,w3,w165,w4,w144,w145],0x10192b1cb01b193901b1ae607c1b0191ae5d01b195f07c192b07c1ae4a07c1b701b6f0191ae01ae481d6c01b365c01931c2d07c371bc01b1ae4c01b1ba591ae01b65f01807c1b3b01b3681ba07c194e07c13f07c1b107c19107c12a07c15801b1687c),
([w166,w0,w1,w2,w150,w3,w4,w144,w145],0x101d5d02b5f1901d5d072b188074a076b04b01d5d01b19018c036d0348034f0369031bd026a022c023d0218d021ba022f014e013f014d012a017e0158012a01b501d5d0601b701f034f023d014d),
([w166,w0,w1,w2,w3,w4,w144,w145],0x101881d2b4b01b2d01b2d07d188707d74a07d1b702d188302d34801b18807d2d301b188201b22c01b23d07d1b201b2d2f07d188107d13f07d1b107d12a07d2d5807d1b107d1b02d1d41e01901b2d02d34f01b2d3d02d4d57d),
([w0,w1,w2,w150,w3,w151,w4,w144],0x101b2e60192e1be02803e2e4a03e1b703e192b0192e5d01b194b03e1b02805a2e4801b5a30195a1a803e5a30195a1bd01b2e2c01b23d01b26803e1b201b21ba01b5a2f03e2e3f03e1b103e191b803e12a03e197e03e5a5803e1b1),
([w167,w0,w1,w2,w3,w151,w4,w144,w145],0x101d5d0296061d5d02b01d1be03903b1901d19b0619803e19036d0348034f031bf0369026a022c023d02680218d022f014e013f014d011b8012a0158012a03e1f01d19b03e6050703690218d012a),
([w167,w0,w1,w2,w3,w4,w144,w145],0x1018291d019a296019a18603e1803e2903e1802932b1a8018481d6c019a365c03e18019a292019a182c019a23d03e18019a22f03e29103e183f03e19a103e12a03e15803e19a103e19a0181d19b03e18019018691c2d01818d1c19a03e182a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D7 : List StD := ([
([w159,w1,w6,w2,w3,w4,w144,w145],0x101d59063906390718c074a076b036d0348034f036902a7e02a402a1b902a1b80378026a022c023d021a0218b01af014e01a3f014d017b011c0401a1),
([w154,w0,w6,w2,w3,w4,w144,w145],0x101d59063906390718c074a076b036d0348034f036902f1ba02f402f6802f18d02f68014e013f014d017b013a01ab026a03a2c023d0250218b03a203a1),
([w0,w1,w6,w2,w168,w4,w144,w145],0x101d59063906390718c01a4a076b036d0348034f036902b4b01d6c065c01a70378026a022c023d01a20218b02f014e013f014d017b01318e01ab01a2),
([w0,w1,w6,w2,w3,w169,w144,w145],0x101d5d063906390718c074a076b036d0348034f036902b4b01d5d065c071ac0378026a022c023d0273b0218b02f014e013f014d017b0137f02a041),
([w0,w1,w6,w2,w3,w4,w144,w170],0x101d59063906390718c074a076b036d0348034f036902b4b01d6c065c071ac0378026a022c023d0273b0218b02f014e013f014d017b01318f02a041),
([w0,w1,w2,w168,w4,w144,w145],0x1041802962b4b0418018718c01a401876b018e293018e43018e34f018e187018e292018e182c018e23d01a18018e22f01a29101a4101a14d01a18701a18e101a18e1),
([w0,w1,w2,w3,w169,w144,w145],0x1041881d02d639042d1d018872b4c0471d5d02d6b619807f2d07f2d07f1884f07f2d07f188207f22c07f2d3d07f218d07f22f018812b4c0411d5d02d4d65c012a73b07f2d07f122f),
([w0,w1,w2,w3,w4,w144,w170],0x101ad4019392b4b041d5901918c2b4c0471d19b076b6198018f196d018f43018f34f018f36901ad24c018f22c018f23d018f218d018f22f01ad194e01ad4101ad14d01ad12a018f131ad018f122f),
([w0,w1,w2,w3,w171,w144,w145],0x1041802d2960418019c18019c29019c1802d293041802d34f019c18042920422c042d3d019c18042d2f019c291019c41019c2d4d019c12a02d35819c04122f),
([w0,w1,w2,w3,w4,w144,w172],0x1041801929041806e19019f29019f18019290418034f65c019f1806e24c0422c0423d019f180422f019f194e019f41019f14d019f12a0158319f04122f),
([w0,w1,w173,w2,w3,w144,w145],0x10192901aa1801aa290192902d184801aa1801b1902d18601b2d02d34f01b29201b182c01aa1801b2d2f01b2d3d01aa194e01aa183f01aa12a02d3581aa02d4d65c01b122f)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
def b8_D6 : List StD := []
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x0 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 16 b8_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C10x0 : levelOK true b8_T b8_t 9 (b8_D9.map Prod.fst) ((b8_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I10 : LevelN true b8_T 10 b8_D10 := levelStep b8_B b8_W b8_I9 (chunks 16 b8_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C10x0
  ))
theorem b8_L : LowN true b8_R b8_T 11 := lowSearch b8_B b8_I10 (by decide +kernel)
def b9_T : Nat := 0xfffff0c0ec00a000fffff0c0ec00a000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,24,26),(2,9,13),(3,5,13),(4,10,26),(5,6,38)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN false b9_R b9_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 5, 3]) := mkSlice (w:=1) b9_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b9_S1 : SliceN false b9_R b9_T (0x3333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b9_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b9_S2 : SliceN false b9_R b9_T (0xcccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b9_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b9_S3 : SliceN false b9_R b9_T (0xf0f0f0f0f0f0f0f0,7,[1, 4, 0, 3, 5]) := mkSlice (w:=4) b9_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b9_S4 : SliceN false b9_R b9_T (0xff00ff00ff00ff00,5,[0, 1, 5, 4, 2]) := mkSlice (w:=8) b9_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b9_S5 : SliceN false b9_R b9_T (0x5050505050505050,6,[1, 3, 4, 5]) := mkSlice (w:=4) b9_B b1_B (lower_down b1_L) (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 5, 3]),(0x3333333333333333,5,[0, 2, 3, 4, 5]),(0xcccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[1, 4, 0, 3, 5]),(0xff00ff00ff00ff00,5,[0, 1, 5, 4, 2]),(0x5050505050505050,6,[1, 3, 4, 5])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN false b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,b9_S2,b9_S3,b9_S4,b9_S5,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(5,[]),(3,[(0,0,3)]),(5,[(0,0,1)]),(0,[(0,0,4)]),(1,[]),(4,[]),(3,[(1,0,3)]),(0,[(1,0,4)]),(2,[]),(3,[(0,0,1)]),(5,[(0,0,2)]),(0,[(0,0,2)]),(3,[(1,0,1)]),(5,[(1,0,2)]),(0,[(1,0,2)]),(3,[(0,0,4)]),(5,[(0,0,3)]),(0,[(0,0,3)]),(3,[(1,0,4)]),(5,[(1,0,3)]),(0,[(1,0,3)]),(3,[(0,1,3)]),(5,[(0,1,2)]),(0,[(0,2,4)]),(3,[(1,1,3)]),(0,[(1,2,4)]),(3,[(0,3,4)]),(0,[(0,3,4)]),(5,[(0,1,3)]),(3,[(1,3,4)]),(0,[(1,3,4)]),(3,[(0,1,4)]),(5,[(0,2,3)]),(0,[(0,2,3)]),(3,[(1,1,4)]),(5,[(1,2,3)]),(0,[(1,2,3)]),(0,[(0,0,4),(1,3,5)]),(5,[(1,0,1)]),(0,[(1,0,4),(0,1,5)]),(0,[(1,0,2),(0,3,5)]),(3,[(0,0,4),(1,3,5)]),(0,[(0,0,3),(1,4,5)]),(3,[(1,0,4),(0,1,5)]),(5,[(1,0,3),(0,2,4)]),(0,[(1,0,3),(0,2,5)]),(3,[(0,3,4),(1,0,5)]),(5,[(0,1,3),(1,0,4)]),(0,[(0,3,4),(1,0,5)]),(3,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(0,0,5)]),(5,[(1,1,3)]),(0,[(1,3,4),(0,1,5)]),(3,[(1,3,4),(0,1,5)]),(0,[(1,3,4),(0,2,5)]),(3,[(0,1,4),(1,0,5)]),(5,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(1,0,5)]),(3,[(0,1,4),(1,3,5)]),(0,[(0,2,3),(1,4,5)]),(3,[(1,1,4),(0,0,5)]),(5,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,0,5)])]
def b9_t : Tabs := (b9_C.map (mkCut false b9_Z),[(13,14),(38,43),(13,25),(13,23),(26,25),(38,37),(48,43),(44,14),(13,37),(38,14),(26,43),(38,23),(44,37),(13,28),(26,23),(48,23),(13,43),(48,25),(44,28),(26,14),(26,28)],[(38,25,37,26,43,13),(38,25,43,13,14,48),(26,37,23,13,14,48),(26,37,23,13,43,48),(44,23,37,13,14,38)],[[]])
theorem b9_W : TabsP false b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_P : List Nat := [253,257,256,258,259,254,269,263,267,7,264,255,261,266,268,260,6,262,10,336,314,0,272,315,31,8,271,2,265,1,318,316,270,273,3,23,33,14,17,20,26,28,36,45,51,55,43,47,48,60,62,11,15,22,29,32,34,35,38,39,40,41,42,44,46,49,50,52,53,54,56,57,58,59,61,63,64,4,5,9,12,13,317,16,18,19,21,24,25,27,30,37]
noncomputable def b9_D8 : List StD := ([
([w0,w1,w2,w3,w4,w144],0x10181b2c01d2a2c0352c03e1c03e1c03e6028242c05242c03242c03e1c02e102e102e3c02e63e02e1)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
noncomputable def b9_D7 : List StD := ([
([w0,w25,w1,w2,w3,w4,w144],0x10181b01d2a03504b1c01c4b064b02842905438031a029402a292c05292d0064b001b119f0181e03d119e0614b014012e3c),
([w0,w1,w2,w3,w26,w4,w144],0x10181b02b1f48052b2d02a31a035003a1c01c3a02b3a2c019602822b05380031a03a1c01b11a801e1801a3c01a190613a012),
([w0,w29,w1,w2,w3,w4,w144],0x101b53f01d2a03501f701c6c019602842905380338029401b291ab003291a0293e001b11aa01e501911a90616c0140292e),
([w0,w1,w2,w3,w4,w30,w144],0x10282b2c0181b001d2a032b2d035071f01c4e01c4e019602822b005380338074e01b11ac016d01e1801916d0614e012),
([w0,w174,w1,w2,w3,w4,w144],0x10183b01d49035071f01c4f0196028480522903229074f00183f0291a2c074f001f11ae01e1801911ad0614f0120292e),
([w0,w1,w2,w3,w4,w144,w147],0x1002b3f2c0181b033801d2a0350758071f01c5801960028480542b0342b0758016e01b16e01e1801911af06158014),
([w0,w1,w2,w41,w3,w4,w144],0x101b2d01d2a03503b2d00071f01c4c064c01c4c0282405240324024292b074c01b11b901e503d11b801e2e3c0614c012),
([w0,w1,w2,w3,w4,w42,w144],0x102a2d0181b002a31a0035071f065901c5901960282401a4290524031a075901b11ba01a3c01e180191a06159012),
([w0,w1,w2,w175,w3,w4,w144],0x10181b01d2a03500182d0071f01c5a0196075a01f240524032402d22b2c075a01b16f01e1801911bb012e3c6f0615a012),
([w0,w1,w2,w3,w4,w144,w176],0x1001a2d2c0183b001d2a051d1a0391a2c073901c39063901a292c02824052401a1d07390781a3c04917801e1803d1a06139012),
([w0,w1,w2,w3,w177,w4,w144],0x10181b0001d2a032d02d32c074d01c4d04d1c01960282403f2402d22b2c0324074d01b17a01e180792e7a0191790614d012),
([w0,w1,w2,w3,w4,w144,w178],0x1000181b032d01d4903501c5b071f01c5b019602d2292c01f2405240324075b01e7b01b17b01e1801911bc0615b012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
noncomputable def b9_D6 : List StD := ([
([w0,w1,w2,w3,w4,w144,w179],0x1003f01801d01d03070701c06042902805030701017c01e03d0601),
([w0,w1,w139,w3,w4,w144],0x10181b02a31a035071f01c2f03a02822b0538031a03a01b17e01e180191a0617d012),
([w0,w1,w2,w3,w4,w180,w144],0x1001801801d031a03070701c019028022b050307017f012e01e0190601),
([w0,w1,w2,w181,w4,w144],0x10183b01d49035071f01c2f0191a0284805229031a075f01f118801e180191a0615f012),
([w0,w1,w2,w3,w182,w144],0x10181b01d2a035071f02f1c5c0196028480542b0342b075c01b16801816801911890615c014),
([w0,w2,w3,w183,w4,w144],0x10181b01f24052401d2a0350324071f01c2f0769019601b118b01e18012019118a06169),
([w0,w184,w2,w3,w4,w144],0x10183b01d2a035071f01c2f065d0282405240292075d01f118c01e1803d1a0615d012),
([w0,w1,w185,w3,w4,w144],0x10183b01d2a051d1903901c2f03902824052401a1d074a01f118e01e180191a06118d012),
([w0,w1,w2,w3,w186,w144],0x10183b01d2a0531a075e01c2f065e028240524031a074a01b118f01e1803d1a0615e012),
([w0,w2,w3,w4,w187,w144],0x1028240181b02b401d2a0324035071f074a01c2f019601b119a01201e180191199061198),
([w0,w1,w2,w4,w188,w144],0x101d2a0181b031a076a019601c2f02824031a0524074a01b119b0191a01e180616a012),
([w0,w189,w2,w3,w4,w144],0x10181b01d49035071f01c6b019601f2405240324074a01b119d01e18019119c0616b0229)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
def b9_D5 : List StD := []
theorem b9_I5 : LevelN false b9_T 5 b9_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C6x0 : levelOK false b9_T b9_t 5 (b9_D5.map Prod.fst) ((b9_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN false b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 16 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C7x0 : levelOK false b9_T b9_t 6 (b9_D6.map Prod.fst) ((b9_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I7 : LevelN false b9_T 7 b9_D7 := levelStep b9_B b9_W b9_I6 (chunks 16 b9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C8x0 : levelOK false b9_T b9_t 7 (b9_D7.map Prod.fst) ((b9_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I8 : LevelN false b9_T 8 b9_D8 := levelStep b9_B b9_W b9_I7 (chunks 16 b9_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C8x0
  ))
theorem b9_L : LowN false b9_R b9_T 9 := lowSearch b9_B b9_I8 (by decide +kernel)
def b10_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b10_R : List Nat := [0, 1, 2, 3]
def b10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
def b10_Z : List SliceD := []
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  intro s h; cases h
def b10_C : List (Nat × List (Nat × Nat × Nat)) := []
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(12,4),(12,8),(11,3)],[],[[]])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_P : List Nat := [253,255,258,260,254,256,257,259,261]
noncomputable def b10_D3 : List StD := ([
([w0,w1,w2,w3],0x102401319012407318026015)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
def b10_D2 : List StD := []
theorem b10_I2 : LevelN true b10_T 2 b10_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C3x0 : levelOK true b10_T b10_t 2 (b10_D2.map Prod.fst) ((b10_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := levelStep b10_B b10_W b10_I2 (chunks 16 b10_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C3x0
  ))
theorem b10_L : LowN true b10_R b10_T 4 := lowSearch b10_B b10_I3 (by decide +kernel)
def b11_T : Nat := 0xfffffaf8ec000000fffffaf8ec000000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,28,29),(1,24,26),(2,25,29),(3,18,26),(4,10,26),(5,3,35)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0x5555555555555555,5,[1, 3, 2, 4, 5]) := mkSlice (w:=0) b11_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b11_S1 : SliceN false b11_R b11_T (0x3333333333333333,7,[0, 3, 2, 4, 5]) := mkSlice (w:=0) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S2 : SliceN false b11_R b11_T (0xff00ff00ff00ff00,7,[0, 2, 1, 4, 5]) := mkSlice (w:=8) b11_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b11_S3 : SliceN false b11_R b11_T (0x4444444444444444,4,[2, 3, 4, 5]) := mkSlice (w:=2) b11_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b11_S4 : SliceN false b11_R b11_T (0x2222222222222222,6,[2, 3, 4, 5]) := mkSlice (w:=1) b11_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b11_S5 : SliceN false b11_R b11_T (0xa0a0a0a0a0a0a0a,6,[1, 3, 4, 5]) := mkSlice (w:=1) b11_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b11_S6 : SliceN false b11_R b11_T (0x5500550055005500,4,[1, 2, 5, 4]) := mkSlice (w:=8) b11_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b11_S7 : SliceN false b11_R b11_T (0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := mkSlice (w:=2) b11_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b11_S8 : SliceN false b11_R b11_T (0x3300330033003300,6,[0, 2, 4, 5]) := mkSlice (w:=8) b11_B b1_B (lower_down b1_L) (by decide +kernel)
def b11_Z : List SliceD := [(0x5555555555555555,5,[1, 3, 2, 4, 5]),(0x3333333333333333,7,[0, 3, 2, 4, 5]),(0xff00ff00ff00ff00,7,[0, 2, 1, 4, 5]),(0x4444444444444444,4,[2, 3, 4, 5]),(0x2222222222222222,6,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,6,[1, 3, 4, 5]),(0x5500550055005500,4,[1, 2, 5, 4]),(0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]),(0x3300330033003300,6,[0, 2, 4, 5])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,b11_S4,b11_S5,b11_S6,b11_S7,b11_S8,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(0,[]),(6,[]),(8,[]),(7,[]),(8,[(1,1,2)]),(8,[(1,1,3)]),(5,[(0,1,2)]),(5,[(0,1,3)]),(4,[(0,2,3)]),(5,[(0,2,3)]),(2,[(0,3,4)]),(4,[(1,2,3)]),(5,[(1,2,3)]),(2,[(1,3,4)]),(2,[(1,0,3)]),(5,[(1,1,2)]),(4,[(1,1,3)]),(2,[(1,0,4)]),(5,[(1,1,3)]),(5,[(0,0,2)]),(1,[(0,2,3)]),(8,[(0,1,2)]),(5,[(0,0,3)]),(1,[(0,2,4)]),(8,[(0,1,3)]),(8,[(0,2,3)]),(8,[(1,2,3)]),(3,[]),(4,[(1,0,3)]),(1,[(1,2,4),(0,3,5)]),(4,[(0,1,3)]),(4,[(0,1,3),(1,2,4)]),(2,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(1,2,5)]),(1,[(1,3,4),(0,2,5)]),(5,[(1,2,3),(0,1,4)]),(5,[(1,1,2),(0,1,2)]),(8,[(1,1,2),(0,1,2)]),(8,[(0,2,3),(1,1,4)]),(2,[(0,3,4),(1,0,5)]),(5,[(1,2,3),(0,0,4)])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[(26,25),(41,42),(36,33),(29,28),(26,23),(35,42),(26,15),(36,15),(26,28),(36,42),(29,23),(35,33),(29,15),(29,25),(35,15),(48,42),(41,33),(26,42),(35,23),(48,33),(36,23),(41,15),(36,28),(41,25),(48,25),(48,28)],[(35,25,33,26,15,41),(26,33,25,35,42,48),(26,33,25,35,23,41),(36,25,33,29,15,48),(35,28,42,29,15,36),(29,42,28,35,15,26),(35,28,42,29,23,36),(41,23,33,26,15,35),(29,42,28,35,25,36)],[[]])
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_P : List Nat := [258,257,253,256,264,255,266,262,269,259,260,267,336,261,271,270,268,314,254,263,0,315,265,318,1,6,272,5,316,14,3,30,11,12,4,273,2,15,9,7,275,317,28,16,10,319,8,29,320,38,274,13,35,33,22,31,17,277,19,321,322,276,26,278,18,20,36,39,40,41,42,43,21,23,24,25,27,32,34,37]
noncomputable def b11_D9 : List StD := ([
([w0,w1,w2,w3,w4,w144],0x10281f1d01c2194d1d02924d191d01c76391d01a63971d02184d3901b352d1d02f352d1d02c32d54d01e2d181d01b412d1d01a412d1d0212d1d062b2d439032b2d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
noncomputable def b11_D8 : List StD := ([
([w13,w0,w1,w2,w3,w4,w144],0x10281f2a2e04d204d291d0396039704d202d502d304d2d02d1e02d1b1d02d104d02d102d301c2a3f1d01a2a1d0039702d30),
([w17,w0,w1,w2,w3,w4,w144],0x10281f2a2e01c2e2190292a21903960397039702d502d302d302d1e02d1b1d02d02d102d102d301f2e1d0023f4d4b1d039702d30),
([w190,w0,w1,w2,w3,w4,w144],0x10283d4c01b2e2190292194b5a03960397039702d502d302d302d1e02d02d1a1d02d21d02d63902d3003b3f3d1d02194b4d1d039602d50),
([w0,w1,w2,w22,w3,w4,w144],0x10281f386903c203c1906b5e1d029381d03c19039180391a1d03918002d1c1d02d1e02d1e002d02d402d102d102d2b02d102d2b),
([w0,w1,w2,w3,w4,w30,w144],0x101b5e1d0281f69003c203c1903c1901c763a38018393a1d01a387603c202d1c1d002d02d302d1e02d402d2b02d102d102d102d3),
([w0,w1,w2,w3,w4,w144,w147],0x1002f7c1d0281f5e7d03c2c03c203c190763a391d01c5e7601a763a7c03c2002d02d1a1d02d23c02d181d02d402d402d102d102d102d2b),
([w0,w1,w2,w3,w4,w38,w144],0x101c2a1d01f3d1a1d001c382190219582a1d01a192a21d0391c1d0039039701b35587c03558381d02f383502c35580391e1d0394039103910391039710394),
([w0,w1,w2,w3,w4,w144,w191],0x1001a3d1d0281f3d025f2e1d01c2e2190293821900390391a1d0391801e5f381d01b5e3502f383502c355f039180391d03940391039103960394),
([w0,w1,w2,w41,w3,w4,w144],0x101f693b1d04d1c1d04d0597d1d0001c764f380764f2a1d04d190764f2a1d03c503c304d1903c303c1e01b5a4103b2a4104d11d0414f2a1d06414f03c3),
([w0,w1,w2,w175,w3,w4,w144],0x10281f382e04d04d3b1d00285a1d001c2e7601a387604d20185d2e1d03c503c304d2c03c1d03c1e01b2e4101a415d2e04d2015d2e1d06415d03c3),
([w0,w1,w2,w3,w177,w4,w144],0x10281f3d0001c3821901a192a21d024d2a1d01c3d7601a2a76074a2a1d02186c4a01b5e3502f38350349381d02c35496c01e183801b3d4101a2a41042d2a1d0212a0641494a032b49),
([w0,w1,w2,w3,w4,w144,w178],0x1000281f3d025c2e1d0592e2190296921907392e1d01f2e7602873d61d02185c4e032d3e2e1d04c7d35029693502c353e5c01e1869043e2e1d04c2e4103b413e2e0212e06413e4e032b3e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
noncomputable def b11_D7 : List StD := ([
([w192,w0,w1,w2,w3,w4,w144],0x10281f01c21902921901c7601a76021801b350293504b1901e1801b13f01a14f021064f032b03f2e7e0003f74f033f3a0),
([w0,w1,w2,w3,w4,w53,w144],0x101c3801f1a2e001c27901890792a1d01c760763918901a76021801b350352d3a02f3502c7901e1801b4107901a4102106410341),
([w193,w0,w1,w2,w3,w4,w144],0x10281f01c24b0295a01c7601a76021801b3502f3502c4b01e1801b4101a41021065d0341003f2a1d003f5d1d03f3a1d0),
([w0,w1,w2,w3,w4,w144,w194],0x1001a2a0287e07b01c219029219073919901c7601a760218037b01b3502f35018a1901e1807b4d18a01b2e01a17b0210617b032b),
([w13,w190,w1,w2,w3,w4,w144],0x10284c01b24b0295a039601a76021801b3502f3502d301e18003b5a013f063903f101b2e01a43f003f4032d03f44d),
([w13,w0,w1,w2,w41,w4,w144],0x101f3b2a0592e001c7604f7027601b350293503c301e1801b5a03b14f0214f064f033c01c5a02a191d04f04f7033c0),
([w195,w0,w1,w2,w3,w4,w144],0x10281f01c21902921901c7601a76021801b3502f3502c4b01e1801b4101a41021064a032b0003f4d03f4a1d03f491d0),
([w0,w1,w2,w3,w4,w144,w196],0x1003e0281f022a07a21902921904e701f7601a760218033e04c350293502c3501e1803e2e1d04c2e01a13e021064e032b),
([w17,w190,w1,w2,w3,w4,w144],0x10284c01b219029219039601a76021801b350293502c4b01e18003b3d013f063902b3f04c2e0024b03f4032d03f41d),
([w0,w1,w2,w3,w4,w197,w144],0x103e01f3d001b21903d22a1d02193b4b01f76064e04e7021801b3503e303e302c3501e1801b43e03e3d1d03b3d025a064e033e),
([w0,w2,w22,w3,w4,w144,w147],0x1002f380281f02c3c01c21902921903a1e3906b5e02953a03a501e3a01c183a01a7c0218002d401b4101a4102102b2d02d1),
([w0,w1,w22,w3,w4,w38,w144],0x101c5e01f69001c2190182190581906b7380580381a1d0581901b1e7c0181e5802f1e5802c58001b41039101a4102102b3902b39),
([w0,w1,w2,w67,w3,w4,w144],0x101f3b3801c21902921901f69002194d19b01c66f06f381d021806f2d19a01b1e50291e502c1e506f01e1801b4103b410210413f2d064102b1e5),
([w0,w1,w2,w3,w4,w198,w144],0x106b5e0281f001c21903a195802921901c718001a718021801b33a002f35802c5801e1801b4102b3f2d01a4102103a7032b),
([w0,w1,w2,w199,w3,w4,w144],0x10287e07a219029219002869024d19d06b71801a718021807f06b5e02f37f02c37f019c01e1807a4101a4102102b3f2d071418032b),
([w0,w1,w2,w3,w4,w144,w200],0x1003a381d0281f03a5f1d01c219029219001c63a01a380218001b1e502f1e502c5f01e1803a3f1d01b4101a41021063a02b1e5),
([w0,w2,w3,w4,w30,w144,w147],0x1003a31d01b5e02f380281f002c3c01c21903a502921901e3a01c760183a01a760218033a01b4102b2d01a41021063a),
([w0,w1,w2,w3,w4,w180,w144],0x100284c04901b219024d5b02921906b760183801a76021801b5e0495e1d02f34902c34901e1801b4102b4901a410210641032b),
([w0,w1,w2,w3,w4,w144,w201],0x1000281f03a681d01c21902921903a73901c7601a760218001b3502f3502c3501e1803e3a1d01b4101a41021063a032b),
([w0,w1,w2,w3,w182,w4,w144],0x101f69049001c21905b1902c5b01c7602f673a03871d021801b54902f38049381d02c5b0183801b4104910494021064102b49),
([w0,w1,w3,w4,w38,w144,w191],0x1003d71d01c3d01a2a01f1a2e0023801c2190182190381a1901e3801b350183502f3502c350393d1d01b41064101a41021032b),
([w0,w1,w2,w41,w3,w38,w144],0x101c2a01c3802919580592e0001c738004f701a74f01b35029350583502f3501e5801b4103b41014f01a4104f71032b),
([w0,w1,w2,w202,w3,w4,w144],0x101f1a3b01c5a029195801c2a04f001c7601a760184f05801b3502f3505835058301e1801b4101a41014f04f1064f032b),
([w0,w1,w2,w3,w38,w144,w178],0x1004e0281f02e1a1d05921902921901a74e01f2e00274e02f2e04c350293502c3501e6901a2e04c4103b4102104e71032b),
([w0,w1,w2,w3,w4,w203,w144],0x100281f04a01c21902a24d02a1a1901c3d04a2a1d01a74a0274a06b3502a33a1d02f3502c3501e5e04a404a401a4102104a71032b),
([w0,w1,w2,w3,w4,w144,w204],0x1000281f02a21d01c219029219001c7601a76021802a2d301b3502f3502c3501e1804e2a1d01b4101a41021064e032b),
([w205,w1,w2,w3,w4,w144,w191],0x1001a3d0281f022e01c219029219003901a3d021801e487801b3502f3502c3501e18003901a41021063902b35),
([w205,w1,w2,w3,w4,w144],0x10281f3d01c2e2190293821903960391a1d0391801b35487802f35487802c4b5780391803901a3d410214b039602b3f548),
([w0,w1,w2,w206,w3,w4,w144],0x10281f01c25f0293805d01a2a001c65d01a38021805f01b3502f3505f2501e5f01e1801b4101a41021015d065d032b),
([w0,w1,w2,w3,w207,w4,w144],0x10281f04a001c21902a1a19022a01c64a01a2a04a2a1d021801b3501a5319e01e482d02c3501e1801b4101a4104a1021064a032b),
([w0,w1,w2,w3,w208,w4,w144],0x101f1a3b01c2a04f01c21902921904f01c3d01a74f0025801b3502f35058302c5801e5801b4101a4104f102104f71032b),
([w0,w1,w2,w209,w3,w4,w144],0x10281f01c21902921900001c7601a76021802a71d01b3502f3502c6c05b2a1d01e1801b4101a4102102a42d0641032b),
([w0,w1,w2,w3,w4,w144,w210],0x1005c0285905c2e1d0592e029195c02e73901887602e728018195c068306850293505c1901e1802e41d07a4103b41012e0641032b),
([w0,w1,w2,w41,w175,w4,w144],0x101f3b3800292a0592e0022a2e1d01c760387601838027601b350293503c5a1d02c3501e1801b4103b41015a02410641032b),
([w0,w1,w2,w41,w3,w177,w144],0x1001c38029196c0285906c001c7602a71d018196c01a7601b350292a06c1902f3501e1801b4103b2a012a01a410641032b),
([w0,w2,w175,w3,w183,w4,w144],0x10281f03c02f3503c0295a02c3c00285a0001c7601a7601e1802180182e01b4101a41034102101486e0641),
([w0,w2,w3,w183,w4,w144],0x10281f382e03c02f5a3503c203c3b1d03c2c01c2e7601a387601e183a03c201b41486e01a41486e03484103c2063a46e),
([w0,w1,w2,w3,w211,w4,w144],0x10281f05d01a2a01c25f0293805d01c185d01a380021801b3502f3501e5f02c5f01e1801b4101a41015d02105d41032b),
([w0,w1,w2,w3,w4,w212,w144],0x105c0281f001c25c05c2a1d0292a01c760182a02a287021801b3506830293502c5c01e1801b41013f2d0284119f0210641032b),
([w1,w2,w3,w177,w4,w213,w144],0x101b410281f01a4100001c21902102a1a1902a21d01c76064a01a7604a2a1d021801b35032b02f350492a1d02c3501e18),
([w0,w1,w2,w3,w4,w187,w144],0x10490281f04901c21902c5b02921901c760183a01a76021801b4849002f484902c5b0183a01b4102b4801a41021063a02b48),
([w0,w2,w3,w177,w4,w187,w144],0x101b350281f02f3500001c21902c3502a1a1902a21d01c7601e1801a7602a71d021801b41032b01a4102a41d0210641),
([w0,w2,w3,w4,w187,w144],0x101b5e350281f3d02f383501c3821902c5b5380292a21901c3d7601e183a01a2a7602183a5b01b414849032b4801a4148490214849063a449),
([w0,w1,w2,w3,w4,w214,w144],0x104a0281f04a01c219022a02a1a1901c3d001a2a024a6d01b3501e482d02f3502c3501e3801b4104a101a4102104a41032b),
([w0,w1,w3,w177,w4,w214,w144],0x101c760281f01a7600001c219021802a1a1902a21d01b3501e1802f3503831d02c3501b41064101a4102a41d021032b),
([w0,w1,w3,w4,w214,w144],0x101c3d760281f3d01a2a7601c3821902182a01a192a21d01b5e3501e183802f383502c6d518b01b3d41062a4101a2a410212a032b4a18b),
([w0,w1,w2,w177,w4,w188,w144],0x101c2190281f06c1900001c76021801a7602a71d01b3502c6c02f3505b2a1d01e1801b4102101a4102a41d0641032b),
([w215,w0,w1,w2,w3,w4,w144],0x10281f01b21902921901f7601a76021801b350293502c4b01e1801b3f3e01a3f3e024b064e034803e03e024b064e03480),
([w215,w1,w2,w3,w4,w144,w178],0x1000281f02e21d05921902921902e71d01f7602e728021802e33e1d04c350293502c3501e18004c4103b410210641032b),
([w215,w1,w2,w3,w4,w144],0x10281f3d01b2e2190295a21901f2e7601a3d7602184e4b01b35483e02935483e02c4b53e01e18483e04c2e4103b3d410214b064e42e032b48),
([w0,w189,w2,w3,w4,w144,w178],0x1000281f0682e1d05921902921902e71d01f7602e7280218004c350293502c6801e1803e2e1d04c4103b410210641032b),
([w0,w1,w216,w3,w4,w144,w178],0x1000281f02e21d059219029219001f7604e7021802e31a81d04c350293502c3501e1804e2e1d04c4103b41021064e032b),
([w0,w1,w2,w217,w3,w4,w144],0x10281f01c2e0292a05c05c001c7602a2870185c6a0182a01b350293505c568068301e1801b4103b41012a013f2d0641032b),
([w0,w1,w2,w217,w4,w144,w178],0x1000281f005921902921902e71d01f7602e728021802e3681d04c350293502c3501e1802e41d04c4103b410210641032b),
([w0,w1,w2,w217,w4,w144],0x10281f2a2e0592e2190292a21901c2e7602872a61d02182a01b7d350295a3502c5a3501e183801b2e4103b2a410212a066a41032b6a68)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
noncomputable def b11_D6 : List StD := ([
([w0,w1,w2,w41,w53,w144],0x101c380592e001c760761918c01a7601b350293502f3501e1801b4107901a4106410341),
([w0,w218,w2,w3,w4,w144],0x10281f01c24b0295a01c7601a76021806e02f3506e01e1801b4101a41021063a0348),
([w0,w1,w219,w3,w4,w144],0x10281f01c24b0295a05d01a7605d01b3502f3502c4b01e1801b4101a4102106410348),
([w0,w1,w2,w3,w220,w144],0x10281f01c24b0292a01c7601a76021801b3502f3502c4b01e1801b4101a4102106410348),
([w0,w221,w2,w3,w4,w144],0x10281f01c21902921901c7601a76021804904902c4b01e1801b4101a41021063a032b),
([w0,w1,w222,w3,w4,w144],0x10281f01c21902921904a04a021801b3502f3502c4b01e1801b4101a410210641032b),
([w215,w1,w2,w3,w4,w144],0x10281f01b21902921901f7601a76021801b350293502c4b01e1803e03e021064e032b),
([w0,w1,w2,w223,w4,w144],0x101f3b2a05921902a21901c7606a7027601b350293502c3501e1801b4103b410241066a0341),
([w0,w1,w67,w3,w38,w144],0x101c5e01c21901821901f69001a19218d01b1e50181e502c1e506f01b41064102101a4102b6f),
([w224,w1,w2,w3,w4,w144],0x10281f01c21902921901c63a01a3d021801b3502f3502c4b01e1807801a4102107802b3f),
([w0,w1,w2,w225,w4,w144],0x10281f05f02921901c63a01a3805f01b1e502f1e502c1e501e1801b4101a41021063a02b48),
([w0,w1,w2,w3,w226,w144],0x10281f01c21902921901c63a01a38021801b1e502f1e502c1e501e1801b4101a41021063a02b48),
([w0,w2,w3,w4,w187,w144],0x10490281f04901c21902c5b02921901c7601e1801a76021801b41032b01a41021063a),
([w227,w1,w2,w3,w4,w144],0x10281f01c21902921901c7601a76021801b3502f3502c4b01e1803e03e021063a032b),
([w0,w1,w2,w228,w4,w144],0x10281f06806801c7601a76021801b3502f3502c3501e1801b4101a41021063a032b),
([w0,w1,w3,w4,w229,w144],0x101c7601f690381a601c21901821901a19218e01b1e50181e502f1e502c1e501b41064101a4102102b1e5),
([w205,w1,w3,w4,w38,w144],0x101c3d01f1a2e001c2190182190381a1901b350183502f3502c35039067101a7102102b35),
([w0,w1,w3,w4,w214,w144],0x104a0281f04a01c219021802a1a1901b3501e1802f3502c3501b41064101a41021032b),
([w0,w1,w2,w217,w38,w144],0x10281c0591a190291a1901c2e001a76a01b350293502f3501e3801b4103b4101a106a71032b),
([w0,w2,w3,w4,w230,w144],0x106b350281f02f3501c21902c3502921901c71801e4801a718021801b41032b01a410210484),
([w231,w1,w2,w3,w4,w144],0x10281f01c21902921901c7601a76021801b3502f3502c4b01e1804e04e021064e032b),
([w0,w1,w2,w232,w4,w144],0x10281f01c21902921901c7601a76021801b3502f3502c3501e1801b4101a41021066a032b),
([w0,w2,w3,w233,w4,w144],0x10281f05b05b01c21902921902c5b01c7601a7601e18021801b4101a41032b021063a),
([w0,w1,w3,w234,w4,w144],0x10281f01c7601a7601c219029219021801b3502f3501e1802c6d01b4101a410641021032b),
([w235,w1,w2,w3,w4,w144],0x10284c01b21902921901887601a76021801b3502935048501e1807a4103b41013f0641032b),
([w0,w1,w2,w217,w4,w144],0x10281f05c05c01c7602a287021801b350293502c3501e1801b4103b410210641032b),
([w0,w2,w41,w183,w4,w144],0x101f3b3803c029350592e002c3501c760387601e18027601b4103b41034102410641),
([w0,w1,w41,w3,w214,w144],0x101c7601c38018196d0285901a76001b3501e1806d1902f3501b410641012a01a41032b),
([w2,w3,w4,w213,w187,w144],0x104901b41032b0281f04901a4101c21902c3502102a1a1901c7601e18064101a760218),
([w1,w3,w4,w213,w214,w144],0x104a01b4106410281f04a01a4101c219021802102a1a1901b3501e18032b02f3502c35),
([w1,w2,w4,w213,w188,w144],0x101c21901b410210281f01a19218f01a4101c760218064101a7601b3502c35032b02f3501e18),
([w0,w3,w4,w187,w214,w144],0x101c7601b3501e180281f01a7602f3501c219021802c3502a1a1901b410641032b01a41021),
([w0,w2,w4,w187,w188,w144],0x101c21905b02c5b0281f05b1905b01c76021801e1801a7601b41021032b01a410641),
([w0,w1,w4,w214,w188,w144],0x101c21901c7602180281f06d1901a7601b3502c6d01e1802f3501b41021064101a41032b),
([w215,w189,w2,w3,w4,w144],0x10281f01b21902921901f7602e728021804c350293502c3501e1803e03e0210641032b),
([w215,w1,w216,w3,w4,w144],0x10281f05921902921901f7604e7021804c350293502c3501e1804e04e021064e032b),
([w215,w1,w2,w217,w4,w144],0x10281f05921902921901f7602e728021801b350293502c3501e1804c4103b410210641032b),
([w0,w189,w216,w3,w4,w144],0x10281f05921902921901f7602876198021804c350293502c3501e1804c4103b410210641032b),
([w0,w189,w2,w217,w4,w144],0x10281f06806801f7602e728021804c350293502c3501e1801b4103b410210641032b),
([w0,w1,w216,w217,w4,w144],0x10281f05921902921901f7606a7021804c350293502c3501e1804c4103b41021066a032b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
def b11_D5 : List StD := []
theorem b11_I5 : LevelN false b11_T 5 b11_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C6x0 : levelOK false b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C6x1 : levelOK false b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C6x2 : levelOK false b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN false b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 16 b11_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  · exact b11_C6x1
  · exact b11_C6x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C7x0 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C7x1 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C7x2 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C7x3 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN false b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 16 b11_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  · exact b11_C7x1
  · exact b11_C7x2
  · exact b11_C7x3
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C8x0 : levelOK false b11_T b11_t 7 (b11_D7.map Prod.fst) ((b11_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN false b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 16 b11_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C9x0 : levelOK false b11_T b11_t 8 (b11_D8.map Prod.fst) ((b11_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I9 : LevelN false b11_T 9 b11_D9 := levelStep b11_B b11_W b11_I8 (chunks 16 b11_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C9x0
  ))
theorem b11_L : LowN false b11_R b11_T 10 := lowSearch b11_B b11_I9 (by decide +kernel)
def b12_T : Nat := 0xffffffaafeccf080ffffffaafeccf080
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18),(5,1,33)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0x3333333333333333,7,[0, 4, 2, 3, 5]) := mkSlice (w:=0) b12_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0xf0f0f0f0f0f0f0f,7,[0, 3, 1, 4, 5]) := mkSlice (w:=0) b12_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0xff00ff00ff00ff,5,[2, 0, 1, 4, 5]) := mkSlice (w:=0) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S3 : SliceN false b12_R b12_T (0xffff0000ffff,5,[1, 0, 2, 3, 5]) := mkSlice (w:=0) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S4 : SliceN false b12_R b12_T (0xffffffff,7,[0, 1, 3, 2, 4]) := mkSlice (w:=0) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S5 : SliceN false b12_R b12_T (0x1111111111111111,4,[2, 4, 5, 3]) := mkSlice (w:=0) b12_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b12_S6 : SliceN false b12_R b12_T (0x505050505050505,4,[1, 3, 5, 4]) := mkSlice (w:=0) b12_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b12_S7 : SliceN false b12_R b12_T (0x333300003333,4,[0, 2, 3, 5]) := mkSlice (w:=0) b12_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b12_S8 : SliceN false b12_R b12_T (0xf000f000f000f,4,[0, 1, 4, 5]) := mkSlice (w:=0) b12_B b10_B (lower_down b10_L) (by decide +kernel)
def b12_Z : List SliceD := [(0x3333333333333333,7,[0, 4, 2, 3, 5]),(0xf0f0f0f0f0f0f0f,7,[0, 3, 1, 4, 5]),(0xff00ff00ff00ff,5,[2, 0, 1, 4, 5]),(0xffff0000ffff,5,[1, 0, 2, 3, 5]),(0xffffffff,7,[0, 1, 3, 2, 4]),(0x1111111111111111,4,[2, 4, 5, 3]),(0x505050505050505,4,[1, 3, 5, 4]),(0x333300003333,4,[0, 2, 3, 5]),(0xf000f000f000f,4,[0, 1, 4, 5])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,b12_S8,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(5,[]),(6,[]),(4,[(0,0,2)]),(2,[]),(0,[(1,0,3)]),(1,[(1,0,1)]),(4,[(1,0,2)]),(4,[(0,0,4)]),(3,[]),(0,[(1,0,1)]),(1,[(1,0,3)]),(4,[(1,0,4)]),(7,[]),(4,[(0,2,4)]),(8,[]),(0,[(1,1,3)]),(4,[(1,2,4)]),(1,[(1,1,3)]),(4,[(0,0,2),(1,1,5)]),(4,[(0,0,4),(1,3,5)])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[(7,21),(7,11),(12,21),(7,38),(25,24),(18,11),(33,11),(18,24),(12,24),(33,21),(18,21),(12,11),(40,11),(33,38),(40,24),(25,21)],[(7,24,38,25,21,18),(7,24,21,18,11,12)],[[]])
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_P : List Nat := [259,255,258,253,262,263,3,264,256,254,257,4,315,260,261,266,265,6,2,1,9,14,0,336,5,10,16,19,21,11,22,7,8,12,13,15,17,18,314,20,267,268]
noncomputable def b12_D8 : List StD := ([
([w0,w1,w2,w3,w4,w144],0x102b502b10233802c2b502c1f02c1a02f12b02f402f1e02f40192b103191b3802191b3802c1a02f4)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D7 : List StD := ([
([w13,w0,w1,w2,w3,w4,w144],0x105390139023053901f1c01a1c013904701e7067019703191d022a0719076012b390374f001a2c1c047380),
([w0,w1,w2,w3,w14,w4,w144],0x1052d02d1031d012d0230052d01f490491a01a49012d0448064801e4801860291b2d031d0022a0181b49061b48),
([w17,w0,w1,w2,w3,w4,w144],0x1053a013a023053a01f1c01a1c013a04701e7018601929033e021d0181c067052b3a0022a4f071c380470),
([w0,w1,w2,w3,w4,w18,w144],0x10292e052e0012e021d023052e0184b01f4b01a4b012e04a4044a01e4a01860291b2e0033e021d0181b4b061b4a),
([w0,w1,w2,w41,w3,w4,w144],0x1053b013b02302a3b5900053b01f4d01a4d01f2c4d0143b044c01e4c01e2f4c018601929033e022a02a1b1d018280628),
([w0,w1,w2,w3,w4,w42,w144],0x1013c053c0013c0023053c01a5801f35801a5a0143c044e044e01e24e01860192901d191b03191b02191b018280628)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D6 : List StD := ([
([w0,w123,w2,w3,w4,w144],0x1053d013d023053d01f1c01a1c0143d04701e7018601929031d022a018280628),
([w0,w1,w236,w3,w4,w144],0x1053f013f023053f01f1c01a1c0143f04701e7018601929033e021d018280628)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
def b12_D5 : List StD := []
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := by intro s h; cases h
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
def b13_T : Nat := 0xfefefc00fefefc00fefefc00fefefc00
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b13_B b10_B b10_L (by decide +kernel)
def b13_Z : List SliceD := [(0x33333333,4,[0, 3, 2, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],[[]])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_P : List Nat := [0]
noncomputable def b13_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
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
theorem b13_L : LowN true b13_R b13_T 5 := lowSearch b13_B b13_I4 (by decide +kernel)
def b14_T : Nat := 0xfffaffc8eeeaeac8fafaeac8eac8eac8
def b14_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,17,81)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN false b14_R b14_T (0x33333333333333333333333333333333,9,[2, 6, 4, 5, 3, 0]) := mkSlice (w:=0) b14_B b9_B b9_L (by decide +kernel)
theorem b14_S1 : SliceN false b14_R b14_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,10,[4, 5, 1, 6, 3, 0]) := mkSlice (w:=0) b14_B b11_B b11_L (by decide +kernel)
theorem b14_S2 : SliceN false b14_R b14_T (0xffffffffffffffff0000000000000000,9,[4, 2, 5, 3, 1, 0]) := mkSlice (w:=64) b14_B b12_B b12_L (by decide +kernel)
theorem b14_S3 : SliceN false b14_R b14_T (0x55005500550055005500550055005500,7,[4, 1, 5, 6, 2]) := mkSlice (w:=8) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S4 : SliceN false b14_R b14_T (0x55555555555555550000000000000000,7,[4, 1, 5, 3, 2]) := mkSlice (w:=64) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S5 : SliceN false b14_R b14_T (0x30303030303030303030303030303030,7,[6, 0, 5, 4, 3]) := mkSlice (w:=4) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S6 : SliceN false b14_R b14_T (0x33330000333300003333000033330000,7,[3, 6, 2, 5, 0]) := mkSlice (w:=16) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S7 : SliceN false b14_R b14_T (0x33333333000000003333333300000000,5,[2, 6, 0, 3, 4]) := mkSlice (w:=32) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S8 : SliceN false b14_R b14_T (0x3333333333333333,5,[2, 4, 5, 3, 0]) := mkSlice (w:=0) b14_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b14_S9 : SliceN false b14_R b14_T (0xf0f00000f0f00000f0f00000f0f,5,[5, 6, 1, 3, 0]) := mkSlice (w:=0) b14_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b14_S10 : SliceN false b14_R b14_T (0xf0f0f0f000000000f0f0f0f,7,[4, 6, 1, 3, 0]) := mkSlice (w:=0) b14_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b14_S11 : SliceN false b14_R b14_T (0xf0f0f0f0f0f0f0f0000000000000000,7,[1, 4, 5, 3, 0]) := mkSlice (w:=64) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S12 : SliceN false b14_R b14_T (0xff000000ff000000ff000000ff0000,5,[6, 1, 5, 2, 0]) := mkSlice (w:=16) b14_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b14_S13 : SliceN false b14_R b14_T (0xff00ff0000000000ff00ff,5,[4, 6, 2, 0, 1]) := mkSlice (w:=0) b14_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b14_S14 : SliceN false b14_R b14_T (0xff00ff00ff00ff0000000000000000,5,[5, 2, 4, 0, 1]) := mkSlice (w:=64) b14_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b14_S15 : SliceN false b14_R b14_T (0xffff000000000000ffff00000000,5,[2, 6, 0, 3, 1]) := mkSlice (w:=32) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S16 : SliceN false b14_R b14_T (0xffff000000000000ffff0000,7,[3, 6, 2, 1, 0]) := mkSlice (w:=16) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S17 : SliceN false b14_R b14_T (0xffff0000ffff0000000000000000,5,[2, 5, 0, 3, 1]) := mkSlice (w:=64) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S18 : SliceN false b14_R b14_T (0xffff0000ffff0000,5,[3, 1, 5, 2, 0]) := mkSlice (w:=16) b14_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b14_S19 : SliceN false b14_R b14_T (0xffffffff0000000000000000,7,[3, 4, 2, 1, 0]) := mkSlice (w:=64) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S20 : SliceN false b14_R b14_T (0xffffffff00000000,5,[3, 1, 4, 2, 0]) := mkSlice (w:=32) b14_B b13_B (lower_down b13_L) (by decide +kernel)
def b14_Z : List SliceD := [(0x33333333333333333333333333333333,9,[2, 6, 4, 5, 3, 0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,10,[4, 5, 1, 6, 3, 0]),(0xffffffffffffffff0000000000000000,9,[4, 2, 5, 3, 1, 0]),(0x55005500550055005500550055005500,7,[4, 1, 5, 6, 2]),(0x55555555555555550000000000000000,7,[4, 1, 5, 3, 2]),(0x30303030303030303030303030303030,7,[6, 0, 5, 4, 3]),(0x33330000333300003333000033330000,7,[3, 6, 2, 5, 0]),(0x33333333000000003333333300000000,5,[2, 6, 0, 3, 4]),(0x3333333333333333,5,[2, 4, 5, 3, 0]),(0xf0f00000f0f00000f0f00000f0f,5,[5, 6, 1, 3, 0]),(0xf0f0f0f000000000f0f0f0f,7,[4, 6, 1, 3, 0]),(0xf0f0f0f0f0f0f0f0000000000000000,7,[1, 4, 5, 3, 0]),(0xff000000ff000000ff000000ff0000,5,[6, 1, 5, 2, 0]),(0xff00ff0000000000ff00ff,5,[4, 6, 2, 0, 1]),(0xff00ff00ff00ff0000000000000000,5,[5, 2, 4, 0, 1]),(0xffff000000000000ffff00000000,5,[2, 6, 0, 3, 1]),(0xffff000000000000ffff0000,7,[3, 6, 2, 1, 0]),(0xffff0000ffff0000000000000000,5,[2, 5, 0, 3, 1]),(0xffff0000ffff0000,5,[3, 1, 5, 2, 0]),(0xffffffff0000000000000000,7,[3, 4, 2, 1, 0]),(0xffffffff00000000,5,[3, 1, 4, 2, 0])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN false b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,b14_S7,b14_S8,b14_S9,b14_S10,b14_S11,b14_S12,b14_S13,b14_S14,b14_S15,b14_S16,b14_S17,b14_S18,b14_S19,b14_S20,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,2,5)]),(3,[]),(6,[]),(4,[]),(10,[]),(5,[]),(1,[(0,4,5)]),(0,[(0,4,5)]),(1,[(1,4,5)]),(0,[(1,4,5)]),(1,[(0,0,5)]),(16,[]),(1,[(1,0,5)]),(1,[(1,1,5)]),(0,[(1,3,5)]),(1,[(0,3,5)]),(0,[(0,1,5)]),(19,[]),(1,[(1,2,4)]),(2,[(1,3,4)]),(1,[(1,0,2)]),(2,[(1,0,4)]),(1,[(1,1,2)]),(1,[(0,0,4)]),(2,[(0,0,3)]),(1,[(1,0,4)]),(0,[(0,3,4)]),(1,[(1,1,4)]),(0,[(1,3,4)]),(1,[(0,3,4)]),(0,[(0,1,4)]),(1,[(1,0,1)]),(1,[(0,0,3)]),(0,[(0,1,3)]),(6,[(1,2,4)]),(5,[(1,1,2)]),(15,[]),(5,[(0,1,4)]),(1,[(1,2,5),(0,4,6)]),(12,[]),(13,[]),(14,[]),(5,[(0,1,3)]),(3,[(0,0,1)]),(9,[]),(16,[(1,3,4)]),(1,[(1,2,5),(0,0,6)]),(17,[]),(5,[(0,1,2)]),(3,[(0,1,2)]),(19,[(1,3,4)]),(3,[(1,1,2)]),(10,[(1,2,4)]),(20,[]),(1,[(1,2,5),(1,1,6)]),(5,[(0,0,1)]),(3,[(0,1,3)]),(11,[(1,0,4)]),(18,[]),(5,[(0,3,4)]),(5,[(0,0,4)]),(3,[(0,0,2)]),(5,[(0,0,3)]),(3,[(0,0,3)]),(3,[(0,2,3)]),(16,[(1,2,4)]),(3,[(1,0,1)]),(4,[(1,0,1)]),(4,[(1,1,2)]),(3,[(0,0,4)]),(4,[(0,0,4)]),(3,[(0,2,4)]),(4,[(0,2,4)]),(19,[(1,2,4)]),(3,[(0,3,4)]),(4,[(0,0,3)]),(5,[(0,2,4)]),(5,[(0,2,3)]),(3,[(1,0,2)]),(5,[(0,0,2)]),(1,[(0,4,5),(1,2,6)]),(6,[(0,0,4)]),(1,[(0,4,5),(1,1,6)]),(16,[(0,0,4)]),(7,[]),(0,[(0,4,5),(1,3,6)]),(1,[(0,4,5),(1,1,2)]),(4,[(0,0,2)]),(5,[(1,2,3)]),(4,[(1,0,2)]),(16,[(1,0,4)]),(5,[(1,1,4)]),(1,[(1,4,5),(1,1,2)]),(6,[(1,0,4)]),(1,[(1,4,5),(0,0,6)]),(1,[(1,4,5),(0,3,6)]),(8,[]),(0,[(1,4,5),(0,1,6)]),(19,[(1,0,4)]),(1,[(0,0,5),(1,2,6)]),(1,[(0,0,5),(1,1,6)]),(1,[(1,0,5),(0,4,6)]),(6,[(0,0,1)]),(5,[(1,1,3)]),(16,[(0,0,1)]),(11,[(1,1,4)]),(1,[(1,0,5),(0,3,6)]),(1,[(1,1,5),(1,1,2)]),(0,[(1,3,5),(0,4,6)]),(1,[(1,1,5),(0,4,6)]),(4,[(0,2,3)]),(6,[(1,3,4)]),(1,[(1,1,5),(0,0,6)]),(0,[(1,3,5),(0,2,6)]),(10,[(0,1,4)]),(1,[(1,1,5),(0,3,6)]),(0,[(1,3,5),(0,1,6)]),(6,[(0,1,4)]),(1,[(0,3,5),(1,1,6)]),(16,[(0,1,4)]),(0,[(0,1,5),(1,3,6)]),(11,[(1,0,3)]),(19,[(1,0,3)]),(16,[(1,0,3)]),(2,[(1,0,4),(0,0,3)]),(1,[(1,0,2),(0,0,4)]),(1,[(1,0,2),(0,4,6)]),(11,[(1,0,1)]),(16,[(0,3,4)]),(1,[(1,1,2),(0,5,6)]),(6,[(0,3,4)]),(1,[(1,1,2),(1,5,6)]),(16,[(0,0,3)]),(1,[(1,1,2),(0,4,6)]),(6,[(0,0,3)]),(1,[(1,1,2),(1,4,6)]),(1,[(1,1,2),(0,0,6)]),(16,[(0,1,3)]),(1,[(1,1,2),(0,3,6)]),(1,[(0,0,4),(1,5,6)]),(1,[(0,0,4),(1,2,6)]),(2,[(0,0,3),(1,4,6)]),(1,[(0,0,4),(1,1,6)]),(19,[(0,0,1)]),(1,[(0,0,4),(0,3,6)]),(1,[(1,0,4),(0,3,6)]),(1,[(1,1,4),(0,0,6)]),(6,[(1,0,3)]),(5,[(1,2,4)]),(1,[(1,1,4),(0,3,6)]),(1,[(0,3,4),(1,5,6)]),(4,[(1,1,3)]),(3,[(1,1,3)]),(1,[(0,3,4),(0,0,6)]),(1,[(0,3,4),(1,0,6)]),(1,[(0,3,4),(1,1,6)]),(3,[(1,2,3)]),(1,[(0,3,4),(0,0,3)]),(1,[(1,0,1),(0,4,6)]),(1,[(1,0,1),(0,3,6)]),(1,[(0,0,3),(1,5,6)]),(19,[(1,1,4)]),(16,[(1,1,4)]),(6,[(1,1,4)]),(19,[(1,1,3)]),(1,[(0,0,3),(1,4,6)]),(19,[(1,0,1)]),(16,[(1,0,1)]),(1,[(0,0,3),(1,1,6)]),(0,[(0,1,3),(1,5,6)]),(4,[(0,0,1)]),(6,[(1,2,4),(1,3,4)]),(19,[(1,3,4),(1,2,4)]),(16,[(1,3,4),(1,2,4)]),(0,[(0,4,5),(0,3,4)]),(5,[(1,1,2),(0,4,5)]),(10,[(1,2,4),(0,3,5)]),(5,[(1,1,2),(0,3,5)]),(3,[(1,1,2),(0,0,5)]),(5,[(1,1,2),(0,0,5)]),(3,[(1,1,2),(0,3,5)]),(10,[(1,2,4),(0,1,5)]),(1,[(1,2,5),(1,1,6),(0,4,7)]),(1,[(1,2,5),(1,1,6),(0,0,7)]),(1,[(1,2,5),(1,1,6),(0,3,7)]),(3,[(0,0,2),(1,1,5)]),(3,[(0,2,3),(1,1,5)]),(3,[(1,0,1),(0,4,5)]),(4,[(1,0,1),(0,4,5)]),(16,[(1,2,4),(0,3,5)]),(6,[(1,2,4),(0,3,5)]),(3,[(1,1,2),(0,4,5)]),(4,[(1,1,2),(0,4,5)]),(3,[(1,2,4)]),(4,[(0,3,4)]),(5,[(1,0,2)]),(4,[(1,2,4)]),(5,[(0,2,3),(1,1,5)]),(3,[(1,0,2),(0,3,5)]),(5,[(0,0,2),(1,1,5)]),(1,[(0,4,5),(1,2,6),(1,1,2)]),(16,[(0,0,4),(1,3,5)]),(1,[(0,4,5),(1,2,6),(1,1,7)]),(10,[(0,3,4)]),(5,[(0,1,4),(1,2,5)]),(19,[(0,0,4)]),(5,[(1,2,3),(0,0,5)]),(16,[(1,0,4),(0,1,5)]),(5,[(1,1,4),(0,0,5)]),(3,[(1,0,3)]),(10,[(1,3,4)]),(1,[(1,1,5),(1,1,2),(0,4,6)]),(1,[(1,1,5),(0,0,6),(1,2,7)]),(5,[(0,0,1),(1,2,5)]),(1,[(0,3,5),(1,1,6),(0,0,7)]),(10,[(1,2,3)]),(1,[(1,1,2),(1,5,6),(0,4,7)]),(1,[(1,1,2),(1,5,6),(0,0,7)]),(1,[(1,1,2),(1,5,6),(0,3,7)]),(1,[(1,1,4),(0,0,6),(1,2,7)]),(5,[(0,0,4),(1,3,5)]),(1,[(0,3,4),(1,0,6),(0,0,3)]),(1,[(0,3,4),(0,0,3),(1,4,7)]),(10,[(0,2,4)]),(19,[(0,3,4)]),(10,[(0,2,3)]),(19,[(0,0,3)]),(6,[(1,0,1)]),(3,[(0,0,3),(1,4,5)]),(3,[(0,0,1),(1,2,5)]),(4,[(0,0,1),(1,2,5)]),(4,[(1,1,2),(0,0,5)]),(19,[(1,3,4),(0,1,5)]),(4,[(1,1,2),(0,3,5)]),(19,[(1,2,4),(0,3,5)]),(19,[(1,2,4),(1,3,4)]),(3,[(0,1,2),(1,0,5)]),(10,[(0,3,4),(1,2,5)]),(4,[(0,0,2),(1,1,5)]),(1,[(0,4,5),(1,1,6),(0,0,7),(1,2,8)]),(6,[(0,0,4),(1,1,5)]),(3,[(1,2,3),(0,0,5)]),(3,[(1,0,3),(0,2,5)]),(10,[(1,3,4),(0,1,5)]),(20,[(1,1,2)]),(4,[(1,0,2),(0,3,5)]),(1,[(0,3,5),(1,1,6),(0,0,7),(1,2,8)]),(10,[(0,2,4),(1,3,5)]),(6,[(1,1,4),(0,0,5)]),(16,[(1,1,4),(0,0,5)])]
def b14_t : Tabs := (b14_C.map (mkCut false b14_Z),[(6,21),(9,58),(9,44),(3,58),(104,101),(52,101),(52,21),(3,74),(81,21),(90,58),(6,58),(6,44),(90,114),(90,74),(104,74),(3,101),(6,74),(9,21),(52,44),(52,92),(9,101),(81,101),(104,92),(104,58),(81,92),(9,92),(52,58),(90,92),(3,114),(104,114),(6,92),(6,114),(49,21),(104,44),(49,101),(49,58),(6,101),(9,74),(49,114),(81,114),(3,21)],[(52,74,58,6,21,104),(90,101,114,9,74,81),(9,114,58,3,21,90),(90,21,92,3,114,9),(81,44,92,9,101,52),(81,44,92,9,21,104),(49,74,58,3,101,90),(81,74,92,3,101,90),(3,92,58,81,21,6),(3,44,58,9,21,6),(3,44,58,9,101,6),(49,44,58,9,101,52),(81,58,92,3,21,90),(9,114,92,3,21,90),(3,92,74,9,21,6),(90,44,92,6,74,52),(90,21,114,9,58,81),(9,114,44,81,21,90),(52,74,58,6,44,90),(90,21,92,3,74,81),(104,21,101,9,92,49),(104,21,101,9,44,81)],[[]])
theorem b14_W : TabsP false b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_P : List Nat := [263,256,268,270,273,276,287,4,336,272,261,253,262,274,267,257,255,269,271,282,279,275,258,264,285,314,5,260,259,254,54,6,293,7,266,286,283,87,39,14,99,278,8,64,42,66,188,20,56,69,277,315,265,81,105,68,281,71,43,37,280,47,284,318,201,63,65,55,92,67,62,1,289,2,0,107,33,38,96,70,90,181,76,84,183,79,80,48,114,17,93,53,82,36,317,155,29,159,24,50,316,111,46,10,91,61,288,101,125,319,19,22,120,116,119,86,27,202,206,210,122,44,166,209,98,241,320,83,85,126,189,290,322,40,78,121,16,211,58,59,72,100,162,3,194,226,178,182,32,180,45,150,147,35,244,165,25,200,232,323,9,11,88,73,321,26,18,57,13,12,31,187,49,123,77,137,167,15,34,124,142,143,145,148,153,158,163,171,154,291,208,41,51,52,74,146,60,23,112,30,139,185,186,234,236,292,195,192,237,251,173,179,172,151,97,212,115,130,136,141,160,161,176,175,174,330,190,177,326,184,106,198,102,113,218,140,94,103,118,21,149,152,191,196,328,156,104,223,333,231,248,204,144,228,324,233,239,245,110,75,132,193,332,199,213,135,170,230,108,109,127,157,238,240,246,249,331,197,329,205,207,216,334,227,229,134,138,327,168,235,242,243,247,250,252,203,214,215,217,219,220,221,222,224,225,335,89,95,325,117,128,129,131,133,164,169,28]
noncomputable def b14_D11 : List StD := ([
([w0,w1,w2,w3,w4,w144,w145],0x101a1d19a1902f619a1901e2e19051b1d19a1906d1a19042b1901982a0198101981019810319b1d19a03819b1f1901c19b4b1903819b6d190198103c1b1d19a19023d19022f190228190198291901c3e19b19)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D10 : List StD := ([
([w0,w1,w6,w2,w3,w4,w144,w145],0x101a1d481902f6481901e2e3b1905181b19051a1819042b181902a82a02a8102a8102a8106481903d4a1902f3b19028181902a81019b3019b3019b1c019b6d18019b3003c181b48023d1819022f183b02281802a8190019b),
([w0,w1,w10,w3,w4,w144,w145],0x101a1d481902f6481901e2e1905181b19051a1819042b181902a5b1d19012e5b19015b4b1901281819036485b031f5b1901c5b4b190385b6d1802d7d5b05a181b480293d181902f5a1819028186b001c291819),
([w13,w0,w1,w2,w3,w4,w144,w145],0x10481b048601e2e190181b480186d0182802c92a02c9102c9102c910481b031f1d81901c2b4b1d81901828032d2c90183c0182018201820186b018201819a018190183b1900185b19018190),
([w0,w1,w2,w3,w14,w4,w144,w145],0x101a1d481902f6481901e2e19018190183d4a0182b19018401840184002ca2a02ca102ca102ca102ca10362da48031f2da1901c2b4b2da1901819b0184032d2ca0183c0182018200182018290182),
([w17,w0,w1,w2,w3,w4,w144,w145],0x10481b048602e2b4b3b5801840184018402d92a02d9102d9102d910481b031f3b1901c3b2b4b0184032d3b2d90183c01820218018201829018201819a0183d19001840185b190181c190),
([w0,w1,w2,w3,w4,w18,w144,w145],0x10581a03b61903b1f4a03b2f03b1e005181b190581a03b281903b2f02ea2a02ea102ea102ea102ea103b303b303b1c03b1c03b3802ea105a181b480583d0021802281805a182ea1903b3),
([w190,w0,w1,w2,w3,w4,w144,w145],0x10481b048604a3d0184018401840481b04a104a101840481b04a1f0582b018404a10183c02180182018201829018201819a00182f3b01850185b190183190),
([w0,w1,w2,w3,w4,w144,w146,w145],0x101d481901d483d4a002f6481902b4b581901e583d1905181b1906d181905183d4a042b181902992a029910299102991029910361ba4801c1ba19031ba1901c1ba4b580382c181ba02991079181b4800218022f1858022818029182991901c3e1819),
([w237,w0,w1,w2,w3,w4,w144,w145],0x1019a1d019a601e2e6819019a4180184018402cf2a02cf102cf102cf1019a6031f1df1901c2b4b1df190184032d2cf019a0182018201820182901820018190182f3b01850185b190183190),
([w0,w1,w2,w3,w26,w4,w144,w145],0x101a1d1e81902f63b1901e2e3b190181b190183d4a0182b190181b190186d0182c003e82a03e81011e5b3e80181980186d019b7d019b38019b7d0019b019b380183c018201820186b018201829019b218),
([w0,w1,w2,w3,w4,w30,w144,w145],0x10581a03b61903b1f4a03b61903b4b0051b1d1cb190581a03b41903b419038e2a038e1038e1038e1038e1019b7d019b1f580019b019b7d019b1c03c1b1d1cb190583d03b291803b4b02281902938e19019b1c),
([w0,w1,w2,w3,w4,w144,w147,w145],0x101b1d681901d681f19002f63b1901e3b1901e3b1f4a051b1d6819051819051f4a19042b3b1902bd2a02bd102bd102bd102bd1019b30019b019b4b58019b38019b303c1b1d68190291819021f4a19022f3b190228190292bd19019b3),
([w0,w1,w2,w41,w3,w4,w144,w145],0x101a1d1ed5802f61ed1901e2e5805181b19051a18580418061ed1901a58190002ce2a02ce102ce102ce102ce10361ed3b031f3b1901c3b2b190382c183b04d3b1902ce103c181b1ed023d1819022f183b022818021819029182ce1901c3e1819),
([w0,w1,w2,w3,w4,w42,w144,w145],0x10581a018190184a1903b2b03b4b0018401840041802a1b4fd0583d01819803b4b018403b303b301819b03b1c018403b30183c0182018201820182018290182),
([w0,w1,w2,w175,w3,w4,w144,w145],0x104a1a0582b04a3d0681b05180582b04a19a004a2b3b004a2a04a104a104a104a10681b04a3190582b03846d181c904a381904a10681d04a3d0582b021846d04a21904a291901c3e1819),
([w0,w1,w2,w3,w4,w144,w176,w145],0x10181b1901a1d68002f658190181e1901e2e58018500518018503982a039810398103981039810362db6801819b031f2db1901c2b4b582db0185032d4a3980183c0182018201820182018290182),
([w0,w1,w2,w150,w3,w4,w144,w145],0x1019a1b019a2b1901e2e6819019a051a1868042b1819001a681902b4b3b19002ad2a02ad102ad102ad102ad2a019a1b031f19d1901c19d4b1903819d181904d19b19d1902ad1019a218023d1819022f1819021844803c1819029182ad1901c3e1819),
([w0,w1,w2,w3,w177,w4,w144,w145],0x104a1f0586680581e04a19a000681b04a1f0581e04a6d1804a2a04a104a104a104a10681b04a1f0581e04a190382c3b1904a10681d04a2190584b04a21902281904a291901c3e3b19),
([w0,w1,w2,w3,w4,w144,w178,w145],0x103b190581a003b2b00581e051b1d681903b4190581a03b2b02eb2a02eb102eb102eb102eb103b303b303b303b1c03b3802eb103c1b1d681903b2180583d03b2b0228190292eb1903b3),
([w0,w1,w2,w3,w151,w4,w144,w145],0x1019a3d58019a02e582b68001a58190019a419051a5819042b3b1902c181902ba2a02ba102ba102ba7f02ba1019a6031f3b1901c3b2b1904d3b190382c3b1902ba1019a6023d4819022f483b079481902284819029482ba1901c3e4819),
([w0,w1,w2,w3,w4,w238,w144,w145],0x1019a00019a2b5804a3d04a2f3b019a1b04a1a04a5180582b019a1b04a104a7f04a104a1019a1b04a31904a3190582b0382c1be1904a1019a1d04a3d04a79190582b0228481904a291901c3e4819)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D9 : List StD := ([
([w0,w1,w6,w10,w3,w4,w144,w145],0x10481b048601e2e7c6c0184018401840481d05b105b10186d048603d3a4a1902f7c3a190182802a80481b05b305b1c018405b2d00181b480183d190182f7c0182800018),
([w1,w6,w10,w3,w4,w144,w145],0x101a1d481902f6481901e2e7c1905181b19051a1819042b181905b205b205b205b205a648190293d1905a2f7c1906b28181902a805b305b305b1c05b6d1805b3e0),
([w0,w1,w6,w2,w3,w4,w144,w146,w145],0x101d4801d48002f602b4b3b3a01e396c051806d180518042b02a1b012a85b0139011e014064801ba03d1ba4a02f584f0281802d29919e03601c1ba031ba01c1ba02c18032d0079180018022f022801819e19001ba),
([w0,w1,w239,w6,w2,w3,w4,w144,w145],0x101a1d02f601e2e0181b3a01a6c02b2c02a1b0139011e0128063a03d3a02f3a01802d28e388063a01f6c03a2b4b0012a85b0036031f01c1d802c18032d001803c18023d022f022801828e19001d801d8),
([w0,w1,w239,w2,w3,w4,w144,w145],0x101a1d7b1fa02f63a01e2e5d7b0181b1901839190182803882a0388103881038810619a5d1fa1901f4a5d7b1902b4b3b5d1900388101d8301d8301d81c01d83801d830180183c01820182018203886b1801d801d83),
([w0,w1,w47,w6,w2,w3,w4,w144,w145],0x101a1d02f602e2b6c051b1d051a042b02a1b0139012b2dd014063a03d4f1b803b0283a02d2af7e063a03d1cd0043a012a85b0036031f01c3b02c31cf032d001c3b03c1b1d023d022f022803a22af19003b03b),
([w0,w1,w47,w2,w3,w4,w144,w145],0x101a1d4f1b803b2b03b1f19051cf1b3a051a1cf1b803b2b02dd2a02dd102dd102dd1061cc19a1903d4f4a190041cf7e1902dd103b303b303b1c03b3802dd103b1c03c1cf1b1cc023d1cf4f03b2b02281cf02dd291903b03b3),
([w0,w1,w240,w6,w2,w3,w4,w144,w145],0x101a1d02f601e2e051b1d051a042b02a1b012e011e01406681bc03d1b802f1b802838a7b02d3894a01d481b8002f1b805181b8012a85b0036031f01c2b4b02c338a032d00319b1803c1b1d023d022f022803a23891900219b1801c3e),
([w0,w1,w6,w2,w3,w4,w144,w152,w145],0x103a1b1901d391f002f603a2b1901e391f051b1d03a41905391f042b02a1b012a85b2d80139011e014061bc69003d18c02f4f1b80283a02d19e18c0360031f01c1ba02c33f032d003c1b1d0023d022f022803a219e19001ba),
([w0,w1,w2,w3,w4,w144,w152,w145],0x101b1bc691901d1bc391f002f64f1b802b4f3b1901e4f391f053f1b69043f3a19053f3918c042b3f4f02d82a02d8102d8102d8102d8101ba3001ba301ba1c01ba3801ba303c3f1b1bc0023d1ba3f022f3f1b802283f02d8291901ba3),
([w0,w1,w241,w6,w2,w3,w4,w144,w145],0x101a6c02f601e2e053a051a042b02a4c0139011e01404803d1bc6902f3a0283a02d29b38d001f6c02f3a053a02a2a85b0036031f01c1df02c329c032d004803c48023d022f022804829b19001df01df),
([w0,w1,w241,w2,w3,w4,w144,w145],0x104839190484c01e2e1da1bc048419051a29c1bc042b3a0484c013929b38d011e29b38d01429c38d001f1bc691902f3b1da190529c691902a29b38d01df301df301df1c01df3801df30480483c0482048204820482901df01df3),
([w0,w1,w6,w2,w41,w3,w4,w144,w145],0x101a1d02f601e2e0518051a018063a01a1cd0002a1b0139011e014012a85b063a03d7b4f02f3b0281803a1902d2ce18f036031f01c3b02c1803b3a19032d003c18023d022f0228021801818f190018),
([w0,w1,w6,w2,w175,w3,w4,w144,w145],0x101a1d02f601e1b80518018042b01d1bc002b1b8002a1b0139011e0140118c061bc03d18c02f1b80186c19018c3a1902d18c036031c901c1c901c91801c918c19032d003c18023d022f0218021801818c19001c9),
([w0,w1,w6,w2,w150,w3,w4,w144,w145],0x101a1b4802f3a01e2e018051a042b001a6c03a2b4b002a1b0139011e01402a2a85b0483a1903d7b6902f3a0183a1903a1902d2ad18a0319d031f01c19d019d18019d3a19032d003c18023d022f021803c1801818a190019d),
([w0,w1,w6,w2,w3,w177,w4,w144,w145],0x101d1bc061bc03b01d1bc00051b1d051f18c041e4b06d1818c02a1b012e011e0118c014061bc01f18c03b6c19018c3a190285c7b02d18c036031f01c3b03b18c1902c35c032d003c1b1d026c021e4b023a0228018c6c19003b),
([w0,w1,w6,w2,w3,w151,w4,w144,w145],0x101a4c1b804802e71bc001a1cd0053a051a042b02c3a02a4c013901707f2a85b014064803d4f5802f3b03a190283a02d2ba18b036031f01c3b03b3a1902c35e032d003c48023d022f07948022804818b190048),
([w0,w1,w6,w2,w3,w4,w238,w144,w145],0x104800071b801e1b8071b8051b1d051a051818c042b02a1b013907f18c0170140486c1903d18c018c3a1902f1b802818e7b02d18c031be031be031be01c1be02c318e032d003c48023d07948022f022804818c19001be),
([w0,w1,w10,w3,w4,w18,w144,w145],0x10481b0484c07c1f4a0484c07c1e0018401840182801840481d0783902ea07c1190186d0481b07c307c1c07c1c018407c30185a018397800180186b001837c),
([w0,w1,w10,w3,w4,w144,w146,w145],0x10481d0481b00484c074b781bf1901e78391901840186d018401840481d0299012994a190119e4b1bf0186d0481b01c19e6c190319e6c1901c19e4b78018402d7d19e0181b480018018778018280018319),
([w0,w1,w10,w3,w4,w30,w144,w145],0x10781a07c4c1907c1f4a07c4c1907c4b0056a1b3a0781a07c41907c41905b105b105b7c1905b105b105b4d05b1f78005b05b4d05b2d05a6a1b1a80783907c1807c4b06b286a005b1c),
([w0,w1,w10,w3,w4,w144,w147,w145],0x101b1d7a6c1901d7a4a1900767a1901e7c1de1901e7c1f4a053f1b188053f18819053f4a19042b3f18805b105b1905b105b105b105b3005b05b4b7805b3805b2d05a3f1b7a0293f6c190293f6c1905a2f3f7c06b283f005b3),
([w0,w1,w51,w10,w3,w4,w144,w145],0x101a1d1880763a01e2e1de0181b190186d0182805b105b105b101804c3a481901a1884a1902b3a7c190005b305b305b1c0182805b2d05b380185a018290185a0186b002c901835b),
([w0,w1,w242,w10,w3,w4,w144,w145],0x101a1d2cc78062cc1bf1902e784b190529d1b19051a29d780429d1de1905b105b105b05b101b1d2cc1bf1902e781bf1900429d1bf19005b305b305b1c05b3805b7d05b1c05a29d1b2cc0293d1bf05a2d97c1906b2829d002d905b3),
([w0,w1,w243,w10,w3,w4,w144,w145],0x104a1f078704a2e0538b1b1ab04a1f078705b105b05b105b104a48004a77c04a18005b305b305b1c05b3805b7d05b305a38b1b48c04a29190782b06b2838b004a19805b3),
([w0,w1,w244,w10,w3,w4,w144,w145],0x10481d0484c01e2e1bf048419051a1ab2df042b3a04805b105b105b1001a1ab6c19073a7c19053a181900484c05b305b1c05b3805b2d05b30485a048290485a04829002cf04835b),
([w0,w1,w10,w41,w3,w4,w144,w145],0x101a1d28f780763a01e2e78018401840180628f3a1901a78188190002a4c28f3a012e18f780118f1de19018280118f3a1903618f28f031f18801c18f7c19018404d18f3a1902d7d18f0185a018290185a0186b0185a0018319),
([w0,w1,w10,w175,w3,w4,w144,w145],0x104a1a078704a390184018018404a48004a2b7c001ab1d04a390784b0186d04a5b01ab1b04a3190787018404a381902d7d1ae0185a018290185a0186b018290018319),
([w0,w1,w10,w150,w3,w4,w144,w145],0x10481b04871901e2e1ab18801801840184001a1ab18819074b3a7c190048119012e18a1ab0118a4b1901811902a18a3a190481b031f18801c18a4b3a018404d18a3a1902d7d18a0185a018290185a0186b0185a0018319),
([w0,w1,w10,w3,w177,w4,w144,w145],0x104a1f0784c1ab0781e04a480001ab1b04a1f0781e04a1801ab1d04a2e0784b04a5b01281de01ab1b04a1f0781e04a190382c5c1af02d7d7c1af01ab1d04a29190784b04a1906b285c001c7c6c19),
([w0,w1,w10,w3,w4,w144,w178,w145],0x107c190781a007c700781e056e1b18807c4190781a07c702a4c1bf07c1190783907c119012818807c307c307c307c1c07c3807c305a6e1b1ab07c180783907c2b06b286e007c3),
([w0,w1,w10,w3,w151,w4,w144,w145],0x1048397804802e7871ab001a781bf190048419051a5e78042b3a02c5e3a190484c012e18b780118b1bf1907f18b3a1901283a0484c031f18b1901c18b7c1904d18b3a190382c5e18b02d7d18b0485a048290485a0485a048290048319),
([w0,w1,w10,w3,w4,w238,w144,w145],0x10480004877804a3904a77c0481b04a1a04a1807870481d04a3904a5b0784b01281880481b04a31904a31907870382c18e1bd02d7d1bd0485a048290484a190485a048290048319),
([w0,w1,w123,w2,w3,w4,w144,w145],0x10481b0484c01e2e1ac2cd0181b480186d0182802882a0288102881028810481b01f4a3a1ff19074b3a3b1901d80288101d84801d81f1901d84b1901d81801d8128800183c0182018201820186b01d801d8218),
([w0,w123,w2,w3,w4,w144,w145],0x10481b0484c01e2e190181b480186d0182802882a0288102881028810481b031f1901c74b1901828028810183c01820182018202886b180182),
([w0,w1,w125,w3,w4,w144,w145],0x10481b0484c01e2e190184018401840481b05b105b102c90481b05b305b1c018405b30183c01820182018202c90182),
([w0,w1,w2,w3,w53,w144,w145],0x10481b0484c03b1e01840184018280481b0583903b701840481b03b303b1c018403b30183c0182018201820185a0182),
([w0,w1,w2,w3,w4,w144,w194,w145],0x10481b0481b00484c01e4f3b1901e4f1901850186d0185018502892a028910289102891028910481b032cb4e19034e2cb1901c74b4f1ec0185032d2890183c0182018201820182018290182),
([w0,w1,w2,w3,w4,w194,w145],0x10481b0484c01e2e1901850186d018502892a0289102891028910481b031f2cb1901c2cb4b190185028910183c018201820182028929180182),
([w13,w0,w1,w2,w3,w4,w30,w144,w145],0x101a1d061a801f1ec061a802e1ec006a5d01a6d02c6a02c6a02a1b013901ac2c9014b28e012804d601f1ec001d804d2c02d7d03c6a023d06a2026a022806b6a01c1d806a1cb06a1ec1906a3b06a3b006a5b01d86a190),
([w13,w0,w1,w2,w3,w4,w144,w147,w145],0x107a1b01d7a007601e1ac28d01e1f1ac03f1b7a03f1ff1906d3f02b2c02a1b012c928e4eb011f28e0170128036001d801d84b1ec0382c032d03c3f03f2023f022f022806b3f01d8303f6803f4e1903f4e1903f3b003f5b01d83f190),
([w13,w0,w1,w2,w3,w177,w4,w144,w145],0x101d1a9061e1a901e2e01d487b0005c7b06d5c02c5c06d5c02a1b012e011e012c928e0128036031f01c1e4b07b2cd190382c032d03c5c025c025c025c022806b5c01c1db05c6805c7b1905c3b05c7b19005c1af1905c2cd190),
([w13,w0,w1,w2,w3,w4,w144,w178,w145],0x101ac18d1901a1d0076001e2e06e5d06e1ac1901a6d02b2c02a1b012c928e01390170128036031ac031ac01c1ac0382c032d03c6e026e023d022f022806b6e01c1db06e6806e3b06e4e1906e3b006e1d91906e1ac190),
([w0,w1,w2,w3,w14,w4,w30,w144,w145],0x101a1d063a01f1bb063a02e1bb006a1da1903d1bb06a1bb1906a1bb19056a051a046a046a002a1b013901bb2ca014b1bb0138e6a01404d601f1c1bb002da01c2da04d2da02d7d03c6a023d03e6a026a002280296a01c3e),
([w0,w1,w2,w3,w14,w4,w144,w147,w145],0x101b1d483a01d188007601e1de01e1f19f03f691903f1881903f4a02b3f4f053f053f053f042b002a1b012ca3dd4ec011f3dd017012bd3f014036002da02da4b1bb0382da0382da032d03c3f0293f023f022f002280293f03e3f),
([w0,w1,w2,w3,w245,w4,w144,w145],0x101a1d28f1bb02f61cc02e4f2b190628f7e1903d4f4a190018401840184018403af2a03af103af103af103af103628f19f031f19f4f01c19f2b1901c19f3a190184032d19f3af0183c0182018201820182018290182),
([w0,w1,w2,w3,w246,w4,w144,w145],0x1048391904871901e2e1da1dc001a694a19071da3b1901840184018404801fd2a01fd101fd101fd2a01fd1048329e031f596901c594b1da0319b59190184032d1fd0183c018201820183c0182018290182),
([w0,w1,w2,w3,w246,w4,w144],0x101e2e1901a1d190761901840184018401fd101fd101fd2a01fd1031f29e1901c29e4b1903629e19018401fd1018201820183c018201fd29180182),
([w0,w1,w2,w3,w14,w177,w4,w144,w145],0x101d1dc061dc01e2e01d1dc0005c1dc1905c4a05c7e1905c4a055c055c045c05c4002a1b012e011e012ca3dd015c7e014036031f01c1e4b01bb1de1901c5c1af03845c032d03c5c025c025c025c002280295c01c3e),
([w0,w1,w2,w3,w14,w4,w144,w178,w145],0x1019f1881901a1d0076001e2e06e1da1906e19f1903d1bb02b19f056e046e051a042b002a1b012ca3dd0139017012eb6e0140360319f0319f01c19f01c19f03819f032d03c6e026e023d022f002280296e01c3e),
([w0,w1,w2,w3,w14,w151,w4,w144,w145],0x101a4c1bb04802e71dc001a188005e481903d5e5802b5e7e05e5919055e051a042b05e4002a4c013901707f2ca3dd012ba5e014036031f01c3a04d3a01c5e18b03845e032d03c5e023d022f05a5e00480295e01c3e),
([w0,w1,w2,w3,w14,w4,w238,w144,w145],0x104800071bb01e1bb071bb018e481903d1bb018e4a02b1bb0518e051a0518e042b002a1b013907f2ca3dd0170118e4a014031b1d03188033a01c74b01c1be18e038418e032d03c18e023d018e1bb19022f004802918e01c3e),
([w0,w1,w247,w2,w3,w4,w144,w145],0x10481b0484c03b4b01840184018403d92a03d9103d9103d910484c03d1b83a1903b2b018402d2af1983d90481b03b1f1903b1c018403b1c00183c0182018201820182903b0182),
([w0,w1,w236,w3,w4,w144,w145],0x10481b0484c01e2e780184018401840481d05b102d901840481b05b305b1c018405b30183c01820182018202d90182),
([w0,w1,w2,w3,w4,w144,w196,w145],0x10481d0481b00484c0584b0581e018401840184018403de2a03de103de103de103de10481b034e19b1905831905870184032d4e3de0183c058018201820182018290182),
([w17,w0,w1,w2,w3,w4,w144,w147,w145],0x107a1b01d7a002f603b4f1903b4b053f053f053f042b02a1b04f2d9011f2af012b4b014036003b03b34b0382c032d03c3f0293f023f03b02280293f03e3f03f6803f4e1903f4e190043f03f5b03f3b190),
([w0,w1,w2,w248,w3,w4,w144,w145],0x10581a03b703b1e0181b1901858018280628f5d190581a018003ef2a03ef103ef103ef1013ef03b303b303b1c0182803b4d03b30183c01820182018201820185a0182),
([w0,w1,w2,w150,w3,w4,w18,w144,w145],0x101a19c0486f1902e19c076f01e2e0018051a0186f190418001a5d19c06f591906f7002a1b0139012ad18a01701402a2ea3cf036f031f01c6f01c6f0386f04d3b6f032d07918023d0018021805a1805a1801c3e),
([w0,w1,w2,w3,w4,w249,w144,w145],0x10485800581a0484c03b1e0480484190581a055e591903b7049e2a049e107f49d5b49e03b70145e49d0484c03b303b303b1c03b3803b30483c04820487904820482048290482),
([w0,w1,w250,w2,w3,w4,w144,w145],0x10481b0484c04a3d0184018401840481b04a104a101840481b04a1f0582b018404a10481b04a1f0587018404a100183c0182018201820182901820182),
([w0,w1,w251,w3,w4,w144,w145],0x10481b0484c04a390184018401840481b05b105b101840481b05b305b1c018405b30183c018201820182018290182),
([w0,w1,w2,w3,w4,w144,w146,w147,w145],0x104e1b6801d6801ba01d680007601e4f04e4b4f01e4f051b1d05182c806d188053f4a042b02a1b04e299014a014a01701403600381ba01ba01ba580382c032d0791b1d0291ba18004a022f02280296c03e199),
([w0,w1,w2,w3,w4,w146,w147,w145],0x10391d7a1b6901d7a691901ba0767a4f01e4f3919074b4f1f3b053f1b69053f393ff06d3f3ff19042b3f4f048b2a0394e4a48b0119e4a01719e4a0143f4a01ba3001ba301ba4b5801ba3801ba30793f1b7a0293d1ba3f0022f3f5802283f0293f19e1901ba3),
([w0,w1,w2,w3,w4,w144,w146,w152,w145],0x104e691901d69001d690007604e4f1904e4b4f01e4f051b1d04e2c81906d1ff05393f042b02a1b04e2990119e18c0139017014036001ba031ba01c1ba0382c032d0791b1d00023d022f02280296c01c3e),
([w0,w1,w2,w41,w3,w4,w144,w146,w145],0x101d2c801d3928f007604f71901e4f05180184f19051801806484f04f1904f39190002a1b012ce18f01390170140129919e03601c18f4f03394f01c7580382c04d1ba6c032d079180018022f022802180291801c3e),
([w0,w1,w2,w252,w3,w4,w144,w146,w145],0x101d1ff01d393da007602c874b01e2c80181b6901806d1802b6d4f01d4869001802b4f58002a1b0138f0139017016d180129919e03601c1ff1ce033ff01c74b0386d4e0381ba4ed032d079180018022f021802180291801c3e),
([w0,w1,w2,w252,w3,w4,w144,w145],0x101a1d3da7b07628d01e5d7b190181b190186d01871901d3da5d1901802b5d3b190038f2a038f1038f1038f1038f10361ce3da031ce1881901c1ce4b5d01831ce0381ce18819038f10183c0182018201820182038f29180182),
([w0,w1,w2,w150,w3,w4,w144,w146,w145],0x104869190481b0071b690694b3a01e396801801869190518042b006919068691906958002a1b012ad18a013901701402a29919e031b4801c19d6903396901c74b03841804d1ba6c032d079180018022f021801869190291801c3e),
([w0,w1,w2,w3,w177,w4,w146,w145],0x10681d0584c680584b04a48000681b06d5c2c8190581e04a1804a2a04a104a104a104a10681b01c1f1b94f0581e04a190382c5c1b904a10681d00584b04a3902285c04a291901c3e6c),
([w0,w1,w2,w3,w253,w4,w144,w146,w145],0x101d1cd01d391a90064b4f05804f394b01d484f004f394a0051b1d06d2c805395c044b4f04184f02a1b017e4f0139014b580129919e01403601c1b94f03394f01c4b4e01c1cd0382c032d0791b1d0058024b5805802280291bf01c3e),
([w0,w1,w2,w3,w253,w4,w144,w145],0x10581f0584c190582e01d1a97e19058390055c1b3a0581f058419045c7e1903b92a03b9103b9103b9103b910361ea1a90581f05831ea01c1b93a190382c5c1b903b9103c5c1b1a9058390584b05802285c0295c3b91901c3e3a),
([w0,w1,w2,w3,w151,w4,w144,w146,w145],0x10484f1904858004804f71904f3968004f1904f39190054c6906d28d05395e042b02c184f02a4c012ba18b013901707f29919e01403601c18b4f03394f01c75804d1cd0382c032d079480048022f0794802280294801c3e),
([w0,w1,w2,w3,w4,w144,w254,w146,w145],0x10480001d480048071d4f0694b1cd071b94f01e3968051d6906d1ff051869053918e042b02a1d4801694ee07f29919e0139017014031d4e01c5969036c03396901c74b0382c032d079480068048022f02280294801c3e),
([w0,w1,w2,w3,w4,w144,w254,w145],0x100481d048048719071da3b19068390484190518e59190681a042b2c803df2a03df7f03df103df103df104831eb035919b1906831901c594b1da0382c18e59032d593df0483c068048204820482048290482),
([w0,w1,w255,w2,w3,w4,w144,w145],0x10481d0484c01e2e1e91bc0184018401840481d013929b38d01729b38d018401df01f1bc6c19073b591e919018402d29b38d01df301df301df4b1901df1801df300183c0182018201820182901df01df3),
([w0,w1,w256,w3,w4,w144,w145],0x10481b0484c01e2e1ab1901840184018402cf05b105b101840481b05b305b1c018405b30183c01820182018202cf0182),
([w0,w1,w2,w3,w4,w144,w257,w145],0x10481d0481d00484c074b4f3b19068719018401840184018402982a029810298102981029810484c034e19b1906831901c4e4b1f90184032d4e2980183c068018201820182018290182),
([w0,w1,w2,w3,w4,w257,w145],0x10481d0484c02e74b1901840184018402982a0298102981029810484c031f2de1901c74b2de190184029810183c018201820182029829180182),
([w237,w0,w1,w2,w3,w4,w30,w144,w145],0x101a1d061cb01f1f9061cb02e1f90056a051a046a046a02a4c013901e92cf014b29b01404d601f1f9001df04d2c02d7d01cb023d03e6a026a02280296a01c3e006a1f91906a3b06a3b056a06a5b01df6a190),
([w237,w0,w1,w2,w3,w4,w144,w147,w145],0x107a691901d7a007601e1cd01e1f1e9053f053f053f042b02a4c0692cf011f29b017014036001df01df4b1f90382c032d0680293f023f022f02280293f01993e003f4e1903f4e19073f3b053f03f5b031df0),
([w237,w0,w1,w2,w3,w4,w144,w178,w145],0x1018d1e91901a1d00760068056e046e051a042b02a4c012cf29b0139017014036031e9031e901c1e90382c032d068026e023d022f02280296e01c3e006e3b06e4e19071e9056e06e1d919031e90),
([w0,w1,w2,w150,w26,w4,w144,w145],0x101e81b01e871901e2e6f1dd01e81b01840184001a6d18802c594b6f001e81b013918a2ec01718a2ec018402a18a6d59019d4d019d38019d4d0019d4d019d3801e818018201820181db0183c01829019d218),
([w0,w1,w2,w3,w258,w4,w144,w145],0x101a1d4f28a03b703b1e061cc19a1901a4f4a19001840184018403b02a1b18f7e013918f7e03b70118f1987e018403b303b303b1c03b4d018403b30183c0182018201820182018290182),
([w0,w1,w2,w3,w259,w4,w144,w145],0x101e81b01e871901e2e6f1dd001a1dd6919074b6f591901e81b01840184019d01e81b013918a2ec01718a2ec02a18a2ec0184019d3019d3019d1c01e8019d38019d301e818018201820183c018201829019d3),
([w0,w1,w2,w3,w26,w177,w4,w144,w145],0x101d1dd061dd03b01d1dd0005c1b1dd05c4a05c1e3b05c4a05c1b1dd06d5c02c5c06d5c002a1b012e011e013e85b02d5c7e016d5c04d60381f04d3b03b28a19003b02d7d03c5c025c025c025c01db5c025c0295c03e5c),
([w0,w1,w2,w3,w26,w151,w4,w144,w145],0x101a4c28a01e802e71dd001a188001e85e1901a5e5802b3b05e591901e85e1901a6d02b2c02c5e002a4c013901707f3e85b02d2ba5e016d5e04d60381f04d3b04d3b003b02d7d03c5e023d022f0795e01db5e025e0295e03e5e),
([w0,w1,w2,w3,w26,w4,w238,w144,w145],0x101e8000728a01e28a0728a01e81b01a28a018e4a02b28a01e81b01a6d06d18e02b2c002a1b013907f3e85b01702d18e4a016d18e04d1be0381be01be28a1904d1be001be02d7d03c18e023d07918e022f01db18e0218e02918e03e18e),
([w0,w1,w2,w41,w3,w30,w144,w145],0x10581a03b703b1e056a5d0581a03b70649f5d190581a0002a1b49f4ef0583903b70146a5d0118f4b5d03b4d03b1f58003b4d03b4d03b1c03c6a1b49f0583903b2b02286a026a3a190296a18f1903b1c),
([w0,w1,w2,w260,w3,w4,w144,w145],0x10581a03b703b1e056a5d0581a03b7061fa19a190581a03b7002a1b18f4f80583903b70146a5d0118f1985d03b303b303b1c03b3803b4d03b303c6a1b1fa0583903b2b02286a026a3a190296a18f1903b3),
([w0,w1,w2,w150,w3,w4,w30,w144,w145],0x101a19c01cb6f1901f19c01cb6f1902e19c001cb051a045d045d001a19c06f591906f5919002a1b013906f2ad014b18a01402a38e5b04d19d01f19c0019d04d19d04d19d02d7d03c1b6a023d03e186f024b6f0241a803c3a0293a01c3e),
([w0,w1,w2,w3,w151,w30,w144,w145],0x101cb5801cb4c03b6800581a001cb4190581a03b702c3a4b1901cb4c0583903b707f18b3ba01418b3ba01cb4c03b1f58003b4d03b4d03b1c01cb4c0583903b2b0791a83a1902283a0291a818b1903b1c),
([w0,w1,w2,w3,w4,w261,w144,w145],0x101cb5800581a01cb4c03b4b01cb01cb4190581a02c3a181903b701cb4c0583902a18b3ba03b701418b3ba01cb4c03b301cb03b1c03b3803b301cb4c0583903c1a83a1903b2b02283a0291a818b1903b3),
([w262,w0,w1,w2,w3,w4,w144,w147,w145],0x107a1b01d7a007601e1de01e1f4fa053f053f053f042b02a1b0148d011f3890170140360031f034b74f90382c032d05a3f0293f0293f03e2f06b280293f01993e03f68003f19b02f3f3b053f03f5b019919b4a0),
([w0,w1,w2,w3,w4,w144,w147,w152,w145],0x104e691904e1b69001d690007604e4f1901e4f01e4f051b1d04e18819053f3a056c042b02a1b04be104e18c4be011f19e0170140360001ba01ba4b4f0382c032d03c1b1d00293f021f1ba022f02280296c01993e),
([w0,w1,w2,w41,w3,w4,w144,w147,w145],0x104f1b3a01d1f58007601e3b01e3b051b1d05185d051f5803b067a4f04f1904f1f190002a1b04f2ce011f18f017014012bd5b036003b03b3580382c03b4f19032d03c1b1d029184f021f4f022f0228023f3cd02918801993e),
([w0,w1,w2,w175,w3,w4,w147,w145],0x10681b05870581e0681b051a1c93f058704a1f004a3b004a2a04a104a104a104a101c93001c95801c93801c93801c930681d0293d6c0582b023f46d04a21904a291901c93),
([w0,w1,w2,w3,w4,w144,w147,w176,w145],0x103f1b6804e1b6802db01d680007601e4f01e4f01e4f053f0053f04a02b2c02a1b014a04e398014a017015036032db002db02db580382c032d03c3f023f0293f023f022f02280293f01993e),
([w0,w1,w2,w160,w3,w4,w144,w147,w145],0x101b1d1fa3a01d188007601e1de01e1f2e8051b1d053f051f1c9042b01b1d7a69001c902b3b4f002a1b013bb011f1ae017014012bd5b036001c901c94b49a0381c90381c9032d03c1b1d0293a023ff022f021ff021ff02918801993e),
([w0,w1,w2,w160,w3,w4,w144,w145],0x101a1d7b1fa0763a01e2e81f7b053f5d051a7b042b5d01b1d1fa19a1901c902b2e85d19003bb2a03bb103bb103bb103bb101c9301c9301c91c01c93801c93801c9303c3f1b1fa023d2c8022f3f2e8023f419023f3a1903bb291901c93),
([w0,w1,w2,w3,w4,w144,w147,w263,w145],0x103f1b6904e1b69001d690007601e4f01e4f01e4f053f0053f053f02b2c02a1b04bf104e4bf011f4e0170150360002db02db4b4f0382c032d03c3f06b3f0293f023f022f02280293f01993e),
([w0,w1,w2,w150,w3,w4,w144,w147,w145],0x10681b0681b1f0071b6901e28d01e1f6f06805185d051f68042b0069190681f0693b002a1b0692ad011f18a01701402a2bd5b0319d0019d019d4b19c03819d019d6919032d03c1b3f0291869021f69022f0247a03c2cd02918801993e),
([w0,w1,w2,w3,w182,w4,w144,w147,w145],0x104f1b1cd01d1f580061e4f03b01e3b067a4f003b0051b1d051de051f58041e3b02c3f4f02a1b04f7e399011f1af011e012bd5b014036003b03b3580580382c032d03c1b1d0294f1de021f4f021e4f021cd02280291de01993e),
([w0,w1,w2,w3,w182,w4,w144,w145],0x10581f03b4c1903b1e061cc19a1903b00528d1b1d0581f03b1e02c1de181903992a0399103991039910399103b303b303b1c05803b380399103c1b1d1cc1cd05821903b219021cd1819022828d0399291903b3),
([w0,w1,w2,w3,w151,w4,w144,w147,w145],0x104f591904f58003b03b4f1903b68004f1904f1f190054c69055e3a051f58042b02c3f4f02a4c04f2ba011f18b01707f2bd5b014036003b03b35803b4f190382c032d03c4c680295e4f021f4f022f0793f4c8022802911901993e),
([w0,w1,w2,w3,w4,w238,w147,w145],0x10681b0005870581e04a3b0681b051a18804a1f058704a2a04a104a7f04a104a101be3001be301be5801be3801be30681d0293d7a6904a79190582b02287a18804a291901be3),
([w0,w1,w2,w3,w4,w144,w264,w147,w145],0x1068000681b1f001be071b4f01e1cd073b4f01e1f69051b6805693a053f69051f68042b02a1b0693bc02a2bd5b011f1bd017014031be006801be01be4b3dc0382c032d03c1b690297a6903c6c021f69022f02280296c01993e),
([w0,w1,w2,w3,w4,w144,w264,w145],0x100681a01be068719073dc5919068390681b053a18190681a042b3a03bc2a03bc2a03bc103bc103bc101be306801be301be1c01be3801be306821903c7a3a1906839022f7a3dc02283a03bc291901be3),
([w0,w1,w2,w41,w3,w101,w4,w144,w145],0x101a1d07601e2e063a03d7b4f0180518051a01802818063a01a28d00002a1b0139017012ed014012ed036031f01c3a01c3a0382c04d3a032d05a18023d022f0022801805a1801c3e),
([w0,w1,w2,w3,w101,w4,w144,w145],0x101a1d28f1bb0763a01e2e1bb0628f3a1903d1bb28d190180184018401840182802ed2a02ed102ed102ed102ed103628f19f031f3cd01c19f71901c19f3a19018402ed10185a018201820018202ed5a180182),
([w0,w1,w2,w41,w3,w265,w4,w144,w145],0x101a1d07601e2e063a01a7b4f03b7051b1d051a03b03b063a01a1cd00002a1b013901702d2ee0140118f2ee04d601f4d4f04d3b004d2c03b02d7d03c1b1d023d022f03e3a0228023a0293a03e3a),
([w0,w1,w2,w3,w265,w4,w144,w145],0x101a1d3fd28a03b703b1e063fd3a1901a28a6c1903b7056a1b3a051a6a28a03b703b02ee2a02ee102ee102ee102ee103b4d03b1f1903b4d003b4d02ee103c6a1b3fd023d6c03b2b03e6a3a1902286a02ee291903b219),
([w0,w1,w2,w41,w3,w4,w144,w210,w145],0x107b1ed01a1d007601e4f01e2e057b058051a058067b38c00580002a1b012ef012e017014017b2ef0360318f4f031a4f01c7580382c04d4e1cd032d03c1b1d02184f021a4f022f02280228d02918801c3e),
([w0,w1,w2,w3,w4,w144,w210,w145],0x101b1d38c7b190581a005870581e0581e056e7b0580581a058702ef2a02ef102ef102ef102ef10364e38c034e19b1905831905870382c6e4e02ef103c6e1b38c026e4e190582190582b02286e02ef291901c3e6e1cd),
([w0,w1,w2,w162,w41,w3,w4,w144,w145],0x101a7b07601e2e055d051a042b01ed01a7b00001a7b00002a1b0139017014017e07e119036031f01c75d0382c04d3a04d3a032d03c1b4c023d022f0228023a05a3a0293a01c3e),
([w0,w1,w2,w162,w3,w4,w144,w145],0x101ed1b01ed4c01e2e4f01ed1b051a7b042b5d001a7b4a190002b92a02b9102b9102b9102b95b1901ed1b031f6f4f01c6f7190382c5e6f04d6f591902b9101ed4c023d5e4f022f5e6f02285e05a5e3a190295e2b91901c3e3a),
([w0,w1,w2,w41,w150,w3,w4,w144,w145],0x101a7b075d01e2e01ed051a018001a7b05d73b001ed1b01a7b0001ed02a1b013901701402a2ce18f012ad18a031b1ed031f01c75d03841804d3a04d3a032d03c18023d022f021803c1802180291801c3e),
([w0,w1,w2,w41,w3,w151,w4,w144,w145],0x101a4f01ed02e4f001a4f0054c5d051a03b02c1ed18061ed01a4f001ed002a4c013901707f7e014017e036031f01c3b04d3b0382c04d3b032d03c4c1ed023d022f0793a0228023a0293a01c3e),
([w0,w1,w2,w3,w4,w266,w145],0x104a1a03b2b03b1e01840184018404a2a04a103b1e018403b303b3803b1c018403b30183c018201820182018290182),
([w0,w1,w2,w3,w4,w267,w144,w145],0x10581a00581a03b703b4b03b7018401840184018402f82a02f8102a2f803b7018403b303b303b4d03b1c018403b30183c01820183c01820182018290182),
([w0,w1,w2,w3,w4,w267,w144],0x10581a03b4b03b701840184018402f8102f82a02f8102f8103b303b4d03b1c018402f8101820183c0182018202f829180182),
([w0,w1,w2,w3,w268,w4,w144,w145],0x104a1a058704a390681d0180582b0184018401840186d04a2a04a104a104a101840681b04a319058701c6c19b19018404a1018680182018200182018290182),
([w0,w1,w2,w3,w183,w4,w144,w145],0x104a1a058704a390681b01c905870681b04a1a058701c904a2a04a104a104a104a101c96801c93801c958001c93801c9380681d04a390582b0293f3a19023f46d04a291901c9219),
([w0,w1,w2,w3,w186,w4,w144,w145],0x10581a0584c190581e061cc19a190581a001840184018405803e92a03e9103e9103e9103e910361cc2b80581f0581e04d1cd19b190184032d7e3e90183c0182018201820182018290182),
([w0,w1,w2,w3,w151,w4,w144,w176,w145],0x105e591901a4f005805e7e1902e4f005e591901a4f0055e005802b2c02c5e02a4c012ba5e012e01707f3983ae015036035e18b031f01c75804d2db1ff0382c032d03c5e025e025e022f0795e02280295e01c3e),
([w0,w1,w2,w3,w4,w144,w269,w145],0x100681a0681a0687190719c59190683901840680184018403ea2a03ea2a03ea103ea103ea10681b035919b190681f01c594b19c0184032d593ea0183c0183c018201820182018290182),
([w0,w1,w2,w150,w3,w270,w4,w144,w145],0x101a1b48073a01e2e01803d7b6902f3a018051a042b048001a2cd03a74b0002a1b013901702a2f901402a2f9031b48031f01c74b01c3a03841804d3a032d03c1803d3c6905a2f003c1801805a1801c28c),
([w0,w1,w2,w3,w270,w4,w144,w145],0x10481b04871901e2e1dc3ed01803d1dc3a1902f3a3b1901840184018404802f92a02f9102f9102f92a02f910481b031f2cd01c3a74b01c3a19b19018402f910183c01839190185a00183c02f95a180183c),
([w0,w1,w2,w150,w3,w165,w4,w144,w145],0x101a1b1e8071b5901e2e019d01a59690594b6f01e8051a042b019d001a6c0594b6f0002a1b013901702d2ad18a01402a18a5904d19d01f4d6904d19d004d19d019d02d7d03c1b59023d022f03e3a0242fd03c3a0293a03e3a),
([w0,w1,w2,w3,w165,w4,w144,w145],0x101e81b01e8601e2e6f1dd019d01a1dd6c19074b6f591901e81b051a1c81dd042b3a019d01e81b013918a2ec01718a2ec02d18a2ec0141c82ec019d4d019d1f19019d4d0019d4d019d4d01e81d023d6c022f1c86f03e1c83a19022fd41c80292fd18a19019d219),
([w0,w1,w2,w162,w150,w3,w4,w144,w145],0x101a7b075d01e2e01ed051a042b001a7b05d190001a7b00002a1b013901701402a593ee05918a190359031f01c590385904d5904d59032d03c1b5e023d022f02428f03c3a05a3a0293a01c3e),
([w0,w1,w2,w150,w3,w4,w271,w144,w145],0x101a19c06f1806f6806f591902e19c0055d051a045d045d001a19c005d19002a1b0139014a8014a801402a5d4a8036f031f01c6f01c6f0386f04d6f032d03c1b1da023d02186f024b6f0245d03c3a0293a01c3e),
([w0,w1,w2,w150,w3,w4,w144,w272,w145],0x107b19a01a7b0071b6901e6f7b01e2e068068051a042b0006807b4b19c002a1b012fa012e01701402a7b2fa031b680319d69031f01c74b03818804d4e6c032d03c1b69021869021a69022f0247b03c2cd02918801c3e),
([w0,w1,w2,w3,w4,w144,w272,w145],0x10681b0681a00684c01e4f3b190681a0681b0680681a042b1ca7b02fa2a02fa102fa102fa102fa10681b034e19b190681f01c4e4b19c0382c1ca4e02fa10681d021ca4e19068219022f1ca19c02287b1ca02fa291901c3e6c),
([w0,w1,w2,w150,w3,w4,w144,w178,w145],0x106f591901a19c0076f0068068045d051a042b006f591901a19c06f7002a1b012ad18a013901701402a2eb1d9036f036f036f01c6f0386f04d6f032d03c1b6e02186f023d022f02418d03c3ed02918801c3e),
([w0,w1,w2,w150,w3,w151,w4,w144],0x102e19c76801a19c69190051a5e5d042b5d04185d5e1901a19c4c6906596f1901b18594c3b003bd103bd103bd7f03bd103bd2a031f6f6901c6f71904d6f59190386f5e1904d65903bd1023d5e69022f5e6f0795e1b3a025e44803c5e3a190295e3bd1901c3e3a),
([w0,w1,w2,w3,w4,w213,w144,w145],0x104a1f0681d04a39058704a390584b0681b04a1f06d5c3a19058704a2a04a104a104a104a10681b04a1f01c1b93a1905870382c5c1b904a10681d04a3900582f02285c04a1901c3e3a),
([w0,w1,w2,w3,w4,w187,w144,w145],0x104a1f0681b03b03b4c6803b1e03b1e0681b04a1f02c1de181903b1e04a2a04a104a103b1e04a103b6803b1f4a003b1e4b03b6d1903b14a0681d04a21903e6c181903b4b02282cd04a291903b219),
([w0,w2,w3,w4,w187,w144,w145],0x104a1f0681b04a1f0584c6804a2e0581e0681b04a1f0382c190581e04a2a04a104a104a104a10681d04a21901c3e190584b02281904a2919),
([w0,w1,w2,w217,w3,w4,w144,w145],0x10581a03b703b1e056e5d0581a03b701b1d1fa19a190581a03b7003be2a03be103be103be103be103b303b303b1c03b3803b3803be103c6e1b1fa0583903b2b026e419026e188190296e3be1903b3),
([w0,w1,w2,w3,w4,w144,w273,w145],0x100581a0581a03b706803b1e0684190518818190581a03b7029f2a029f7f029f1029f1029f103b303b303b303b1c03b38029f106821907918d1bf190583903b2b022818d18802918d29f1903b3),
([w0,w1,w2,w3,w4,w144,w273],0x10581a03b703b1e051b1d190581a03b7029f7f029f1029f1029f103b303b303b1c03b38029f10791b1d190583903b2b022819029f291903b3),
([w0,w1,w2,w3,w151,w4,w274,w144,w145],0x101a4c2bc0484c03d4f5804802e74fb048001a1bf00053a051a0283a042b02c3a02a4c013907f2fb01707f49d2fb014036031f01c3a01c3a04d3a0382c032d079480793d00792f04806b2805a4801c2fe),
([w0,w1,w2,w3,w4,w274,w144,w145],0x10481b0484c03d2bc1bf190484c01e2e2bc0480481b051a5e2bc0285e3a19042b3a02fb2a02fb102fb7f02fb102fb10481b031f4c801c1fb3a1901c1fb7190382c5e1fb02fb104879048790048790485a02fb5a4804879),
([w0,w1,w2,w3,w151,w4,w275,w144,w145],0x101a4c5903b01a594f01cb02e72e901cb001a1cd00054c59051a02c5e59042b02c3a02a4c013902d2ba18b01707f18b5901404d601f4d4f004d3b03b04d2c02d7d03c4c1cb023d03e3a022f0793a02280293a03e3a),
([w0,w1,w2,w3,w4,w275,w144,w145],0x101cb1d03b01a2e91cd1901cb4c03b4b01cb01cb419051a1ff02c3a181903b701cb1d013918b3ba02d18b3ba03b701418b3ba01cb4c03b1f19003b4d03b4d03b4d01cb1d023d1cd03e1a83a1903b2b02283a0291a818b1903b219),
([w0,w1,w2,w162,w3,w151,w4,w144,w145],0x101a4f01ed02e4f001a4f0054c59051a042b02c5e001a4f00002a4c013901707f7e01405918b19036031f01c5904d590382c04d59032d03c4c1ed023d022f0793a022805a3a0293a01c3e),
([w0,w1,w2,w3,w151,w4,w276,w144,w145],0x101a4c49b05e3b01a5e5807602e74fc02b19a5e001a28d0005e591901a6d002b2c02c5e02a4c0139014c901707f4c9016d5e036031f0385e18b01c3a04d3a0382c032d03c5e023d025e022f0795e025e0295e01c3e),
([w0,w1,w2,w3,w151,w4,w144,w277,w145],0x105801a4f005806802e4f000580054c690528d051a042b02c28d02a4c012fc012e01707f4f2fc0140360318b4f031a4f01c75804d1cd0382c032d03c4c68025e4f021a4f022f0791bf02280291bf01c3e),
([w0,w1,w2,w3,w4,w144,w277,w145],0x10580581a005870680581e0684190518818190581a058702fc2a02fc102fc102fc102fc10684c034e19b1905831905870382c18802fc10681d0218d4e190582190582b022818d18802fc291901c3e18d1cd),
([w0,w1,w2,w3,w4,w144,w278,w145],0x10481d0481b0480487580582b04a390481b06d18e4af1904a1a05870481b04a7f04a104a104a10481b01c3ad6c1904a31905870382c18e3ad04a104879004879048790484190484a1904879),
([w0,w1,w2,w3,w4,w144,w279,w145],0x101be04a1a01be0587058704a390681b053a181904a1a058704a2a04a104a104a104a101be3001be301be5801be6d1901be30681d03e7a3a1904a390582b02283a04a291901be3)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D8 : List StD := ([
([w1,w6,w10,w3,w4,w144,w146,w145],0x101d4801d480076074b7c3a01e396c051806d180518042b0794c0119e0219e0219e02280648019e0293d02f29780281802d19e03601c19e0319e01c19e02c1803e19e0),
([w0,w1,w47,w10,w3,w4,w144,w145],0x101a1d02f602e2b6c051cf051a042b02a4c012e012af012806483ab03d4a3ca0041cf07c036031f01c2af0382c02d2af01cf05a1cf0293d05a2f0281cf002af01c2af),
([w0,w1,w10,w3,w4,w144,w152,w145],0x107a3a1901d7a007603a71901e391f053f03f3a19053f042b02a4c02d80119e0119e01280360031f01c19e0382c02d19e03f1b7a00293d02f293c90283f001c19e),
([w1,w239,w6,w10,w3,w4,w144,w145],0x101a1d07601e2e0181b3a01a6c02b2c03c4c022e0228e0228063a03d3a02f3a0180388063a01f6c03a74b00228e0036031f01c28e02c1803e28e0018),
([w1,w47,w6,w10,w3,w4,w144,w145],0x101a1d02f602e2b6c051b1d051a042b03c4c022e022af022805a60293d07c0283a02dd063a03d1cd0043a07c0036031f01c2af02c31cf03e2af001c2af),
([w1,w240,w6,w10,w3,w4,w144,w145],0x101a1d07601e2e051b1d051a042b03c4c022e02389022805a60293d05a2f06b28018c01d4818c002f7c18c051818c023890036031f01c38902c338a03e389003389),
([w1,w6,w10,w3,w4,w144,w152,w145],0x103a1b1901d391f007603a71901e391f051b1d03a41905391f042b03c4c02d80219e0219e022806297a00293d02f293c90283a02d80360031f01c19e02c33f03e19e0),
([w1,w241,w6,w10,w3,w4,w144,w145],0x101a6c07601e2e053a051a042b03c4c022e0229b02280480293d05a2f0283a02d29b001f6c073a053a03c29b0036031f01c29b02c329c03e29b0048),
([w1,w6,w10,w41,w3,w4,w144,w145],0x101a1d07601e2e0518051a018063a01a1cd0003c4c022e0218f02280218f05a60293d05a2f06b2805a3a07c036031f01c18f02c18018f3a1903e18f0),
([w1,w6,w10,w175,w3,w4,w144,w145],0x101a1d07601e3918c0518018042b01d4818c002b7c18c003c4c021ae021ae021ae021ae05a60293d05a2f06b6c0293a018c036031ae01c1ae018401ae18c1903e1ae0),
([w1,w6,w10,w150,w3,w4,w144,w145],0x101a1b48073a01e2e018051a042b001a6c03a74b003c18a022e0218a0218a03c18a05a3a0293d05a2f06b3a05a3a02d18a0318a031f01c18a0184018a3a1903e18a0),
([w1,w6,w10,w3,w177,w4,w144,w145],0x101d3c8061e3c807c01d4818c00051b1d051f18c041e4b06d1818c03c4c022e021af021af022805a60291f05a6c018c3a1906b2807c036031f01c1af01af18c1902c35c03e1af0),
([w1,w6,w10,w3,w151,w4,w144,w145],0x101a4c3bf04802e73c8001a1cd0053a051a042b02c3a03c4c022e0218b07918b022805a60293d05a2f05a3a06b2807c036031f01c18b018b3a1902c35e03e18b0),
([w1,w6,w10,w3,w4,w238,w144,w145],0x104800073bf01e3bf073bf051b1d051a051818c042b03c1bd021bd0791bd021bd022805a6c0293d018c3a1905a2f06b28018c031bd031bd031bd01c1bd02c318e03e1bd0),
([w0,w1,w280,w2,w3,w4,w144,w145],0x101a1d07601e2e051cf051a042b02a1b0139017014061fa07e4e1900017e036031f01c1ac0382c032d01cf03c1cf023d022f02280291cf01ac01c3e),
([w0,w1,w2,w3,w4,w144,w281,w145],0x104e7b01d69007601e4f01e4f053f03f4e19053f02b2c02a1b011985b011f4e01701503603f031f01c2cb0382c032d03c3f023f023f022f02280293f01c3e),
([w0,w1,w282,w2,w3,w4,w144,w145],0x101a7b07601e2e0529c051a042b02a1b0139017014001f7b0593b002a1985b036031f01c590382c032d029c03c29c023d022f022802929c03c29c01c3e),
([w0,w1,w239,w2,w175,w4,w144,w145],0x101a1d07601e5d01d1fa002b2c02a1b01390170128056055d045d05d41901403603393cc01c74b0382c032d01803c18023d022f022806b18021801c3e),
([w0,w1,w239,w2,w150,w4,w144,w145],0x101a7b075d01e2e001a7b02c5d02a1b013901702a28055d051f045d05d419a014031b1fa031f01c74b04d2c032d01803c18023d022f03c2806b18021801c3e),
([w0,w1,w2,w3,w4,w144,w283,w145],0x104e591901d69007601b94e1901e1b9051b1d04185d05394e042b02a1b011985b013901701403601b8031b901c1b90382c032d03c1b1d01b9023d022f02280293ca01c3e),
([w0,w1,w284,w2,w3,w4,w144,w145],0x101a4f07602e4f054c59051a042b02a4c013901701400594e19002c185907f7e036031f01c1e90382c032d03ab03c3ab023d022f02280293ab01e901c3e),
([w0,w1,w47,w2,w3,w177,w144,w145],0x101d1cc02f1d0051b1d051f1b802b6d02a1b012e017e014061cc01e7e07e2b19041e4b011e036031f03b7e190382c032d01b803c1b1d021f4f022f02280296c03b01c3e),
([w0,w1,w6,w2,w168,w4,w144,w145],0x101a1d07601e391f051b1d05391f042b02a1b0139017014061fa6903d1ce3ac02f5d4f0283a02d2ab3ac036031f01c1ce02c3a032d003c1b1d023d022f022803a22ab19001ce),
([w0,w1,w6,w2,w3,w169,w144,w145],0x101d391f07601e391f051b1d05391f042b02a1b0139017014061cc6903d1ea1b802f3a0283a02d2ae7e036031f01c1ea02c31aa032d003c1b1d023d022f022803a22ae19001ea),
([w0,w1,w6,w2,w3,w4,w144,w170],0x101d391f07601e391f051b1d051a042b02a1b0139017014063a03d1eb3ce02f4f1da0283a02d2ac3ce036031f01c1eb02c31ad032d003c1b1d023d022f022803a22ac19001eb),
([w0,w1,w2,w168,w3,w4,w144,w145],0x101a1d07601e5d03f5d01a7b02b5d05d19a03f02b5d002a1b0139017013f3ac011985b036031f01c1ce0381ce03f032d03c3f023d022f023f023f0293f01c3e),
([w0,w1,w2,w168,w4,w144,w152,w145],0x104e691901d69007604e4f1901e4f051b1d005391f042b02a1b04e3ac39a01390170140360031f01c1ce0382c032d03c1b1d0023d022f02280293a01c3e),
([w0,w1,w2,w168,w4,w144,w145],0x101a1d690765d4f01e5d1f3ac055d1d1fa055d1f4e042b5d039a2a039a1039a1039a101ce301ce301ce1c01ce3801ce303c3f1b1fa023d1ce3f022f3f5d02283a039a291901ce3),
([w0,w1,w2,w3,w169,w4,w144,w145],0x101d1cc061cc02e4f061cc01b90051b1d05391f041aa7e04187e02a1b0139017e017e014036031f01c1ea01b80382c032d03c1b1d023d021aa1b901b902280293a01c3e),
([w0,w1,w2,w3,w169,w144,w152,w145],0x104e691901d690076001e4f051b1d04e3a1905391f042b02a1b04e7e39b01390170140360031f01c1ea0382c032d03c1b1d0023d022f02280293a01c3e),
([w0,w1,w2,w3,w169,w144,w145],0x101d1cc391b80761cc01e7e394e051aa1b69051aa391b8042b1aa7e039b2a039b1039b1039b101ea301ea301ea1c01ea3801ea303c1aa1b1cc023d1ea1aa022f3a02281aa039b291901ea3),
([w0,w1,w2,w3,w4,w144,w170,w152],0x10001d6904e4f1907601e4f04e3a19051b1d05391f042b04e3ce2dc02a1b01390170140036031f01c1eb0382c032d003c1b1d023d022f02280293a01c3e),
([w0,w1,w2,w3,w4,w144,w170,w145],0x1001a1bc07a071da071da01e1da051ad59051859051a042b02a2dc02a2dc0139017014031eb07a031f01c1eb0382c032d03c7a01bc023d022f02280297a01c3e),
([w0,w1,w2,w3,w4,w144,w170],0x101d591f4e0761da01e4f391f051ad1b59051a1ad3ce042b1ad4f02dc2a02dc102dc102dc101eb301eb301eb1c01eb3801eb303c1ad1b3a023d1eb1ad022f1ad1da02281ad02dc291901eb3),
([w0,w1,w2,w3,w4,w144,w285,w145],0x107a4e1901d7a007604e7e1901e4f051d6905185d051f1bc042b02a4c011985b011f4e01701403607a031f01c2de0382c032d03c7a01bc027a022f02280297a01c3e),
([w0,w1,w241,w2,w150,w3,w4,w144],0x101e2e051a042b01a6906590013901701402a4c01f69071da0529c029c02a1b031f01c590385904d6032d029c023d022f0229c03c29c02929c03c29c01c3e),
([w0,w1,w241,w2,w3,w4,w238,w144],0x1001e1da076051a054c59042b013907f4c01701401d590591b19071da051b1d02a1b035903601c590382c032d048023d07948022f02280294801bc01c3e),
([w0,w6,w2,w3,w265,w4,w144,w145],0x101a1d07601e2e036031a06a056a051a042b03b02a1b0139017032d01404d603d4d4f04d2f06a04d2802d7d03c6a023d022f01c3e022806a18f190),
([w0,w1,w2,w3,w286,w4,w144,w145],0x101a1d07601e2e0619a5903d4e4a06a056a051a042b019f02a1b013901702d1985b014036031f01c19f004d2c032d03c6a023d022f0022805a6a01c3e),
([w0,w6,w2,w3,w183,w4,w144,w145],0x101a1d07601e1b8031b1d01c901c2b053f051a042b01c902a1b0139017032d014061bc0383d02f1b803f0382c02d18c03c3f023d022f01c3e023f03f1ae190),
([w0,w1,w2,w3,w287,w4,w144,w145],0x101a1d07601e1b801bc3a1903f02b1b8053f051a042b03f3a1902a1b013901702d18c014036031f01c74b00382c032d03c3f023d022f002280293f01c3e),
([w0,w6,w2,w3,w165,w4,w144,w145],0x101a1d07601e2e019d031a01c74b051c8051a042b019d02a1b0139017032d01404d603d4d6904d2f01c804d2c02d7d03c1c8023d022f01c3e021c801c818a190),
([w0,w1,w2,w3,w288,w4,w144,w145],0x101a1d07601e2e01c803d4e4a02f3b7e051c8051a042b02fd02a1b013901702d1985b014036031f01c74b004d2c032d03c1c8023d022f0022805a1c801c3e),
([w0,w6,w2,w3,w4,w187,w144,w145],0x101d1bc03603b061bc01e2e01c1e4b051b1d051f18c02c318041e4b02a1b012e03118c011e014061bc01f18c018c03b6c190287b5f02d18c03c1b1d026c01c3e021e4b0228018c6c190),
([w0,w1,w2,w3,w4,w289,w144,w145],0x101d1bc061bc01b907601e2e01b93a19051b1d05391f028185d0474b02a1b0139018c1017014036031f001c1b902c35f032d03c1b1d023d0022f0228018c3a1901c3e),
([w0,w6,w2,w3,w4,w275,w144,w145],0x101a1d03b031a07602e74b01a8053a051a02c318042b02a4c0139032d01701404d603d4d4f01a804d2f04d2802d7d03c1a8023d01c3e022f022801a818b190),
([w0,w1,w2,w3,w4,w290,w144,w145],0x101a1d01fb03d4e4a07601e2e01a8051b1d051a028185d042b02a1b013902d1985b017014036031f001c1fb04d2c032d03c1a8023d0022f022805a1a801c3e),
([w0,w1,w2,w3,w4,w144,w291,w145],0x107a3a1901a1d07a07602f1b801e1b8051b1d03a419051a042b02a1b02d18c01390170140360031f01c3ad02c328b032d03c7a0023d022f022807a18c1901c3e),
([w0,w1,w242,w10,w3,w18,w144,w145],0x101a1d062cc02e780529d051a02829d02a4c012e013cf0128071b1d01e2e00429d0036031f01c3cf0382c07d3cf01c3cf05a29d03d78006b28007c01c3cf),
([w0,w1,w10,w3,w4,w146,w147,w145],0x107a1b01d7a03f07601e3ca074b1f7c053f053f06d3f042b02a4c019e6c19048b0119e012803600381f019e4b780382c02d19e03f1b7a0293d002f293c90283f0019919e),
([w0,w1,w243,w10,w3,w4,w146,w145],0x101d48c07602e74b0538b06d38b042b02a4c04a0119e012804c48c001e780538b003601c1f01c19e0382c07d19e0319e038b1ab002f7802838b00293d01c19e),
([w0,w1,w10,w3,w177,w4,w146,w145],0x101d1a9061a902e1e4b01d1a900055c06d5c045c06d5c02a4c04a011e4b01394a012803601c1f01c1e4b04a6c190382c02d7d05c1ab005c7803d4a0285c001c6c),
([w0,w1,w10,w3,w253,w4,w144,w145],0x101d1a9061a902e7801d1a905c0055c055c045c045c02a4c012e014b2ae0780128036031f01c4b2ae01c3a0382c02d7d05a5c0293d05a5c0780285c001c3a),
([w0,w1,w292,w3,w4,w144,w145],0x10781a07c4c1907c4b053cb1b3a0781a07c41902a1b1d3eb3a0783905b0143a05b4d05b1f7805b1c05b4d05b1c028c3cb1b3eb0783907c4b06b283cb07c05b1c),
([w0,w1,w10,w41,w3,w30,w144,w145],0x101a1d07601e1f056a051a042b063a01a780002a4c012e018f7c1901280118f04d601f78004d2c04d18f02d7d05a6a0293d05a2f06b2805a6a001c18f),
([w0,w1,w10,w260,w3,w4,w144,w145],0x101a1d07601e2e056a051a042b063a01a7806a002a4c012e0118f01280118f036031f01c18f0382c06a02d7d05a6a0293d05a2f06b2805a6a001c18f),
([w0,w1,w10,w3,w151,w30,w144,w145],0x101a7807601f78001a780053a051a042b02c3a02a4c012e018b7c1907f18b012804d601f78004d18b04d2c02d7d05a1a80293d05a2f05a1a806b28001c18b),
([w0,w1,w10,w3,w4,w261,w144,w145],0x101a78001a7807602e7801a8053a051a02c3a042b02a4c012e02a18b0118b0128036031f01a801c18b0382c02d7d05a1a80293d05a1a805a2f06b28001c18b),
([w0,w1,w293,w3,w4,w144,w147,w145],0x106c1b1d01d6c007601e1de01e1f48e051b1d05188056c042b02a4c005b011e015036005b05b4b3a80382c02d35b028c1b1d0296c0296c03e2f06b28048d01993e),
([w0,w1,w293,w3,w4,w144,w145],0x101d39f3a81907639f4ad01e2e3a8052a91b188052a93a819042b2a918802a4c6c05b011e48e6c0152a96c05b305b305b7d05b3805b3028c2a91b39f0292a96c1903e2f2a948e06b282a9048d05b3),
([w0,w1,w10,w175,w3,w4,w147,w145],0x101a1b1d07601e78053f051a042b01d1ab002b78002a4c01ae6c19011ae011ae011ae036001ae780381ae0381f02d1ae05a3f0293d05a2f06b3f0293f001991ae),
([w0,w1,w10,w160,w3,w4,w144,w145],0x101a1d07601e391f053f051a042b03a1b1d03f02b3a002a4c011ae011ae011ae011ae036031f01c1ae0381ae03f02d1ae05a3f0293d05a2f06b3f0293f001c1ae),
([w0,w1,w10,w3,w182,w4,w144,w145],0x101d1f78061e1901e2e06483a01af0051b1d051f78041e1aa02c183a02a4c012e011af011af0128036031f01c1af0780382c02d1af05a1b1d0293ca05a1e1aa0293a1cd1906b28001c1af),
([w0,w1,w10,w3,w151,w4,w144,w147,w145],0x104c3a04c780070719071f003a6c018800505050402c02a04ad010107f010300303780348f03802d05a02902905a05a06b00199),
([w0,w1,w10,w3,w4,w238,w147,w145],0x101a1b1d00077801e780778051b1d051a051f4a042b02a1bd01bd6c1907f1bd011bd0128031bd0031f01bd780382c02d1bd05a7a0293d07a4a1905a2f06b28001991bd),
([w0,w1,w10,w3,w4,w144,w264,w145],0x1001a1ab07a073a073a01e391f051b1ad053a051a042b02a1bd02a1bd011bd011bd0128031bd07a031f01c1bd0382c02d1bd05a7a07a3a190293d05a2f06b28001c1bd),
([w0,w1,w294,w10,w3,w4,w144,w145],0x101a1d07601e2e0529d051a042b02a4c012e0118f012803a1b4801a6c000036031f01c18f0382c02d7d04d18f05a29d0293d05a2f06b28005a29d01c18f),
([w0,w1,w10,w3,w4,w144,w295,w145],0x101d6c01a1d007601e7c6c01e2e053ec03ae051a02b2c02a4c03ec012e013ae0128036033ae033ae01c3ae0382c02d7d05a3ec06b3ec0291a3ec05a2f06b28001c3ae),
([w0,w1,w296,w10,w3,w4,w144,w145],0x101a1d07601e2e052df051a042b02a4c012e0118a0128001a6c03a77c00036031f01c18a0382c02d7d04d18a05a2df0293d05a2f06b28005a2df01c18a),
([w0,w1,w51,w10,w150,w4,w144,w145],0x101a1b4ae073a01e2e001a6d02c74b02a18a012e0118a02a28051b4ae051a042b018a00318a031f01c18a04d2c02d7d03818a05a180293d05a2f05a28006b1801c18a),
([w0,w1,w10,w3,w4,w144,w297,w145],0x101d6c01a1d007601d901e2e051b1d046c051a042b02a4c078012e011d90128036031d9031d901c1d90382c02d7d05a1b1d0780293d05a2f06b28001c1d9),
([w0,w1,w298,w10,w3,w4,w144,w145],0x101a1d07602e74b053a051a042b02a4c012e0118b0128001a6c003a4180036031f01c18b0382c02d7d04d18b05a2cc0293d05a2f06b28005a2cc01c18b),
([w0,w1,w242,w10,w41,w3,w144,w145],0x101a1d0529d051a0618801a1bf002a4c012e01280118f071b1d01e2e042b029d0036031f0382c04d18f07d18f01c18f05a29d0293d06b2805a29d005a2f01c18f),
([w0,w1,w242,w10,w150,w3,w4,w144,w145],0x101a01b3f902e050504001a04b188002a01010102a01b3a02e00403a190030301c03804d07d01c05a02905a06b05a005a01c),
([w0,w1,w242,w10,w3,w144,w178,w145],0x107c1bf1901a1d0051b1d04188051a02a4c011d9012e0128071b1d001e2e042b0036031d9031d90382c07d1d901c1d905a1b1d0294b7c0293d06b28007c01c1d9),
([w0,w1,w242,w10,w3,w151,w144,w145],0x101a4c78001a1bf054c3f9051a02c4b18802a4c012e07f18b0128074c2cc02e77802cc042b0036031f04d18b0382c07d18b01c18b05a2cc0293d05a2cc06b28005a2f01c18b),
([w0,w1,w10,w3,w4,w144,w299,w145],0x103d801a1d007601bf74b01e2e05188056c051a042b02a4c0498012e013d80128036033d8033d801c3d80382c02d7d05a49801ab0291a49805a2f06b28001c293d8),
([w0,w1,w244,w10,w150,w3,w4,w144],0x101e2e051a042b01a1d0674b0012e0118a0118a02a4c01a188073a052df02df0031f01c18a03818a04d602d7d0318a0293d05a2f06b2df05a2df005a2df01c18a),
([w0,w1,w10,w3,w265,w4,w144,w145],0x101a1d07601e2e063a01a6c06a056a051a042b018f02a4c012e0118f02d18f012804d601f6c04d18f004d2c02d7d05a6a0293d05a2f05a6a06b28006a18f19),
([w0,w1,w10,w3,w4,w144,w210,w145],0x101bf1b1d01a1d007606e01e2e056e078051a042b02a4c015b6c012e011bf0128036035b6c0318801c7780382c02d7d05a6e0296e0296e05a2f06b28001c291cd),
([w0,w1,w10,w162,w3,w4,w144,w145],0x101a1b4c07601e2e055e051a042b001a1bf0002a4c012e01188012803a5b1036031f01c3a0382c04d3a02d7d05a5e0293d05a2f06b2805a5e001c3a),
([w0,w1,w10,w3,w183,w4,w144,w145],0x101a1d07601e7801ab1b03f02b78053f051a042b01ae02a4c011ae011ae02d1ae011ae061ab0381f01ae7800382c02d1ae05a3f0293d05a2f0293f06b3f003f1ae19),
([w0,w1,w10,w3,w165,w4,w144,w145],0x101a1d07601e2e01c801a6c03a74b051c8051a042b02fd02a18a012e0118a02d18a0118a04d601f6c04d18a004d2c02d7d05a1c80293d05a2f05a1c806b1c8001c818a19),
([w0,w1,w10,w3,w4,w144,w272,w145],0x101ca01a1d007601e1bf01e2e051ca01ab051a042b02a4c016c012e0174b0128036036c031f01c74b0382c02d7d05a1ca0291ca0291ca05a2f06b28001c6c),
([w0,w1,w10,w150,w3,w151,w4,w144],0x102e71ab01a1880051a042b05e401a4c78063a05e0012e0173f907f1b3a013a02a4c031f01c3a04d3a03845e04d602d7d0293d05a2f05a5e06b5e05a5e001c3a),
([w0,w1,w10,w3,w4,w213,w144,w145],0x101d1a901d1a905c07601e2e05c055c055c06d5c045c02a4c012e04a0174b0128036031f01c3a01c74b0382c02d7d05c1ab03d4a002f780285c001c3a),
([w1,w10,w3,w4,w213,w144,w145],0x104a1f01ab1d04a39078704a390784b01ab1b04a1f06b6d3a078701ab1d04a3904a0784b02283a01ab1b04a1f01c2be3a1907870382c5c2be03e7d3c92be),
([w0,w1,w10,w3,w4,w187,w144,w145],0x101d1ab061ab01af061ab01e2e01af051b1d051f4a02c183a041e4b02a4c012e01af6c19011af0128061ab01f4a001af7802c5f1af02d1af05a1b1d0296c06c291905a1e4b06b28001af6c19),
([w0,w10,w3,w4,w187,w144,w145],0x104a1f01ab1b04a1f0784c1ab04a2e0781e01ab1b04a1f0382c1de0781e01ab1d04a2e07d6c1190784b01281de01ab1d04a291901c6c29190784b06b285f0),
([w0,w1,w300,w10,w3,w4,w144,w145],0x101a1d07601e2e051b1d051a042b02a4c012e011d9012804c483a01d901d9043a0036031f01c1d90382c07d1d9031d905a1b1d0293d05a2f06b28007c01c1d9),
([w0,w1,w10,w217,w3,w4,w144,w145],0x101a1d07601e2e056e051a042b01881b1d06e06e002a4c012e0118801188015b3a036037c01c7c0387c0387c02d7d05a6e0293d05a2f06b6e0296e001c7c),
([w0,w1,w10,w3,w4,w144,w273,w145],0x1001a78018d077c018d01e2e0518805188051a042b02a1bf07f5b3a012e011bf0128037c037c037c01c7c0382c02d7d05a18d05a18d0293d05a2f06b28001c7c),
([w0,w1,w10,w3,w4,w144,w273],0x10781a07c707c1e051891b1880781a07c707f4c1bf0783907c119012818807c307c307c1c07c3807c305a1891b1bf0783907c2b06b2818d189007c3),
([w0,w1,w10,w3,w4,w275,w144,w145],0x101a1d018b01a6c07602e74b01a8053a051a02c3a042b02a4c012e02d18b0118b012804d601f48f004d18b04d2c02d7d05a1a80293d05a1a805a2f06b28001a818b19),
([w0,w1,w10,w3,w4,w144,w277,w145],0x107801a1d0076018d01e2e0518805188051a042b02a4c015b6c012e011bf0128036035b6c0318801c7780382c02d7d05a18d02918d02918d05a2f06b28001c291cd),
([w1,w10,w3,w4,w144,w278,w145],0x10481d0481b0480487780782b04a390481b06b6d4af04a1a07870481d04a04a390784b01281880481b01c1ee6c1904a31907870382c18e1ee02fe7d1ee),
([w0,w1,w10,w3,w4,w144,w279,w145],0x101bd01a1d07a076077801e78051b1d053a051a042b02a1bd02d1bd011bd011bd01280360031f01bd7802c328b02d1bd05a7a07a3a190293d05a2f06b28001991bd),
([w0,w123,w2,w3,w4,w30,w144,w145],0x101a1d061a801f1ac7b061a802e4b1ac006a5d01a6d02c6a02c6a02a1b013901ac288014b28e012804d601f1c4f06a01c3a01d802d7d03c6a023d03e6a026a022806b6a01d8),
([w0,w123,w2,w3,w4,w144,w147,w145],0x107a1b01d7a007601e28d01e1f1ac03f1b7a03f1ff1906d3f02b2c02a1b0128828e4d8011f28e017012803603f031f034b73b01d8032d03c3f03e3f023f022f022806b3f01d8),
([w0,w1,w301,w2,w3,w4,w144,w145],0x101a1d07601e2e051cf051a042b02a1b0139017014063ab07e4e19001ac017e036031f01c1ac0382c032d01cf03c1cf023d022f02280291cf01ac01c3e),
([w0,w1,w2,w3,w4,w144,w302,w145],0x107a1b01d7a007601e4f01e4f053f03f4e19053f02b2c02a1b04e198011f4e0170150360031f02cb4b4f0382c032d03c3f03f2023f022f02280293f01993e),
([w0,w301,w123,w2,w3,w4,w144,w145],0x101a1d07601e2e01cf1b3ab01a6d02b2c02a1b01390170128036031f01c3a0382c032d063ab028d3919002c1cf0128828e003c1cf023d022f022806b1cf01c1db021cf),
([w0,w123,w2,w3,w4,w303,w144,w145],0x101a1d061a801f3fc061a802e3fc006a5d01a6d02c6a02c6a02a1b013901ac288014b1ac012804d601f1c3fc001c3a01ac02d7d03c6a023d06a2026a022806b6a01ac),
([w0,w304,w123,w2,w3,w4,w144,w145],0x101a1d07601e2e038a7b01a6d02b2c02a1b01390170128036031f01c74b0382c032d01d487b007b1ac1906d38a0128828e003c38a023d022f022806b38a01c1db0238a),
([w0,w123,w2,w3,w4,w144,w302,w145],0x107a1b01d7a007601e28d01e3cd03f1b7a03f1ff1906d3f02b2c02a1b04b81011f4b801701280360031f034b73fc0382c032d03c3f03f2023f022f022806b3f01991db),
([w0,w123,w2,w3,w177,w4,w144,w145],0x101d1a9061a901e2e01d1a90005c7b06d5c02c5c06d5c02a1b012e011e0128828e0128036031f01c1e4b07b2cd190382c032d03c5c025c025c025c022806b5c01c1db),
([w0,w123,w2,w3,w4,w144,w178,w145],0x1018d1ac1901a1d0076001e2e06e5d06e1ac1901a6d02b2c02a1b0128828e01390170128036033a033cd01c71ac01ac032d03c6e026e023d022f022806b6e01ac),
([w0,w1,w125,w3,w177,w4,w144,w145],0x101d1a9061a901e2e01d1a900055c055c045c06d5c02a1b012e011e011af0128036031f01c1af01af7b190382c032d03c5c025c025c025c022806b5c01c1db),
([w0,w1,w125,w3,w4,w144,w178,w145],0x1018d5d1901a1d0076001e2e056e046e051a042b02a1b011d901390170128036031d9031d901c1d90382c032d03c6e026e023d022f022806b6e01c1db),
([w0,w1,w2,w3,w4,w194,w147,w145],0x107a1b01d7a02cb07601e4f01e4f053f053f06d3f02b2c02a1b04e289011f5b0170150360031f02cb4b4f0382c032d03c3f0293f023f022f02280293f01993e),
([w0,w1,w2,w3,w177,w4,w194,w145],0x101d1a9061a901e2e01d1a900055c01ef02c5c06d5c02a1b012e011e012891ef015036031f01c1e4b07b6c190382c032d03c5c01ec025c025c02280295c01c3e),
([w0,w1,w2,w3,w4,w194,w178,w145],0x1018d4e1901a1d06e076001e2e056e056e01ec02b2c02a1b012894e0139017015036034e034e01c4e0382c032d03c6e026e01ec022f02280296e01c3e),
([w0,w1,w2,w3,w305,w4,w144,w145],0x101d1a9061a901e2e01d1a905c0055c055c045c01ec02a1b012e011e017e014036031f01c1e4b07e6c190382c032d03c5c025c025c01ec02280295c01c3e),
([w0,w1,w2,w3,w4,w30,w194,w145],0x101a1d061a801f4e7b061a802e4b4e0056a01ec02c6a02c6a02a1b013905d289014b5d01504d601f1c4f002cb04d2c02d7d03c6a01ec03e6a026a02280296a01c3e),
([w0,w1,w2,w3,w4,w194,w302,w145],0x107a1b01d7a007601e4f01e4f053f03f4e1906d3f02b2c02a1b04e289011f4e017015036002cb02cb4b4f0382c032d03c3f03f2023f022f02280293f01993e),
([w0,w1,w2,w3,w305,w4,w194,w145],0x101d1a9061a901e2e01d1a900055c06d5c02c5c06d5c02a1b012e011e012894b9015036031f01c1e4b07b6c190382c032d03c5c025c025c025c02280295c01c3e),
([w0,w1,w2,w3,w4,w194,w306,w145],0x1018d4e1901a1d0076001e2e056e06e4e1901ec02b2c02a1b012894b90139017015036034e034e01c4e0382c032d03c6e026e01ec022f02280296e01c3e),
([w13,w0,w1,w2,w160,w4,w144,w145],0x101a1d07601e5d05d6d03cc02b2c02a1b01390170128036031f01c3cc03f032d03c3f023d022f022806b3f01c1db053f053f043f03f5d19043f03cc3f190),
([w0,w1,w2,w3,w4,w307,w144,w145],0x101d1a901d1a905c061a901e2e05c05c7b06d5c01ef02c5c02a1b012e011ef011e0128036031f07b2cd1901c1e4b0382c032d03c5c025c01ef025c022806b5c01c3e),
([w13,w0,w2,w3,w4,w187,w144,w145],0x101d2ff036031f061e2ff01e2e01c1e4b05f7b06d5f0382c02c5f02a1b012e0311ef011e012803c5f025f01c39e025f022806b5f05f6805f1ef1905f2cd1905f3b005f1af190),
([w13,w0,w1,w2,w217,w4,w144,w145],0x101a1d07601e2e05d6d06e06e02a1b01390170128036031ac01c1ac0382c032d03c6e023d022f022806b6e01c1db056e056e046e01ac046e06e1ac190),
([w13,w0,w1,w2,w3,w4,w144,w273],0x1018d018d01e2e01895d01a6d02b2c07f1b01390170128036031ac01c1ac0382c032d079189023d022f022806b18901c1db018928d1901894e1901893b001891fc1901891ac190),
([w0,w1,w2,w3,w245,w30,w144,w145],0x101a1d02f601f1bb064b5903d1bb0056a051a042b019f02a1b0139019f3af014b5b01404d601f1bb001c19f04d2c02d7d03c6a023d03e2f019f02280296a01c3e),
([w0,w1,w2,w3,w308,w4,w144,w145],0x101a1d02f602e1bb0619a5903d1bb06a056a051a042b019f02a1b0139012b4b011985b01404d60381f01c19f06a0382c02d7d03c6a023d022f019f02280296a01c3e),
([w0,w1,w2,w3,w246,w4,w30,w144],0x101f1f802e1f8001a1d061da061da051a046a046a056a013901f81fd014b1f802a1b01401f1c1f80029e04d604d29e02d7d023d03e6a026a03c6a02280296a01c3e),
([w0,w1,w2,w3,w309,w4,w144,w145],0x101a1d07601e3d1f01b1d19a5903f02b3b7e053f051a042b053f02a1b013d1f017011985b014036031f01c74b03f03843f032d03c3f023d022f0293f02280293f01c3e),
([w0,w1,w2,w3,w246,w4,w144,w147],0x1001e1de01e1f690691b1d01d69076053f053f042b053f0691fd011f6901702a1b0140029e029e4b1f803603829e032d0293f023f022f03c3f02280293f01993e),
([w0,w1,w2,w3,w310,w4,w144,w145],0x101a1d02f602e2b4b0619a5903d4e4a06a056a051a042b019f02a1b0139012b4b02d1985b01404d601f1c4f01c19f004d2c02d7d03c6a023d022f019f02280296a01c3e),
([w0,w1,w2,w3,w4,w144,w311,w145],0x104e591901a1d007606e01e2e056e01bb051a042b02a1b011985b0139017014036034e034e01c4e0382c032d03c6e01bb023d022f02280296e01c3e),
([w0,w1,w2,w3,w312,w4,w144,w145],0x101a4f07602e4f001a4f0055e051a042b028f02a4c01390170595b014036031f01c5904d590382c032d03c5e023d022f05a5e02280295e01c3e),
([w0,w1,w2,w3,w245,w177,w144,w145],0x101d1cc02f1d0061cc01e2e05c055c055c02b2c01bb02a1b012e017e011e014036031f07e1de1901c1e4b0382c032d03c5c025c022f01bb02280295c01c3e),
([w0,w1,w2,w3,w313,w4,w144,w145],0x101a1d07601e2e029e01a4e59073b59051c8051a042b02fd02a1d2fd013901702d1985b014036031f04d29e004d2c032d03c1c8023d022f03e1c802280291c801993e),
([w0,w1,w2,w3,w4,w144,w314,w145],0x101ca01a1d007604e7e1901e2e051ca01dc051a042b02a4c011985b012e017014036034e031f01c4e0382c032d03c1ca01dc021ca022f02280291ca01c3e),
([w0,w1,w2,w3,w246,w151,w4,w144],0x102e6901a69001a6907605e051a042b05e4048013901707f1fd29a02a4c014031f01c5904d5903603859032d023d022f0795e03c5e02280295e01c3e),
([w0,w1,w2,w3,w246,w4,w238,w144],0x1001e1f8071f801a1d018e071f8051a0518e042b048013907f1fd29a01702a1b0140359035901c59035903859032d023d07918e022f01dc022802918e01c3e),
([w0,w1,w2,w3,w246,w313,w4,w144],0x101e2e01a596907591f801a1d0760051a042b051c8051c8013901702d1fd29a02a1d29a014031f04d29e0029e04d29e032d023d022f03e1c803c1c802280291c801993e),
([w0,w1,w2,w3,w312,w246,w4,w144],0x102e6901a6907601a6900051a042b055e05e4013901702a4c05929a19014031f01c5903604d5903859032d023d022f03c5e05a5e02280295e01c3e),
([w0,w1,w2,w3,w246,w4,w315,w144],0x101f8391901e2e001a1d0076051a043b8043b8053b80139011fd29a01702a1b014031f0329e1f801c74b03603843b8032d023d023b8022f03c3b8022802913b801c3e),
([w0,w1,w2,w3,w316,w246,w4,w144],0x101e1f801a1d071f80071f80051a042b01dc0518e013901702a1b05929a19014035901c590359035903859032d023d022f01dc018e5919022802918e01c3e),
([w0,w1,w2,w3,w246,w4,w144,w314],0x1006928d1901e2e001a1d076051ca051a042b051ca011fd29a012e01702a4c0140329e69031f01c74b03603841ca032d021ca021ca022f03c1ca02280291ca01c3e),
([w0,w1,w2,w3,w246,w177,w4,w144],0x101e2e0001d1f1f8061e6901d1ff055c045c05c401dc012e011e011fd29a02a1b014031f01c1e4b01f81de1903603845c032d025c025c025c01dc02280295c01c3e),
([w0,w1,w2,w3,w246,w4,w144,w178],0x10001e2e01f8591901a1d076046e051a042b056e011fd29a013901702a1b0140329e1f803396901c71f803603846e032d026e023d022f03c6e02280296e01c3e),
([w0,w2,w3,w14,w4,w187,w144,w145],0x101d1dc036031f061dc01e2e01c1e4b05f1dc1905f4a01c1de05f7e19055f055f03845f045f002a1b012e031499011e015f7e01403c5f025f01c3e025f002280295f),
([w0,w1,w2,w3,w317,w4,w144,w145],0x101a1d07601e2e01881b1906e06e056e051a042b019f02a1b0139017011985b0140360319f01c19f0319f03819f032d03c6e023d022f019f02280296e01c3e),
([w0,w1,w2,w3,w14,w4,w144,w273],0x101a1d07601e2e0189591903d1bb02b19f05189051a042b007f1b01390170129f1890140360319f01c19f01c19f03819f032d05a189023d022f0022802918901c3e),
([w1,w2,w3,w14,w4,w144,w278,w145],0x1018e01a1d018e071bb022f01e1bb07918e04990793d0792b0518e021ff051a042b002a1b07f29013901701499014031b1d01c3e0318801c74b01c2fe038418e032d),
([w0,w247,w2,w3,w4,w144,w147,w145],0x107a1b01d7a002f601c4f03b4b053f053f053f042b02a1b04f3d9011f2af012b4b01403603f031f03b2b0384032d03c3f01c29023f022f02280293f03b),
([w0,w1,w2,w3,w4,w144,w318,w145],0x107a4e1901d7a007601b94e1901e1b9053f043f053f042b02a1b04e19801390170140360031f01c1b90382c032d03c3f01b9023d022f02280293f01c3e),
([w0,w1,w2,w3,w4,w196,w147,w145],0x107a1b01d7a03f07601e1b901b94b053f053f043f042b02a1b0394e011f5b0170140360031f01b934b0382c032d03c3f0293d01b9022f02280293f01993e),
([w17,w0,w1,w2,w3,w182,w144,w145],0x101d1cc02f603b051aa051aa02b2c02a1b012e017e014036031f0580382c032d03c1aa021aa022f02280291aa01c3e01aa1e01e1aa01aa7e19041aa01e1aa01c3b0),
([w0,w1,w2,w319,w3,w4,w144,w145],0x101a7b07601e2e055e051a042b001a7b05e002a1b01390170140595b036031f01c6f0382c04d6f032d03c5e023d022f022805a5e0295e01c3e),
([w0,w1,w2,w248,w150,w4,w144,w145],0x101a7b076f01e2e001a7b02c5d055d051a018028f02a1b013901702a28014036f031f01c6f04d2c04d6f032d03c18023d022f03c28021805a1801c3e),
([w0,w1,w2,w150,w3,w4,w249,w144],0x101a19c01e2e05e051a055e042b01a19c05e06590013907f1b01701402a4c031f036f01c6f0386f04d6032d023d0795e022f025e03c5e0295e01c3e),
([w0,w1,w2,w252,w3,w4,w147,w145],0x101a1b1d07601e1de03f1b6901a18802b6d4f01d1f5903f02b1f3b002a1b03914d9017016d3f011f5b036001ce4b1ec0381ce0381f032d03c3f0293d022f023f023f0293f01993e),
([w0,w1,w2,w3,w182,w4,w146,w145],0x101d1cd061e4f02e4f06394801b90051b1d06d1de041e1aa02c391802a1b012e011e013901403601c1f01c1b90580382c032d0791b1d0021e1aa023d02280293ca01c3e),
([w0,w1,w2,w3,w4,w254,w147,w145],0x101a69007a071d5901e1cd071f3b051d59051a051f59042b02a1d7a0396907f1f5b017014031eb0031f01eb4b1f90382c032d03c7a0293d068022f02280297a01993e),
([w0,w1,w2,w168,w4,w144,w146,w145],0x101d6901d69007604e4b4f01e4f051b1d01ce05394e042b02a1b012ab3ac013901701403601c1ce031ce01c1ce0382c032d0791b1d0023d022f02280296c01c3e),
([w0,w1,w2,w3,w169,w144,w146,w145],0x101d6901d69007601ea01e4f051b1d06d1ff05391aa042b02a1b012ae7e013901701403601c1ea031ea01c1ea0382c032d0791b1d0023d022f02280296c01c3e),
([w0,w1,w2,w3,w4,w144,w146,w170],0x101eb01d69007604e4b4f01e4f051b1d06d1ff05391ad042b02a1b012ac3ce013901701403601c1eb031eb01c1eb0382c032d0791b1d0023d022f02280296c01c3e),
([w0,w1,w2,w3,w4,w146,w210,w145],0x104e3901a1d06e07606e02e4e056e05801a6d042b02a1b0139012e017014036034e01c4e01c4e0382c032d0796e023d0022f02280296e01c3e),
([w0,w1,w2,w320,w3,w4,w144,w145],0x101a1d07601e2e055c051a042b01d1fa05c0002a1b0139017014017e036031f01c74b0382c07e3a19032d03c5c023d022f022801ec0295c01c3e),
([w0,w1,w2,w3,w4,w144,w321,w145],0x104e591901a1d007606e01e2e056e01bb051a042b02a1b011985b013901701403601c4e034e01c4e0382c032d0796e0023d022f02280296e01c3e),
([w0,w1,w2,w41,w252,w4,w144,w145],0x101a1d07601e5d051d018042b061fa01a6d001ec02a1b0139017014016d2ab03603394f01c75d0382c04d6d1ce032d03c18023d022f01ec02180291801c3e),
([w0,w1,w2,w41,w3,w253,w144,w145],0x101d1cc071d05c055c055c042b061cc02e4f05c002a1b0139017014017e036031f01c3a0382c04d4b1ea032d03c5c023d0580228025c0295c01c3e),
([w0,w1,w2,w3,w322,w4,w144,w145],0x101a1d07601e391f01b1d19a5903f02b3b7e03f1b3a01a6d02b2c01ce02a1b013901702d1985b016d3f06381fa0381f01ce4b5d00382c02d381ce03c3f023d022f01db3f023f0293f03e3f),
([w0,w1,w2,w323,w3,w4,w144,w145],0x101a1d075d01e5d0518e051a042b0018e0593b002a1b01390170140595b0359035901c5903859059319032d03c18e023d022f0218e02ff02918e01c3e),
([w0,w1,w2,w252,w150,w4,w144,w145],0x101a7b075d01e5d001a6d05d74b055d018042b03da02a1b013901702a6d2ab014031b3da03396901c74b04d6d1ce0383a032d03c18023d022f03c1802ff0291801c3e),
([w0,w1,w2,w252,w3,w177,w4,w145],0x1062ff01a1d005c5d05c7b01a6d01d2ff02e5d05c002a1b011e0139011ef012e03601c1e4b01ef1de190386d5d0381f032d03c5c025c023d025c01ef0295c01c3e),
([w1,w2,w3,w270,w4,w144,w146,w145],0x103c690481b0071b6905a6901e391dc01801dc023d022f051803c690518042b04802a1b015a013901702a29014031b4801c28c03396901c74b01c3e038418032d),
([w0,w1,w2,w3,w4,w146,w272,w145],0x101ca01a1d01ca07601e4f02e4e051ca06801a6d042b02a1b0139012e017014036034e01c1f01c4e0382c032d0791ca023d0022f02280291ca01c3e),
([w0,w1,w2,w3,w4,w144,w324,w145],0x101ca01a1d007604e7e1901e2e051ca01dc051a042b02a1b011985b013901701403601c4e031f01c4e0382c032d03c1ca0023d022f02280291ca01c3e),
([w0,w1,w2,w150,w3,w4,w144,w254],0x1018e071da01e1da0518e051a042b018e01a1d0591d007f1b013901701402a1d2ac0359035901c590385904d59032d068023d022f0218e03c18e02918e01c3e),
([w0,w1,w2,w3,w4,w187,w146,w145],0x101d68066801b9066802e1e4b01b91e051b1d06d1de02c3918041e4b02a1b012e03914a011e014066801f1b94f001b91e4b02c5f1b902d4a0791b1d003e3d021e4b02280296c03e6c),
([w0,w2,w3,w4,w187,w146,w145],0x10681d0681b01c1f6c0584c680584b0581e0681b06d5f2c8190382c5f2c80581e04a2a04a104a104a104a10681d001c3e6c0584b02285f04a2919),
([w0,w1,w2,w3,w4,w325,w144,w145],0x101d391f0619a5901b9063a02e1b801ea051b1d05391f04185d043a02a1b0139011985b4da014b2ae01406491cc01f1b800491ea02c495f02d4903c1b1d023d01b9024b1b902280293a01c3e),
([w0,w1,w2,w3,w326,w4,w144,w145],0x101a1d07602e4f001a90051d59051a042b06d185902a4c013901707f7e014036031f0495905949190382c0492d03c1a9023d022f01f902280291a901c3e),
([w0,w1,w2,w3,w253,w151,w144,w145],0x101a958002e4f07601a901a9054c6905391f02c4b7e042b02a4c013907f7e017014036031f04d4b1ea0493a0382c0492d03c1a9023d0791a905802280291a901c3e),
([w0,w1,w2,w3,w4,w146,w277,w145],0x105801a1d018d076018d02e4e051d6905391801a6d042b02a4c0139012e017014036034e01c4e0494e0382c0492d07918d023d0022f022802918d01c3e),
([w0,w1,w2,w3,w4,w144,w327,w145],0x102bc01a1d0076018d01e2e051b1d04e5d19051a042b02a1b011985b013901701403601c4e034e0494e0382c0492d07918d0023d022f022802918d01c3e),
([w0,w1,w2,w3,w151,w4,w144,w254],0x104807604f396801f901a1d0054c59051a042b02c1d5907f4c013901707f1d2ac01403603590495904d590382c0492d01f9023d022f0794802280294801c3e),
([w0,w1,w2,w3,w4,w144,w328,w145],0x101eb01a1d07a076073b5901e391f051d59051859051a042b02a1d7a02d1985b01390170140360031f01eb4b1da02c328b032d03c7a01bc023d022f02280297a01993e),
([w0,w255,w2,w3,w4,w30,w144,w145],0x101a1d036031f061a802e4b1e90056a051a046a046a02a4c0139031e9014b29b01401df01f494f06a0494b5904d50492d03c6a023d01993e026a02280296a01df),
([w0,w1,w329,w2,w3,w4,w144,w145],0x101a1d07602e4f051cf051a042b02a4c013901701401e90594e19002c1cf017e036031f0491e90382c0492d01cf03c1cf023d022f02280291cf01e901c3e),
([w0,w1,w2,w3,w4,w144,w330,w145],0x107a4e1901d7a007604e7e1901e4f053f053f053f042b02a4c04e198011f4e0170140360031f02de4b4f0382c032d03c3f01bc023f022f02280293f01993e),
([w0,w1,w256,w3,w4,w144,w178,w145],0x1018d1da1901a1d0076001ab056e046e051a042b02a4c011d901390170140360491d9031d90491d90382c0492d03c6e026e023d022f022801ab01c3e),
([w0,w1,w2,w3,w4,w257,w147,w145],0x107a4e1901d7a02de07601e4f04e1f053f053f053f042b02a4c04e298011f5b0170140360031f02de4b4f0382c032d03c3f0293f068022f02280293f01993e),
([w0,w1,w2,w3,w4,w257,w178,w145],0x1018d4e1901f906e076002e4e056e046e051a042b02a4c012984e01390170140360494e034e0494e0382c0492d03c6e026e01f9022f02280296e01c3e),
([w0,w1,w2,w3,w331,w4,w144,w145],0x101d1a9061a902e4f01f905c0055c055c045c06d5c02a4c012e017e017e014036031f0494b4e07e1cd190382c0492d03c5c025c025c01f902280295c01c3e),
([w0,w1,w2,w3,w4,w30,w257,w145],0x101f9061a801f1cd061a802e4b4e0056a051a046a046a02a4c013901f9298014b1f901404d601f494f002de04d2c0492d03c6a01f903e6a026a02280296a01c3e),
([w0,w1,w2,w3,w4,w257,w330,w145],0x107a4e1901d7a007604e4f1904e1f053f053f053f042b02a4c04e298011f4e017014036002de02de4b4f0382c032d03c3f0293f023f022f02280293f01993e),
([w0,w1,w2,w3,w331,w4,w257,w145],0x101d1a9061a902e4e01d1a900055c055c045c06d5c02a4c012e014b4db012984ba014036031f0494b4e04f1cd190382c0492d03c5c025c025c025c02280295c01c3e),
([w0,w1,w2,w3,w4,w257,w332,w145],0x1018d4e1901f90076002e4e056e046e051a042b02a4c012984ba01390170140360494e034e0494e0382c0492d03c6e026e01f9022f02280296e01c3e),
([w237,w0,w1,w2,w3,w4,w144,w264],0x107a07601e1da051ad051a042b02a4c013901701407a031f049590382c0492d03c1ad023d022f02280291ad01c3e01ad591901ad4e19071da051ad01b1ad03590),
([w237,w0,w1,w2,w3,w4,w144,w273],0x1018d018d01e2e05189051a042b07f4c0139017014036031e90491e90382c0492d079189023d022f022802918901c3e01e901894e19071e90518901891fc19031e90),
([w0,w1,w2,w150,w26,w151,w4,w144],0x102e71dd01a1880051a042b05e401a6d065905e0013901707f1b042d02a4c0381f04d6f04d6f004d602d7d023d022f0795e01db5e03c5e0295e03e5e),
([w0,w1,w2,w3,w4,w144,w333,w145],0x104e1b5901a1d007606e01e2e056e02b8051a042b02a1b011985b012e017014036028a032b80492b80382c0492d03c6e026e026e022f02280296e01c3e),
([w0,w1,w2,w3,w334,w4,w144,w145],0x101a4f07601e2e001a4f0055e051a042b06f02a1b013901707f7e014036031f0496f04d6f0382c0492d03c5e023d022f0795e02280295e01c3e),
([w0,w1,w2,w3,w4,w144,w335,w145],0x101ca01a1d007601e4f01e2e051ca01dd051a042b02a1b011985b012e01701403601dd031f0494e0382c0492d03c1ca021ca021ca022f02280291ca01c3e),
([w0,w1,w2,w3,w259,w151,w4,w144],0x102e6901a69001a69065905e051a042b02c5e01e8013901707f1b02a4c014031f0496f04d6f01e80382c0492d023d022f0795e03c5e025e0295e01c3e),
([w0,w2,w3,w26,w4,w187,w144,w145],0x101d1dd04d603b061dd01e2e04d1e4b05f1b1dd05f4a03db05f1e3b05f1b1dd06d5f0382c02c5f002a1b012e07d13db011e02d5f7e016d5f03c5f025f03e5f025f01db5f025f0295f),
([w0,w2,w3,w26,w4,w144,w279,w145],0x101be01a1d01be07604d701e28a0328b03db031a02b28a028b1b590386d5901a6d02b2c002a1b02d7d0139017032d013db03c28b03e28b023d022f01991db0228b02928b),
([w0,w1,w2,w3,w101,w30,w144,w145],0x101a1d07601e1f064b5903d1bb06a056a051a042b019f02a1b01390719f014b5b01404d601f1bb001c19f04d2c0492d05a6a023d03e2f0022805a6a01c3e),
([w0,w1,w2,w162,w3,w30,w144,w145],0x101a19c07601e1f055d051a042b001a19c0002a1b0139076f0140595b04d601f19c004d2c04d6f0492d03c1b4c023d03e2f022805a3a0293a01c3e),
([w0,w1,w2,w3,w336,w4,w144,w145],0x101a1d07601e2e0619a5903d1bb06a056a051a042b019f02a1b0139017011985b014036031f04919f06a0382c0492d03c6a023d022f0022805a6a01c3e),
([w0,w1,w2,w337,w3,w4,w144,w145],0x101a7b07601e2e055d051a042b001a7b06f7002a1b013901701402a1985b036031f0496f0382c04d6f0492d03c1b4c023d022f022803c3a0293a01c3e),
([w0,w1,w2,w150,w3,w151,w30,w144],0x101f19c01a19c0051a042b0594b01a19c065906f00139076f07f1b01402a4c01f19c004d6f04d6f04d60492d023d03e2f0791b4b0241a803c3a0293a01c3e),
([w0,w1,w2,w150,w3,w4,w261,w144],0x101a19c02e19c01cb051a05918042b01a19c06f06590013902a1b01701402a4c031f01cb0496f0386f04d60492d023d03c1b18022f0241a803c3a0293a01c3e),
([w0,w1,w2,w3,w274,w30,w144,w145],0x101a2bc07601e1f01fb03d2bc01a8051b4c051a042b0284b5d02a1b0139071fb07f4b5b01404d601f2bc001c1fb04d2c0492d0791a80793d05a2f006b2805a1a801c2fe),
([w0,w1,w2,w3,w4,w338,w144,w145],0x101a2bc01fb03d2bc07601e2e01a8051b4c051a028185d042b02a1b013902a1985b017014036031f01a80491fb0382c0492d03c1a80793d00792f03c2805a1a801c28c),
([w0,w1,w2,w168,w4,w144,w147,w145],0x104e1b6901d69007601e4f01e4f051b1d054e5d056c042b02a1b04e3ac4dc011f2ab017014036001ce01ce4b4f0382c032d03c1b1d0291ce3f021f1ce022f02280296c01993e),
([w0,w1,w2,w3,w169,w144,w147,w145],0x104e1b6901d69007601e4f01e4f051b1d051aa3a056c042b02a1b04e7e4dd011f2ae017014036001ea01ea4b4f0382c032d03c1b1d0291ea1aa021f1ea022f02280296c01993e),
([w0,w1,w2,w3,w4,w144,w147,w170],0x104e1b5901d69007601e4f01e4f051b1d051ad3a056c042b02a1b04e3ce4de011f2ac017014036001eb01eb4b4f0382c032d03c1b1d0291eb1ad021f1eb022f02280296c01993e),
([w0,w2,w3,w265,w4,w144,w147,w145],0x104d4f01d1f28a007604d1e01e3b036028a031f03b7051b1d04d5051f28a042b03b02a1b07d4f011f18f017032d01403c1b1d0294d4f021f4f022f01993e02280296c),
([w0,w1,w2,w3,w4,w147,w210,w145],0x104e1b5901a4e02b807601e2b801e2e051b1d02b8051a042b02a1b011f5b02e4e017014036031f002b83580382c032d03c1b1d021f4e0291a4e022f022802918801993e),
([w0,w1,w2,w339,w3,w4,w144,w145],0x101a1d07601e2e055d051a042b061fa02e80002a1b0139017014017e036031f0492e80382c049a0492d03c1b1d023d022f0228023a0293a01c3e),
([w0,w1,w2,w3,w4,w144,w340,w145],0x104e1b5901a1d007601e2b801e2e051b1d02b8051a042b02a1b04e198012e0170140360031f04d2b80382c032d03c1b1d029184e021a4e022f02280296c01993e),
([w0,w1,w2,w3,w268,w4,w147,w145],0x101a1b1d07601e5801d6803f02b58053f051a042b03f6d02a1b03914a017014a014036005870381f03846d032d03f680293d022f002280293f01993e),
([w0,w1,w2,w3,w341,w4,w144,w145],0x101a1d07601e391f03a1b1903f02b3b7e053f051a042b03f3a1902a1b0139017011985b014036031f04974b03f03843f0492d03c3f023d022f002280293f01c3e),
([w0,w1,w2,w342,w3,w4,w144,w145],0x101a7b075d01e5d055d051a042b005919b0593b002a1b013901701402a1985b0359031f0495903859059494a0492d03c1b1ad023d022f0245d03c3a0293a01c3e),
([w0,w2,w3,w165,w4,w144,w147,w145],0x104d6901d1dd007604d1e01e1f6f019d01dd031f59034b73b051b1d04d5051f1dd042b019d02a1b07d69011f18a017032d01403c1b1d0294d69021f69022f01993e0246d0296c),
([w0,w1,w2,w3,w4,w144,w343,w145],0x104e1801a1d007601e4f01e2e051b1d01dd051a042b02a1b04e198012e0170140360031f04d4e0382c032d03c1b1d029184e021a4e022f02280296c01993e),
([w0,w1,w2,w3,w4,w344,w144,w145],0x101d391f0619a5901b907601e2e01b93a19051b1d05391f028185d0471aa02a1b0139011985b017014036031f01b80491b90382c0492d0791b1d023d0022f022803a22be1901c3e),
([w0,w1,w2,w3,w345,w4,w144,w145],0x101a4f07601e2e005919b0051b4c051a042b02c185902a1b013901707f7e014036031f0495903dc0382c0492d03c1b4c023d022f0793a02280293a01c3e),
([w0,w1,w2,w3,w182,w151,w144,w145],0x104f58001e2e07603b07e719a054c69051f5802c1e1aa02b2c02a4c012e07f1e017014036031f04d3b0580382c0492d03c4c1cc021f4f0791e1aa022f022802911901c3e),
([w0,w2,w3,w4,w275,w144,w147,w145],0x104d4f01d2e9003b02e9031f07604d4f03b4b02e9051d6904d5051f2e90382c042b02a4c07d4f011f18b032d01701403c1d2e90294d4f021f4f01993e022f022802948f),
([w0,w1,w2,w3,w4,w147,w277,w145],0x105801a4e04e1a19b07606801e2e051d6905188051a042b02a4c011f5b02e4e017014036031f004e580382c032d03c1d68021f4e0291a4e022f022802918801993e),
([w0,w1,w2,w3,w4,w144,w346,w145],0x104e3b01a1d007602e901e2e051d6905185d051a042b02a4c04e198012e0170140360031f04d4e0382c032d03c1d2e9029184e021a4e022f02280296c01993e),
([w0,w1,w2,w3,w151,w4,w144,w264],0x10594c07604f391f03dc01a4f0054c59051a042b02c1b1ad02a4c013901707f1b01403dc031f0495904d590382c0492d03c3a023d022f0791b1ad02280293a01c3e),
([w0,w1,w2,w3,w4,w278,w147,w145],0x101a1b1d07a1d07a075801e5802f58051b1d051a06d1ff042b02a1b03914a07f4a017014033ad001991f03ad580382c032d0797a03d39e00792f0287918807a1ee1901992fe),
([w0,w1,w2,w3,w4,w144,w347,w145],0x107a3a1901a1bc07a073a02f3b7e01e391f051b1ad03a419051a042b02a1b02a1985b0139017014033ad07a031f0493ad0382c0492d03c7a00793d0792f03c2807a1ee1901c28c),
([w0,w1,w2,w3,w348,w4,w144,w145],0x101a6907601e2e001a6905e055e051a042b028f02a4c01390170595b014036031f0495903590382c0492d03c5e023d022f05a5e02280295e01c3e),
([w0,w1,w2,w3,w349,w4,w144,w145],0x101a6907601e2e001a6906f7051b4c051a042b06f02a1b013901702a1985b014036031f0496f03fd0382c0492d03c1b4c023d022f03c3a02280293a01c3e),
([w0,w1,w2,w3,w4,w144,w350,w145],0x1001a7b01a7b0719c038c01e2e057b019c051a042b02a1b07f1985b0139017014035903590359049590382c0492d03c1b1890791bf023d022f02280291bf01c3e),
([w0,w1,w41,w3,w351,w4,w144,w145],0x101a7b07601e2e02b9013902b9055d051a042b02b9061fa01a7b002b90036031f04918f0492d0382c04d18f03c1b4c023d022f029118f0228023a01c3e),
([w0,w1,w2,w3,w352,w4,w144,w145],0x101a1b4c07601e2e05e03d4e4a05e055e051a042b028f02a1b013901703a5b1014036031f0493a01c3a0382c0492d05a5e03d5a4f05a2f006b2805a5e01c3a),
([w0,w1,w2,w3,w353,w4,w144,w145],0x101a1d07601e2e06f01a4e5906f7051b1d051a042b06f02a1b013901702d1985b01404d601f4d4f04d6f004d2c02d7d03c1b1d023d022f03e3a02280293a03e3a),
([w0,w1,w162,w3,w351,w4,w144,w145],0x101a7b07601e2e02b9013902b9055d051a042b02b9001a7b000036031f049590492d0382c04d5903c1b4c023d022f0293a022805a3a01c3e),
([w0,w1,w2,w3,w4,w144,w354,w145],0x1019c01a1d0076038c01e2e057b019c051a042b02a1b011985b012e017014036034e034e0494e0382c0492d03c1b1d02184e021a4e022f02280291bf01c3e),
([w0,w1,w2,w3,w4,w355,w144,w145],0x101a1d0619a5902b8066c01e2e06a056a051a02b8046a02a1b012e011985b4df011e01404d601f28a004d2b804d2c02d7d03c6a026a03e6a026a02280296a03e6a),
([w0,w1,w2,w3,w356,w4,w144,w145],0x101a7b07601e2e001a7b0055e051a042b019c02a1b013901707f7e014036031f0495904d590382c0492d03c5e023d022f0795e02280295e01c3e),
([w0,w1,w2,w3,w186,w151,w144,w145],0x101a4f001a1e07602e4f05e055e051a02c5e05802a4c012e07f1e017014036031f04d1cd04d76c0382c0492d03c5e025e0795e022f02280295e01c3e),
([w0,w1,w2,w3,w151,w4,w144,w269],0x101a4f07602e4f05e01a4f0019c051a042b02c5e02a4c013901707f1b014036031f0495904d590382c0492d03c5e023d022f0795e02280295e01c3e),
([w0,w1,w2,w3,w4,w144,w357,w145],0x101c801a1d01a1dd076073b5901e2e051c801dd051a042b02a1b02d1985b01390170140360031f04d5904d2c032d03c1c803e1c8023d022f02280291c801993e),
([w0,w1,w2,w3,w358,w4,w144,w145],0x101a4f02f602e4f05e03d4f0055e051a042b028f02a1b0139017e07e15b014036031f0493a0493a0382c0492d03c5e023d022f05a5e02280295e01c3e),
([w0,w1,w2,w3,w270,w151,w4,w144],0x102e71dc01a3ed003d4c5802f605e051a042b05e4048013901707f1b02a4c014031f0493a04d3a01c603845e0492d03d3c6905a2f05a5e003c2805a5e01c28c),
([w0,w1,w2,w3,w359,w4,w144,w145],0x101a1d07601e2e06f01a4f0051b1d051a042b06f02a1b0139017017e014036031f0496f04d6f0382c0492d03c1b1d023d022f023a02280293a01c3e),
([w0,w1,w150,w3,w351,w4,w144,w145],0x101a7b075d01e2e03ee013903ee055d051a042b03ee001a7b0595d1903ee00318a031f04918a0492d03818a04d18a03c1b59023d022f029118a0245d03c3a01c3e),
([w0,w1,w2,w162,w3,w271,w144,w145],0x101a7b076f01e6f055d051a042b001a7b0002a1b01390170140593f819036031f0496f0382c04d6f0492d03c1b6023d022f0242c05a3a0293a01c3e),
([w0,w1,w2,w150,w3,w151,w271,w144],0x106f6801a19c0051a042b0594b01a19c006f0013901707f1b01402a64e8031f0496f04d6f0386f04d60492d023d022f0791b4b0245d03c3a0293a01c3e),
([w0,w1,w2,w3,w360,w4,w144,w145],0x101a1d061cc01e2e019c02e7b0057b051a047b019c02a1b012e011e017e014036031f0491e19c04d19b6c0382c0492d03c1b1d021a4f021e7e023a02280291bf01c3e),
([w0,w1,w2,w361,w3,w4,w144,w145],0x101a7b076f01e2e055d051a042b001a7b038c002a1b01390170140595b036f036f0496f0386f04d6f0492d03c1b189023d022f0245d05a184bb02918801c3e),
([w0,w1,w2,w150,w3,w4,w144,w273],0x101a19c06801e2e055d051a042b06f01a19c06f7007f1b013901701402a29f1fc036f036f0496f0386f04d6f0492d0791b18023d022f02418d03c3ed02918801c3e),
([w0,w1,w2,w150,w3,w4,w275,w144],0x101a1b6902e74b01cb051a05918042b01a1d06f06590013902d1b01701402a4c01f4d69004d6f04d6f04d602d7d023d03e1b18022f0241a803c3a0293a03e3a),
([w0,w1,w2,w150,w151,w4,w276,w144],0x1051a02e69042b01a690001a6d0065905e013901401707f594e902a4c031f038590495904d5904d60492d023d025e022f0795e03c5e0295e01c3e),
([w0,w1,w2,w150,w3,w4,w144,w277],0x1006801e2e051b18051a042b019c01a1d06690011b012e01701402a4c031b69031a69049719c03818804d60492d021b18021a69022f02418d03c3ed02918801c3e),
([w0,w1,w2,w362,w3,w4,w144,w145],0x101a1d07601e2e05c5d01a6d02b2c01d1fa05c05c002a1b01390170128011ef036031f04974b0382c05d3a190492d03c5c023d022f022801ef06b5c01c3e),
([w0,w1,w2,w363,w3,w4,w144,w145],0x101a1d07601e2e055d051a042b061fa02e802e87002a1b0139017014011985b036031f0492e80382c049a0492d03c1b1d023d022f0228023a0293a01c3e),
([w364,w0,w2,w3,w4,w187,w144,w145],0x101d4bc04d60381f061e4bc01e2e01c1e4b055f055f0382c045f02a1b012e07d12aa011e014028c5f0295f01c3e03e5f06b280295f05f6805f3b005f3b05f41905f1af190),
([w0,w2,w3,w4,w187,w289,w144,w145],0x101d1bc061bc01f18c036031f0061bc01e2e01b86c190491e4b051b1d051f18c0285f7b02c495f041e4b02a1b012e018c1049118c011e01403c1b1d026c001c3e021e4b0228018c6c19),
([w0,w2,w363,w3,w4,w187,w144,w145],0x101d4bd036031f061e4bd01e2e0491e4b057b057b0382c047b067b1cc01f3fe007b3b002a1b012e04913fe011e014011af7e03c1b1d022c801c3e021e4b0228025f4ea0291de),
([w0,w2,w3,w4,w187,w365,w144,w145],0x101d1dd05f1b1dd05f3b04d60381f0061dd01e2e05f1e7e04d1e4b05f1b1dd06d5f00382c02c5f02a1b012e05f4a07d13db011e013db03c5f025f06b5f03e5f025f025f0295f),
([w0,w1,w2,w3,w366,w4,w144,w145],0x101a1d07601e2e01881b1906e06e056e051a042b019f02a1b0139017011985b0140360319f04919f01c19f03819f0492d05a6e023d022f002280296e01c3e),
([w0,w1,w2,w3,w4,w144,w367,w145],0x101fb01a2bc018d071fb018d01e2e051b18901bf45d19051a042b02a1b07f1985b0139017014031fb01c1fb031fb0491fb0382c0492d07918d00793d0792f06b2805a18d01c2fe),
([w368,w0,w1,w2,w3,w4,w144,w273],0x1018d018d01e2e05189051a042b07f4c0139017014036031e90491e90382c0492d079189023d022f022802918901c3e001894e19071e90518901891fc19031e90),
([w0,w1,w2,w3,w4,w144,w273,w367],0x1003d2bc01a2bc02f1fb071fb01e2e01bf45d19051b189051a042b07f29f1fc07f1b013901701401c1fb031fb031fb0491fb0382c0492d00791890793d0792f06b2805a1bf01c2fe),
([w0,w1,w2,w361,w3,w4,w144,w273],0x101a19c076f01e2e05189051a042b001a19c06f7007f1b01390170140591fc19036f036f0496f0386f04d6f0492d0791b189023d022f0245d05a4bb02918801c3e),
([w0,w1,w2,w3,w4,w144,w273,w369],0x1001a49b01a1d0749c07601e2e005189051a02b2c0129f18907f4c01390170150349c036033949c049749b0382c0492d02189079189023d022f022802918901c3e),
([w0,w1,w2,w370,w3,w4,w144,w145],0x101a7b07601e2e05e5d01a7b02b2c05e01a7b05e002a1b0139017012805d5b036031f04975d0382c04d3a0492d03c5e023d022f022806b5e05a5e01c1db),
([w0,w1,w2,w371,w3,w4,w144,w145],0x101a1d07601e2e055d051a042b06f01a7b06f7002a1b0139017014011985b036031f0496f0382c04d6f0492d03c1b1d023d022f0228023a0293a01c3e),
([w0,w1,w3,w351,w151,w4,w144,w145],0x101a4f07602e4f001a4f002a4c013901707f18b054c59051a042b02c593fa014036031f04918b04d18b0492d0382c03c4c1cc023d022f0793a029118b022801c3e),
([w0,w1,w2,w372,w3,w4,w144,w145],0x101a1d07601e2e055d051a042b019c01a7b038c002a1b0139017014011985b0360318804975d0381880383a0492d03c1b1d023d022f0245d0218802918801c3e),
([w0,w1,w2,w373,w3,w4,w144,w145],0x101a1d075d01e5d018e5d01a6d02b5d018e018e05d73b002a1b0139017011ef01ef5b5d031b1d031ff04974b0386d5d05d3a190492d03c18e023d022f0218e01ef06b18e01c1db),
([w0,w1,w2,w374,w3,w4,w144,w145],0x101a1d07601e5d055d051a042b0591b1d05919b0593b002a1b0139017014013fe036031f049590385903fe0492d03c1b1d023d022f0245d023a0293a01c3e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D7 : List StD := ([
([w0,w1,w10,w168,w4,w144,w145],0x101a1d07601e391f051b1d03f042b02a4c012ab012ab0128036031f0492ab03f02d2ab03f6b0293d02f296b028296b001c2ab),
([w0,w1,w10,w3,w169,w144,w145],0x101d391f07601e391f051aa051aa042b02a4c012e012ae0128036031f0492ae0382c02d2ae05a1aa0293d02f3a0281aa001c2ae),
([w0,w1,w10,w3,w4,w144,w170],0x107a07601e391f051ad051a042b02a4c012ac012ac012807a031f0492ac0382c02d2ac01ad1b3a0293d05a2f0281ad001c2ac),
([w1,w6,w10,w168,w4,w144,w145],0x101a1d07601e391f051b1d05391f042b03c4c022ab022ab022806296b0293d02f296b028296b039a036031f0492ab02c3a03e2ab0),
([w1,w6,w10,w3,w169,w144,w145],0x101d391f07601e391f051b1d05391f042b03c4c022e022ae022805a60293d02f3a0283a039b036031f0492ae02c491aa03e2ae0),
([w1,w6,w10,w3,w4,w144,w170],0x101d391f07601e391f051b1d051a042b03c4c022ac022ac0228063a0293d05a2f0283a02dc036031f0492ac02c491ad03e2ac0),
([w6,w10,w3,w265,w4,w144,w145],0x101a1d07601e2e036031a06a056a051a042b018f03c4c022e0218f03e18f022804d60293d04d2f06a04d2807c),
([w6,w10,w3,w183,w4,w144,w145],0x101a1d07601e3bf031b1d03f0492b053f051a042b01ae03c4c021ae021ae03e1ae021ae05a60383d05a2f03f0382c018c),
([w6,w10,w3,w165,w4,w144,w145],0x101a1d07601e2e01c8031a04974b051c8051a042b02fd03c18a022e0218a03e18a0218a04d60293d04d2f01c804d2c02d7d),
([w6,w10,w3,w4,w187,w144,w145],0x101d3c803601af063c801e2e01af051b1d051f18c02c4918041e4b03c4c022e03e1af021af022805a60291f018c05a6c06b2807c),
([w1,w10,w3,w4,w289,w144,w145],0x101d3c805a603c907601e2e05a3a051b1d05391f06b280474b03c4c022e018c022be0228036031f00492be02c495f03e2be),
([w6,w10,w3,w4,w275,w144,w145],0x101a1d018b031a07602e74b01a8053a051a02c4918042b03c4c022e03e18b0218b022804d60293d01a804d2f04d2807c),
([w1,w10,w3,w4,w144,w291,w145],0x105a3a01a1d07a07605a2f01e3bf051b1d06b3a051a042b03c1ee018c021ee021ee02280360031f0491ee02c4928b03e1ee),
([w0,w1,w2,w3,w4,w375,w145],0x101a4e07601e2e052bf051a042b02a1b0139017014036031f0494e0382c0492d03c2bf023d022f022802912bf01c3e),
([w0,w1,w2,w168,w4,w144,w145],0x101a1d07601e5d055d03f042b02a1b0139017014036031f0494e03f0492d03c3f023d022f02280293f01c3e),
([w0,w1,w2,w3,w169,w144,w145],0x101d1cc07601b9051b1d05391f042b02a1b0139017014036031f01b80382c0492d03c1b1d023d01b902280293a01c3e),
([w0,w1,w2,w3,w4,w144,w376],0x101d5907601e4f051b1d051a042b07f1b0139017014036034e0494e0382c0492d0791b1d023d022f02280293ca01c3e),
([w0,w1,w2,w3,w4,w377,w145],0x101a4e07602e4e051d59051a042b02a4c0139017014036031f0494e0382c0492d03c488023d022f0228029148801c3e),
([w0,w47,w2,w3,w187,w144,w145],0x101d1cc03603b051b1d051f1b80382c02a1b012e04917e014061cc01e7e01b8041e4b011e03c1b1d021f4f01c3e02280296c03b),
([w0,w1,w2,w168,w169,w144,w145],0x101d6907601e4f051b1d05391f042b02a1b0139017014036031f0494e0382c0492d03c1b1d023d022f02280293a01c3e),
([w0,w1,w2,w168,w4,w144,w170],0x101d6907601e4f051b1d05391f042b02a1b0139017014036031f0494e0382c0492d03c1b1d023d022f02280293a01c3e),
([w0,w1,w2,w3,w169,w144,w170],0x101d6907601e4f051b1d05391f042b02a1b0139017014036031f0494e0382c0492d03c1b1d023d022f02280293a01c3e),
([w0,w1,w2,w3,w378,w144,w145],0x101d39c07601e7e051d69051f4ca02b2c02a4c012e017014036031f04e4b7e0382c0492d03c39c0239c022f0228029139c01c3e),
([w0,w1,w2,w3,w4,w144,w170],0x107a07601e4f051b1d051a042b02a1b013901701407a031f0494e0382c0492d01bc023d022f02280297a01c3e),
([w0,w1,w2,w3,w379,w4,w144],0x101e1da01d59076051a042b051ad013901702a1b014031f0495901bc0382c0492d023d022f01bc02280291ad01c3e),
([w0,w1,w2,w380,w4,w144,w145],0x101a1d07601e5d055d055d045d02a1b0139017014036031f04974b02c5d0492d03c39d023d022f022806b139d01c3e),
([w0,w1,w293,w3,w4,w146,w145],0x101d39f07602e74b052a906d2a9042b02a4c019e011e0150360381f019e7d0382c02d37d02a939e003e2f0282a90293d01993e),
([w0,w10,w3,w4,w187,w146,w145],0x101d1ab03601c1f061ab02e1e4b0491e4b055f06d5f0382c045f02a4c04a07d6c011e4b012805f1ab001c6c05f780285f0),
([w0,w1,w292,w41,w3,w144,w145],0x101a1d053cb051a063a01a78002a1b1d012e014018f04d601f7804d2c04d18f02d7d028c3cb0293d06b2803e3cb07c01c3e),
([w0,w1,w292,w3,w151,w144,w145],0x101a78001a78053a051a02c3a02a4c3eb012e018b01404d601f7804d18b04d2c02d7d028c3eb0293d05a3eb06b2807c01c3e),
([w0,w1,w293,w175,w3,w4,w145],0x1076052a9042b01d1f2aa02b2e002a4c011e01501ae03601ae7d0381ae0381f02aa028c2a903e2f06b2a90292a902aa01993e),
([w0,w1,w293,w3,w4,w238,w145],0x10073a8072e051b1d051f2aa042b02a1b39f01bd011e015031bd031f01bd7d0382c02aa028c39f039e39f03e2f06b2802aa01993e),
([w1,w10,w3,w4,w344,w144,w145],0x101d391f05a603c907601e2e05a3a051b1d05391f06b280471aa0794c022e012be022be0228036031f01c2be0492be0382c03e2be),
([w0,w1,w10,w3,w182,w151,w144,w145],0x104c78001e0707c039c050502c02b02a0107f0101030304d07803802d05a02905a02f06b001c),
([w1,w10,w3,w4,w278,w147,w145],0x101a1b1d05a1b1d07a077801e7805a2f051b1d051a06b6d042b0791ee039e1ee04a0791ee0128031ee001991f01ee780382c02fe1ee),
([w1,w10,w3,w4,w144,w347,w145],0x105a3a01a1b7a07a073a05a2f01e391f051b1ad06b3a051a042b03c1ee02a1ee0791ee0791ee03c28031ee07a031f0491ee0382c028c1ee),
([w0,w1,w10,w3,w381,w4,w144,w145],0x101a03f902e01b180394a03f80505040402a010102a01030304904903807d05a02905a05a06b001c),
([w0,w1,w242,w10,w3,w144,w273],0x101a1d051b1d051a07f4c012e0128071b1d01e2e042b0036031fc0382c07d1fc0491fc05a1b1d0293d06b28007c01c1fc),
([w0,w1,w382,w3,w4,w144,w145],0x101d3a9063a901e2e051b1d051f2aa041e4b02a1b3a901af01af016c067d1af01f2aa01af7d02c7d1af02aa028c1b1d0296c03e1e4b06b2802aa03e6c),
([w10,w3,w4,w187,w289,w144,w145],0x101d4a905a60291f036031f0061e4a901e2e05a6c0491e4b051b1d051f18c06b2802c495f041e4b03c4c022e018c03e6c021e4b0228),
([w0,w382,w3,w4,w187,w144,w145],0x101d3a9063a901f2aa063a901e2e03a81e051b1d051f2aa02c1de041e4b02a1b3a9016c0011e3a8016c028c1b1d0296c03e6c03e1e4b06b2802aa),
([w0,w123,w2,w160,w4,w144,w145],0x101a1d07601e5d039d1b03cc02b2c02a1b01390170128036031f04974b03f0492d03c3f023d022f022806b3f03cc),
([w0,w1,w2,w3,w4,w383,w145],0x101a4e07601e2e052bf051a042b02a1b0139017014036031f0494e0382c0492d03c2bf023d022f02280292bf01c3e),
([w0,w123,w2,w3,w4,w383,w145],0x101a1b1d07601e2e02bf1b48801a28d02b2c02a1b01390170128036031f0493a0382c0492d03c2bf023d022f022806b2bf01c1db),
([w0,w123,w2,w3,w384,w144,w145],0x101a1d07601e2e04895d01a6d02b2c02a1b01390170128036031f04974b01ac0492d03c489023d022f022806b148901ac),
([w0,w123,w2,w168,w4,w144,w145],0x101a1d07601e5d039d1b03f02b2c02a1b01390170128036031f04974b03f0492d03c3f023d022f022806b3f01c1db),
([w0,w2,w3,w4,w385,w144,w145],0x101d1fe036031f061e1fe01e2e0491e4b05f7b06d5f0382c02c5f02a1b012e04914aa011e012803c5f025f01c39e025f022806b5f),
([w0,w123,w2,w217,w4,w144,w145],0x101a1d07601e2e05d6d06e06e02a1b01390170128036033cd04971ac01ac0492d03c6e023d022f022806b6e01ac),
([w0,w123,w2,w3,w4,w144,w273],0x1018d018d01e2e01895d01a6d02b2c07f1b01390170128036033cd04971ac01ac0492d079189023d022f022806b18901ac),
([w0,w125,w3,w4,w187,w144,w145],0x101d1fe03601af061fe01e2e01af055f055f0382c045f02a1b012e0496c011e01ef03c5f025f01c39e025f022801ef),
([w0,w1,w125,w3,w4,w144,w273],0x1018d018d01e2e05189051a042b07f1b01390170128036031fc0491fc0382c0492d079189023d022f022806b18901c1db),
([w0,w2,w3,w4,w187,w194,w145],0x101d1fe036031f061fe01e2e0491e4b055f01ef0382c02c5f02a1b012e04911ef011e01503c5f01ef01c3e025f02280295f),
([w0,w1,w2,w3,w4,w194,w273],0x1018d018d01e2e0518901ec02b2c07f1b0139017015036034e0494e0382c0492d07918901ec022f022802918901c3e),
([w0,w2,w3,w4,w386,w144,w145],0x101d1fe036031f061fe01e2e0491e4b055f055f0382c045f02a1b012e04917e011e01403c5f025f01c3e025f02280295f),
([w0,w1,w2,w168,w4,w194,w145],0x101a1d07601e5d055d03f02b2c02a1b0139017015036031f0494e03f0492d03c3f023d022f02280293f01c3e),
([w0,w2,w3,w4,w386,w194,w145],0x101d1fe036031f061fe01e2e0491e4b055f06d5f0382c02c5f02a1b012e04914cb011e01503c5f025f01c3e025f02280295f),
([w0,w1,w2,w387,w4,w194,w145],0x101a1d07601e2e055d06e06e02a1b0139017015036034e0494e0382c0492d03c6e01ec022f02280296e01c3e),
([w0,w1,w2,w3,w4,w194,w388],0x1018d018d01e2e0518901ec02b2c07f1b0139017015036034e0494e0382c0492d07918901ec022f022802918901c3e),
([w0,w1,w2,w3,w4,w144,w389],0x1018d018d01e2e01895d051a02b2c07f1b013901701503603394cc04975d0382c0492d079189023d022f022805a18901c1db),
([w0,w1,w2,w3,w4,w144,w390],0x101a1d07601e2e05189051a042b07f1b0139017014036034e0494e0382c0492d079189023d022f022802918901c3e),
([w0,w2,w3,w245,w187,w144,w145],0x101d1cc036031f061cc01e2e0491e4b055f055f0382c01bb02a1b012e04917e011e01403c5f025f01c3e01bb02280295f),
([w0,w1,w2,w3,w391,w144,w145],0x101a1d07601e2e052bb051a02b2c02a4c012e017014036031f04d4e0382c0492d03c2bb022bb022f022802912bb01c3e),
([w0,w1,w3,w246,w392,w4,w144],0x101e2e013901701a6907602a4c051a042b014053fa031f04929a0492d03603829a023d022f0293fa03c3fa022801c3e),
([w0,w1,w2,w3,w246,w4,w393],0x101e2e01a1d076051a0448a01dc013901702a1b014031f04974b036038448a0492d023d022f01dc0228029148a01c3e),
([w1,w2,w3,w394,w246,w4,w144],0x101e1f801a1d071f8018e022f018e051a042b01dc021ff013901702a1b029188014035904959035901c3e038590492d),
([w0,w1,w3,w246,w395,w4,w144],0x101e2e013901701a1d071f802a1b051a042b01401dc0329a04929a0492d0329a03829a023d022f029129a01dc022801c3e),
([w0,w1,w2,w3,w246,w391,w144],0x101e2e01a1d076051a02b42bb052bb012e01702a4c014031f04d74b03603842bb0492d022bb022f03c2bb02280292bb01c3e),
([w0,w2,w3,w246,w4,w187,w144],0x1031f01e2e0491e4b01d1f4ab036061e4cd055f03845f045f01dc012e04914ab011e02a1b014025f01c3e025f01dc02280295f),
([w0,w1,w2,w3,w396,w4,w144],0x101e2e01a1d076051a042b05189013901701b59014035904959036038590492d023d022f05a189022802918901c3e),
([w0,w1,w2,w3,w4,w144,w397],0x107a07601e4f051ad051a042b02a1b013901701407a031f0494e0382c0492d03c1ad023d022f02280291ad01c3e),
([w0,w2,w3,w398,w4,w144,w145],0x101a1d07601e2e036031f04974b055f051a042b0382c02a1b01390170492d01403c5f023d022f01c3e02280295f),
([w0,w1,w2,w3,w4,w144,w399],0x101a1d07601e2e05189051a042b07f1b0139017014036034e0494e0382c0492d079189023d022f022802918901c3e),
([w0,w2,w3,w400,w4,w144,w145],0x101a1d07601e5d03590359049590528b051a042b0385902a1b01390170492d01403c28b023d022f01c3e0228b02928b),
([w0,w2,w252,w3,w4,w187,w145],0x1036062ff0491e4b05f7b0386d7b05f7b01d2ff0381f02e7b002a1b04911ef011e011ef012e03c5f01c3e025f025f01ef0295f),
([w0,w1,w2,w3,w401,w144,w145],0x101a1d07601e2e052bb051a042b02a1b0139017014036031f0494e0382c0492d03c2bb023d022f02280292bb01c3e),
([w0,w2,w3,w4,w402,w144,w145],0x101a1d036031f07602e4f04959051d59051a0382c042b02a4c01390492d01701403c1fe023d01c3e022f02280291fe),
([w0,w1,w2,w403,w4,w144,w145],0x101a1d07601e2e055d051a042b02a1b0139017014036034e0494e0382c0492d03c3fb023d022f022802913fb01c3e),
([w0,w1,w2,w3,w4,w404,w145],0x101a4e07602e4e052bf051a042b02a4c0139017014036031f0494e0382c0492d03c2bf023d022f02280292bf01c3e),
([w0,w1,w2,w3,w405,w144,w145],0x101d39c07601e7e051aa051aa02b2c02a4c012e017014036031f04e4b7e0382c0492d03c1aa021aa022f02280291aa01c3e),
([w0,w1,w256,w3,w4,w144,w273],0x1018d018d01e2e05189051a042b07f4c0139017014036031fc0491fc0382c0492d079189023d022f022801ab01c3e),
([w0,w1,w2,w3,w4,w257,w264],0x107a07604e1f051ad051a042b02a4c013901701407a031f0494e0382c0492d03c1ad068022f02280291ad01c3e),
([w0,w1,w2,w3,w4,w257,w273],0x1018d018d02e4e05189051a042b07f4c0139017014036034e0494e0382c0492d07918901f9022f022802918901c3e),
([w0,w2,w3,w4,w406,w144,w145],0x101d1fe036031f061fe02e4f0494b7e055f055f0382c045f02a4c012e04917e017e01403c5f025f01c3e025f02280295f),
([w0,w1,w2,w3,w405,w257,w145],0x101d39c07604e1f051aa051aa02b2c02a4c012e017014036031f04e4b4f0382c0492d03c1aa021aa022f02280291aa01c3e),
([w0,w1,w2,w3,w4,w257,w170],0x107a07604e1f051ad051a042b02a4c013901701407a031f0494e0382c0492d03c1ad023d022f02280291ad01c3e),
([w0,w2,w3,w4,w406,w257,w145],0x101d1fe036031f061fe02e4f0494b4f055f055f0382c045f02a4c012e04914ac014b4ac01403c5f025f01c3e025f02280295f),
([w0,w1,w2,w3,w4,w257,w407],0x1018d018d02e4e05189051a042b07f4c0139017014036034e0494e0382c0492d07918901f9022f022802918901c3e),
([w0,w1,w2,w3,w408,w4,w144],0x101e1da01d59076051a042b051ad013901702a1b014031f04959036038590492d023d022f03c1ad02280291ad01c3e),
([w0,w1,w2,w409,w4,w144,w145],0x101a7b075d01e5d055d055d045d02a1b013901702a4031b39d031f04974b02c5d0492d03c39d023d022f03c2806b39d01c28c),
([w0,w1,w3,w351,w271,w144,w145],0x101a7b075d01e5d02a1b0139017055d051a042b014036031f0493f80492d0382c03c1b6023d022f02913f80242c01c3e),
([w0,w2,w3,w410,w4,w144,w145],0x101a1d07601e2e036031f04974b05f5d01a6d02b2c0382c02a1b01390170492d012803c5f023d022f01c1db022806b5f),
([w0,w411,w3,w4,w187,w144,w145],0x101d1fe03601af061fe01e2e01af055f055f0382c045f02a1b012e02aa011e014028c5f0295f01c3e03e5f06b2802aa),
([w0,w2,w412,w4,w187,w144,w145],0x101d1fe04d60381f061fe01e2e01c1e4b055f055f0382c045f02a1b012e07d14ce011e01403c5f025f01c3e025f06b280295f),
([w0,w2,w3,w169,w187,w144,w145],0x101d1cc036031f061cc01e7e01b8051b1d051f1b80382c041e4b02a1b012e04917e011e01403c1b1d021f4f01c3e01b802280296c),
([w0,w1,w2,w3,w413,w4,w144],0x101e2e01a1d076051a042b05189013901701b59014035904959036038590492d023d022f05a189022802918901c3e),
([w0,w1,w2,w414,w4,w144,w145],0x101a7b073aa01e2e055d051a045d02a1b0139017045d033aa03393aa04975d04d2c0492d03c3fb023d022f06b2805a3fb01c1db),
([w0,w1,w415,w3,w4,w144,w273],0x1018d018d01e2e05189051a042b07f4c0139017014036031fc0491fc0382c0492d079189023d022f022802918901c3e),
([w0,w1,w2,w3,w4,w416,w273],0x1018d018d02e4e05189051a042b07f4c0139017014036034e0494e0382c0492d07918901f9022f022802918901c3e),
([w0,w1,w2,w414,w4,w144,w273],0x101a1b4cf073aa01e2e055d051a045d07f1b0139017045d033aa033aa0493aa04d2c0492d0791b189023d022f06b2805a1bf01c1db),
([w0,w1,w3,w417,w4,w144,w273],0x101a69075d01e2e07f1b0139017055d051a042b014031fc031fc0491fc0492d0381fc0791b4c023d022f02911fc022801c3e),
([w0,w2,w3,w418,w4,w144,w145],0x101a1d07601e5d031b1d03391f04974b028b5d01a6d02b2c0386d5d02a1b01390170492d014aa03c28b023d022f01c1db0228b06b28b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
def b14_D6 : List StD := []
theorem b14_I6 : LevelN false b14_T 6 b14_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x0 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x1 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x2 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x3 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x4 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x5 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x6 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN false b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 16 b14_D7 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  · exact b14_C7x1
  · exact b14_C7x2
  · exact b14_C7x3
  · exact b14_C7x4
  · exact b14_C7x5
  · exact b14_C7x6
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x0 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x1 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x2 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x3 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x4 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x5 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x6 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x7 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x8 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x9 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x10 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x11 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x12 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x13 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x14 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x15 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x16 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x17 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN false b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 16 b14_D8 18 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  · exact b14_C8x1
  · exact b14_C8x2
  · exact b14_C8x3
  · exact b14_C8x4
  · exact b14_C8x5
  · exact b14_C8x6
  · exact b14_C8x7
  · exact b14_C8x8
  · exact b14_C8x9
  · exact b14_C8x10
  · exact b14_C8x11
  · exact b14_C8x12
  · exact b14_C8x13
  · exact b14_C8x14
  · exact b14_C8x15
  · exact b14_C8x16
  · exact b14_C8x17
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x0 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x1 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x2 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x3 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x4 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x5 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x6 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x7 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x8 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x9 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I9 : LevelN false b14_T 9 b14_D9 := levelStep b14_B b14_W b14_I8 (chunks 16 b14_D9 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C9x0
  · exact b14_C9x1
  · exact b14_C9x2
  · exact b14_C9x3
  · exact b14_C9x4
  · exact b14_C9x5
  · exact b14_C9x6
  · exact b14_C9x7
  · exact b14_C9x8
  · exact b14_C9x9
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C10x0 : levelOK false b14_T b14_t 9 (b14_D9.map Prod.fst) ((b14_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C10x1 : levelOK false b14_T b14_t 9 (b14_D9.map Prod.fst) ((b14_D10.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I10 : LevelN false b14_T 10 b14_D10 := levelStep b14_B b14_W b14_I9 (chunks 16 b14_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C10x0
  · exact b14_C10x1
  ))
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
def ffun (x : Fin 7 → Bool) : Bool := (25965847128345216484776495524812087 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.not, [18]⟩]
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
    exact excludes b8_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96349__k13

theorem PEqualNP.Outside.V_meta_96349__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25965847128345216484776495524812087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25965847128345216484776495524812087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96349__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96349__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96349__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96349__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
